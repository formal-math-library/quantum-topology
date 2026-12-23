/-
Connected bordisms of surfaces joined by single surgeries.
-/
import Canon.DGGPR.Proofs.StateSpace.UpperBound.SurgeryChain
import Canon.Lemmas.Bordism.Unbend
import Canon.Lemmas.CGP.BordismGluingCongr
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Spanning.Proofs.BallPair

/-!
# Connected bordisms joined by single surgeries

Any two connected bordisms between the same two surfaces are joined by finitely many surgeries, each
along one tube, through connected bordisms.  For a bordism with boundary, all ends are bent to the
outgoing side.  A closed manifold is cut along a sphere, and one part is changed after the other.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsSurgeryInvariant`: the properties that surgeries keep.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsSurgeryInvariant.of_connected`
-/

noncomputable section

open Set Filter Function Topology BordismB
open scoped Manifold ContDiff

namespace FurtherTheorems.GeneralisedOrbifolds

section Bend

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A bordism from the empty manifold to `N ⊔ M̄`, read as a bordism from `M` to `N`. -/
def unbendIn (V : BordismB (ClosedOrientedManifold.empty m) (N.sum M.reverse)) :
    BordismB M N where
  carrier := V.carrier
  orientation := V.orientation
  inCollar := V.outCollar ∘ Prod.map id Sum.inr
  outCollar := V.outCollar ∘ Prod.map id Sum.inl
  isLocalDiffeomorph_inCollar := fun p =>
    Manifold.isLocalDiffeomorphAt_comp_prodMap_id_inr (M := N.carrier) (M' := M.carrier)
      (F := V.outCollar) (p := p.1) (x := p.2) (V.isLocalDiffeomorph_outCollar (p.1, Sum.inr p.2))
  injective_inCollar := V.injective_outCollar.comp (injective_id.prodMap Sum.inr_injective)
  preserves_inCollar := by
    have h := ((Manifold.Orientation.preserves_prod_sum_iff halfLine N.orientation
      (-M.orientation) (-V.orientation) V.outCollar).1 V.reverses_outCollar).2
    rw [Manifold.Orientation.prod_neg] at h
    exact Manifold.Orientation.neg_reverses_iff.1 h
  isLocalDiffeomorph_outCollar := fun p =>
    Manifold.isLocalDiffeomorphAt_comp_prodMap_id_inl (M := N.carrier) (M' := M.carrier)
      (F := V.outCollar) (p := p.1) (x := p.2) (V.isLocalDiffeomorph_outCollar (p.1, Sum.inl p.2))
  injective_outCollar := V.injective_outCollar.comp (injective_id.prodMap Sum.inl_injective)
  reverses_outCollar :=
    ((Manifold.Orientation.preserves_prod_sum_iff halfLine N.orientation
      (-M.orientation) (-V.orientation) V.outCollar).1 V.reverses_outCollar).1
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h := congrArg Prod.snd (V.injective_outCollar hq)
    exact Sum.inl_ne_inr h
  boundary_eq := by
    rw [V.boundary_eq]
    have h1 : V.inCollar '' {p | p.1.1 0 = 0} = ∅ :=
      Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun p _ => isEmptyElim p.2)
    rw [h1, empty_union]
    ext x
    constructor
    · rintro ⟨⟨t, y | y⟩, hp, rfl⟩
      · exact Or.inr ⟨(t, y), hp, rfl⟩
      · exact Or.inl ⟨(t, y), hp, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨(p.1, Sum.inr p.2), hp, rfl⟩
      · exact ⟨(p.1, Sum.inl p.2), hp, rfl⟩

/-- Equivalent bordisms unbend to equivalent ones. -/
theorem isBordismEquiv_unbendIn
    {V V' : BordismB (ClosedOrientedManifold.empty m) (N.sum M.reverse)}
    {ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V'.carrier} (h : CGP.IsBordismEquiv V V' ψ) :
    CGP.IsBordismEquiv (unbendIn V) (unbendIn V') ψ := by
  obtain ⟨ho, -, ⟨δ, hδ, hout⟩⟩ := h
  exact ⟨ho, ⟨δ, hδ, fun p hp => hout (p.1, Sum.inr p.2) hp⟩,
    ⟨δ, hδ, fun p hp => hout (p.1, Sum.inl p.2) hp⟩⟩

/-- A gluing of connected bordisms along a surface with points is connected. -/
theorem connectedSpace_of_isGluing {R : ClosedOrientedManifold m} {A : BordismB M R}
    {B : BordismB R N} {X : BordismB M N} {a : A.carrier → X.carrier} {b : B.carrier → X.carrier}
    (h : IsGluing A B X a b) [hR : Nonempty R.carrier] [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] : ConnectedSpace X.carrier := by
  obtain ⟨y⟩ := hR
  have h1 : (range a ∩ range b).Nonempty :=
    ⟨a (A.outEnd y), mem_range_self _, B.inEnd y, ((h.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm⟩
  have h2 := (isConnected_range h.continuous_left).union h1 (isConnected_range h.continuous_right)
  rw [h.range_union] at h2
  exact connectedSpace_iff_univ.2 h2

end Bend

variable {S T : ClosedOrientedManifold 2}

/-- A property of bordisms that equivalences and surgeries along one tube keep, as long as the
bordisms are connected. -/
structure IsSurgeryInvariant (P : BordismB S T → Prop) : Prop where
  /-- Equivalences keep the property. -/
  equiv : ∀ {V V' : BordismB S T} {ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier},
    ConnectedSpace V.carrier → ConnectedSpace V'.carrier → CGP.IsBordismEquiv V V' ψ → P V → P V'
  /-- Surgeries along one tube keep the property. -/
  surgery : ∀ {V V' : BordismB S T} {τ : Fin 1 → Circle × ℂ → V.toOther.carrier}
    {σ : Fin 1 → Circle × ℂ → V'.toOther.carrier} {f : V.toOther.carrier → V'.toOther.carrier},
    ConnectedSpace V.carrier → ConnectedSpace V'.carrier →
      V.toOther.IsSurgeryAlong V'.toOther τ σ f → P V → P V'

namespace IsSurgeryInvariant

/-- Bending the incoming end does not change which bordisms arise by surgery. -/
theorem bend {P : BordismB S T → Prop} (hP : IsSurgeryInvariant P) :
    IsSurgeryInvariant fun V : BordismB (ClosedOrientedManifold.empty 2) (T.sum S.reverse) =>
      P (unbendIn V) where
  equiv hV hV' h := hP.equiv (V := unbendIn _) (V' := unbendIn _) hV hV' (isBordismEquiv_unbendIn h)
  surgery {V V' τ σ f} hV hV' h := by
    refine hP.surgery (V := unbendIn _) (V' := unbendIn _) (τ := τ) (σ := σ) (f := f) hV hV'
      ⟨h.gluing, h.range_subset, h.range_newTube_subset, fun x => ?_, fun y => ?_⟩
    · have hc : Tendsto (fun p : S.carrier × EuclideanHalfSpace 1 =>
          ((Sum.inr p.1, p.2) : (T.carrier ⊕ S.carrier) × EuclideanHalfSpace 1)) (𝓝 (x, 0))
          (𝓝 (Sum.inr x, 0)) :=
        (continuous_inr.prodMap continuous_id).tendsto (x, 0)
      exact hc.eventually (h.comp_outCollar (Sum.inr x))
    · have hc : Tendsto (fun p : T.carrier × EuclideanHalfSpace 1 =>
          ((Sum.inl p.1, p.2) : (T.carrier ⊕ S.carrier) × EuclideanHalfSpace 1)) (𝓝 (y, 0))
          (𝓝 (Sum.inl y, 0)) :=
        (continuous_inl.prodMap continuous_id).tendsto (y, 0)
      exact hc.eventually (h.comp_outCollar (Sum.inl y))

/-- The properties of the gluings with a fixed second part. -/
theorem glue_left {R : ClosedOrientedManifold 2} [Nonempty R.carrier] {P : BordismB S T → Prop}
    (hP : IsSurgeryInvariant P) (B : BordismB R T) [ConnectedSpace B.carrier] :
    IsSurgeryInvariant fun A : BordismB S R => ∀ X a b, IsGluing A B X a b → P X where
  equiv _ _ h hA X a b hX := hA X _ _ (hX.congr_left h)
  surgery {A A' τ σ f} _ _ h hA X' a' b' hX' := by
    obtain ⟨X, a, b, hX⟩ := exists_isGluing A B
    obtain ⟨-, σ', f', -, -, h', -⟩ := hX.exists_isSurgeryAlong_left hX' h
    exact hP.surgery (connectedSpace_of_isGluing hX) (connectedSpace_of_isGluing hX') h'
      (hA X a b hX)

/-- The properties of the gluings with a fixed first part. -/
theorem glue_right {R : ClosedOrientedManifold 2} [Nonempty R.carrier] {P : BordismB S T → Prop}
    (hP : IsSurgeryInvariant P) (A : BordismB S R) [ConnectedSpace A.carrier] :
    IsSurgeryInvariant fun B : BordismB R T => ∀ X a b, IsGluing A B X a b → P X where
  equiv _ _ h hB X a b hX := hB X _ _ (hX.congr_right h)
  surgery {B B' τ σ f} _ _ h hB X' a' b' hX' := by
    obtain ⟨X, a, b, hX⟩ := exists_isGluing A B
    obtain ⟨σ', f', h', -⟩ := hX.exists_isSurgeryAlong_right hX' h
    exact hP.surgery (connectedSpace_of_isGluing hX) (connectedSpace_of_isGluing hX') h'
      (hB X a b hX)

end IsSurgeryInvariant

/-- A connected filling of a surface without points is cut along a sphere into connected parts. -/
theorem exists_isGluing_sphere {N : ClosedOrientedManifold 2} [IsEmpty N.carrier]
    (W : BordismB (ClosedOrientedManifold.empty 2) N) [ConnectedSpace W.carrier] :
    ∃ (A : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2))
      (B : BordismB (ClosedOrientedManifold.sphere 2) N) (a : A.carrier → W.carrier)
      (b : B.carrier → W.carrier), IsGluing A B W a b ∧ ConnectedSpace A.carrier ∧
        ConnectedSpace B.carrier := by
  obtain ⟨x⟩ := ‹ConnectedSpace W.carrier›.toNonempty
  have hx : (𝓡∂ (2 + 1)).IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro h
    have h' : x ∈ (𝓡∂ (2 + 1)).boundary W.carrier := h
    rw [W.boundary_eq] at h'
    rcases h' with ⟨p, -, -⟩ | ⟨p, -, -⟩
    · exact isEmptyElim p.2
    · exact isEmptyElim p.2
  obtain ⟨i, hi, -, -⟩ := ShortProofs.SurgeryHQFT.exists_isBall_subset hx univ_mem
  obtain ⟨A, B, a, b, h, hB, ha, hb, hin, hout⟩ := exists_isGluing_ball two_pos hi
  refine ⟨A, B, a, b, h, ?_, IsPuncture.connectedSpace two_pos ⟨hi, b, hB, hb, hin, hout⟩⟩
  have hball : IsConnected (range a) := by
    rw [ha]
    exact ((convex_closedBall 0 1).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩).image i
      hi.1.contMDiff.continuous.continuousOn
  rw [← image_univ] at hball
  exact connectedSpace_iff_univ.2
    ⟨hball.nonempty.of_image, ((h.continuous_left.isClosedEmbedding
      h.injective_left).isInducing.isPreconnected_image).1 hball.isPreconnected⟩

namespace IsSurgeryInvariant

/-- Connected bordisms with boundary are joined by single surgeries. -/
private theorem of_nonempty {P : BordismB S T → Prop} (hP : IsSurgeryInvariant P)
    (hne : Nonempty (T.sum S.reverse).carrier) {H W : BordismB S T}
    (hHc : ConnectedSpace H.carrier) (hWc : ConnectedSpace W.carrier) (hH : P H) : P W := by
  have : ConnectedSpace H.bendIn.carrier := hHc
  have : ConnectedSpace W.bendIn.carrier := hWc
  exact BordismB.induction_surgery H.bendIn W.bendIn (fun _ _ _ h h' => hP.bend.equiv h h')
    (fun _ _ _ _ _ h h' => hP.bend.surgery h h') hH

/-- **Connected bordisms are joined by single surgeries.**  A property that equivalences and
surgeries along one tube keep holds for all connected bordisms between two surfaces if it holds for
one of them. -/
theorem of_connected {P : BordismB S T → Prop} (hP : IsSurgeryInvariant P) {H W : BordismB S T}
    [hHc : ConnectedSpace H.carrier] [hWc : ConnectedSpace W.carrier] (hH : P H) : P W := by
  rcases isEmpty_or_nonempty (T.sum S.reverse).carrier with hN | hN
  · have : ConnectedSpace H.bendIn.carrier := hHc
    have : ConnectedSpace W.bendIn.carrier := hWc
    obtain ⟨A, B, a, b, h, hA, hB⟩ := exists_isGluing_sphere H.bendIn
    obtain ⟨A', B', a', b', h', hA', hB'⟩ := exists_isGluing_sphere W.bendIn
    obtain ⟨z⟩ := ClosedOrientedManifold.nonempty_sphere_carrier 2
    have : Nonempty (ClosedOrientedManifold.sphere 2).carrier := ⟨z⟩
    have h₁ := (hP.bend.glue_right A).of_nonempty ⟨Sum.inr z⟩ hB hB' fun X x y hX =>
      let ⟨_, hψ, _⟩ := h.exists_isBordismEquiv hX
      hP.bend.equiv ‹_› (connectedSpace_of_isGluing hX) hψ hH
    exact (hP.bend.glue_left B').of_nonempty ⟨Sum.inl z⟩ hA hA' h₁ W.bendIn a' b' h'
  · exact hP.of_nonempty hN hHc hWc hH

end IsSurgeryInvariant

end FurtherTheorems.GeneralisedOrbifolds

end
