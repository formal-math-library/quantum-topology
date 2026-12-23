import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.Puncture
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.Sum
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Interior sums exist

Given a positively and a negatively embedded copy of four-space, the complements of the two
centres glued along the inversion form a compact bordism, the collars being cut down so as to
avoid the first centre.

## Main results

* `FurtherProofs.DInvariant.BordismB.exists_isSumData`: sum data exist at any two balls.
-/

open Set Function Filter Topology Metric Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

/-- A closed bordism has no boundary points. -/
theorem notMem_boundary_of_closed
    (S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
    (x : S.carrier) : x ∉ (𝓡∂ (3 + 1)).boundary S.carrier := by
  rw [S.boundary_eq]
  rintro (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

/-- The inversion in the unit sphere inverts norms. -/
theorem norm_inversion_zero (v : EuclideanSpace ℝ (Fin 4)) :
    ‖EuclideanGeometry.inversion 0 1 v‖ = 1 / ‖v‖ := by
  have h := EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 4)) v (1 : ℝ)
  rwa [dist_zero_right, dist_zero_right, one_pow] at h

/-- The inversion in the unit sphere is a local diffeomorphism off the centre. -/
theorem isLocalDiffeomorphAt_inversion_zero {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (EuclideanGeometry.inversion 0 1) v := by
  have hne : ∀ {x : EuclideanSpace ℝ (Fin 4)}, x ∈ ({0}ᶜ : Set _) →
      EuclideanGeometry.inversion 0 1 x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
    fun hx e => hx ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
  have hs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (EuclideanGeometry.inversion 0 1) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) := fun x hx =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx).contMDiffAt.contMDiffWithinAt
  exact ⟨{ toFun := EuclideanGeometry.inversion 0 1
           invFun := EuclideanGeometry.inversion 0 1
           source := {0}ᶜ
           target := {0}ᶜ
           map_source' := fun _ => hne
           map_target' := fun _ => hne
           left_inv' := fun x _ => EuclideanGeometry.inversion_inversion 0 one_ne_zero x
           right_inv' := fun x _ => EuclideanGeometry.inversion_inversion 0 one_ne_zero x
           open_source := isOpen_compl_singleton
           open_target := isOpen_compl_singleton
           contMDiffOn_toFun := hs
           contMDiffOn_invFun := hs }, hv, fun _ _ => rfl⟩

variable {A B : ClosedOrientedManifold 3}
  {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
  {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {W : BordismB A B} {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier}
  {i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier}

/-- Sum data exist at a positive embedding of four-space in the bordism and a negative one in
the closed summand. -/
theorem exists_isSumData (h1 : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i₁)
    (h1i : Injective i₁)
    (h2 : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i₂) (h2i : Injective i₂)
    (hp : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Preserves
      W.orientation i₁)
    (hr : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Reverses
      S.orientation i₂) :
    ∃ (W' : BordismB A B) (j₁ : W.carrier → W'.carrier) (j₂ : S.carrier → W'.carrier),
      IsSumData o S W W' i₁ i₂ j₁ j₂ := by
  let M : TopologicalSpace.Opens W.carrier := ⟨{i₁ 0}ᶜ, isOpen_compl_singleton⟩
  let N : TopologicalSpace.Opens S.carrier := ⟨{i₂ 0}ᶜ, isOpen_compl_singleton⟩
  let R : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let inv : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    EuclideanGeometry.inversion 0 1
  have hinv0 : ∀ v, v ≠ 0 → inv v ≠ 0 := fun v hv e =>
    hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
  have hinvinv : ∀ v, inv (inv v) = v := EuclideanGeometry.inversion_inversion 0 one_ne_zero
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 4))
  let a : R → M := fun r => ⟨i₁ r, fun e => r.2 (h1i e)⟩
  let b : R → N := fun r => ⟨i₂ (inv r), fun e => hinv0 _ r.2 (h2i e)⟩
  have : Nonempty R := ⟨⟨e₀, he₀⟩⟩
  have hai : Injective a := fun r s h => Subtype.ext (h1i (congrArg Subtype.val h))
  have hbi : Injective b := fun r s h => Subtype.ext (by
    rw [← hinvinv r, h2i (congrArg Subtype.val h), hinvinv])
  have hinvd : ∀ {v}, v ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ inv v := fun {v} hv =>
    isLocalDiffeomorphAt_inversion_zero hv
  have had : ∀ r, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ a r := fun r =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val M (a r))
      (IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorph_subtype_val R r) (h1 r))
  have hbd : ∀ r, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ b r := fun r =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val N (b r))
      (IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorph_subtype_val R r)
          (hinvd r.2)) (h2 _))
  let σ : M → N := b ∘ invFun a
  have hσa : ∀ r, σ (a r) = b r := fun r => congrArg b (leftInverse_invFun hai r)
  have hUo : IsOpen (range a) := IsLocalDiffeomorph.isOpen_range had
  have hσd : ∀ x ∈ range a, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ σ x := by
    rintro _ ⟨r, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (had r)
      (by rw [show σ ∘ a = b from funext hσa]; exact hbd r)
  have : Nonempty M := ⟨a ⟨e₀, he₀⟩⟩
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt
    (⟨range a, hUo⟩ : TopologicalSpace.Opens M) σ (by
      rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ h
      rw [hσa, hσa] at h
      rw [hbi h]) hσd
  have hDV' : (D.V : Set N) = range b := by
    rw [hDV]
    exact (range_comp σ a).symm.trans (congrArg range (funext hσa))
  have hDa : ∀ r, a r ∈ D.U := fun r => by rw [hDU]; exact mem_range_self r
  have hglue : ∀ r, D.inl (a r) = D.inr (b r) := fun r => by
    rw [← D.inr_σ (hDa r), hDσ, hσa]
  have hmemU : ∀ {x}, x ∈ D.U → ∃ r, a r = x := fun hx => by rw [hDU] at hx; exact hx
  have hD1 : D.IsSmooth (𝓡∂ 4) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have := Manifold.OpenGluing.isManifold hD
  have : IsManifold (𝓡∂ 4) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  -- separation and compactness
  have hballO : ∀ (r : ℝ), IsClosed (i₁ '' closedBall 0 r) ∧ IsClosed (i₂ '' closedBall 0 r) :=
    fun r => ⟨((isCompact_closedBall _ r).image h1.contMDiff.continuous).isClosed,
      ((isCompact_closedBall _ r).image h2.contMDiff.continuous).isClosed⟩
  have : T2Space D.Space := D.t2Space fun x y hx hy => by
    refine ⟨Subtype.val ⁻¹' (i₁ '' closedBall 0 1)ᶜ, Subtype.val ⁻¹' (i₂ '' closedBall 0 1)ᶜ,
      (hballO 1).1.isOpen_compl.preimage continuous_subtype_val,
      (hballO 1).2.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, ?_⟩
    · rintro ⟨v, -, hv⟩
      refine hx (hDU ▸ ⟨⟨v, fun h0 => x.2 ?_⟩, Subtype.ext hv⟩)
      rw [← hv, show v = 0 from h0]
      rfl
    · rintro ⟨v, -, hv⟩
      have hv0 : v ≠ 0 := fun h0 => y.2 (by rw [← hv, h0]; rfl)
      refine hy (show y ∈ (D.V : Set N) from ?_)
      rw [hDV']
      exact ⟨⟨inv v, hinv0 v hv0⟩, Subtype.ext ((congrArg i₂ (hinvinv v)).trans hv)⟩
    · intro x' hx' hx'U
      obtain ⟨r, rfl⟩ := hmemU hx'U
      rw [hDσ, hσa]
      refine fun hnot => hnot ⟨_, ?_, rfl⟩
      have hr1 : 1 < ‖(r : EuclideanSpace ℝ (Fin 4))‖ := not_le.1 fun h =>
        hx' ⟨r, mem_closedBall_zero_iff.2 h, rfl⟩
      rw [mem_closedBall_zero_iff, norm_inversion_zero, div_le_one (by linarith)]
      exact hr1.le
  have hK : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (i : EuclideanSpace ℝ (Fin 4) → X) (P : TopologicalSpace.Opens X),
      IsOpenMap i → (P : Set X) = {i 0}ᶜ →
        IsCompact (Subtype.val ⁻¹' (i '' ball 0 1)ᶜ : Set P) := by
    intro X _ _ _ i P hi hP
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact (hi _ isOpen_ball).isClosed_compl.isCompact
    · intro x hx
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [← SetLike.mem_coe, hP]
      exact fun e => hx ⟨0, mem_ball_self one_pos, e.symm⟩
  have : CompactSpace D.Space := by
    refine D.compactSpace (hK i₁ M h1.isOpenMap rfl) (hK i₂ N h2.isOpenMap rfl) (fun x => ?_)
      fun y => ?_
    · by_cases hx : (x : W.carrier) ∈ i₁ '' ball 0 1
      · obtain ⟨v, hv, hvx⟩ := hx
        have hv0 : v ≠ 0 := fun h0 => x.2 (by rw [← hvx, h0]; rfl)
        have hxa : x = a ⟨v, hv0⟩ := Subtype.ext hvx.symm
        refine Or.inr ⟨hxa ▸ hDa _, ?_⟩
        rw [hxa, hDσ, hσa]
        rintro ⟨w, hw, hwe⟩
        have hwv : w = inv v := h2i hwe
        rw [mem_ball_zero_iff] at hv hw
        rw [hwv, norm_inversion_zero, div_lt_one (norm_pos_iff.2 hv0)] at hw
        linarith
      · exact Or.inl hx
    · by_cases hy : (y : S.carrier) ∈ i₂ '' ball 0 1
      · obtain ⟨v, hv, hvy⟩ := hy
        have hv0 : v ≠ 0 := fun h0 => y.2 (by rw [← hvy, h0]; rfl)
        have hyb : y = b ⟨inv v, hinv0 v hv0⟩ :=
          Subtype.ext (by show (y : S.carrier) = i₂ (inv (inv v)); rw [hinvinv, hvy])
        refine Or.inr ⟨?_, ?_⟩
        · show y ∈ (D.V : Set N)
          rw [hDV', hyb]
          exact mem_range_self _
        rw [hyb, ← hσa, ← hDσ, D.τ_σ _ (hDa _)]
        rintro ⟨w, hw, hwe⟩
        have hwv : w = inv v := h1i hwe
        rw [mem_ball_zero_iff] at hv hw
        rw [hwv, norm_inversion_zero, div_lt_one (norm_pos_iff.2 hv0)] at hw
        linarith
      · exact Or.inl hy
  -- orientation
  obtain ⟨oD, hol, hor⟩ := Manifold.OpenGluing.exists_orientation hD1
    (W.orientation.restrictOpens M) (S.orientation.restrictOpens N) (fun x hx => by
      obtain ⟨r, rfl⟩ := hmemU hx
      rw [hDσ]
      have hav : ((Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          o).restrictOpens R).PreservesAt (W.orientation.restrictOpens M) a r :=
        Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : M → W.carrier))
          (W.orientation.restrictOpens_preserves M (a r))
          (Manifold.Orientation.PreservesAt.comp (g := i₁)
            (f := (Subtype.val : R → EuclideanSpace ℝ (Fin 4))) (hp r)
            ((Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
              o).restrictOpens_preserves R r)
            ((h1 r).mdifferentiableAt (by simp))
            ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) R r).mdifferentiableAt (by simp)))
          ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) M (a r)).mdifferentiableAt (by simp))
          ((had r).mdifferentiableAt (by simp))
      have hbv : ((Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          o).restrictOpens R).PreservesAt (S.orientation.restrictOpens N) b r := by
        refine Manifold.Orientation.PreservesAt.of_comp_left
          (g := (Subtype.val : N → S.carrier))
          (S.orientation.restrictOpens_preserves N (b r)) ?_
          ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) N (b r)).mdifferentiableAt (by simp))
          ((hbd r).mdifferentiableAt (by simp))
        have h' : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            o).PreservesAt (- -S.orientation) (i₂ ∘ inv) r :=
          Manifold.Orientation.PreservesAt.comp_inversion r.2 (hr _)
            ((h2 _).mdifferentiableAt (by simp))
        rw [Manifold.Orientation.neg_neg] at h'
        exact Manifold.Orientation.PreservesAt.comp (g := i₂ ∘ inv)
          (f := (Subtype.val : R → EuclideanSpace ℝ (Fin 4))) h'
          ((Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            o).restrictOpens_preserves R r)
          (((h2 _).mdifferentiableAt (by simp)).comp _ ((hinvd r.2).mdifferentiableAt (by simp)))
          ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) R r).mdifferentiableAt (by simp))
      exact Manifold.Orientation.PreservesAt.of_comp_right hav
        (by rw [show σ ∘ a = b from funext hσa]; exact hbv)
        ((hσd _ (mem_range_self r)).mdifferentiableAt (by simp))
        ((had r).mdifferentiableAt (by simp)))
  -- the maps of the two pieces
  let d₀ : D.Space := D.inl (a ⟨e₀, he₀⟩)
  let j₁ : W.carrier → D.Space := Function.extend Subtype.val D.inl fun _ => d₀
  let j₂ : S.carrier → D.Space := Function.extend Subtype.val D.inr fun _ => d₀
  have hj₁v : ∀ x : M, j₁ x = D.inl x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hj₂v : ∀ x : N, j₂ x = D.inr x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hj₁d : ∀ {x}, x ≠ i₁ 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₁ x := fun {x} hx =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := (Subtype.val : M → W.carrier)) (w := ⟨x, hx⟩)
      (Manifold.isLocalDiffeomorph_subtype_val M _)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _) (Eventually.of_forall hj₁v)
  have hj₂d : ∀ {x}, x ≠ i₂ 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₂ x := fun {x} hx =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := (Subtype.val : N → S.carrier)) (w := ⟨x, hx⟩)
      (Manifold.isLocalDiffeomorph_subtype_val N _)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _) (Eventually.of_forall hj₂v)
  have hj₁o : ∀ {x}, x ≠ i₁ 0 → W.orientation.PreservesAt oD j₁ x := fun {x} hx => by
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : M → W.carrier))
      (w := ⟨x, hx⟩) (W.orientation.restrictOpens_preserves M _)
      (by rw [show j₁ ∘ Subtype.val = D.inl from funext hj₁v]; exact hol _)
      ((hj₁d hx).mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) M _).mdifferentiableAt (by simp))
  have hj₂o : ∀ {x}, x ≠ i₂ 0 → S.orientation.PreservesAt oD j₂ x := fun {x} hx => by
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : N → S.carrier))
      (w := ⟨x, hx⟩) (S.orientation.restrictOpens_preserves N _)
      (by rw [show j₂ ∘ Subtype.val = D.inr from funext hj₂v]; exact hor _)
      ((hj₂d hx).mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) N _).mdifferentiableAt (by simp))
  have hj₁i : InjOn j₁ {i₁ 0}ᶜ := fun x hx y hy e =>
    congrArg Subtype.val (D.inl_injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      (by rw [← hj₁v, ← hj₁v]; exact e))
  -- collars
  have hint : i₁ 0 ∉ (𝓡∂ (3 + 1)).boundary W.carrier := fun h =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (i₁ 0)).1
      (((h1 0).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) h
  obtain ⟨δi, hδi, havi⟩ := exists_collar_avoid W W.isLocalDiffeomorph_inCollar.contMDiff.continuous
    (inEnd_mem_boundary W) isClosed_singleton (K := {i₁ 0}) fun x hx => by
      rw [mem_singleton_iff.1 hx]; exact hint
  obtain ⟨δo, hδo, havo⟩ := exists_collar_avoid W
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous
    (outEnd_mem_boundary W) isClosed_singleton (K := {i₁ 0}) fun x hx => by
      rw [mem_singleton_iff.1 hx]; exact hint
  let ci : EuclideanHalfSpace 1 × A.carrier → W.carrier := Manifold.shrunkCollar W.inCollar δi
  let co : EuclideanHalfSpace 1 × B.carrier → W.carrier := Manifold.shrunkCollar W.outCollar δo
  have hci : ∀ p, ci p ≠ i₁ 0 := fun p e => by
    obtain ⟨q, hq, hqe⟩ := Manifold.shrunkCollar_mem_image W.inCollar hδi p
    exact havi q hq (hqe.trans e)
  have hco : ∀ p, co p ≠ i₁ 0 := fun p e => by
    obtain ⟨q, hq, hqe⟩ := Manifold.shrunkCollar_mem_image W.outCollar hδo p
    exact havo q hq (hqe.trans e)
  have hci0 : ∀ {p : EuclideanHalfSpace 1 × A.carrier}, p.1.1 0 = 0 → ci p = W.inCollar p :=
    fun hp0 => Manifold.shrunkCollar_of_lt hδi (by rw [hp0]; linarith)
  have hco0 : ∀ {p : EuclideanHalfSpace 1 × B.carrier}, p.1.1 0 = 0 → co p = W.outCollar p :=
    fun hp0 => Manifold.shrunkCollar_of_lt hδo (by rw [hp0]; linarith)
  have hcid := Manifold.isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_inCollar hδi
  have hcod := Manifold.isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_outCollar hδo
  have hbM : ∀ x : M, x ∈ (𝓡∂ 4).boundary M ↔ (x : W.carrier) ∈ (𝓡∂ 4).boundary W.carrier := by
    intro x
    show (𝓡∂ 4).IsBoundaryPoint x ↔ (𝓡∂ 4).IsBoundaryPoint (x : W.carrier)
    rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) M x).isInteriorPoint_iff (by simp)
  have hbN : ∀ y : N, y ∉ (𝓡∂ 4).boundary N := fun y h => by
    refine notMem_boundary_of_closed S y ?_
    show (𝓡∂ 4).IsBoundaryPoint (y : S.carrier)
    have h' : (𝓡∂ 4).IsBoundaryPoint y := h
    rw [← not_not (a := (𝓡∂ 4).IsBoundaryPoint (y : S.carrier)),
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hi => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint y).1
      (((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) N y).isInteriorPoint_iff (by simp)).2 hi)
      h'
  let W' : BordismB A B :=
    { carrier := D.Space
      orientation := oD
      inCollar := fun p => j₁ (ci p)
      outCollar := fun p => j₁ (co p)
      isLocalDiffeomorph_inCollar := fun p =>
        IsLocalDiffeomorphAt.comp _ _ (hcid p) (hj₁d (hci p))
      injective_inCollar := fun p q e =>
        Manifold.injective_shrunkCollar W.injective_inCollar hδi (hj₁i (hci p) (hci q) e)
      preserves_inCollar := fun p => Manifold.Orientation.PreservesAt.comp
        (hj₁o (hci p))
        (Manifold.Orientation.Preserves.shrunkCollar W.isLocalDiffeomorph_inCollar
          W.preserves_inCollar hδi p)
        ((hj₁d (hci p)).mdifferentiableAt (by simp)) ((hcid p).mdifferentiableAt (by simp))
      isLocalDiffeomorph_outCollar := fun p =>
        IsLocalDiffeomorphAt.comp _ _ (hcod p) (hj₁d (hco p))
      injective_outCollar := fun p q e =>
        Manifold.injective_shrunkCollar W.injective_outCollar hδo (hj₁i (hco p) (hco q) e)
      reverses_outCollar := fun p => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hj₁o (hco p)))
        (Manifold.Orientation.Preserves.shrunkCollar W.isLocalDiffeomorph_outCollar
          W.reverses_outCollar hδo p)
        ((hj₁d (hco p)).mdifferentiableAt (by simp)) ((hcod p).mdifferentiableAt (by simp))
      disjoint_range := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        obtain ⟨p', -, hp'⟩ := Manifold.shrunkCollar_mem_image W.inCollar hδi p
        obtain ⟨q', -, hq'⟩ := Manifold.shrunkCollar_mem_image W.outCollar hδo q
        exact Set.disjoint_left.1 W.disjoint_range ⟨p', rfl⟩
          ⟨q', hq'.trans ((hj₁i (hco q) (hci p) hq).trans hp'.symm)⟩
      boundary_eq := by
        show (𝓡∂ 4).boundary D.Space = _
        rw [Manifold.OpenGluing.boundary_eq hD (by simp)]
        ext z
        simp only [mem_union, mem_image, mem_ofPred_eq]
        constructor
        · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, -⟩)
          · have hx' := (hbM x).1 hx
            rw [W.boundary_eq] at hx'
            rcases hx' with ⟨p, hp0, hpe⟩ | ⟨p, hp0, hpe⟩
            · exact Or.inl ⟨p, hp0, by rw [hci0 hp0, hpe, hj₁v]⟩
            · exact Or.inr ⟨p, hp0, by rw [hco0 hp0, hpe, hj₁v]⟩
          · exact absurd hy (hbN y)
        · rintro (⟨p, hp0, rfl⟩ | ⟨p, hp0, rfl⟩)
          · refine Or.inl ⟨⟨ci p, hci p⟩, (hbM _).2 ?_, (hj₁v _).symm⟩
            show ci p ∈ _
            rw [hci0 hp0, W.boundary_eq]
            exact Or.inl ⟨p, hp0, rfl⟩
          · refine Or.inl ⟨⟨co p, hco p⟩, (hbM _).2 ?_, (hj₁v _).symm⟩
            show co p ∈ _
            rw [hco0 hp0, W.boundary_eq]
            exact Or.inr ⟨p, hp0, rfl⟩ }
  refine ⟨W', j₁, j₂, ⟨h1, h1i, h2, h2i, hp, hr, fun x => hj₁d x.2, hj₁i, fun x => hj₂d x.2,
    fun x hx y hy e => congrArg Subtype.val (D.inr_injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      (by rw [← hj₂v, ← hj₂v]; exact e)), fun x hx => hj₁o hx, fun x hx => hj₂o hx,
    ?_, ?_, ?_, fun a' => ?_, fun b' => ?_⟩⟩
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨x | y, rfl⟩ := D.surjective_proj z
    · exact Or.inl ⟨x, x.2, hj₁v x⟩
    · exact Or.inr ⟨y, y.2, hj₂v y⟩
  · ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      have e' : D.inl ⟨x, hx⟩ = D.inr ⟨y, hy⟩ := by rw [← hj₁v, ← hj₂v]; exact e.symm
      obtain ⟨hxU, -⟩ := D.inl_eq_inr_iff.1 e'
      obtain ⟨r, hr'⟩ := hmemU hxU
      exact ⟨x, ⟨r, r.2, congrArg Subtype.val hr'⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨⟨_, fun e => hv (h1i e), rfl⟩, ⟨_, fun e => hinv0 v hv (h2i e), ?_⟩⟩
      exact (hj₂v (b ⟨v, hv⟩)).trans ((hglue ⟨v, hv⟩).symm.trans (hj₁v (a ⟨v, hv⟩)).symm)
  · intro v hv
    exact (hj₁v (a ⟨v, hv⟩)).trans ((hglue ⟨v, hv⟩).trans (hj₂v (b ⟨v, hv⟩)).symm)
  · show j₁ (W.inEnd a') = j₁ (ci (Manifold.halfLineMk 0, a'))
    rw [hci0 (Manifold.halfLineCoord_mk_of_nonneg le_rfl)]
    rfl
  · show j₁ (W.outEnd b') = j₁ (co (Manifold.halfLineMk 0, b'))
    rw [hco0 (Manifold.halfLineCoord_mk_of_nonneg le_rfl)]
    rfl

end FurtherProofs.DInvariant.BordismB
