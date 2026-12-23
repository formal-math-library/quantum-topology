/-
The exterior of a filling whose inside lies in a closed manifold.
-/
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.FurtherNotions.CylinderAction.MovedLink
import Canon.Lemmas.FieldTheoryResults.RTDefect.EmbeddedPieces

/-!
# The exterior of a filling whose inside lies in a closed manifold

Let `H` be a bordism from an empty manifold, and let its inside be placed in a closed manifold `X`
of the same dimension, with the orientation kept.  Pushed away from its boundary, `H` is a piece
of `X`, and `X` is glued from `H` and the rest.  Everything inside `H` that misses the boundary
can be kept where it is.

## Main results

* `FurtherNotions.ColouredCylinder.exists_push`: a bordism is pushed away from its outgoing end.
* `FurtherNotions.ColouredCylinder.exists_isGluing_exterior`: the exterior of the pushed piece.
* `FurtherNotions.ColouredCylinder.connectedSpace_right`: an exterior with connected boundary in a
  connected manifold is connected.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Manifold Set

noncomputable section

namespace FurtherNotions.ColouredCylinder

variable {m : ℕ} {E T E' : ClosedOrientedManifold m}

/-- A bordism from an empty manifold has its boundary at the foot of the outgoing collar. -/
theorem isInteriorPoint_iff_notMem_outCollar [IsEmpty E.carrier] (H : BordismB E T)
    (w : H.carrier) :
    (𝓡∂ (m + 1)).IsInteriorPoint w ↔ w ∉ H.outCollar '' {p | p.1.1 0 = 0} := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  refine not_congr (?_ : w ∈ (𝓡∂ (m + 1)).boundary H.carrier ↔ _)
  rw [H.boundary_eq, eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 × E.carrier | p.1.1 0 = 0},
    image_empty, empty_union]

/-- **Pushing a bordism away from its outgoing end.**  A bordism with outgoing end only is mapped
into its inside, along its collar, by a smooth injection which fixes a given closed set off the
boundary and is an orientation-preserving local diffeomorphism off the boundary. -/
theorem exists_push [IsEmpty E.carrier] (H : BordismB E T) {C : Set H.carrier} (hC : IsClosed C)
    (hCi : ∀ w ∈ C, (𝓡∂ (m + 1)).IsInteriorPoint w) :
    ∃ π : H.carrier → H.carrier, ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ π ∧ Injective π ∧
      (∀ w, (𝓡∂ (m + 1)).IsInteriorPoint (π w)) ∧ (∀ w ∈ C, π w = w) ∧
      (∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w →
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ π w ∧
          H.orientation.PreservesAt H.orientation π w) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < a →
        π (H.outCollar p) = H.outCollar (halfLineMk (a + p.1.1 0), p.2) := by
  have hz : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨ε, hε, hεC⟩ := CylinderAction.exists_forall_collar_notMem
    H.isLocalDiffeomorph_outCollar.contMDiff.continuous hC fun y hy =>
      (isInteriorPoint_iff_notMem_outCollar H _).1 (hCi _ hy) ⟨(halfLineMk 0, y), hz, rfl⟩
  obtain ⟨Φ, hmono, -, hΦ0, hΦ1, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := ε / 4) (b := 3 * ε / 4) (α₀ := 1) (β₀ := ε / 4) (α₁ := 1) (β₁ := 0) (by linarith)
    one_pos one_pos (by linarith)
  have hR : ∀ t, 3 * ε / 4 ≤ t → Φ t = t := fun t ht => by rw [hΦ1 t ht]; ring
  have h0 : Φ 0 = ε / 4 := by rw [hΦ0 0 (by positivity)]; ring
  have h0' : 0 ≤ Φ 0 := by rw [h0]; positivity
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => h0'.trans (hmono.monotone ht)
  refine ⟨collarTwist H.outCollar Φ,
    contMDiff_collarTwist H.isLocalDiffeomorph_outCollar H.injective_outCollar
      Φ.contMDiff.contDiff hnn hR,
    injective_collarTwist H.injective_outCollar hnn hmono.injective.injOn, fun w => ?_,
    fun w hw => ?_, fun w hw => ?_, ε / 4, by positivity, fun p hp => ?_⟩
  · rw [isInteriorPoint_iff_notMem_outCollar]
    have h := mem_range_self (f := collarTwist H.outCollar Φ) w
    rw [range_collarTwist_of_strictMono H.injective_outCollar Φ hmono h0'] at h
    rintro ⟨p, hp, e⟩
    have hp0 : halfLineCoord p.1 = 0 := hp
    exact h ⟨p, show halfLineCoord p.1 < Φ 0 by rw [h0, hp0]; positivity, e⟩
  · refine collarTwist_of_notMem_image H.injective_outCollar hR ?_
    rintro ⟨p, hp, rfl⟩
    exact hεC p (lt_of_le_of_lt hp (by linarith)) hw
  · rw [isInteriorPoint_iff_notMem_outCollar] at hw
    exact ⟨isLocalDiffeomorphAt_collarTwist_of_notMem_zero H.isLocalDiffeomorph_outCollar
        H.injective_outCollar Φ hmono h0' hR hw,
      Orientation.preservesAt_collarTwist_of_notMem_zero _ H.isLocalDiffeomorph_outCollar
        H.injective_outCollar Φ hmono h0' hR hw⟩
  · rw [collarTwist_apply H.injective_outCollar]
    refine congrArg H.outCollar (Prod.ext ?_ rfl)
    show halfLineMk (Φ (p.1.1 0)) = _
    rw [hΦ0 _ hp.le, one_mul, add_comm]

/-- **The exterior of a filling.**  Let the inside of the bordism `H` from an empty manifold be
placed in the closed manifold `X`, with its orientation, and let `C` be a closed subset of the
inside.  Then `X` is glued from `H` and another bordism, where `H` enters by the given map after a
push into its inside that fixes `C`. -/
theorem exists_isGluing_exterior [IsEmpty E.carrier] [IsEmpty E'.carrier] (H : BordismB E T)
    (X : BordismB E E') {J : H.carrier → X.carrier}
    (hJ : ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ J w ∧
        H.orientation.PreservesAt X.orientation J w)
    (hinj : InjOn J {w | (𝓡∂ (m + 1)).IsInteriorPoint w}) {C : Set H.carrier} (hC : IsClosed C)
    (hCi : ∀ w ∈ C, (𝓡∂ (m + 1)).IsInteriorPoint w) :
    ∃ (π : H.carrier → H.carrier) (N : BordismB T E') (j : N.carrier → X.carrier),
      IsGluing H N X (J ∘ π) j ∧ (∀ w ∈ C, π w = w) ∧
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ π ∧ Injective π ∧
      (∀ w, (𝓡∂ (m + 1)).IsInteriorPoint (π w)) ∧
      ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w →
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ π w ∧
          H.orientation.PreservesAt H.orientation π w := by
  obtain ⟨π, hπ, hπi, hπint, hπC, hπl, a, ha, hπa⟩ := exists_push H hC hCi
  have hloc : ∀ w, w ∉ H.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (J ∘ π) w ∧
        H.orientation.PreservesAt X.orientation (J ∘ π) w := fun w hw => by
    obtain ⟨h1, h2⟩ := hπl w ((isInteriorPoint_iff_notMem_outCollar H w).2 hw)
    obtain ⟨h3, h4⟩ := hJ _ (hπint w)
    exact ⟨h1.comp _ _ h3, h4.comp h2 (h3.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))⟩
  have hβ : ∀ y : T.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (fun p : ℝ × T.carrier => J (H.outCollar (halfLineMk (a - p.1), p.2))) (0, y) := fun y => by
    have hi : (𝓡∂ (m + 1)).IsInteriorPoint (H.outCollar (halfLineMk (a - 0), y)) := by
      rw [isInteriorPoint_iff_notMem_outCollar]
      rintro ⟨p, hp, e⟩
      have h1 := congrArg (fun q => halfLineCoord q.1) (H.injective_outCollar e)
      dsimp only at h1
      rw [show halfLineCoord p.1 = 0 from hp,
        halfLineCoord_mk_of_nonneg (by linarith : (0 : ℝ) ≤ a - 0)] at h1
      linarith
    exact ((isLocalDiffeomorphAt_prod_halfLineMk_sub (J := 𝓡 m) (N := T.carrier)
      (p := (0, y)) ha).comp _ _ (H.isLocalDiffeomorph_outCollar _)).comp _ _ (hJ _ hi).1
  obtain ⟨δ, h⟩ := FieldTheoryResults.RTDefect.exists_isEmbeddedRegion_of_germ (V := X) (E := H)
    (j := J ∘ π) (fun w => (hJ _ (hπint w)).1.contMDiffAt.comp w (hπ w))
    (fun w w' e => hπi (hinj (hπint w) (hπint w') e)) hloc hβ
    ⟨a, ha, fun p hp => by rw [comp_apply, hπa p hp, sub_neg_eq_add]⟩ fun y => isEmptyElim y
  obtain ⟨N, j, hN, -, -, -⟩ := h.exists_complement ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  exact ⟨π, N, j, hN, hπC, hπ, hπi, hπint, hπl⟩

/-- **Connected exteriors.**  In a connected gluing with a first piece that is not empty, the
second piece is connected when the surface between the pieces is connected and is the whole
boundary of the second piece. -/
theorem connectedSpace_right [IsEmpty E'.carrier] [ConnectedSpace T.carrier] {H : BordismB E T}
    {N : BordismB T E'} {X : BordismB E E'} [Nonempty H.carrier] [ConnectedSpace X.carrier]
    {i : H.carrier → X.carrier} {j : N.carrier → X.carrier} (h : IsGluing H N X i j) :
    ConnectedSpace N.carrier := by
  have hc : Continuous fun y : T.carrier => N.inCollar (halfLineMk 0, y) :=
    N.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp (by fun_prop)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty T.carrier)
  -- a clopen set which misses the boundary is empty
  have key : ∀ V : Set N.carrier, IsClopen V → N.inCollar (halfLineMk 0, y₀) ∉ V → V = ∅ :=
      fun V hV hy₀ => by
    have hoff : ∀ y, N.inCollar (halfLineMk 0, y) ∉ V := fun y hy =>
      hy₀ ((isPreconnected_range hc).subset_isClopen hV ⟨_, mem_range_self y, hy⟩
        (mem_range_self y₀))
    have hne : ∀ w, ∀ v ∈ V, i w ≠ j v := fun w v hv he => by
      obtain ⟨y, -, rfl⟩ := (h.eq_iff w v).1 he
      exact hoff y hv
    have hcompl : (j '' V)ᶜ = range i ∪ j '' Vᶜ := by
      ext z
      constructor
      · intro hz
        rcases (h.range_union ▸ mem_univ z : z ∈ range i ∪ range j) with hi | ⟨v, rfl⟩
        · exact Or.inl hi
        · exact Or.inr ⟨v, fun hv => hz (mem_image_of_mem _ hv), rfl⟩
      · rintro (⟨w, rfl⟩ | ⟨v, hv, rfl⟩) ⟨v', hv', he⟩
        · exact hne w v' hv' he.symm
        · exact hv (h.injective_right he ▸ hv')
    have hopen : IsOpen (j '' V) := by
      rw [← isClosed_compl_iff, hcompl]
      exact (isCompact_range h.continuous_left).isClosed.union
        (hV.compl.1.isCompact.image h.continuous_right).isClosed
    rcases isClopen_iff.1 ⟨(hV.1.isCompact.image h.continuous_right).isClosed, hopen⟩ with h0 | h0
    · exact image_eq_empty.1 h0
    · obtain ⟨w⟩ := (inferInstance : Nonempty H.carrier)
      obtain ⟨v, hv, he⟩ : i w ∈ j '' V := h0 ▸ mem_univ _
      exact (hne w v hv he.symm).elim
  have : PreconnectedSpace N.carrier := preconnectedSpace_iff_clopen.2 fun V hV => by
    by_cases h0 : N.inCollar (halfLineMk 0, y₀) ∈ V
    · exact Or.inr (compl_empty_iff.1 (key _ hV.compl (not_not.2 h0)))
    · exact Or.inl (key V hV h0)
  exact ⟨⟨N.inCollar (halfLineMk 0, y₀)⟩⟩

end FurtherNotions.ColouredCylinder
