/-
The boundary of the four-manifold of a Heegaard triple.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Identification
import Canon.Lemmas.Manifold3.HandlebodyUnion

/-!
# The ends of the four-manifold of a triple

The four-manifold glued from three open handlebodies has over each vertex of the triangle a closed
three-manifold in its boundary, the union of the handlebodies of the two sides at the vertex.

## Main result

* `FloerAnalysis.TripleManifold.IsGluing.exists_isBoundaryPiece`: the end over a vertex.
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

open Manifold3

variable {S : Type} {V : Fin 3 → Type} [∀ i, TopologicalSpace (V i)] {k : ∀ i, S × ℝ → V i}
  {X : Type} [TopologicalSpace X] {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X}

/-- The ends of the handlebodies of the two sides at a vertex are glued over the vertex. -/
theorem toPlane_zero_eq (m : Fin 3) (p : S) (t : ℝ) :
    toPlane (m + 1) (0, p, t) = toPlane (m + 2) (1, p, -t) := by
  refine Prod.ext ?_ rfl
  show polar (m + 1) (0 : unitInterval) (Real.tanh t) =
    polar (m + 2) (1 : unitInterval) (Real.tanh (-t))
  rw [Real.tanh_neg]
  fin_cases m <;> simp [polar]

/-- Two sides at a vertex meet over the vertex only in the ends of their handlebodies. -/
theorem IsGluing.exists_end_of_zero (h : IsGluing k j f) {m : Fin 3} {x : V (m + 1)} {y : V (m + 2)}
    {r : unitInterval} (hxy : j (m + 1) (0, x) = j (m + 2) (r, y)) :
    r = 1 ∧ ∃ p t, k (m + 1) (p, t) = x ∧ k (m + 2) (p, -t) = y := by
  obtain ⟨⟨r', p, t⟩, q, h4, h5, h6⟩ := h.exists_toPlane_eq _ _ _ _ hxy (by simp)
  obtain rfl : r' = 0 := congrArg Prod.fst h4
  rw [toPlane_zero_eq] at h6
  obtain rfl := injective_toPlane _ h6
  exact ⟨(congrArg Prod.fst h5).symm, p, t, congrArg Prod.snd h4, congrArg Prod.snd h5⟩

variable [ChartedSpace (EuclideanHalfSpace 4) X]

/-- A three-manifold over an end point of the interval is a piece of the boundary near a point. -/
private theorem isBoundaryPiece_aux {W M : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {u : W → M} {e : M → X}
    {ψ : unitInterval × W → X} {r : unitInterval}
    (hψ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ ψ)
    (hr : r ∈ (𝓡∂ 1).boundary unitInterval) (he : ∀ y, e (u y) = ψ (r, y)) {y : W}
    (hu : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ u y) :
    ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ e (u y) ∧ Injective (mfderiv (𝓡 3) (𝓡∂ 4) e (u y)) ∧
      e (u y) ∈ (𝓡∂ 4).boundary X := by
  have h1 : e ∘ u = ψ ∘ fun y => (r, y) := funext he
  have h2 : ContMDiff (𝓡 3) ((𝓡∂ 1).prod (𝓡 3)) ∞ fun y : W => (r, y) :=
    contMDiff_const.prodMk contMDiff_id
  have h3 : ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ e (u y) := by
    rw [← hu.contMDiffAt_comp_iff, h1]
    exact (hψ.contMDiff.comp h2).contMDiffAt
  refine ⟨h3, ?_, ?_⟩
  · have h4 := mfderiv_comp y (h3.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
    rw [h1, mfderiv_comp y (hψ.contMDiff.mdifferentiable (by simp) _)
      (h2.mdifferentiable (by simp) y), mfderiv_prod_right] at h4
    refine Injective.of_comp_right ?_ (hu.mfderivToContinuousLinearEquiv (by simp)).surjective
    have h5 : Injective (mfderiv (𝓡 3) (𝓡∂ 4) e (u y) ∘ mfderiv (𝓡 3) (𝓡 3) u y) := by
      rw [← ContinuousLinearMap.coe_comp, ← h4]
      exact ((hψ (r, y)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
        fun a b hab => congrArg Prod.snd hab
    exact h5
  · have h4 := IsLocalDiffeomorph.preimage_boundary (by simp) hψ
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h4
    have h5 : (r, y) ∈ ψ ⁻¹' (𝓡∂ 4).boundary X := h4 ▸ ⟨hr, trivial⟩
    rw [he]
    exact h5

variable [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [CompactSpace S]
  [Nonempty S] [∀ i, T2Space (V i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)]
  [∀ i, IsManifold (𝓡 3) ∞ (V i)] [T2Space X] {d : ℕ} {g : Fin 3 → Fin d → Circle → S}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)}

/-- **The end of the four-manifold over a vertex** is the union of the open handlebodies of the two
sides at the vertex. -/
theorem IsGluing.exists_isBoundaryPiece (h : IsGluing k j f)
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hV : ∀ i, IsOpenHandlebody oS (oV i) (g i) (k i)) (m : Fin 3) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (u : V (m + 1) → M.carrier)
      (v : V (m + 2) → M.carrier) (e : M.carrier → X),
      IsHandlebodyUnion (k (m + 1)) (k (m + 2)) (oV (m + 1)) (oV (m + 2)) M.orientation u v ∧
        IsBoundaryPiece e ∧ (∀ y, e (u y) = j (m + 1) (0, y)) ∧
        ∀ y, e (v y) = j (m + 2) (1, y) := by
  obtain ⟨M, u, v, hM⟩ := exists_isHandlebodyUnion (hV (m + 1)) (hV (m + 2))
  obtain ⟨e, heu, hev⟩ := hM.exists_desc (α := fun y => j (m + 1) (0, y))
    (β := fun y => j (m + 2) (1, y)) fun p t => by
      show j (m + 1) (Prod.map id (k _) (0, p, t)) = j (m + 2) (Prod.map id (k _) (1, p, -t))
      rw [h.apply_end, h.apply_end, toPlane_zero_eq]
  have h0 {r : unitInterval} : r ∈ (𝓡∂ 1).boundary unitInterval ↔ r = 0 ∨ r = 1 := by
    rw [boundary_Icc]
    rfl
  have h1 (x : M.carrier) : ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ e x ∧
      Injective (mfderiv (𝓡 3) (𝓡∂ 4) e x) ∧ e x ∈ (𝓡∂ 4).boundary X := by
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hM.exists_eq x
    · exact isBoundaryPiece_aux (hj _) (h0.2 (.inl rfl)) heu (hM.isLocalDiffeomorph_fst y)
    · exact isBoundaryPiece_aux (hj _) (h0.2 (.inr rfl)) hev (hM.isLocalDiffeomorph_snd y)
  have h2 : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ e := fun x => (h1 x).1
  have h3 (x : V (m + 1)) (y : V (m + 2)) (hxy : e (u x) = e (v y)) : u x = v y := by
    rw [heu, hev] at hxy
    obtain ⟨-, p, t, rfl, rfl⟩ := h.exists_end_of_zero hxy
    exact hM.apply_end p t
  refine ⟨M, u, v, e, hM, ⟨h2, h2.continuous.isClosedEmbedding fun x y hxy => ?_,
    fun x => (h1 x).2.1, fun x => (h1 x).2.2⟩, heu, hev⟩
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hM.exists_eq x <;> obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hM.exists_eq y
  · rw [heu, heu] at hxy
    exact congrArg u (congrArg Prod.snd ((h.isOpenEmbedding _).injective hxy))
  · exact h3 x y hxy
  · exact (h3 y x hxy.symm).symm
  · rw [hev, hev] at hxy
    exact congrArg v (congrArg Prod.snd ((h.isOpenEmbedding _).injective hxy))

end FloerAnalysis.TripleManifold
