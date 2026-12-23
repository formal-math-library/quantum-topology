/-
Curves that miss a sutured manifold meet its surfaces with the same parity.
-/
import Canon.InstantonFloer.Admissible.SuturedMonopole
import Canon.Lemmas.InstantonFloer.Admissible.StandardCurve

/-!
# Curves that miss a piece

Closed curves that miss a piece of a 3-manifold meet its surfaces with the same parity.  So the
standard curves of two closures of a sutured manifold do.

## Main results

* `InstantonFloer.Admissible.IsTransverseCurve.exists_link`: the closed curves used for closures are
  links.
* `InstantonFloer.Admissible.meetSurfacesWithSameParity_of_isStandardCurve`: standard curves have the
  same parity.
-/

open Set
open scoped Manifold ContDiff

namespace InstantonFloer.Admissible

/-- The closed curves used for closures are links. -/
theorem IsTransverseCurve.exists_link {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y] {θ : Y → ℂ} {w : Set Y}
    (h : IsTransverseCurve I θ w) : ∃ n, ∃ L : Knot.Link I Y n, L.carrier = w := by
  obtain ⟨n, c, hc, hd, rfl, hv⟩ := h
  refine ⟨n,
    { toFun := fun k t => c k (Circle.exp t)
      contMDiff' := fun k => (c k).contMDiff.comp contMDiff_circleExp
      periodic' := fun k t => congrArg (c k) (Circle.exp_add_two_pi t)
      mfderiv_ne_zero' := fun k t h => (hv k t).1 (by rw [h]; rfl)
      injective' := fun k l s t h => by
        obtain rfl : k = l := by
          by_contra hkl
          exact disjoint_left.1 (hd hkl) (mem_range_self (Circle.exp s)) ⟨_, h.symm⟩
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hc k).injective h)
        exact ⟨rfl, m, by rw [hm]; ring⟩ }, iUnion_congr fun k => ?_⟩
  exact (Circle.exp_surjective.range_comp _ : range (c k ∘ Circle.exp) = _)

section General

variable {HM : Type*} [TopologicalSpace HM] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {H : Type*} [TopologicalSpace H] {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {H' : Type*} [TopologicalSpace H'] {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H' Y']
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) HM}
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  [IsManifold J ∞ M] [IsManifold I ∞ Y] [IsManifold I' ∞ Y'] {j : M → Y} {j' : M → Y'} {n n' : ℕ}

/-- Closed curves that miss the image of the interior have the same parity. -/
theorem meetSurfacesWithSameParity_of_disjoint (hj : ContMDiffOn J I ∞ j (J.interior M))
    (hj' : ContMDiffOn J I' ∞ j' (J.interior M)) (L : Knot.Link I Y n) (L' : Knot.Link I' Y' n')
    (h : ∀ x ∈ J.interior M, j x ∉ L.carrier) (h' : ∀ x ∈ J.interior M, j' x ∉ L'.carrier) :
    MeetSurfacesWithSameParity J I I' j L.carrier j' L'.carrier := by
  refine ⟨hj, hj', n, n', L, L', rfl, rfl, fun F _ _ _ _ _ f hf _ _ => ?_⟩
  have e : (j ∘ f) ⁻¹' L.carrier = ∅ :=
    eq_empty_of_forall_notMem fun z hz => h _ (hf ⟨z, rfl⟩) hz
  have e' : (j' ∘ f) ⁻¹' L'.carrier = ∅ :=
    eq_empty_of_forall_notMem fun z hz => h' _ (hf ⟨z, rfl⟩) hz
  simp [e, e']

end General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {oY : Manifold.Orientation I Y}

variable (γ) in
/-- The corners of a sutured manifold lie on its boundary. -/
theorem interior_subset_compl_corners : (𝓡∂ 3).interior M ⊆ γ.cornersᶜ := fun x hx h => by
  obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
  exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1 (γ.collar_subset i ⟨p, rfl⟩) hx

/-- The inclusion of a sutured manifold into a closure is smooth on the interior. -/
theorem contMDiffOn_inclM_interior (C : γ.Closure oY) :
    ContMDiffOn (𝓡∂ 3) I ∞ C.inclM ((𝓡∂ 3).interior M) :=
  C.contMDiffOn_inclM.mono (interior_subset_compl_corners γ)

/-- **Standard curves** of two closures of one sutured manifold have the same parity on it. -/
theorem meetSurfacesWithSameParity_of_isStandardCurve [T2Space Y] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'} {Y' : Type*} [TopologicalSpace Y']
    [ChartedSpace H' Y'] [IsManifold I' ∞ Y'] [T2Space Y'] {oY' : Manifold.Orientation I' Y'}
    {C : γ.Closure oY} {C' : γ.Closure oY'} {w : Set Y} {w' : Set Y'}
    (hw : IsStandardCurve C w) (hw' : IsStandardCurve C' w') :
    MeetSurfacesWithSameParity (𝓡∂ 3) I I' C.inclM w C'.inclM w' := by
  obtain ⟨n, L, rfl⟩ := hw.1.exists_link
  obtain ⟨n', L', rfl⟩ := hw'.1.exists_link
  exact meetSurfacesWithSameParity_of_disjoint (contMDiffOn_inclM_interior C)
    (contMDiffOn_inclM_interior C') L L'
    (fun x _ h => disjoint_left.1 hw.disjoint_inclM h (mem_range_self x))
    fun x _ h => disjoint_left.1 hw'.disjoint_inclM h (mem_range_self x)

end InstantonFloer.Admissible
