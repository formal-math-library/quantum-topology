/-
Cycles and functionals that bound the gradings of the Lee homology of a planar diagram.
-/
import Canon.Lemmas.Lee.CanonicalGrading
import Canon.Lemmas.Lee.PlanarCube
import Canon.Lemmas.Filtration.Gradings
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Bounds on the gradings of Lee homology by cycles and functionals

For an oriented planar diagram `D`:

* `KhovanovB.le_sMax_of_leeCoord_ne_zero`: a cycle of Lee's complex in the term `N` of the
  `q`-filtration with a nonzero canonical coordinate shows `N ≤ s_max`;
* `KhovanovB.sMin_lt_of_functional`: a functional that vanishes on the boundaries and on the term
  `N` of the `q`-filtration, and not on a canonical cycle, shows `s_min < N`.

For a planar diagram of a knot both bounds are attained:

* `KhovanovB.exists_cycle_sMax`: there is a cycle in the term `s_max` whose canonical coordinates
  are all nonzero;
* `KhovanovB.exists_functional_sMin`: for every canonical cycle there is a functional that
  vanishes on the boundaries and on the term `s_min + 1`, and not on that cycle.
-/

namespace FilteredComplex

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Over a field, a cycle whose class has no representative in `F n` is separated from the
boundaries and from `F n` by a functional, when the differential squares to zero. -/
theorem exists_functional_of_mk_notMem (d : M →ₗ[K] M) (hd : ∀ y, d (d y) = 0)
    (F : ℤ → Submodule K M) {n : ℤ} (z : LinearMap.ker d)
    (hz : (Submodule.Quotient.mk z :
      LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ∉
        inducedFiltration d F n) :
    ∃ φ : M →ₗ[K] K, (∀ y, φ (d y) = 0) ∧ (∀ x ∈ F n, φ x = 0) ∧ φ (z : M) ≠ 0 := by
  have hnot : (z : M) ∉ F n ⊔ LinearMap.range d := by
    intro hmem
    obtain ⟨f, hf, r, hr, hfr⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨y, rfl⟩ := hr
    have hfk : d f = 0 := by
      have h1 : f = (z : M) - d y := by rw [← hfr]; abel
      rw [h1, map_sub, hd, LinearMap.mem_ker.1 z.2, sub_zero]
    apply hz
    have heq : (Submodule.Quotient.mk z :
        LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) =
        Submodule.Quotient.mk ⟨f, LinearMap.mem_ker.2 hfk⟩ := by
      rw [Submodule.Quotient.eq]
      show ((z : M) - f) ∈ LinearMap.range d
      exact ⟨y, by rw [← hfr]; abel⟩
    rw [heq]
    exact mk_mem_inducedFiltration d F _ hf
  obtain ⟨φ, hφz, hφ⟩ := Submodule.exists_le_ker_of_notMem hnot
  refine ⟨φ, fun y => ?_, fun x hx => ?_, hφz⟩
  · exact LinearMap.mem_ker.1 (hφ (Submodule.mem_sup_right ⟨y, rfl⟩))
  · exact LinearMap.mem_ker.1 (hφ (Submodule.mem_sup_left hx))

end FilteredComplex

namespace KhovanovB

open Diagram FilteredComplex

variable {D : PD} (o : D.Orientation)

/-- Lee's differential of a planar diagram squares to zero. -/
theorem leeDifferential_leeDifferential_of_isPlanar (h : D.IsPlanar) (f : EnhancedState D → ℚ) :
    leeDifferential D (leeDifferential D f) = 0 := by
  have h0 := lee_mul_self_of_isPlanar h leeMulCoeff leeComulCoeff (by decide) (by decide)
    (Matrix.of fun x y => (leeIncidence D x y : ℚ)) (fun _ _ => rfl)
  show Matrix.vecMul (Matrix.vecMul f _) _ = 0
  rw [Matrix.vecMul_vecMul, h0, Matrix.vecMul_zero]

/-- **A lower bound for `s_max`.**  A cycle of Lee's complex of a planar diagram that lies in the
term `N` of the `q`-filtration and has a nonzero canonical coordinate shows `N ≤ s_max`. -/
theorem le_sMax_of_leeCoord_ne_zero (h : D.IsPlanar) {z : EnhancedState D → ℚ}
    (hz : leeDifferential D z = 0) {N : ℤ} (hN : z ∈ qFiltration D o N) {x : EnhancedState D}
    (hx : x.IsAlternating) (hxz : leeCoord x z ≠ 0) : N ≤ sMax D o := by
  set v : LeeHomology D := Submodule.Quotient.mk ⟨z, LinearMap.mem_ker.2 hz⟩ with hv
  have hv0 : v ≠ 0 := by
    intro h0
    have h1 : leeCoordEquiv h v ⟨x, hx⟩ = leeCoord x z := leeCoordEquiv_mk h _ _
    rw [h0, map_zero] at h1
    exact hxz h1.symm
  have hmem : v ∈ leeFiltration D o N := mk_mem_inducedFiltration _ _ _ hN
  obtain ⟨i, hi⟩ := exists_hasGrading_leeFiltration o hv0
  exact ((hi.mem_iff (leeFiltration_antitone o)).1 hmem).trans (le_sMax_of_hasGrading o hi)

/-- **An upper bound for `s_min`.**  A functional on Lee's complex of a planar diagram that
vanishes on the boundaries and on the term `N` of the `q`-filtration, and not on the idempotent
of an alternating colouring, shows `s_min < N`. -/
theorem sMin_lt_of_functional (h : D.IsPlanar) (φ : (EnhancedState D → ℚ) →ₗ[ℚ] ℚ)
    (hφd : ∀ g, φ (leeDifferential D g) = 0) {N : ℤ} (hφN : ∀ f ∈ qFiltration D o N, φ f = 0)
    {x : EnhancedState D} (hx : x.IsAlternating) (hxφ : φ (leeCanonicalCycle x) ≠ 0) :
    sMin D o < N := by
  set z : LinearMap.ker (leeDifferential D) :=
    ⟨leeCanonicalCycle x, LinearMap.mem_ker.2 (leeDifferential_leeCanonicalCycle h hx)⟩ with hz
  set v : LeeHomology D := Submodule.Quotient.mk z with hv
  have hnot : v ∉ leeFiltration D o N :=
    mk_notMem_inducedFiltration_of_functional _ _ φ hφd (fun f hf _ => hφN f hf) z hxφ
  have hv0 : v ≠ 0 := mk_ne_zero_of_functional _ φ hφd z hxφ
  obtain ⟨i, hi⟩ := exists_hasGrading_leeFiltration o hv0
  have h1 : ¬ N ≤ i := fun hle => hnot ((hi.mem_iff (leeFiltration_antitone o)).2 hle)
  have h2 := sMin_le_of_hasGrading o hi
  omega

/-- A planar diagram with one component has an alternating enhanced state. -/
theorem exists_isAlternating (h : D.IsPlanar) (h1 : D.numComponentsB = 1) :
    ∃ x : EnhancedState D, x.IsAlternating := by
  have hc := card_isAlternating_of_numComponents_eq_one h h1
  have hpos : 0 < Fintype.card {x : EnhancedState D // x.IsAlternating} := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.1 hpos
  exact ⟨x.1, x.2⟩

/-- **A cycle of top degree.**  Lee's complex of an oriented planar diagram with one component
has a cycle in the term `s_max` of the `q`-filtration whose canonical coordinates at the
alternating enhanced states are all nonzero. -/
theorem exists_cycle_sMax (h : D.IsPlanar) (h1 : D.numComponentsB = 1) :
    ∃ z : EnhancedState D → ℚ, leeDifferential D z = 0 ∧ z ∈ qFiltration D o (sMax D o) ∧
      ∀ x : EnhancedState D, x.IsAlternating → leeCoord x z ≠ 0 := by
  obtain ⟨⟨-, y, -, -, hy⟩, hmax, -⟩ := rasmussen_of_isPlanar o h h1
  obtain ⟨z, hzF, hzy⟩ := (mem_inducedFiltration_iff _ _).1 hy.1
  refine ⟨z, LinearMap.mem_ker.1 z.2, hzF, fun x hx => ?_⟩
  have hmem : y ∈ leeFiltration D o (sMin D o + 1) :=
    leeFiltration_antitone o (by omega) hy.1
  have h2 := leeCoordEquiv_ne_zero_of_mem_leeFiltration o h h1 hy.ne_zero hmem ⟨x, hx⟩
  rw [← hzy] at h2
  exact h2

/-- **A functional of bottom degree.**  For every alternating enhanced state of an oriented
planar diagram with one component there is a functional on Lee's complex that vanishes on the
boundaries and on the term `s_min + 1` of the `q`-filtration, and not on the idempotent of that
colouring. -/
theorem exists_functional_sMin (h : D.IsPlanar) (h1 : D.numComponentsB = 1)
    {x : EnhancedState D} (hx : x.IsAlternating) :
    ∃ φ : (EnhancedState D → ℚ) →ₗ[ℚ] ℚ, (∀ g, φ (leeDifferential D g) = 0) ∧
      (∀ f ∈ qFiltration D o (sMin D o + 1), φ f = 0) ∧ φ (leeCanonicalCycle x) ≠ 0 := by
  have hg := hasGrading_leeCanonical o h h1 ⟨x, hx⟩
  rw [leeCanonical_eq_mk] at hg
  exact exists_functional_of_mk_notMem (leeDifferential D)
    (leeDifferential_leeDifferential_of_isPlanar h) (qFiltration D o) _ hg.2

end KhovanovB
