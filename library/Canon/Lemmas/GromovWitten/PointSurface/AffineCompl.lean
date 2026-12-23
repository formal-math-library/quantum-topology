/-
Complements of finitely many smooth points of a curve with nodes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FamilyConditions
import Canon.Lemmas.GromovWitten.PointSurface.AffineCover

/-!
# The complement of finitely many smooth points is affine

A finite set of smooth points of a proper curve with at most nodes that meets each component is the
set of the poles of a function with zeros at the nodes.  The function is a finite morphism to the
projective line, so the complement of the set is affine.

## Main results

* `GromovWitten.exists_order_neg`: the function.
* `GromovWitten.IsPointSurface.exists_isAffineOpen_compl`: the complement is affine.
-/

open CategoryTheory AlgebraicGeometry Function Set Filter
open StableMappingClass.Moduli FurtherNotions.StableMap
open StatementNotions StatementNotions.SchemePoints
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- There is a function whose poles are the points of `A` and that is zero at given further
points. -/
theorem exists_order_neg {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] (A T : Finset S) : ∃ f : S → ℂ,
      (∀ x ∉ A, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧ (∀ x ∈ A, RiemannSurface.order f x < 0) ∧
        ∀ t ∈ T, f t = 0 := by
  obtain ⟨f, hf, hfA⟩ := RiemannSurface.exists_order_neg A
  let P : Polynomial ℂ := Polynomial.X * ∏ t ∈ T, (Polynomial.X - Polynomial.C (f t))
  have hP : 0 < P.degree := Polynomial.degree_pos_of_root (a := 0)
    (Polynomial.monic_X.mul (Polynomial.monic_prod_X_sub_C _ _)).ne_zero (by simp [P])
  refine ⟨fun x => P.eval (f x), fun x hx => ?_, fun x hx => ?_, fun t ht => ?_⟩
  · exact (P.differentiable _).mdifferentiableAt.comp x (hf x hx)
  · have h1 := tendsto_cobounded_of_meromorphicOrderAt_neg (hfA x hx)
    have h2 := meromorphicAt_of_meromorphicOrderAt_ne_zero (hfA x hx).ne
    refine (tendsto_cobounded_iff_meromorphicOrderAt_neg ?_).1 ?_
    · simp only [comp_def, Polynomial.eval_eq_sum_range]
      exact MeromorphicAt.fun_sum fun k _ => (MeromorphicAt.const _ _).mul (h2.pow k)
    · rw [← tendsto_norm_atTop_iff_cobounded] at h1 ⊢
      exact P.tendsto_norm_atTop hP h1
  · have : (∏ t ∈ T, (Polynomial.X - Polynomial.C (f t))).eval (f t) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero ht (by simp)
    simp [P, this]

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X}

namespace IsPointSurface

/-- Over a smooth point of the curve lies one point of the surface. -/
theorem apply_mem_image_iff (h : IsPointSurface N q) {S : Set N.carrier}
    (hS : Disjoint N.branchSet S) {x : N.carrier} : q x ∈ q '' S ↔ x ∈ S := by
  refine ⟨?_, mem_image_of_mem q⟩
  rintro ⟨y, hy, hyx⟩
  obtain rfl | ⟨k, hk⟩ := h.apply_eq_iff.1 hyx
  · exact hy
  · obtain ⟨rfl, -⟩ | ⟨-, rfl⟩ := Sym2.eq_iff.1 hk
    exacts [(disjoint_right.1 hS hy ⟨(k, false), rfl⟩).elim,
      (disjoint_right.1 hS hy ⟨(k, true), rfl⟩).elim]

/-- **The complement of finitely many smooth points is affine** if each component has one of
them. -/
theorem exists_isAffineOpen_compl [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) {S : Finset N.carrier} (hb : Disjoint N.branchSet S)
    (hc : ∀ x, ∃ y ∈ S, y ∈ connectedComponent x) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ pointsIn U = (q '' S)ᶜ := by
  classical
  have hT : N.branchSet.Finite := finite_range _
  obtain ⟨f, hf, hfS, hfT⟩ := exists_order_neg S hT.toFinset
  simp only [Finite.mem_toFinset] at hfT
  let g (x : N.carrier) : OnePoint ℂ := if x ∈ S then ∞ else f x
  have hg (x) (hx : x ∈ S) : g x = ∞ := if_pos hx
  have hg' (x) (hx : x ∉ S) : g x = f x := if_neg hx
  have hgb (x) (hx : x ∈ N.branchSet) : g x = (0 : ℂ) := by
    rw [hg' x (disjoint_left.1 hb hx), hfT x hx]
  obtain ⟨φ, hφ⟩ := h.exists_lineMap hX
    (FixedMaps.mdifferentiable_of_order_neg S.finite_toSet hf hfS hg hg') fun k =>
      (hgb _ ⟨(k, false), rfl⟩).trans (hgb _ ⟨(k, true), rfl⟩).symm
  have := h.isFinite_left hX hφ fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨y, hy, hyS⟩ := exists_mem_connectedComponent_notMem S.finite_toSet x
      exact ⟨y, hy, by rw [hg x hx, hg' y hyS]; exact OnePoint.coe_ne_infty _⟩
    · obtain ⟨y, hyS, hy⟩ := hc x
      exact ⟨y, hy, by rw [hg y hyS, hg' x hx]; exact (OnePoint.coe_ne_infty _).symm⟩
  refine ⟨φ.left ⁻¹ᵁ lineChart 0, (isAffineOpen_lineChart 0).preimage φ.left, ?_⟩
  ext p
  obtain ⟨x, rfl⟩ := h.surjective p
  rw [mem_pointsIn_preimage_iff (hφ x), mem_compl_iff, h.apply_mem_image_iff hb]
  by_cases hx : x ∈ S
  · rw [hg x hx]
    exact iff_of_false (fun h => (mem_lineChart_succ_iff 1 ((lineHomeomorph 1).symm 0).2).1 h
      (lineCoord_lineHomeomorph_symm 1 0)) fun h => h hx
  · rw [hg' x hx, lineSphere_coe]
    exact iff_of_true ((lineHomeomorph 0).symm (f x)).2 hx

end IsPointSurface

end GromovWitten
