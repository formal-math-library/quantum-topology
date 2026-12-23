/-
A coupon at the centre of a tetrahedron lies across it.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Picture
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Coordinates
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualShape
import Canon.Lemmas.Triangulation.CoordinateDeriv

/-!
# Coupons across a tetrahedron

A coupon that is a small upright rectangle at the centre of a tetrahedron, seen in the cube, lies
across the tetrahedron.

## Main results

* `FurtherNotions.DualGraph.coord_plaque_pos`: the coupon is inside the tetrahedron.
* `FurtherNotions.DualGraph.isAcrossTetrahedron_of_inCube`: it lies across it.
-/

open BordismB CategoryTheory RibbonGraphB Set DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  FieldTheoryResults.Orbifold FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FurtherNotions.DualGraph

/-- The sums of two coordinates of a point of the middle plane of the cube. -/
theorem add_eq_of_inCube_eq {ε : ℤˣ} {l : Fin 4 → ℝ} {a b : ℝ} (hl : ∑ j, l j = 1)
    (h : inCube ε l = (a, b, 0)) :
    l 1 + l 2 = (1 + a) / 2 ∧ l 0 + l 2 = (1 + ((ε : ℤ) : ℝ) * b) / 2 ∧ l 2 + l 3 = 1 / 2 := by
  rw [Fin.sum_univ_four] at hl
  obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ := by simpa [inCube, Prod.ext_iff] using h
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at h2 ⊢ <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Inside

variable {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'} {G : DGGPR.CobordismGraph (S := R) (S' := R') W}

/-- **The coupon at the centre** lies inside the tetrahedron. -/
theorem coord_plaque_pos (h : G.nhd.Nonempty) (c : Fin G.diagram.graph.coupons)
    (s : t.toTriangulation.Simplex 3) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 4))
    (hc : ∀ q ∈ unitSquare, G.chart h (G.diagram.plaque c q) ∈ t.toTriangulation.simplex s.1 ∧
      inCube (t.sign s) (tetraCoord t s (G.chart h (G.diagram.plaque c q))) =
        (2 * r * (2 * q.1 - 1), r * (2 * q.2 - 1), 0)) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (j : Fin 4) : 0 < tetraCoord t s (G.chart h (G.diagram.plaque c q)) j := by
  have hsum : ∑ j, tetraCoord t s (G.chart h (G.diagram.plaque c q)) j = 1 :=
    sum_coordinates_eq_one (hc q hq).1
  obtain ⟨h1, h2, h3⟩ := add_eq_of_inCube_eq hsum (hc q hq).2
  rw [Fin.sum_univ_four] at hsum
  have a1 := mul_nonneg hr.1.le hq.1.1
  have a2 := mul_le_mul_of_nonneg_left hq.1.2 hr.1.le
  have a3 := mul_nonneg hr.1.le hq.2.1
  have a4 := mul_le_mul_of_nonneg_left hq.2.2 hr.1.le
  have := hr.2
  rcases Int.units_eq_one_or (t.sign s) with he | he <;> simp [he] at h2 <;>
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

end Inside

variable [BraidedCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- **The coupon at the centre** lies across the tetrahedron. -/
theorem isAcrossTetrahedron_of_inCube {t : BordismTriangulation W τ τ'}
    {G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
    (h : G.nhd.Nonempty) (c : Fin G.diagram.graph.coupons) (s : t.toTriangulation.Simplex 3)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 4))
    (hc : ∀ q ∈ unitSquare, G.chart h (G.diagram.plaque c q) ∈ t.toTriangulation.simplex s.1 ∧
      inCube (t.sign s) (tetraCoord t s (G.chart h (G.diagram.plaque c q))) =
        (2 * r * (2 * q.1 - 1), r * (2 * q.2 - 1), 0)) :
    IsAcrossTetrahedron (t.sign s) fun i q => D.localCoord t G h s i (G.diagram.plaque c q) := by
  intro q hq
  have hpos := fun {q} (hq : q ∈ unitSquare) => coord_plaque_pos h c s hr hc hq
  refine ⟨hpos hq, fun z hz => ?_⟩
  have hd : ∀ j, DifferentiableAt ℝ
      (fun q => D.localCoord t G h s j (G.diagram.plaque c q)) q := fun j => by
    have h1 := hasMFDerivAt_coordinates t.isOfClass s.2.1 (by rw [s.2.2]; simp) (hc q hq).1
      fun a ha => by
        obtain ⟨i, rfl⟩ : ∃ i, s.vertex i = a := by
          simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using ha
        exact hpos hq i
    have h2 := (h1.comp _ (G.mdifferentiableAt_chart h (G.support_subset_nhd
      ⟨G.diagram.plaque_mem_support c hq, G.diagram.plaque_mem_openCube c q hq⟩)).hasMFDerivAt).comp
        q ((G.diagram.plaque_contDiff c).differentiable (by simp) q).hasFDerivAt.hasMFDerivAt
    exact differentiableAt_pi.1 (hasMFDerivAt_iff_hasFDerivAt.1 h2).differentiableAt (s.vertex j)
  have key : ∀ {f : ℝ × ℝ → ℝ} (L : ℝ × ℝ →L[ℝ] ℝ) (b : ℝ), DifferentiableAt ℝ f q →
      (∀ q ∈ unitSquare, f q = L q + b) → fderiv ℝ f q = L := fun L b hf hL =>
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).eq
      hf.hasFDerivAt.hasFDerivWithinAt
      ((L.hasFDerivAt.add_const b).hasFDerivWithinAt.congr hL (hL q hq))
  have hs := fun {q} (hq : q ∈ unitSquare) =>
    add_eq_of_inCube_eq (sum_coordinates_eq_one (hc q hq).1) (hc q hq).2
  refine lt_of_lt_of_eq ?_ (congrArg₂
    (fun a b : ℝ × ℝ →L[ℝ] ℝ => z.1 * a z + ((t.sign s : ℤ) : ℝ) * z.2 * b z)
    (key ((2 * r) • ContinuousLinearMap.fst ℝ ℝ ℝ) (1 / 2 - r) ((hd 1).add (hd 2)) fun q hq =>
      (hs hq).1.trans (by simp; ring))
    (key ((((t.sign s : ℤ) : ℝ) * r) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 - ((t.sign s : ℤ) : ℝ) * r) / 2) ((hd 0).add (hd 2)) fun q hq =>
        (hs hq).2.1.trans (by simp; ring))).symm
  have h2 : 0 < 2 * (z.1 * z.1) + z.2 * z.2 := by
    rcases eq_or_ne z.1 0 with h1 | h1
    · nlinarith [mul_self_pos.2 fun h2 : z.2 = 0 => hz (Prod.ext h1 h2), mul_self_nonneg z.1]
    · nlinarith [mul_self_pos.2 h1, mul_self_nonneg z.2]
  rcases Int.units_eq_one_or (t.sign s) with he | he <;> simp [he] <;> nlinarith [mul_pos hr.1 h2]

end FurtherNotions.DualGraph

end
