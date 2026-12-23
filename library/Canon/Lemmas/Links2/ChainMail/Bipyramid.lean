import Canon.Knot.Standard
import Canon.Knot.Tube
import Canon.Lemmas.Knot.ExpTube
import Canon.Published2.Pseudomanifold.Boundary
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Two tetrahedra with a common triangle

## Main definitions

* `Published2.ChainMail.bipyramid`: the complex of two tetrahedra with a common triangle.
* `Published2.ChainMail.verticalTube`: a tube round the unit circle with vertical bands.

## Main results

* `Published2.ChainMail.mem_interiorSimplices_bipyramid_iff`: the common triangle is the only
  interior triangle, and there is no interior edge.
* `Published2.ChainMail.exists_homeomorph_planeTriangle`: a homeomorphism of the plane from a
  triangle to the unit disc.
-/

open Published2.Pseudomanifold Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.ChainMail

/-- The **bipyramid**: two tetrahedra with the common triangle `012` and the apices `3` and `4`. -/
def bipyramid : AbstractSimplicialComplex (Fin 5) where
  faces := {s | s.Nonempty ∧ ¬ (3 ∈ s ∧ 4 ∈ s)}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, fun h => hs.2 ⟨hts h.1, hts h.2⟩⟩⟩
  singleton_mem := fun v => ⟨Finset.singleton_nonempty v, fun h =>
    absurd ((Finset.mem_singleton.1 h.1).trans (Finset.mem_singleton.1 h.2).symm) (by decide)⟩

theorem mem_bipyramid_iff {s : Finset (Fin 5)} :
    s ∈ bipyramid.toPreAbstractSimplicialComplex ↔ s.Nonempty ∧ ¬ (3 ∈ s ∧ 4 ∈ s) :=
  Iff.rfl

private theorem exists_boundary_triangle : ∀ s : Finset (Fin 5), s.card = 2 ∨ s.card = 3 →
    ¬ (3 ∈ s ∧ 4 ∈ s) → s ≠ {0, 1, 2} →
    ∃ t : Finset (Fin 5), s ⊆ t ∧ t.card = 3 ∧ (3 ∈ t ∧ 4 ∉ t ∨ 4 ∈ t ∧ 3 ∉ t) := by
  decide

private theorem eq_tetrahedron : ∀ u : Finset (Fin 5), ¬ (3 ∈ u ∧ 4 ∈ u) → u.card = 4 →
    (3 ∈ u → u = {0, 1, 2, 3}) ∧ (4 ∈ u → u = {0, 1, 2, 4}) := by
  decide

private theorem subset_tetrahedron : ∀ t : Finset (Fin 5), (4 ∉ t → t ⊆ {0, 1, 2, 3}) ∧
    (3 ∉ t → t ⊆ {0, 1, 2, 4}) := by
  decide

/-- The only interior triangle is the common triangle of the two tetrahedra, and there is no
interior edge. -/
theorem mem_interiorSimplices_bipyramid_iff {s : Finset (Fin 5)} (hs : s.card = 2 ∨ s.card = 3) :
    s ∈ interiorSimplices bipyramid.toPreAbstractSimplicialComplex 3 ↔ s = {0, 1, 2} := by
  constructor
  · rintro ⟨h, hb⟩
    by_contra hne
    obtain ⟨t, hst, ht, h34⟩ := exists_boundary_triangle s hs h.2 hne
    refine hb ⟨h.1, t, ⟨h.1.mono hst, by tauto⟩, hst, ht, ?_⟩
    rcases h34 with ⟨h3, h4⟩ | ⟨h4, h3⟩
    · exact ⟨{0, 1, 2, 3}, ⟨⟨by decide, by decide⟩, (subset_tetrahedron t).1 h4, by decide⟩,
        fun u hu => (eq_tetrahedron u hu.1.2 hu.2.2).1 (hu.2.1 h3)⟩
    · exact ⟨{0, 1, 2, 4}, ⟨⟨by decide, by decide⟩, (subset_tetrahedron t).2 h3, by decide⟩,
        fun u hu => (eq_tetrahedron u hu.1.2 hu.2.2).2 (hu.2.1 h4)⟩
  · rintro rfl
    refine ⟨⟨by decide, by decide⟩, fun ⟨_, t, _, hst, ht, u, _, hu⟩ => ?_⟩
    obtain rfl := Finset.eq_of_subset_of_card_le hst (by rw [ht]; decide)
    exact absurd ((hu {0, 1, 2, 3} ⟨⟨by decide, by decide⟩, by decide, by decide⟩).trans
      (hu {0, 1, 2, 4} ⟨⟨by decide, by decide⟩, by decide, by decide⟩).symm) (by decide)

/-- The triangle with the corners `(-1/5, -1/5)`, `(2/5, -1/5)`, `(-1/5, 2/5)` in the plane. -/
def planeTriangle : Set ℂ :=
  {z | -(1 / 5) ≤ z.re ∧ -(1 / 5) ≤ z.im ∧ z.re + z.im ≤ 1 / 5}

theorem interior_planeTriangle :
    interior planeTriangle = {z | -(1 / 5) < z.re ∧ -(1 / 5) < z.im ∧ z.re + z.im < 1 / 5} := by
  have h : IsOpenMap fun z : ℂ => z.re + z.im :=
    (Complex.reCLM + Complex.imCLM).isOpenMap fun a => ⟨a, by simp⟩
  have h1 : planeTriangle = Complex.re ⁻¹' Ici (-(1 / 5)) ∩ (Complex.im ⁻¹' Ici (-(1 / 5)) ∩
      (fun z : ℂ => z.re + z.im) ⁻¹' Iic (1 / 5)) := rfl
  rw [h1, interior_inter, interior_inter, Complex.interior_preimage_re,
    Complex.interior_preimage_im, ← h.preimage_interior_eq_interior_preimage (by fun_prop), interior_Ici, interior_Iic]
  rfl

theorem mem_frontier_planeTriangle_iff {z : ℂ} : z ∈ frontier planeTriangle ↔
    z ∈ planeTriangle ∧ (z.re = -(1 / 5) ∨ z.im = -(1 / 5) ∨ z.re + z.im = 1 / 5) := by
  have h : IsClosed planeTriangle :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  rw [h.frontier_eq, interior_planeTriangle, mem_sdiff]
  refine and_congr_right fun ⟨h1, h2, h3⟩ => ?_
  simp only [mem_ofPred_eq, not_and_or, not_lt]
  constructor
  · rintro (h | h | h)
    exacts [.inl (h.antisymm h1), .inr (.inl (h.antisymm h2)), .inr (.inr (h3.antisymm h))]
  · rintro (h | h | h)
    exacts [.inl h.le, .inr (.inl h.le), .inr (.inr h.ge)]

theorem exists_homeomorph_planeTriangle :
    ∃ φ : ℂ ≃ₜ ℂ, φ '' frontier planeTriangle = Metric.sphere 0 1 := by
  have hc : Convex ℝ planeTriangle := by
    rintro z ⟨h1, h2, h3⟩ w ⟨h4, h5, h6⟩ a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> nlinarith
  have hb : Bornology.IsBounded planeTriangle := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z ⟨h1, h2, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have h4 : |z.re| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h5 : |z.im| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  obtain ⟨φ, -, -, h⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
    ⟨0, by rw [interior_planeTriangle]; norm_num⟩ hb
  exact ⟨φ, h⟩

/-- The bipyramid in space. The common triangle lies in a horizontal plane, to which the
homeomorphism `φ` is applied. -/
def toSpace (φ : ℂ ≃ₜ ℂ) (x : bipyramid.stdRealization) : EuclideanSpace ℝ (Fin 3) :=
  let z := φ ⟨x.1 0 + (x.1 3 + x.1 4) / 3 - 1 / 3, x.1 1 + (x.1 3 + x.1 4) / 3 - 1 / 3⟩
  !₂[z.re, z.im, 10 * (x.1 4 - x.1 3)]

theorem isEmbedding_toSpace (φ : ℂ ≃ₜ ℂ) : Topology.IsEmbedding (toSpace φ) := by
  have h34 : ∀ x : bipyramid.stdRealization, x.1 3 = 0 ∨ x.1 4 = 0 := fun x => by
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
    exact (not_and_or.1 hs.2).imp (hx.2 3) (hx.2 4)
  have h1 : ∀ x : bipyramid.stdRealization, x.1 ∈ stdSimplex ℝ (Fin 5) := fun x =>
    AbstractSimplicialComplex.realization_subset_stdSimplex _ x.2
  refine (Continuous.isClosedEmbedding ?_ fun x y h => ?_).isEmbedding
  · have hc : ∀ i, Continuous fun x : bipyramid.stdRealization => x.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    have h (i : Fin 5) : Continuous fun x : bipyramid.stdRealization =>
        x.1 i + (x.1 3 + x.1 4) / 3 - 1 / 3 :=
      ((hc i).add (((hc 3).add (hc 4)).div_const 3)).sub continuous_const
    have h2 : Continuous fun x : bipyramid.stdRealization =>
        φ ⟨x.1 0 + (x.1 3 + x.1 4) / 3 - 1 / 3, x.1 1 + (x.1 3 + x.1 4) / 3 - 1 / 3⟩ :=
      φ.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp ((h 0).prodMk (h 1)))
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [Complex.continuous_re.comp h2, Complex.continuous_im.comp h2,
      continuous_const.mul ((hc 4).sub (hc 3))]
  · have h2 := φ.injective (Complex.ext (congrFun (congrArg WithLp.ofLp h) 0)
      (congrFun (congrArg WithLp.ofLp h) 1))
    have h3 : 10 * (x.1 4 - x.1 3) = 10 * (y.1 4 - y.1 3) := congrFun (congrArg WithLp.ofLp h) 2
    have h4 := congrArg Complex.re h2
    have h5 := congrArg Complex.im h2
    have h6 := (h1 x).2.trans (h1 y).2.symm
    rw [Fin.sum_univ_five, Fin.sum_univ_five] at h6
    have h7 : x.1 3 = y.1 3 ∧ x.1 4 = y.1 4 := by
      have := (h1 x).1 3
      have := (h1 x).1 4
      have := (h1 y).1 3
      have := (h1 y).1 4
      rcases h34 x with hx | hx <;> rcases h34 y with hy | hy <;> constructor <;> linarith
    refine Subtype.ext (funext fun i => ?_)
    simp only at h4 h5
    fin_cases i
    exacts [by simp; linarith, by simp; linarith, by simp; linarith, h7.1, h7.2]

open Knot Knot.ExpTube in
/-- The exponential tube of the unit circle, turned by a quarter, so that its bands are vertical. -/
def verticalTube : Tube unknot where
  toFun _ p := tubeFun (p.1, Complex.I * p.2)
  contMDiff' _ := Tube.contMDiff_of_contDiff
    (contDiff_tubeFun.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
  periodic' _ t _ := tubeFun_add_two_pi t _
  mfderiv_injective' _ p := by
    let A : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap
      (ContinuousLinearMap.mul ℝ ℂ Complex.I)
    have hA : Function.Injective A := fun x y h =>
      have h := Prod.ext_iff.1 h
      Prod.ext h.1 (mul_left_cancel₀ Complex.I_ne_zero h.2)
    rw [Tube.mfderiv_eq_fderiv_of_euclidean]
    show Function.Injective (fderiv ℝ (tubeFun ∘ A) p)
    rw [fderiv_comp p (contDiff_tubeFun.differentiable (by simp) _) A.differentiableAt, A.fderiv]
    exact (fderiv_tubeFun_injective _).comp hA
  injective' i j s t w w' h := by
    obtain ⟨h1, h2⟩ := tubeFun_injective h
    exact ⟨Subsingleton.elim i j, mul_left_cancel₀ Complex.I_ne_zero h1, h2⟩
  core' _ t := by rw [mul_zero, tubeFun_zero]; rfl

theorem verticalTube_apply (t r : ℝ) :
    verticalTube 0 (t, (r : ℂ)) = !₂[Real.cos t, Real.sin t, r] := by
  show Knot.ExpTube.tubeFun (t, Complex.I * r) = _
  simp [Knot.ExpTube.tubeFun]

end Published2.ChainMail
