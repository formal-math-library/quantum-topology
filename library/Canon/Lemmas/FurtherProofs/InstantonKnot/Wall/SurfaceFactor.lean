/-
Products of surfaces and flat tori.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Torus

/-!
# Products of surfaces and flat tori

The curvature of a surface is a function, since the area form does not depend on the gauge.  So the
product of a surface and a flat torus is locally the product of a surface and a flat plane.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_riemann_eq`: the curvature of a surface.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_hasPlaneFactor_prod`: the products.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The square torus is flat. -/
theorem isParallel_squareTorus : squareTorus.IsParallel where
  turn hk := turn_squareTorus hk
  connection hk i := by
    ext j m
    exact connection_squareTorus hk i j m

namespace MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The curvature is antisymmetric as a matrix. -/
theorem riemann_apply_swap {n : ℕ} (T : MetricFrame I M n) (k : T.Index) (i j m l : Fin n) (x : M) :
    T.riemann k i j x m l = -T.riemann k i j x l m := by
  have h1 (i : Fin n) : T.leviCivita k i m l = -T.leviCivita k i l m :=
    funext fun y => T.leviCivita_swap k i m l y
  have h2 (i j : Fin n) : frameDeriv (T.gauge k) j (T.leviCivita k i m l) x =
      -frameDeriv (T.gauge k) j (T.leviCivita k i l m) x := by
    rw [h1, frameDeriv, mfderiv_neg]
    rfl
  have h3 (i j p : Fin n) : T.leviCivita k i m p x * T.leviCivita k j p l x =
      T.leviCivita k j l p x * T.leviCivita k i p m x := by
    rw [T.leviCivita_swap k i m p, T.leviCivita_swap k j p l]
    ring
  simp only [riemann, h2, h3, T.leviCivita_swap k _ m l, mul_neg, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib]
  ring

/-- **The curvature of a surface** is a function. -/
theorem exists_riemann_eq [BoundarylessManifold I M] (T : MetricFrame I M 2) :
    ∃ κ : M → ℝ, ∀ k x, x ∈ T.source k → T.riemann k 0 1 x = κ x • !![0, 1; -1, 0] := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set F := (MetricBundle.trivial T ℝ).forms
  set e : PiLp 2 fun _ : Fin 2 => ℝ := WithLp.toLp 2 (Pi.single 1 1)
  refine ⟨fun x => F.curvatureMap 0 1 x e 0, fun k x hk => ?_⟩
  have h0 (m : Fin 2) : T.riemann k 0 1 x m m = 0 :=
    self_eq_neg.1 (T.riemann_apply_swap k 0 1 m m x)
  set t := T.turn k x
  have ht : t 0 0 * t 1 1 - t 0 1 * t 1 0 = 1 := by
    have h : t.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2
    rwa [Matrix.det_fin_two] at h
  have h1 (v : PiLp 2 fun _ : Fin 2 => ℝ) (i : Fin 2) : F.turn k x v i = ∑ m, t i m * v m := rfl
  have h2 (i : Fin 2) := congrArg (fun v : PiLp 2 fun _ : Fin 2 => ℝ => v i)
    (F.sum_turn_curvatureMap hk 0 1 e)
  have h3 (a : Fin 2) : F.curvatureMap a a x e = 0 := PiLp.ext fun i => self_eq_neg.1
    (congrArg (fun L : (PiLp 2 fun _ : Fin 2 => ℝ) →L[ℝ] PiLp 2 fun _ : Fin 2 => ℝ => L e i)
      (F.curvatureMap_swap a a x))
  have h4 : F.curvatureMap 1 0 x e = -F.curvatureMap 0 1 x e :=
    congrArg (fun L : (PiLp 2 fun _ : Fin 2 => ℝ) →L[ℝ] _ => L e) (F.curvatureMap_swap 1 0 x)
  have h5 (i : Fin 2) : F.gaugeCurvature k 0 1 x (F.turn k x e) i =
      ∑ l, T.riemann k 0 1 x i l * t l 1 := by
    refine ((MetricBundle.trivial T ℝ).forms_gaugeCurvature_apply hk 0 1 _ i).trans ?_
    rw [MetricBundle.gaugeCurvature_trivial hk, zero_add]
    simp [h1, e]
  have h6 : t 0 1 * t 0 1 + t 1 1 * t 1 1 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (T.transpose_mul_turn k x) 1) 1
  have h7 := T.riemann_apply_swap k 0 1 1 0 x
  simp only [h5, Fin.sum_univ_two, h3, h4, map_zero, smul_zero, map_neg, PiLp.add_apply,
    PiLp.smul_apply, PiLp.neg_apply, h1, smul_eq_mul] at h2
  have h8 := h2 0
  have h9 := h2 1
  simp only [PiLp.zero_apply, h0, h7] at h8 h9
  have h10 : T.riemann k 0 1 x 0 1 = F.curvatureMap 0 1 x e 0 := by
    linear_combination -T.riemann k 0 1 x 0 1 * h6 - t 1 1 * h8 + t 0 1 * h9 +
      F.curvatureMap 0 1 x e 0 * (t 0 0 * t 1 1 - t 0 1 * t 1 0 + 1) * ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h7, h10]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [BoundarylessManifold I' N]

/-- **The product of a surface and a flat torus** is locally the product of a surface and a flat
plane. -/
theorem exists_hasPlaneFactor_prod [BoundarylessManifold I M] (T : MetricFrame I M 2)
    {T' : MetricFrame I' N 2} (hT' : T'.IsParallel) : ∃ κ : M × N → ℝ,
      (T.prod T' : MetricFrame (I.prod I') (M × N) 4).HasPlaneFactor κ := by
  obtain ⟨κ, hκ⟩ := T.exists_riemann_eq
  have h {k p} (hk : p ∈ (T.prod T').source k) := prod_eq_of_flat (fun _ _ hl => hT'.turn hl)
    (fun _ _ hl i j m => congrFun₂ (hT'.connection hl i) j m) hk (hκ k.1 p.1 hk.1)
  exact ⟨fun p => κ p.1, fun hk i _ hj => (h hk).1 i _ hj, fun hk i l _ hj => (h hk).2.1 i l _ hj,
    fun hk => (h hk).2.2⟩

end MetricFrame

end FurtherProofs.InstantonKnot
