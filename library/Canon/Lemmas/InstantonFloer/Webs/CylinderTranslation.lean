/-
Translations in time and the operator `∂̄ + ∂̄*` of a cylinder.
-/
import Canon.Lemmas.InstantonFloer.Webs.CylinderDolbeault

/-!
# Translations in time

The operator `∂̄_B + ∂̄_B*` of the cylinder over a 3-dimensional bifold does not change if the path
of connections and the path of pairs are moved by the same time.

## Main results

* `InstantonWeb.Dolbeault.realOperator_comp_add`: translations of a chart.
* `InstantonWeb.Dolbeault.cylinderOperator_comp_sub`: translations in time.
-/

open scoped Matrix

noncomputable section

namespace InstantonWeb.Dolbeault

section Chart

variable {n : ℕ} (G J : Coord n → Matrix (Fin n) (Fin n) ℝ) (B b : Coord n → Fin n → End3)
  (a z : Coord n)

private theorem pderiv_comp_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin n)
    (f : Coord n → F) : pderiv μ (fun y => f (y + a)) z = pderiv μ f (z + a) := by
  simp [pderiv, fderiv_comp_add_right]

private theorem derivOne_comp_add :
    derivOne (fun y => B (y + a)) (fun y => b (y + a)) z = derivOne B b (z + a) :=
  funext fun μ => funext fun ν => by
    simp only [derivOne, pderiv_comp_add a z μ fun y => b y ν, pderiv_comp_add a z ν fun y => b y μ]

private theorem derivAdjoint_comp_add :
    derivAdjoint (fun y => G (y + a)) (fun y => B (y + a)) (fun y => b (y + a)) z =
      derivAdjoint G B b (z + a) := by
  have h (μ : Fin n) := pderiv_comp_add a z μ fun y => √(G y).det • ∑ ν, (G y)⁻¹ μ ν • b y ν
  simp only [derivAdjoint, h]

/-- **The operator `∂̄_B + ∂̄_B*`** of a chart after a translation. -/
theorem realOperator_comp_add :
    (realOperator (fun y => G (y + a)) (fun y => J (y + a)) (fun y => B (y + a))
        fun y => b (y + a)).1 z = (realOperator G J B b).1 (z + a) ∧
      (realOperator (fun y => G (y + a)) (fun y => J (y + a)) (fun y => B (y + a))
        fun y => b (y + a)).2 z = (realOperator G J B b).2 (z + a) := by
  have h1 := derivOne_comp_add B b a z
  have h2 : derivOne (fun y => B (y + a)) (rotate (fun y => J (y + a)) fun y => b (y + a)) z =
      derivOne B (rotate J b) (z + a) := derivOne_comp_add B (rotate J b) a z
  refine ⟨congrArg (- ·) (derivAdjoint_comp_add G B b a z), funext fun μ => funext fun ν =>
    congrArg₂ (fun x y : End3 => (2 : ℝ) • x - ((J (z + a))ᵀ * G (z + a)) μ ν • y) ?_
      (derivAdjoint_comp_add G B (rotate J b) a z)⟩
  simp only [dbarOne, ofReal, antiTwo, Prod.map, rotateLeft, rotateRight, timesI, Prod.smul_fst,
    Prod.fst_add, Pi.smul_apply, Pi.add_apply, Prod.smul_snd, Prod.snd_add, Pi.neg_apply, h1, h2]

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} (g : BifoldMetric A) (ξ : A.Index → Coord 3 → Coord 3)

/-- **The operator of the cylinder** after a translation in time. -/
theorem cylinderOperator_comp_sub (B : ℝ → FrameOneForm A) (u : ℝ → FramePair A) (c t : ℝ) :
    cylinderOperator g ξ B (fun s => u (s - c)) t =
      cylinderOperator g ξ (fun s => B (s + c)) u (t - c) := by
  have h1 (z : Coord 4) : spacePart (z + timeCons (-c) 0) = spacePart z := by
    ext k
    simp [spacePart, timeCons]
  have h2 (z : Coord 4) : (z + timeCons (-c) 0) 0 = z 0 - c := (sub_eq_add_neg _ _).symm
  have h3 (x : Coord 3) : timeCons t x + timeCons (-c) 0 = timeCons (t - c) x := by
    ext k
    refine Fin.cases (sub_eq_add_neg _ _).symm (fun k => ?_) k
    simp [timeCons]
  have h4 (i : A.Index) := realOperator_comp_add (fun z => productGram (g.gram i (spacePart z)))
    (fun z => fieldStructure (g.gram i (spacePart z)) (ξ i (spacePart z)))
    (cylinderForm (fun s => (0, B (s + c))) i) (cylinderForm u i) (timeCons (-c) 0)
  simp only [cylinderForm, h1, h2, sub_add_cancel] at h4
  exact Prod.ext (funext fun i => funext fun x => (h4 i _).1.trans (congrArg _ (h3 x)))
    (funext fun i => funext fun x => funext fun μ =>
      congrFun₂ ((h4 i _).2.trans (congrArg _ (h3 x))) 0 μ.succ)

end InstantonWeb.Dolbeault
