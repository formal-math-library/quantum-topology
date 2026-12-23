/-
Limits of solutions of the Seiberg-Witten equations solve the equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.FamilyCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.OtherMetric

/-!
# Limits of the equations

The Seiberg-Witten equations contain the first derivatives of a pair, and depend continuously on the
metric.  So the left sides converge if the metrics and the pairs do.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.tendsto_equation`: the equations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

omit [FiniteDimensional ℝ E] in
/-- A smooth function of a parameter and a point is continuous in the parameter. -/
private theorem continuous_of_contMDiffOn {g : Λ → M → ℝ} {x : M} (hg : ContMDiffOn
    (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ (fun z : Λ × M => g z.1 z.2) (univ ×ˢ T.source (T.index x))) :
    Continuous fun l => g l x :=
  continuous_iff_continuousAt.2 fun l => ContinuousAt.comp (f := fun l => (l, x))
    (g := fun z : Λ × M => g z.1 z.2) (hg.contMDiffAt (prod_mem_nhds univ_mem
      ((T.isOpen_source _).mem_nhds (T.mem_source_index x)))).continuousAt (by fun_prop)

variable {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
include hG

omit [FiniteDimensional ℝ E] in
/-- The metrics of a smooth family depend continuously on the parameter. -/
theorem continuous_stretch_apply (x : M) : Continuous fun l => (G l).toFun x := by
  set k := T.index x
  have h1 : Continuous fun l => (G l).turned k x := continuous_matrix fun a b =>
    continuous_of_contMDiffOn (g := fun l y => (G l).turned k y a b) (hG k a b)
  refine ((continuous_const (y := (T.turn k x).transpose)).matrix_mul (h1.matrix_mul
    (continuous_const (y := T.turn k x)))).congr fun l => ?_
  rw [(G l).turned_mul_turn, ← Matrix.mul_assoc, T.transpose_mul_turn, Matrix.one_mul]

/-- The Levi-Civita connections of a smooth family depend continuously on the parameter. -/
theorem continuous_stretchForm (i : Fin 4) (x : M) : Continuous fun l => stretchForm (G l) i x := by
  set k := T.index x
  refine (continuous_const.matrix_mul (continuous_matrix fun a b => ?_)).matrix_mul continuous_const
  have h1 (l : Λ) (j : Fin 4) : ∑ m, T.turn k x j m • gaugeStretchForm (G l) k m x a b =
      (T.stretch (G l)).leviCivita k j a b x -
        ∑ m, (G l).turned k x j m * T.leviCivita k m a b x := by
    rw [← sum_turn_smul_gaugeStretchForm, Matrix.sum_apply]
    rfl
  have h2 (l : Λ) := T.sum_turn_smul_sum k x (fun m => gaugeStretchForm (G l) k m x a b) i
  simp only [h1] at h2
  have h3 (j : Fin 4) : Continuous fun l => (T.stretch (G l)).leviCivita k j a b x :=
    continuous_of_contMDiffOn (hG.contMDiffOn_leviCivita k j a b)
  have h4 (j m : Fin 4) : Continuous fun l => (G l).turned k x j m :=
    continuous_of_contMDiffOn (g := fun l y => (G l).turned k y j m) (hG k j m)
  exact Continuous.congr (by fun_prop) h2

end Metric

/-- The left side of the equations for another metric, as a function of the matrix, the difference
of the Levi-Civita connections, the curvature, the derivatives of the pair and the pair. -/
private def equationOf (R : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (c : Fin 4 → Fin 4 → ℝ) (D : Fin 4 → PairSpace) (p : PairSpace) : PairSpace :=
  toLp 2 (toLp 2 (Fin.cons 0 fun i => PropertyP.selfDual (PropertyP.rotated R fun i j =>
      c i j + ((D i).fst j - (D j).fst i)) i + spinorSquare p.snd i),
    ∑ i, clifford (EuclideanSpace.single i 1) (∑ j, R i j • (D j).snd - leftPart (B i) * p.snd +
      (∑ j, R i j • p.fst j) • phase Complex.I p.snd))

/-- The left side depends continuously on its parts. -/
private theorem tendsto_equationOf {R : ℕ → Matrix (Fin 4) (Fin 4) ℝ}
    {R₀ : Matrix (Fin 4) (Fin 4) ℝ} {B : ℕ → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {B₀ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} (c : Fin 4 → Fin 4 → ℝ) {D : ℕ → Fin 4 → PairSpace}
    {D₀ : Fin 4 → PairSpace} {p : ℕ → PairSpace} {p₀ : PairSpace} (hR : Tendsto R atTop (𝓝 R₀))
    (hB : ∀ i, Tendsto (fun n => B n i) atTop (𝓝 (B₀ i)))
    (hD : ∀ i, Tendsto (fun n => D n i) atTop (𝓝 (D₀ i))) (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun n => equationOf (R n) (B n) c (D n) (p n)) atTop
      (𝓝 (equationOf R₀ B₀ c D₀ p₀)) := by
  have h0 (j : Fin 4) : Continuous fun q : PairSpace => q.fst j :=
    ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) j : _ →L[ℝ] ℝ).comp (fstL 2 ℝ _ _)).continuous
  have h0' : Continuous fun q : PairSpace => q.snd := (sndL 2 ℝ _ _).continuous
  have h1 (i j : Fin 4) : Tendsto (fun n => R n i j) atTop (𝓝 (R₀ i j)) :=
    ((continuous_id.matrix_elem i j).tendsto R₀).comp hR
  have h2 (i j : Fin 4) := ((h0 j).tendsto (D₀ i)).comp (hD i)
  have h3 (i : Fin 4) := (h0'.tendsto (D₀ i)).comp (hD i)
  have h4 (j : Fin 4) := ((h0 j).tendsto p₀).comp hp
  have h5 := (h0'.tendsto p₀).comp hp
  have h6 (i : Fin 4) := (leftPart.continuous_of_finiteDimensional.tendsto (B₀ i)).comp (hB i)
  have h7 (i : Fin 3) : Tendsto (fun n => spinorSquare (p n).snd i) atTop
      (𝓝 (spinorSquare p₀.snd i)) := by
    have h := (h5.mul_const (Complex.I : ℍ[ℝ])).mul h5.star
    fin_cases i
    · exact ((Quaternion.continuous_imI.tendsto _).comp h).div_const 2
    · exact ((Quaternion.continuous_imJ.tendsto _).comp h).div_const 2
    · exact ((Quaternion.continuous_imK.tendsto _).comp h).div_const 2
  have h8 (i j : Fin 4) : Tendsto (fun n => PropertyP.rotated (R n) (fun i j =>
      c i j + ((D n i).fst j - (D n j).fst i)) i j) atTop (𝓝 (PropertyP.rotated R₀ (fun i j =>
        c i j + ((D₀ i).fst j - (D₀ j).fst i)) i j)) :=
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      ((h1 i a).mul (h1 j b)).smul (tendsto_const_nhds.add ((h2 a b).sub (h2 b a)))
  refine ((prod_continuous_toLp 2 _ _).tendsto _).comp (Tendsto.prodMk_nhds
    (((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2
      (Fin.cases tendsto_const_nhds fun i => ((h8 _ _).add (h8 _ _)).add (h7 i))))
        (tendsto_finsetSum _ fun i _ => ((cliffordSymbol i).continuous.tendsto _).comp ?_))
  exact ((tendsto_finsetSum _ fun j _ => (h1 i j).smul (h3 j)).sub ((h6 i).mul h5)).add
    ((tendsto_finsetSum _ fun j _ => (h1 i j).smul (h4 j)).smul (h5.mul_const _))

namespace SpincBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] {T : MetricFrame I M 4}
  {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The left side of the equations in terms of the derivatives. -/
private theorem theory_equation_eq_equationOf {w : M → PairSpace} (hw : S.pairs.IsSmooth w)
    (G : T.Stretch) (x : M) : S.theory.equation G w x = equationOf (G.toFun x)
      (fun i => stretchForm G i x) (fun i j => S.lineCurvature i j x)
        (fun i => S.pairs.deriv i w x) (w x) := by
  have hd (i : Fin 4) := MetricBundle.deriv_prod (hw.isDiffAt x) i
  have h1 (i : Fin 4) : (S.stretch G).covariant (G.components fun y => (w y).fst)
      (fun y => (w y).snd) i x = ∑ j, G.toFun x i j • S.plus.deriv j (fun y => (w y).snd) x -
        leftPart (stretchForm G i x) * (w x).snd + (∑ j, G.toFun x i j • (w x).fst j) •
          phase Complex.I (w x).snd := by
    rw [covariant, deriv_stretch_plus]
    rfl
  have h2 (i j : Fin 4) := S.curvature_stretch (MetricBundle.isSmooth_prod.1 hw).1 G i j x
  rw [theory_equation, equation, equationOf]
  simp only [hd]
  refine congrArg₂ (fun f q => toLp 2 (toLp 2 (Fin.cons 0 f), q)) (funext fun i => ?_)
    (Finset.sum_congr rfl fun i _ => congrArg _ (h1 i))
  exact congrArg (fun F => PropertyP.selfDual F i + _) (funext fun i => funext fun j => h2 i j)

/-- **Limits of the equations.** -/
theorem tendsto_equation {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {l : ℕ → Λ}
    {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀)) {u : ℕ → M → PairSpace} {v : M → PairSpace}
    (hu : ∀ n, S.pairs.IsSmooth (u n)) (hv : S.pairs.IsSmooth v) {x : M}
    (h : S.pairs.TendstoSmoothlyAt atTop u v x) :
    Tendsto (fun n => S.theory.equation (G (l n)) (u n) x) atTop
      (𝓝 (S.theory.equation (G l₀) v x)) := by
  simp only [theory_equation_eq_equationOf (hu _), theory_equation_eq_equationOf hv]
  exact tendsto_equationOf _ (((continuous_stretch_apply hG x).tendsto l₀).comp hl)
    (fun i => ((continuous_stretchForm hG i x).tendsto l₀).comp hl)
    (fun i => ((PiLp.proj 2 (fun _ : Fin 4 => PairSpace) i : _ →L[ℝ] PairSpace).continuous.tendsto
      _).comp h.gradient.tendsto_apply) h.tendsto_apply

end SpincBundle

end FurtherProofs.MonopoleKnot
