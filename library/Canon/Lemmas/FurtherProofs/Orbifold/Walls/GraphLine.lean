/-
Lines of times on a cylinder which begin at the graph of a function.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.GraphNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Gradients

/-!
# Cylinders along graphs

A cylinder is also a cylinder for the times which begin at the graph of a function and have another
speed, if the metric is changed in the directions of the slice and of the time.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isIdentification_graphLine`: the identification.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.InstantonKnot (cylinderFrame sum_smul_cylinderFrame)
open FurtherProofs.InstantonKnot.Join (graphLine)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {G : T.cylinder.Stretch} {h : C(N, ℝ)}
  (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {ε : ℝ} (hε : 0 < ε)
  (hG : ∀ p, G.toFun p = 1 +
    Matrix.vecMulVec (Fin.cons (ε - 1) fun i => frameDeriv T.frame i h p.2) (Pi.single 0 1))

include hG in
/-- The frames and the connections are changed by multiples of those in the direction of the
time. -/
private theorem sum_toFun_smul {X : Type*} [AddCommGroup X] [Module ℝ X] (p : ℝ × N)
    (v : Fin (n + 1) → X) (i : Fin (n + 1)) : ∑ l, G.toFun (graphLine h hε p) i l • v l =
      v i + (Fin.cons (ε - 1) fun i => frameDeriv T.frame i h p.2 : Fin (n + 1) → ℝ) i • v 0 := by
  rw [hG]
  simp [Matrix.one_apply, Matrix.vecMulVec_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply,
    graphLine]

include hh hG

private theorem MetricFrame.isIdentification_graphLine : T.cylinder.IsIdentification
    (T.cylinder.stretch G) (graphLine h hε).toOpenPartialHomeomorph where
  contMDiffOn := ContMDiff.contMDiffOn
    (((hh.comp contMDiff_snd).add (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd)
  contMDiffOn_symm := ContMDiff.contMDiffOn
    (((contMDiff_fst.sub (hh.comp contMDiff_snd)).div₀ contMDiff_const fun _ => hε.ne').prodMk
      contMDiff_snd)
  mfderiv_frame i p _ := by
    let L : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) h p.2
    have h1 := (((((hh.mdifferentiable (by simp)) p.2).hasMFDerivAt.comp p (hasMFDerivAt_snd p)).add
      ((hasMFDerivAt_fst p).const_smul ε)).prodMk (hasMFDerivAt_snd p)).mfderiv
    refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L (cylinderFrame T.frame i p)) h1).trans ?_
    refine Eq.trans ?_ (sum_toFun_smul hε hG p
      (fun l => (cylinderFrame T.frame l (graphLine h hε p) : ℝ × E)) i).symm
    refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
    · show L 0 + ε * 1 = 1 + (ε - 1) * 1
      rw [map_zero]
      ring
    · show (0 : E) = 0 + (ε - 1) • (0 : E)
      simp
    · show L (T.frame i p.2) + ε * 0 = 0 + L (T.frame i p.2) * 1
      ring
    · let v : E := T.frame i p.2
      show v = v + L v • (0 : E)
      rw [smul_zero, add_zero]

/-- **Bundles** over a cylinder which begins at the graph of a function. -/
theorem MetricBundle.isIdentification_graphLine {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    F.cylinder.IsIdentification (F.cylinder.stretch G)
      (graphLine h hε).toOpenPartialHomeomorph := by
  refine isIdentification_of_gauge (MetricFrame.isIdentification_graphLine hh hε hG) id
    (fun _ _ _ hk => hk) (fun _ _ _ => rfl) fun k i p _ => ?_
  refine (sum_toFun_smul hε hG p (fun l => F.cylinder.form k l (graphLine h hε p)) i).trans ?_
  have h1 : F.cylinder.form k 0 (graphLine h hε p) = 0 := rfl
  rw [h1, smul_zero, add_zero]
  exact Fin.cases rfl (fun _ => rfl) i

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I N] {n : ℕ} {T : MetricFrame I N n}

/-- **The metric** for which the times begin at the graph of `h` and have the speed `ε`, where the
function `φ` is one. -/
theorem MetricFrame.exists_stretch_graph (T : MetricFrame I N n) {φ : ℝ × N → ℝ}
    (hφ : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) φ) (hφ0 : ∀ p, 0 ≤ φ p) (hφ1 : ∀ p, φ p ≤ 1) {h : N → ℝ}
    (hh : IsSmoothFunction I h) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : T.cylinder.Stretch, ∀ p, G.toFun p = 1 + φ p •
      Matrix.vecMulVec (Fin.cons (ε - 1) fun i => T.frameDeriv i h p.2) (Pi.single 0 1) := by
  have hf : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × N => (ε - 1) * p.1 + h p.2 :=
    (contMDiff_const.mul contMDiff_fst).add (hh.comp contMDiff_snd)
  have hg : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × N => p.1 := contMDiff_fst
  have h1 (p : ℝ × N) : (fun i => T.cylinder.frameDeriv i
      (fun p : ℝ × N => (ε - 1) * p.1 + h p.2) p) =
        Fin.cons (ε - 1) fun i => T.frameDeriv i h p.2 := funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine (T.frameDeriv_cylinder_zero (hf.isDiffFunctionAt p)).trans ?_
      simp
    · have h1 : IsSmoothFunction I fun _ : N => (ε - 1) * p.1 := contMDiff_const
      refine (T.frameDeriv_cylinder_succ i (hf.isDiffFunctionAt p)).trans
        ((T.frameDeriv_fun_add i (h1.isDiffFunctionAt _) (hh.isDiffFunctionAt _)).trans ?_)
      rw [frameDeriv_fun_const, zero_add, Fin.cons_succ]
  have h2 (p : ℝ × N) : (fun i => T.cylinder.frameDeriv i (fun p : ℝ × N => p.1) p) =
      Pi.single 0 1 := funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine (T.frameDeriv_cylinder_zero (hg.isDiffFunctionAt p)).trans ?_
      simp
    · exact (T.frameDeriv_cylinder_succ i (hg.isDiffFunctionAt p)).trans
        (T.frameDeriv_fun_const i p.1 p.2)
  obtain ⟨G, hG⟩ := T.cylinder.exists_stretch_gradients hφ hf hg fun p => by
    have h3 := congrArg₂ dotProduct (h1 p) (h2 p)
    rw [dotProduct_single_one, Fin.cons_zero] at h3
    refine lt_of_lt_of_eq ?_ (congrArg (fun c => 1 + φ p * c) h3.symm)
    rcases (hφ1 p).eq_or_lt with h4 | h4
    · rw [h4]
      linarith
    · linarith [mul_nonneg (hφ0 p) hε.le, mul_sub (φ p) ε 1]
  exact ⟨G, fun p => by rw [hG, h1, h2]⟩

/-- **A cylinder which begins at the graph of a function** and has another speed, for a changed
metric. -/
theorem MetricBundle.isIdentification_graphLine {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) {G : T.cylinder.Stretch}
    {h : C(N, ℝ)} (hh : IsSmoothFunction I h) {ε : ℝ} (hε : 0 < ε)
    (hG : ∀ p, G.toFun p = 1 + Matrix.vecMulVec (Fin.cons (ε - 1) fun i => T.frameDeriv i h p.2)
      (Pi.single 0 1)) :
    F.cylinder.IsIdentification (F.cylinder.stretch G)
      (graphLine h hε).toOpenPartialHomeomorph := by
  let g : C(Cover I N, ℝ) := h.comp ⟨proj, continuous_proj⟩
  have h1 := InstantonKnot.MetricBundle.isIdentification_graphLine (G := G.cover) (h := g) hh hε
    (fun p => ?_) F.cover
  · exact fun p _ => ⟨_, .of_cover ⟨h1.contMDiffOn, h1.contMDiffOn_symm, mem_univ _,
      Prod.ext (congrArg (fun x => h x + ε * p.1) (proj_lift p.2)) rfl, fun _ => mem_univ _,
        fun _ => rfl, fun _ => Iff.rfl⟩ h1⟩
  · refine (hG (p.1, proj p.2)).trans ?_
    simp only [← (hh.isDiffFunctionAt _).frameDeriv_proj]
    rfl

end FurtherProofs.Orbifold
