/-
The Seiberg-Witten equations for near metrics as elliptic systems.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Relative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.FamilyCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.GaugeEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SpinorIntegral
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The equations for near metrics

For the metrics of a smooth family the Seiberg-Witten equations, with the gauge fixing for one of
them, are in a gauge a quadratic system of first order.  Its coefficients are smooth in the
parameter and the point together, and for this one metric it is of Dirac type.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_system`: the system.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Derivatives along the frames of a gauge for two metrics. -/
theorem InstantonKnot.MetricFrame.Stretch.frameDeriv_gaugeFrame_relative {n : ℕ}
    {T : InstantonKnot.MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G G' : T.Stretch) (k : T.Index) (i : Fin n) (f : T.piece k → V) (x : T.piece k) :
    frameDeriv ((T.stretch G').gaugeFrame k) i f x =
      ∑ j, (G.relative G').turned k x i j • frameDeriv ((T.stretch G).gaugeFrame k) j f x := by
  have h1 : (T.stretch G').gauge k i (x : M) =
      ∑ j, (G.relative G').turned k x i j • (T.stretch G).gauge k j (x : M) := by
    refine Eq.trans ?_ ((G.relative G').gauge_stretch k i x)
    show ∑ j, T.turn k x i j • ∑ l, G'.toFun x j l • T.frame l x =
      ∑ j, T.turn k x i j • ∑ l, (G.relative G').toFun x j l • ∑ m, G.toFun x l m • T.frame m x
    simp only [← sum_mul_smul, G.relative_toFun_mul]
  refine (congrArg (mfderiv I 𝓘(ℝ, V) f x) h1).trans ((map_sum _ _ _).trans ?_)
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

namespace MonopoleKnot

open InstantonKnot

variable [FiniteDimensional ℝ E] {T : MetricFrame I M 4} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-! ### Fields of linear maps -/

omit [FiniteDimensional ℝ E] in
/-- Functions on the domain of a gauge and the parameters. -/
private theorem contMDiff_piece {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : T.Index}
    {f : Λ × M → V} (hf : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, V) ∞ f (univ ×ˢ T.source k)) :
    ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, V) ∞ fun z : Λ × T.piece k => f (z.1, z.2) :=
  hf.comp_contMDiff (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))
    fun z => ⟨mem_univ _, z.2.2⟩

/-- Derivatives of fields of linear maps along a frame of a gauge. -/
private theorem contMDiff_frameDeriv_clm {k : T.Index}
    {Q : Λ × T.piece k → PairSpace →L[ℝ] PairSpace}
    (hQ : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞ Q) (i : Fin 4) :
    ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞ fun z : Λ × T.piece k =>
      (frameDeriv (T.gaugeFrame k) i (fun y => Q (z.1, y)) z.2 : PairSpace →L[ℝ] PairSpace) :=
  fun z => contMDiffAt_clm_of_apply fun p => by
    refine ((contMDiffOn_mvfderiv_snd isOpen_univ
      (hQ.clm_apply (contMDiff_const (c := p))).contMDiffOn isOpen_univ
        ((T.isLocalFrameOn_gaugeFrame k).contMDiffOn i)
          fun _ _ => mem_univ _).contMDiffAt Filter.univ_mem).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => ?_)
    exact (frameDeriv_clm_apply _ _ (ContinuousLinearMap.apply ℝ PairSpace p)
      ((hQ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) z.2)).symm

/-- A matrix which acts on the forms. -/
private def turnForm (A : Matrix (Fin 4) (Fin 4) ℝ) : PairSpace →L[ℝ] PairSpace :=
  LinearMap.toContinuousLinearMap
    { toFun p := toLp 2 (toLp 2 fun i => ∑ j, A i j * p.fst j, p.snd)
      map_add' p q := ofLp_injective 2 (Prod.ext (PiLp.ext fun i => by
        simp [mul_add, Finset.sum_add_distrib]) rfl)
      map_smul' c p := ofLp_injective 2 (Prod.ext (PiLp.ext fun i => by
        simp [Finset.mul_sum, mul_left_comm]) rfl) }

private theorem turnForm_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (p : PairSpace) :
    turnForm A p = toLp 2 (toLp 2 fun i => ∑ j, A i j * p.fst j, p.snd) := rfl

private theorem turnForm_one : turnForm 1 = .id ℝ PairSpace := by
  refine ContinuousLinearMap.ext fun p => ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  simp [turnForm_apply, Matrix.one_apply]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_turnForm {k : T.Index} {R : Λ × T.piece k → Matrix (Fin 4) (Fin 4) ℝ}
    (hR : ∀ i j, ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ fun z => R z i j) :
    ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞ fun z => turnForm (R z) :=
  fun z => contMDiffAt_clm_of_apply fun p => by
    have h1 : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℝ) ∞
        fun z => toLp 2 fun i => ∑ j, R z i j * p.fst j :=
      (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp (contMDiff_pi_space.2 fun i =>
        contMDiff_finsetSum fun j _ => (hR i j).mul contMDiff_const)
    exact (prodContinuousLinearEquiv 2 ℝ _ _).symm.contDiff.contMDiff.contMDiffAt.comp z
      ((h1 z).prodMk_space (contMDiffAt_const (c := p.snd)))

/-- The function part of the values of the equations. -/
private def functionPart : PairSpace →L[ℝ] PairSpace := LinearMap.toContinuousLinearMap
  { toFun p := toLp 2 (toLp 2 (Fin.cons (p.fst 0) 0), 0)
    map_add' p q := by
      refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (add_zero _).symm)
      refine Fin.cases rfl (fun i => (add_zero _).symm) i
    map_smul' c p := by
      refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (smul_zero _).symm)
      refine Fin.cases rfl (fun i => (smul_zero c).symm) i }

private theorem functionPart_apply (p : PairSpace) :
    functionPart p = toLp 2 (toLp 2 (Fin.cons (p.fst 0) 0), 0) := rfl

namespace SpincBundle

/-! ### The equations -/

variable (S : SpincBundle T)

/-- The gauges of the values do not depend on the metric. -/
private theorem targets_turn_stretch (G : T.Stretch) (k : T.Index) (x : M) (p : PairSpace) :
    (S.stretch G).targets.turn k x p = S.targets.turn k x p := rfl

/-- The gauges of the pairs do not depend on the metric. -/
theorem pairs_turn_stretch (G : T.Stretch) (k : T.Index) (x : M) (p : PairSpace) :
    (S.stretch G).pairs.turn k x p = S.pairs.turn k x p := rfl

/-- The function part in a gauge. -/
private theorem turn_functionPart (k : T.Index) (x : M) (p : PairSpace) :
    S.targets.turn k x (functionPart p) = functionPart (S.targets.turn k x p) := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (map_zero (S.minus.turn k x)))
  have h1 (p : PairSpace) (i : Fin 4) : (S.targets.turn k x p).fst i =
      ∑ j, PropertyP.valueTurn (T.turn k x) i j * p.fst j := rfl
  refine (h1 _ i).trans ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · show _ = (S.targets.turn k x p).fst 0
    rw [h1]
    simp [functionPart_apply, PropertyP.valueTurn, Fin.sum_univ_succ]
  · show _ = (0 : ℝ)
    simp [functionPart_apply, PropertyP.valueTurn, Fin.sum_univ_succ]

/-- A pair in the frames of a gauge for two metrics. -/
private theorem read_stretchPair (G G' : T.Stretch) (k : T.Index) (v : M → PairSpace) (x : M) :
    S.pairs.read k (stretchPair G' v) x =
      turnForm ((G.relative G').turned k x) (S.pairs.read k (stretchPair G v) x) := by
  have h := ((MetricBundle.trivial T ℝ).stretch G).read_components (G.relative G') k
    (G.components fun y => (v y).fst) x
  rw [G.relative_components] at h
  exact ofLp_injective 2 (Prod.ext (PiLp.ext h) rfl)

variable {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)

include hG in
/-- The connections on the pairs for the metrics of a smooth family. -/
private theorem isFamily_pairs : MetricBundle.IsFamily fun l => (S.stretch (G l)).pairs :=
  (MetricBundle.IsFamily.trivial.forms hG).prod (S.contMDiffOn_gaugeForm_stretch hG)

variable [BoundarylessManifold I M]

include hG in
/-- The equations for the pair zero. -/
private theorem contMDiff_equation_zero (k : T.Index) :
    ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞ fun z : Λ × T.piece k =>
      S.targets.turn k z.2 ((S.stretch (G z.1)).equation 0 z.2) := by
  have h1 (i j : Fin 4) : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ fun z : Λ × T.piece k =>
      -LinearMap.trace ℝ ℍ[ℝ] (((S.stretch (G z.1)).plus.gaugeCurvature k i j z.2 :
        ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ phase Complex.I) / 4 / 2 := by
    let L : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →ₗ[ℝ] ℝ := LinearMap.trace ℝ ℍ[ℝ] ∘ₗ
      (LinearMap.lcomp ℝ ℍ[ℝ] (phase Complex.I)) ∘ₗ ContinuousLinearMap.coeLM ℝ
    have hB : MetricBundle.IsFamily fun l => (S.stretch (G l)).plus :=
      S.contMDiffOn_gaugeForm_stretch hG
    exact ((L.toContinuousLinearMap.contMDiff.comp (contMDiff_piece (k := k)
      (f := fun z : Λ × M => (S.stretch (G z.1)).plus.gaugeCurvature k i j z.2) fun z hz =>
        (hB.contMDiffAt_gaugeCurvature hG hz.2 i j).contMDiffWithinAt)).neg.div_const 4).div_const 2
  have h2 : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℝ) ∞
      fun z : Λ × T.piece k => ∑ i, valueSymbol ℝ i (toLp 2 fun j =>
        -LinearMap.trace ℝ ℍ[ℝ] (((S.stretch (G z.1)).plus.gaugeCurvature k i j z.2 :
          ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ phase Complex.I) / 4 / 2) :=
    contMDiff_finsetSum fun i _ => (valueSymbol ℝ i).contMDiff.comp
      ((PiLp.contDiff_toLp (n := ∞)).contMDiff.comp (contMDiff_pi_space.2 fun j => h1 i j))
  have h3 : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞ fun z : Λ × T.piece k =>
      (toLp 2 (∑ i, valueSymbol ℝ i (toLp 2 fun j =>
        -LinearMap.trace ℝ ℍ[ℝ] (((S.stretch (G z.1)).plus.gaugeCurvature k i j z.2 :
          ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ phase Complex.I) / 4 / 2), 0) : PairSpace) :=
    (prodContinuousLinearEquiv 2 ℝ _ _).symm.contDiff.contMDiff.comp
      (h2.prodMk_space (contMDiff_const (c := (0 : ℍ[ℝ]))))
  refine h3.congr fun z => ?_
  rw [← S.targets_turn_stretch (G z.1)]
  exact turn_equation_zero (S := S.stretch (G z.1)) (k := k) z.2.2

/-- The principal part for another metric. -/
private theorem sum_principal (γ D C : Fin 4 → PairSpace →L[ℝ] PairSpace)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (Q : PairSpace →L[ℝ] PairSpace) (w : PairSpace)
    (u : Fin 4 → PairSpace) : ∑ i, (∑ a, R a i • (γ a ∘L Q)) (u i) +
        (∑ a, γ a ∘L (∑ i, R a i • D i + C a ∘L Q)) w =
      ∑ a, γ a (∑ i, R a i • (D i w + Q (u i))) + ∑ a, γ a (C a (Q w)) := by
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, add_apply, map_add, map_sum,
    map_smul, smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  abel

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The pair zero in the frames of another metric. -/
private theorem stretchPair_zero (G : T.Stretch) : stretchPair G 0 = 0 := by
  funext x
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  show ∑ j, G.toFun x i j * (0 : ℝ) = 0
  simp

set_option maxSynthPendingDepth 3 in
include hG in
/-- **The equations in a gauge are an elliptic system**: the gauge fixing for the same metric. -/
private theorem exists_system_fixing (l₀ : Λ) (k : T.Index) :
    ∃ (A : Λ → Fin 4 → T.piece k → PairSpace →L[ℝ] PairSpace)
      (Z : Λ → T.piece k → PairSpace →L[ℝ] PairSpace)
      (q : Λ → T.piece k → PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace)
      (s : Λ → T.piece k → PairSpace),
      (∀ i, ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞
        fun z : Λ × T.piece k => A z.1 i z.2) ∧
      ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞
        (fun z : Λ × T.piece k => Z z.1 z.2) ∧
      ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace) ∞
        (fun z : Λ × T.piece k => q z.1 z.2) ∧
      ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞ (fun z : Λ × T.piece k => s z.1 z.2) ∧
      (∀ i x, A l₀ i x = pairSymbol i) ∧
      (∀ l x p p', p.snd = 0 → p'.snd = 0 → q l x p p' = 0) ∧
      ∀ l v, S.pairs.IsSmooth v → ∀ x : T.piece k,
        let w := fun y : T.piece k => S.pairs.read k (stretchPair (G l₀) v) y
        ∑ i, A l i x (frameDeriv ((T.stretch (G l₀)).gaugeFrame k) i w x) + Z l x (w x) +
            q l x (w x) (w x) + s l x =
          S.targets.read k (fun y => S.theory.equation (G l) v y + S.theory.fixing (G l) 0 v y)
            x := by
  have hR (i j : Fin 4) := contMDiff_piece (hG.relative (G l₀) k i j)
  have hQ := contMDiff_turnForm hR
  have hD (i : Fin 4) := contMDiff_frameDeriv_clm (T := T.stretch (G l₀)) (k := k) hQ i
  have hC (i : Fin 4) := contMDiff_piece (k := k)
    (f := fun z : Λ × M => (S.stretch (G z.1)).pairs.gaugeForm k i z.2)
      fun z hz => ((S.isFamily_pairs hG).contMDiffAt_gaugeForm hz.2 i).contMDiffWithinAt
  let B : PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ((1 / 2 : ℝ) • pairProduct))
  let R (l : Λ) (x : T.piece k) := ((G l₀).relative (G l)).turned k x
  let D (i : Fin 4) (l : Λ) (x : T.piece k) : PairSpace →L[ℝ] PairSpace :=
    frameDeriv ((T.stretch (G l₀)).gaugeFrame k) i (fun y => turnForm (R l y)) x
  refine ⟨fun l i x => ∑ a, R l x a i • (pairSymbol a ∘L turnForm (R l x)),
    fun l x => ∑ a, pairSymbol a ∘L (∑ i, R l x a i • D i l x +
      (S.stretch (G l)).pairs.gaugeForm k a x ∘L turnForm (R l x)),
    fun l x => B.bilinearComp (turnForm (R l x)) (turnForm (R l x)),
    fun l x => S.targets.turn k x ((S.stretch (G l)).equation 0 x), fun i => ?_, ?_, ?_,
    S.contMDiff_equation_zero hG k, fun i x => ?_, fun l x p p' hp hp' => ?_, fun l v hv x => ?_⟩
  · exact contMDiff_finsetSum fun a _ => (hR a i).smul (contMDiff_const.clm_comp hQ)
  · exact contMDiff_finsetSum fun a _ => contMDiff_const.clm_comp ((contMDiff_finsetSum fun i _ =>
      (hR a i).smul (hD i)).add ((hC a).clm_comp hQ))
  · exact fun z => contMDiffAt_clm_of_apply fun p =>
      (((B.contMDiff.comp (hQ.clm_apply (contMDiff_const (c := p)))).clm_comp hQ) z)
  · have h : R l₀ x = 1 := by
      show T.turn k x * ((G l₀).relative (G l₀)).toFun x * (T.turn k x)ᵀ = 1
      rw [(G l₀).relative_toFun_eq_one (G l₀) rfl, mul_one, T.turn_mul_transpose]
    simp only [h, turnForm_one, ContinuousLinearMap.comp_id, Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · show (1 / 2 : ℝ) • pairProduct (turnForm (R l x) p) (turnForm (R l x) p') = 0
    simp [pairProduct_apply, turnForm_apply, hp, hp']
  · intro w
    have h1 := turn_equation_add_fixing (S := S.stretch (G l)) (k := k) (x := x)
      ((S.isSmooth_stretchPair (G l) hv).isDiffAt x)
    have hw : MDifferentiableAt I 𝓘(ℝ, PairSpace) w x :=
      ((S.isSmooth_stretchPair (G l₀) hv k).comp_contMDiff contMDiff_subtype_val
        fun y => y.2).mdifferentiable (by simp) x
    have h2 (a : Fin 4) : frameDeriv ((T.stretch (G l)).gaugeFrame k) a
        (fun y : T.piece k => S.pairs.read k (stretchPair (G l) v) y) x = ∑ i, R l x a i •
          (D i l x (w x) + turnForm (R l x)
            (frameDeriv ((T.stretch (G l₀)).gaugeFrame k) i w x)) := by
      rw [(G l₀).frameDeriv_gaugeFrame_relative (G l)]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      simp only [S.read_stretchPair (G l₀) (G l)]
      exact frameDeriv_fun_bilin _ _ (.id ℝ (PairSpace →L[ℝ] PairSpace))
        ((hQ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) x) hw
    have h3 : S.targets.read k (fun y => S.theory.equation (G l) v y +
        S.theory.fixing (G l) 0 v y) x = S.targets.turn k x ((S.stretch (G l)).equation
          (stretchPair (G l) v) x + fixing (T.stretch (G l)) 0 (stretchPair (G l) v) x) :=
      congrArg (fun u => S.targets.turn k x ((S.stretch (G l)).equation (stretchPair (G l) v) x +
        fixing (T.stretch (G l)) u (stretchPair (G l) v) x)) (stretchPair_zero (G l))
    have h4 (y : T.piece k) : (S.stretch (G l)).pairs.read k (stretchPair (G l) v) y =
      S.pairs.read k (stretchPair (G l) v) y := S.pairs_turn_stretch (G l) k y _
    rw [sum_principal, h3, ← S.targets_turn_stretch (G l)]
    have h5 := (h4 x).trans (S.read_stretchPair (G l₀) (G l) k v x)
    refine Eq.trans (congrArg (· + _) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)) h1.symm
    · exact Finset.sum_congr rfl fun a _ => congrArg (pairSymbol a) ((h2 a).symm.trans
        (congrArg (fun f => frameDeriv ((T.stretch (G l)).gaugeFrame k) a f x) (funext h4).symm))
    · exact Finset.sum_congr rfl fun a _ => congrArg (fun p => pairSymbol a
        ((S.stretch (G l)).pairs.gaugeForm k a x p)) h5.symm
    · exact congrArg (fun p => (1 / 2 : ℝ) • pairProduct p p) h5.symm

omit [BoundarylessManifold I M] in
/-- The function part of the equations and of the gauge fixing. -/
private theorem functionPart_equation (G G' : T.Stretch) (v : M → PairSpace)
    (x : M) : functionPart (S.theory.equation G v x) = 0 ∧
      functionPart (S.theory.fixing G' 0 v x) = S.theory.fixing G' 0 v x :=
  ⟨ofLp_injective 2 (Prod.ext (PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i) rfl), rfl⟩

set_option maxSynthPendingDepth 3 in
include hG in
/-- **The equations in a gauge are an elliptic system.**  The gauge fixing is that for one metric of
the family, and every term of second order contains a spinor. -/
theorem exists_system (l₀ : Λ) (k : T.Index) :
    ∃ (A : Λ → Fin 4 → T.piece k → PairSpace →L[ℝ] PairSpace)
      (Z : Λ → T.piece k → PairSpace →L[ℝ] PairSpace)
      (q : Λ → T.piece k → PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace)
      (s : Λ → T.piece k → PairSpace),
      (∀ i, ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞
        fun z : Λ × T.piece k => A z.1 i z.2) ∧
      ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞
        (fun z : Λ × T.piece k => Z z.1 z.2) ∧
      ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace) ∞
        (fun z : Λ × T.piece k => q z.1 z.2) ∧
      ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞ (fun z : Λ × T.piece k => s z.1 z.2) ∧
      (∀ i x, A l₀ i x = pairSymbol i) ∧
      (∀ l x p p', p.snd = 0 → p'.snd = 0 → q l x p p' = 0) ∧
      ∀ l v, S.pairs.IsSmooth v → ∀ x : T.piece k,
        let w := fun y : T.piece k => S.pairs.read k (stretchPair (G l₀) v) y
        ∑ i, A l i x (frameDeriv ((T.stretch (G l₀)).gaugeFrame k) i w x) + Z l x (w x) +
            q l x (w x) (w x) + s l x =
          S.targets.read k (fun y => S.theory.equation (G l) v y + S.theory.fixing (G l₀) 0 v y)
            x := by
  obtain ⟨A, Z, q, s, hA, hZ, hq, hs, hA0, hq0, h⟩ := S.exists_system_fixing hG l₀ k
  set P := functionPart with hP
  let P' : PairSpace →L[ℝ] PairSpace := .id ℝ PairSpace - P
  have h0 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Λ × T.piece k → W}
      (hf : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, W) ∞ f) :
      ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, W) ∞ fun z : Λ × T.piece k => f (l₀, z.2) :=
    hf.comp (contMDiff_const.prodMk contMDiff_snd)
  refine ⟨fun l i x => P' ∘L A l i x + P ∘L A l₀ i x, fun l x => P' ∘L Z l x + P ∘L Z l₀ x,
    fun l x => .compL ℝ PairSpace PairSpace PairSpace P' ∘L q l x +
      .compL ℝ PairSpace PairSpace PairSpace P ∘L q l₀ x, fun l x => P' (s l x) + P (s l₀ x),
    fun i => (contMDiff_const.clm_comp (hA i)).add (contMDiff_const.clm_comp (h0 (hA i))),
    (contMDiff_const.clm_comp hZ).add (contMDiff_const.clm_comp (h0 hZ)),
    (contMDiff_const.clm_comp hq).add (contMDiff_const.clm_comp (h0 hq)),
    (P'.contMDiff.comp hs).add (P.contMDiff.comp (h0 hs)), fun i x => ?_, fun l x p p' hp hp' => ?_,
    fun l v hv x => ?_⟩
  · show P' ∘L A l₀ i x + P ∘L A l₀ i x = pairSymbol i
    rw [hA0]
    exact ContinuousLinearMap.ext fun p => sub_add_cancel (pairSymbol i p) (P (pairSymbol i p))
  · show P' (q l x p p') + P (q l₀ x p p') = 0
    rw [hq0 l x p p' hp hp', hq0 l₀ x p p' hp hp', map_zero, map_zero, add_zero]
  · intro w
    have h1 (l : Λ) : P (S.targets.read k (fun y => S.theory.equation (G l) v y +
        S.theory.fixing (G l) 0 v y) x) = S.targets.turn k x (S.theory.fixing (G l) 0 v x) := by
      have h2 := functionPart_equation S (G l) (G l) v x
      refine (S.turn_functionPart k x _).symm.trans (congrArg _ ?_)
      rw [map_add, h2.1, h2.2, zero_add]
    have h2 : ∑ i, (P' ∘L A l i x + P ∘L A l₀ i x)
          (frameDeriv ((T.stretch (G l₀)).gaugeFrame k) i w x) + (P' ∘L Z l x + P ∘L Z l₀ x) (w x) +
        (ContinuousLinearMap.compL ℝ PairSpace PairSpace PairSpace P' ∘L q l x +
          ContinuousLinearMap.compL ℝ PairSpace PairSpace PairSpace P ∘L q l₀ x) (w x) (w x) +
        (P' (s l x) + P (s l₀ x)) =
      P' (S.targets.read k (fun y => S.theory.equation (G l) v y + S.theory.fixing (G l) 0 v y) x) +
      P (S.targets.read k (fun y => S.theory.equation (G l₀) v y +
        S.theory.fixing (G l₀) 0 v y) x) := by
      rw [← h l v hv x, ← h l₀ v hv x]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        map_add, map_sum, Finset.sum_add_distrib, w]
      abel
    refine h2.trans ?_
    have h3 (p : PairSpace) : P' p = p - P p := rfl
    rw [h3, h1, h1]
    have h4 (f g : M → PairSpace) : S.targets.read k (fun y => f y + g y) x =
      S.targets.turn k x (f x) + S.targets.turn k x (g x) := map_add _ _ _
    rw [h4, h4]
    abel

end SpincBundle

end MonopoleKnot

end FurtherProofs
