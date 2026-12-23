/-
The linearised monopole equations near a pair on a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderOperator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Linearisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.NeckDerivative
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The linearised equations near a pair

Near a centre of a family the linearised problem in the directions of the pairs, an operator from
sections of class `L²_1` to square-integrable ones, depends continuously on the parameter and on
the variation, which is a section of class `L²_2`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCentre.exists_continuousOn_termDeriv`: the
  derivatives of the perturbations.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_continuous_isEquationDeriv`: the linearised
  unperturbed equations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCentre.exists_linearization_eq`: the
  linearised problem at a centre.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCentre.eventually_norm_sub_le`: the linearised
  problems near a centre are near that at the centre.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {F : MetricBundle T V} {F' : MetricBundle T W} {K : Set M} {C : ℝ≥0}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ W] in
/-- The product of sections of class `L²_1` is square-integrable. -/
private theorem exists_product (hC : F.IsEmbedded C) (B : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    ∃ p : F.jets →L[ℝ] F.jets →L[ℝ] Lp W 2 T.volume, ∀ (J K : F.jets) w k, F.IsJet J.1 w →
      F.IsJet K.1 k → p J K =ᵐ[T.volume] fun x => B (w x) (k x) := by
  have := SeibergWitten.holderTriple_four
  refine ⟨(B.toContinuousBilinearMap.holderL T.volume 4 4 2).bilinearComp hC.value hC.value,
    fun J K w k hJ hK => ?_⟩
  have h1 : F.jetValue J =ᵐ[T.volume] w := hJ.fst_ae_eq
  have h2 : F.jetValue K =ᵐ[T.volume] k := hK.fst_ae_eq
  filter_upwards [B.toContinuousBilinearMap.coeFn_holder (r := 2) (hC.value J) (hC.value K),
    hC.coeFn_value J, hC.coeFn_value K, h1, h2] with x h3 h4 h5 h6 h7
  rw [← h6, ← h7, ← h4, ← h5]
  exact h3

omit P in
private theorem continuous_operator {P X Y Y' Z : Type*} [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : P → Y →L[ℝ] Z} (ha : Continuous a) {b : P → Y' →L[ℝ] Z} (hb : Continuous b)
    {c : P → X →L[ℝ] X} (hc : Continuous c) (D₀ : X →L[ℝ] Z) (i : X →L[ℝ] Y) (j : X →L[ℝ] Y')
    (q : X →L[ℝ] X →L[ℝ] Z) : Continuous fun y : P × X =>
      D₀ + (a y.1 ∘L i + b y.1 ∘L j) + q (y.2 + c y.1 y.2) ∘L (.id ℝ X + c y.1) := by
  fun_prop

private theorem coeFn_sum {α V : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup V] (a : Lp V 2 μ) {b c d : Lp V 2 μ} {f g h : α → V} (hb : b =ᵐ[μ] f)
    (hc : c =ᵐ[μ] g) (hd : d =ᵐ[μ] h) :
    (a + (b + c) + d : Lp V 2 μ) =ᵐ[μ] fun x => a x + (f x + g x) + h x := by
  filter_upwards [hb, hc, hd, Lp.coeFn_add (a + (b + c)) d, Lp.coeFn_add a (b + c),
    Lp.coeFn_add b c] with x h1 h2 h3 h4 h5 h6
  rw [h4, Pi.add_apply, h5, Pi.add_apply, h6, Pi.add_apply, h1, h2, h3]

/-- **Operators of order one with a product** are continuous in the parameter and in one factor. -/
private theorem exists_continuous_add_product (hC : F.IsEmbedded C) (B : V →ₗ[ℝ] V →ₗ[ℝ] W)
    {A : P → M → V →L[ℝ] W} (hA : F.IsFieldFamily F' K A)
    {Z : P → M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (hZ : F.forms.IsFieldFamily F' K Z)
    {N : P → M → V →L[ℝ] V} (hN : F.IsFieldFamily F K N) (D₀ : F.jets →L[ℝ] Lp W 2 T.volume) :
    ∃ D : P × F.jets → F.jets →L[ℝ] Lp W 2 T.volume, Continuous D ∧
      ∀ p (J K : F.jets) w k, F.IsJet J.1 w → F.IsJet K.1 k → D (p, J) K =ᵐ[T.volume] fun x =>
        D₀ K x + (A p x (k x) + Z p x (F.gradient k x)) +
          B (w x + N p x (w x)) (k x + N p x (k x)) := by
  obtain ⟨q, hq⟩ := exists_product hC B
  refine ⟨_, continuous_operator hA.contDiff_lpMap.continuous hZ.contDiff_lpMap.continuous
    hN.contDiff_jetMap.continuous D₀ F.jetValue F.jetGradient q, fun p J K w k hJ hK => ?_⟩
  have h4 : F.jetValue K =ᵐ[T.volume] k := hK.fst_ae_eq
  have h5 : F.jetGradient K =ᵐ[T.volume] F.gradient k := hK.snd_ae_eq
  refine coeFn_sum (D₀ K) ((hA.coeFn_lpMap p _).trans (h4.mono fun x hx => congrArg (A p x) hx))
    ((hZ.coeFn_lpMap p _).trans (h5.mono fun x hx => congrArg (Z p x) hx))
    (hq (J + hN.jetMap p J) (K + hN.jetMap p K) _ _
      (hJ.add (hN.isJet_jetMap hJ p)) (hK.add (hN.isJet_jetMap hK p)))

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot
open PropertyP (IsSobolevPiece)

/-- The derivative of a sum with coefficients at almost every point. -/
private theorem ae_hasDerivAt_sum {α ι V : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ι → Lp V 2 μ} {f : ι → ℝ → α → V}
    (h : ∀ i, ∀ᵐ x ∂μ, HasDerivAt (fun s => f i s x) (g i x) 0) (a : α → V) (c : ι → ℝ) :
    ∀ᵐ x ∂μ, HasDerivAt (fun s => a x + ∑ i, c i • f i s x) ((∑ i, c i • g i : Lp V 2 μ) x) 0 := by
  filter_upwards [ae_all_iff.2 h, Lp.coeFn_fun_finsetSum Finset.univ fun i => c i • g i,
    ae_all_iff.2 fun i => Lp.coeFn_smul (c i) (g i)] with x h1 h2 h3
  refine ((HasDerivAt.fun_sum fun i _ => (h1 i).const_smul (c i)).const_add _).congr_deriv
    (Eq.trans ?_ h2.symm)
  exact Finset.sum_congr rfl fun i _ => (h3 i).symm

/-- A sum of operators with coefficients, on square-integrable functions and on sections of class
`L²_1`. -/
private theorem exists_sum_apply {ι X Y Y' : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X'] {i : X' →L[ℝ] X}
    {j : Y' →L[ℝ] Y} {B : ι → X →L[ℝ] Y} (h : ∀ m, ∃ β : X' →L[ℝ] Y', ∀ K, j (β K) = B m (i K))
    (c : ι → ℝ) : ∃ β : X' →L[ℝ] Y', ∀ K, j (β K) = (∑ m, c m • B m) (i K) := by
  choose β hβ using h
  refine ⟨∑ m, c m • β m, fun K => ?_⟩
  simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul, hβ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {P : S.Family Λ}
  {u : M → PairSpace}

namespace Family

/-- **The derivatives of the perturbations** near a centre are continuous in the parameter and the
variation. -/
theorem IsCentre.exists_continuousOn_termDeriv (hu : P.IsCentre u) :
    ∃ B : Λ × S.pairs.secondJets → Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume,
      ContinuousOn B {y | ∃ w, S.pairs.IsSecondJet y.2.1 w} ∧
      ∀ l (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w →
        (∃ β : S.pairs.jets →L[ℝ] S.targets.jets,
          ∀ K, S.targets.jetValue (β K) = B (l, J) (S.pairs.jetValue K)) ∧
        ∀ (K : S.pairs.jets) k, HasCompactSupport k → S.pairs.IsJet K.1 k →
          ∀ᵐ x ∂T.volume, HasDerivAt (fun s : ℝ => P.term l (u + w + s • k) x)
            (B (l, J) (S.pairs.jetValue K) x) 0 := by
  by_contra hG
  obtain ⟨v, hv, hvm, J₀, hJ₀⟩ := hu.exists_isConstantFarOut
  choose B hB hB' using fun m => (P.neckTerm m).exists_continuousOn_operator hv (hvm m)
  refine hG ⟨fun y => ∑ m, P.coefficient m y.1 • B m (J₀ + y.2), ?_, fun l J w hJ =>
    ⟨exists_sum_apply (fun m => (hB' m _ _ (hJ₀.add hJ)).1) _, fun K k hk hK => ?_⟩⟩
  · refine continuousOn_finsetSum _ fun m _ => ?_
    exact ((P.contDiff_coefficient m).continuous.comp continuous_fst).continuousOn.smul
      ((hB m).comp (continuous_const.add continuous_snd).continuousOn
        fun y ⟨w, hw⟩ => ⟨_, hJ₀.add hw⟩)
  · have h1 : v + (fun x => u x - v x + w x) = u + w :=
      funext fun x => (add_assoc _ _ _).symm.trans (congrArg (· + w x) (add_sub_cancel _ _))
    have h2 (m : P.Index) := (hB' m (J₀ + J) _ (hJ₀.add hJ)).2 K k hk hK
    rw [h1] at h2
    have h3 := ae_hasDerivAt_sum h2 (P.form l) fun m => P.coefficient m l
    rw [_root_.sum_apply]
    exact h3

end Family

section Metrics

variable {C : ℝ≥0} {G : Λ → T.Stretch} {K : Set M} {w k : M → PairSpace}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
/-- The linearised equations at a sum. -/
private theorem linearisation_add (G : T.Stretch) (u w k : M → PairSpace) (x : M) :
    (S.stretch G).linearisation (stretchPair G (u + w)) (stretchPair G k) x =
      (S.stretch G).linearisation (stretchPair G u) (stretchPair G k) x +
        pairProduct (stretchPair G w x) (stretchPair G k x) := by
  have h := congrFun (stretchPair_add G u w) x
  rw [linearisation, linearisation, add_assoc]
  refine congrArg _ ((congrArg (fun p => pairProduct p (stretchPair G k x)) h).trans ?_)
  rw [map_add, LinearMap.add_apply]

variable [FiniteDimensional ℝ Λ]

/-- **The linearised equations near a pair** are continuous in the metric and the variation. -/
theorem exists_continuous_isEquationDeriv (hC : IsSobolevPiece I T.frame univ C)
    (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1)
    (hu : S.theory.IsField u) :
    ∃ D : Λ × S.pairs.jets → S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume, Continuous D ∧
      ∀ l (J : S.pairs.jets) w, S.pairs.IsJet J.1 w →
        S.IsEquationDeriv (G l) (u + w) (D (l, J)) := by
  obtain ⟨A, Z, hA, hZ, hAZ⟩ := exists_isFieldFamily_linearisation hG hK h1 hu.1
  have hm := memLp_pairProduct hu
  obtain ⟨D, hD, h⟩ := MetricBundle.exists_continuous_add_product (S.pairs.isEmbedded hC)
    pairProduct hA hZ (isFieldFamily_stretchEquiv_sub (S := S) hG hK h1)
    (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + 0))
  refine ⟨D, hD, fun l J w hJ K k hK => ?_⟩
  filter_upwards [h l J K w k hJ hK, hK.coeFn_diracOperator_fieldMulL pairSymbol hm 0,
    Lp.coeFn_zero PairSpace 2 T.volume] with x h2 h3 h4
  have h5 (v : M → PairSpace) : v x + ((stretchEquiv (G l) x : PairSpace →L[ℝ] PairSpace) -
      .id ℝ PairSpace) (v x) = stretchPair (G l) v x :=
    (add_sub_cancel _ _).trans (stretchEquiv_apply (G l) v x)
  have h6 : S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + 0) K x =
      S.linearisation u k x := by
    refine h3.trans ((add_assoc _ _ _).symm.trans ?_)
    rw [zero_apply, h4]
    exact add_zero _
  rw [h2, h5, h5, h6, ← hAZ l k hK.isSmooth x, add_sub_cancel, linearisation_add]

end Metrics

namespace Family

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {c : Λ → (M → PairSpace) → Φ} {l : Λ}
  {v : M → PairSpace} {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- **The linearised problem at a smooth pair** in the directions of the pairs. -/
private theorem fst_linearization_eq (hL : (P.problem c).IsLinearization (l, v) L)
    (hv : S.pairs.IsSmooth v) {D : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}
    (hD : S.IsEquationDeriv (P.metric l) v D)
    {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}
    (hB : ∀ (K : S.pairs.jets) k, HasCompactSupport k → S.pairs.IsJet K.1 k → ∀ᵐ x ∂T.volume,
      HasDerivAt (fun s : ℝ => P.term l (v + s • k) x) (B (S.pairs.jetValue K) x) 0)
    (K : S.pairs.jets) : (L (0, K)).1 = D K + B (S.pairs.jetValue K) := by
  refine MetricBundle.jets_induction (P := fun K => (L (0, K)).1 = D K + B (S.pairs.jetValue K))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun K k hk hK => Lp.ext ?_) K
  filter_upwards [(hL 0 K k hK).1, hD K k hK, hB K k hk hK,
    Lp.coeFn_add (D K) (B (S.pairs.jetValue K))] with x h1 h2 h3 h4
  refine (h1.unique (hasDerivAt_sliceEquation_zero (P := P.problem c) (z := (l, v)) hv hK.isSmooth
    h3)).trans ?_
  rw [h4, Pi.add_apply, h2]
  rfl

variable [FiniteDimensional ℝ Λ] {C : ℝ≥0}

/-- **The linearised problem at a centre** in the directions of the pairs is the sum of the
linearised unperturbed equations and an operator which preserves the class `L²_1`. -/
theorem IsCentre.exists_linearization_eq (hC : IsSobolevPiece I T.frame univ C)
    (hu : P.IsCentre u) (hL : (P.problem c).IsLinearization (l, u) L) :
    ∃ (D : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume) (β : S.pairs.jets →L[ℝ] S.targets.jets),
      S.IsEquationDeriv (P.metric l) u D ∧
        ∀ K, (L (0, K)).1 = D K + S.targets.jetValue (β K) := by
  by_contra hG
  obtain ⟨D, -, h⟩ := exists_continuous_isEquationDeriv hC P.isSmoothFamily_metric
    P.isCompact_core (fun l x hx => P.metric_eq_one l hx) (u := u) ⟨hu.isSmooth,
      hu.isBounded.exists_bound.imp fun C hC x => (hC x).1⟩
  obtain ⟨B, -, h'⟩ := hu.exists_continuousOn_termDeriv
  have h1 := h l 0 0 .zero
  obtain ⟨⟨β, hβ⟩, h2⟩ := h' l 0 0 .zero
  rw [add_zero] at h1
  simp only [add_zero] at h2
  exact hG ⟨D (l, 0), β, h1, fun K => (fst_linearization_eq hL hu.isSmooth h1 h2 K).trans
    (congrArg _ (hβ K).symm)⟩

/-- The linearised problems near a centre in the directions of the pairs. -/
private theorem IsCentre.exists_continuousOn_linearization (hC : IsSobolevPiece I T.frame univ C)
    (hu : P.IsCentre u) (c : Λ → (M → PairSpace) → Φ) :
    ∃ D : Λ × S.pairs.secondJets → S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume,
      ContinuousOn D {y | ∃ w, S.pairs.IsSecondJet y.2.1 w} ∧
      ∀ l (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w →
        ∀ L, (P.problem c).IsLinearization (l, u + w) L → ∀ K, (L (0, K)).1 = D (l, J) K := by
  obtain ⟨D, hD, h⟩ := exists_continuous_isEquationDeriv hC P.isSmoothFamily_metric
    P.isCompact_core (fun l x hx => P.metric_eq_one l hx) (u := u) ⟨hu.isSmooth,
      hu.isBounded.exists_bound.imp fun C hC x => (hC x).1⟩
  obtain ⟨B, hB, h'⟩ := hu.exists_continuousOn_termDeriv
  refine ⟨fun y => D (y.1, S.pairs.toJet y.2) + B y ∘L S.pairs.jetValue, ?_,
    fun l J w hJ L hL => fst_linearization_eq hL (hu.isSmooth.add hJ.fst.isSmooth)
      (h l _ w hJ.fst) (h' l J w hJ).2⟩
  exact (hD.comp (continuous_fst.prodMk (S.pairs.toJet.continuous.comp
    continuous_snd))).continuousOn.add (hB.clm_comp continuousOn_const)

/-- **The linearised problems near a centre** are near that at the centre in the directions of the
pairs. -/
theorem IsCentre.eventually_norm_sub_le (hC : IsSobolevPiece I T.frame univ C)
    (hu : P.IsCentre u) (hL : (P.problem c).IsLinearization (l, u) L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (0 : Λ × S.pairs.secondJets), ∀ w L', S.pairs.IsSecondJet y.2.1 w →
      (P.problem c).IsLinearization ((l, u) + (y.1, w)) L' →
        ∀ K, ‖(L' (0, K)).1 - (L (0, K)).1‖ ≤ ε * ‖K‖ := by
  obtain ⟨D, hD, h⟩ := hu.exists_continuousOn_linearization hC c
  have h0 : S.pairs.IsSecondJet (0 : S.pairs.secondJets).1 0 := .zero
  have h1 : (P.problem c).IsLinearization (l, u + 0) L := (add_zero u).symm ▸ hL
  have h2 : Filter.Tendsto (fun y : Λ × S.pairs.secondJets => (l + y.1, y.2)) (𝓝 0)
      (𝓝 (l, 0)) := by
    have h3 : Continuous fun y : Λ × S.pairs.secondJets => (l + y.1, y.2) :=
      (continuous_const.add continuous_fst).prodMk continuous_snd
    simpa using h3.tendsto 0
  have h3 := eventually_nhdsWithin_iff.1 ((hD (l, 0) ⟨0, h0⟩).eventually
    (eventually_norm_sub_lt (E := S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume) _ hε))
  filter_upwards [h2.eventually h3] with y hy w L' hw hL' K
  refine (congrArg norm (congrArg₂ (· - ·) (h (l + y.1) y.2 w hw L' hL' K)
    (h l 0 0 h0 L h1 K))).trans_le ?_
  exact ContinuousLinearMap.le_of_opNorm_le _ (hy ⟨w, hw⟩).le K

end Family

end FurtherProofs.MonopoleKnot.SpincBundle
