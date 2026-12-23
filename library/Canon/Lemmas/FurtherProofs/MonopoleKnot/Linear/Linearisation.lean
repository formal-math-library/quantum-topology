/-
The linearised problem of a family of metrics and perturbations of the Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.System
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Change
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.NeckTerm

/-!
# The linearised problem

In the direction of the pairs the linearised problem of a family of metrics and perturbations is the
sum of the linearised equations and the derivative of the perturbations. In the direction of the
parameters it is a smooth section which vanishes off the core of the family. So the linearised
problem exists as soon as the derivative of the perturbations does.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.fst_linearization_apply`: the linearised problem
  in the direction of the pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_isLinearization`: the linearised problem
  exists.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {u v w : M → PairSpace} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

namespace Family

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Ψ : Type*}
  [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] {P : S.Family Λ} {C : Λ → (M → PairSpace) → Ψ} {l : Λ}
  {D : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}
  {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}

/-- **The linearised problem in the direction of the pairs.** -/
theorem fst_linearization_apply {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Ψ}
    (hL : (P.problem C).IsLinearization (l, u) L) (hu : S.theory.IsField u)
    (hD : S.IsEquationDeriv (P.metric l) u D) (hB : P.IsTermDeriv l u B) (J : S.pairs.jets) :
    (L (0, J)).1 = D J + B (S.pairs.jetValue J) := by
  refine MetricBundle.jets_induction (P := fun J => (L (0, J)).1 = D J + B (S.pairs.jetValue J))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [(hL 0 J w hJ).1, hD J w hJ, hB J w hJ,
    Lp.coeFn_add (D J) (B (S.pairs.jetValue J))] with x h1 h2 h3 h4
  refine (h1.unique (hasDerivAt_sliceEquation_zero (P := P.problem C) (z := (l, u)) hu.1 hJ.isSmooth
    h3)).trans ?_
  rw [h4, Pi.add_apply, h2]
  rfl

end Family

section Metric

variable [BoundarylessManifold I M] {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
include hG

/-- The equations for the metrics of a smooth family in a gauge are smooth in the parameter and the
point together, up to a term which does not depend on the parameter. -/
private theorem exists_contMDiff_equation (hv : S.pairs.IsSmooth v) (k : T.Index) :
    ∃ (f : Λ × T.piece k → PairSpace) (c : T.piece k → PairSpace),
      ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞ f ∧
        ∀ l x, f (l, x) = S.targets.turn k x (S.theory.equation (G l) v x) + c x := by
  obtain ⟨A, Z, q, s, hA, hZ, hq, hs, -, -, h⟩ := S.exists_system hG 0 k
  let w (y : T.piece k) : PairSpace := S.pairs.read k (stretchPair (G 0) v) y
  have h1 := (S.isSmooth_stretchPair (G 0) hv k).comp_contMDiff
    (contMDiff_subtype_val (U := T.piece k)) fun y => y.2
  have hw : ContMDiff I 𝓘(ℝ, PairSpace) ∞ w := h1
  let d (i : Fin 4) (y : T.piece k) : PairSpace :=
    frameDeriv ((T.stretch (G 0)).gaugeFrame k) i w y
  have hd (i : Fin 4) : ContMDiff I 𝓘(ℝ, PairSpace) ∞ (d i) := fun y =>
    contMDiffAt_frameDeriv (((T.stretch (G 0)).isLocalFrameOn_gaugeFrame k).contMDiffAt isOpen_univ
      (mem_univ y) i) (hw y)
  have h2 {g : T.piece k → PairSpace} (hg : ContMDiff I 𝓘(ℝ, PairSpace) ∞ g) :
      ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞ fun z : Λ × T.piece k => g z.2 :=
    hg.comp contMDiff_snd
  refine ⟨fun z => ∑ i, A z.1 i z.2 (d i z.2) + Z z.1 z.2 (w z.2) +
    q z.1 z.2 (w z.2) (w z.2) + s z.1 z.2,
    fun x => S.targets.turn k x (S.theory.fixing (G 0) 0 v x), ?_, fun l x => ?_⟩
  · have h3 := contMDiff_finsetSum (t := Finset.univ) fun i _ => (hA i).clm_apply (h2 (hd i))
    have h4 := hZ.clm_apply (h2 hw)
    have h5 := (hq.clm_apply (h2 hw)).clm_apply (h2 hw)
    exact ((h3.add h4).add h5).add hs
  · exact (h l v hv x).trans (map_add _ _ _)

/-- The equations for the metrics of a smooth family are differentiable in the parameter. -/
private theorem differentiable_equation (hv : S.pairs.IsSmooth v) (x : M) :
    Differentiable ℝ fun l => S.theory.equation (G l) v x := by
  obtain ⟨f, c, hf, h⟩ := exists_contMDiff_equation hG hv (T.index x)
  let y : T.piece (T.index x) := ⟨x, T.mem_source_index x⟩
  have h1 : Differentiable ℝ fun l => f (l, y) :=
    (hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
  have h2 (l : Λ) : S.theory.equation (G l) v x =
      (S.targets.turn (T.index x) x).symm (f (l, y) - c y) := by
    rw [h, add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply]
  simp only [h2]
  exact (S.targets.turn (T.index x) x).symm.differentiable.comp (h1.sub_const _)

/-- Their derivative is a smooth section. -/
private theorem isSmooth_fderiv_equation (hv : S.pairs.IsSmooth v) (l l' : Λ) :
    S.targets.IsSmooth fun x => fderiv ℝ (fun l => S.theory.equation (G l) v x) l l' := by
  intro k x hx
  obtain ⟨f, c, hf, h⟩ := exists_contMDiff_equation hG hv k
  have h1 : ContMDiff I 𝓘(ℝ, PairSpace) ∞ fun y : T.piece k => fderiv ℝ (fun l => f (l, y)) l l' :=
    (contMDiffOn_fderiv_fst isOpen_univ hf.contMDiffOn l').comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) fun _ => mem_univ _
  have h2 (y : T.piece k) :
      S.targets.turn k y (fderiv ℝ (fun l => S.theory.equation (G l) v y) l l') =
        fderiv ℝ (fun l => f (l, y)) l l' := by
    simp only [h, fderiv_add_const]
    exact (congrArg (· l') ((S.targets.turn k y).toContinuousLinearEquiv.comp_fderiv
      (f := fun l => S.theory.equation (G l) v y) (x := l))).symm
  exact (contMDiffAt_subtype_iff (U := T.piece k) (x := ⟨x, hx⟩)).1
    ((h1 _).congr_of_eventuallyEq (.of_forall h2)) |>.contMDiffWithinAt

end Metric

/-- The perturbation of a neck is differentiable along a line of pairs. -/
private theorem Neck.differentiableAt_term (N : S.Neck) (β : ℝ → ℝ) (hu : S.pairs.IsSmooth u)
    (hw : S.pairs.IsSmooth w) (x : M) :
    DifferentiableAt ℝ (fun s : ℝ => N.term β (u + s • w) x) 0 := by
  by_cases hx : x ∈ N.map.target
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ N.map.source, N.map p = x :=
      ⟨_, N.map.map_target hx, N.map.right_inv hx⟩
    exact (N.hasDerivAt_term β hu hw (N.source_map ▸ hp :).1 p.2).differentiableAt
  · have h (s : ℝ) : N.term β (u + s • w) x = 0 := if_neg hx
    simp only [h]
    exact differentiableAt_const _

/-- The derivative along the diagonal. -/
private theorem hasDerivAt_diagonal {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × ℝ → W} (hf : DifferentiableAt ℝ f (0, 0)) {p q : W}
    (hp : HasDerivAt (fun t => f (t, 0)) p 0) (hq : HasDerivAt (fun s => f (0, s)) q 0) :
    HasDerivAt (fun t => f (t, t)) (p + q) 0 := by
  have h (v : ℝ × ℝ) : HasDerivAt (fun t => f (t * v.1, t * v.2)) (fderiv ℝ f (0, 0) v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t * v.1, t * v.2)) v 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).mul_const v.1).prodMk ((hasDerivAt_id (0 : ℝ)).mul_const v.2)
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 hf.hasFDerivAt h1 (by simp)
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  have h3 := h (1, 1)
  simp only [mul_one, mul_zero] at h1 h2 h3
  rw [hp.unique h1, hq.unique h2, ← map_add]
  simpa using h3

namespace Family

variable (P : S.Family Λ)

private theorem differentiable_form (x : M) : Differentiable ℝ fun l => P.form l x :=
  (contDiffOn_univ.1 (MetricBundle.IsSmoothFamily.contDiffOn (F := S.targets)
    (P.contMDiffOn_form ·) x)).differentiable (by simp)

private theorem differentiable_coefficient (m : P.Index) : Differentiable ℝ (P.coefficient m) :=
  (P.contDiff_coefficient m).differentiable (by simp)

/-- The perturbations are differentiable in the parameter and along a line of pairs. -/
private theorem differentiableAt_term (hu : S.pairs.IsSmooth u) (hw : S.pairs.IsSmooth w) (l l' : Λ)
    (x : M) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => P.term (l + z.1 • l') (u + z.2 • w) x) (0, 0) := by
  have h1 : Differentiable ℝ fun z : ℝ × ℝ => l + z.1 • l' := by fun_prop
  have h2 (m : P.Index) : DifferentiableAt ℝ
      (fun z : ℝ × ℝ => (P.neckTerm m).term (P.neckTerm m).weight (u + z.2 • w) x) (0, 0) :=
    DifferentiableAt.comp (f := Prod.snd)
      (g := fun s : ℝ => (P.neckTerm m).term (P.neckTerm m).weight (u + s • w) x) ((0, 0) : ℝ × ℝ)
        ((P.neckTerm m).differentiableAt_term _ hu hw x) differentiableAt_snd
  exact ((P.differentiable_form x).comp h1 _).add (DifferentiableAt.fun_sum fun m _ =>
    ((P.differentiable_coefficient m).comp h1 _).smul (h2 m))

/-- The perturbations are differentiable in the parameter. -/
private theorem hasFDerivAt_term (u : M → PairSpace) (l : Λ) (x : M) :
    HasFDerivAt (fun l => P.term l u x) (fderiv ℝ (fun l => P.form l x) l + ∑ m,
      (fderiv ℝ (P.coefficient m) l).smulRight ((P.neckTerm m).term (P.neckTerm m).weight u x)) l :=
  (P.differentiable_form x l).hasFDerivAt.add (HasFDerivAt.fun_sum fun m _ =>
    (P.differentiable_coefficient m l).hasFDerivAt.smul_const _)

variable [BoundarylessManifold I M]

/-- The derivative of the equation in the direction of the parameters. -/
private theorem isSmooth_fderiv (hu : S.pairs.IsSmooth u) (l l' : Λ) :
    S.targets.IsSmooth fun x => fderiv ℝ (fun l => S.theory.equation (P.metric l) u x) l l' +
      fderiv ℝ (fun l => P.term l u x) l l' := by
  refine (isSmooth_fderiv_equation P.isSmoothFamily_metric hu l l').add ?_
  have h1 (x : M) : fderiv ℝ (fun l => P.term l u x) l l' = fderiv ℝ (fun l => P.form l x) l l' +
      ∑ m, fderiv ℝ (P.coefficient m) l l' • (P.neckTerm m).term (P.neckTerm m).weight u x := by
    rw [(P.hasFDerivAt_term u l x).fderiv]
    simp
  simp only [h1]
  exact ((MetricBundle.IsSmoothFamily.fderiv isOpen_univ (F := S.targets) (P.contMDiffOn_form ·)
    l').isSmooth (mem_univ l)).add (MetricBundle.isSmooth_sum _ fun m =>
      ((P.neckTerm m).isSmooth_term hu).const_smul _)

/-- Off the core the equation does not depend on the parameter. -/
private theorem fderiv_eq_zero [T2Space M] (hu : S.pairs.IsSmooth u) (l l' : Λ) {x : M}
    (hx : x ∉ P.core) : fderiv ℝ (fun l => S.theory.equation (P.metric l) u x) l l' +
      fderiv ℝ (fun l => P.term l u x) l l' = 0 := by
  have h1 (k : Λ) : S.theory.equation (P.metric k) u x = S.equation u x := by
    refine S.theory_equation_eq hu ?_
    filter_upwards [P.isCompact_core.isClosed.isOpen_compl.mem_nhds hx] with y hy
      using P.metric_eq_one k hy
  have h2 (k : Λ) : P.term k u x = P.term l u x := by
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ => ?_)
    · rw [P.form_eq_zero k hx, P.form_eq_zero l hx]
    · rcases P.support_subset m with h | h
      · rw [(P.neckTerm m).term_eq_zero u fun h' => hx (h h'), smul_zero, smul_zero]
      · rw [h k l]
  simp only [h1, h2, fderiv_fun_const]
  exact add_zero _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The derivative of the equation in the direction of the parameters is an operator. -/
private theorem exists_parameterDeriv [FiniteDimensional ℝ Λ] (hu : S.pairs.IsSmooth u) (l : Λ) :
    ∃ N : Λ →L[ℝ] Lp PairSpace 2 T.volume, ∀ l', N l' =ᵐ[T.volume] fun x =>
      fderiv ℝ (fun l => S.theory.equation (P.metric l) u x) l l' +
        fderiv ℝ (fun l => P.term l u x) l l' := by
  have h (l' : Λ) : MemLp (fun x => fderiv ℝ (fun l => S.theory.equation (P.metric l) u x) l l' +
      fderiv ℝ (fun l => P.term l u x) l l') 2 T.volume :=
    (P.isSmooth_fderiv hu l l').memLp 2 (HasCompactSupport.intro P.isCompact_core fun x hx =>
      P.fderiv_eq_zero hu l l' hx)
  let N : Λ →ₗ[ℝ] Lp PairSpace 2 T.volume :=
    { toFun := fun l' => (h l').toLp _
      map_add' := fun a b => (MemLp.toLp_congr _ ((h a).add (h b)) (ae_of_all _ fun x => by
        simp only [map_add, Pi.add_apply, add_add_add_comm])).trans (MemLp.toLp_add _ _)
      map_smul' := fun c a => (MemLp.toLp_congr _ ((h a).const_smul c) (ae_of_all _ fun x => by
        simp only [map_smul, Pi.smul_apply, smul_add])).trans (MemLp.toLp_const_smul _ _) }
  exact ⟨LinearMap.toContinuousLinearMap N, fun l' => (h l').coeFn_toLp⟩

variable {Ψ : Type*} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] {C : Λ → (M → PairSpace) → Ψ} {l : Λ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] in
/-- The derivative of the equation with gauge fixing. -/
private theorem hasDerivAt_sliceEquation (hu : S.pairs.IsSmooth u) (hw : S.pairs.IsSmooth w)
    (l' : Λ) {x : M} {b : PairSpace}
    (hb : HasDerivAt (fun s : ℝ => P.term l (u + s • w) x) b 0) :
    HasDerivAt (fun s : ℝ => (P.problem C).sliceEquation (l, u) (s • (l', w)) x)
      (fderiv ℝ (fun l => S.theory.equation (P.metric l) u x) l l' +
        fderiv ℝ (fun l => P.term l u x) l l' +
          ((S.stretch (P.metric l)).linearisation (stretchPair (P.metric l) u)
            (stretchPair (P.metric l) w) x + b)) 0 := by
  have h1 : Differentiable ℝ fun s : ℝ => l + s • l' := by fun_prop
  have h2 : HasDerivAt (fun s : ℝ => l + s • l') l' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const l').const_add l
  have h3 : HasDerivAt (fun s : ℝ => P.term (l + s • l') (u + s • w) x)
      (fderiv ℝ (fun l => P.term l u x) l l' + b) 0 := by
    refine hasDerivAt_diagonal (f := fun z : ℝ × ℝ => P.term (l + z.1 • l') (u + z.2 • w) x)
      (P.differentiableAt_term hu hw l l' x) ?_ ?_
    · simp only [zero_smul, add_zero]
      exact (P.hasFDerivAt_term u l x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2
        (by simp)
    · simp only [zero_smul, add_zero]
      exact hb
  refine (MonopoleKnot.hasDerivAt_sliceEquation (P := P.problem C) (z := (l, u)) hu hw
    (fun v hv => (differentiable_equation P.isSmoothFamily_metric hv x).comp h1 0)
    ((differentiable_equation P.isSmoothFamily_metric hu x
      l).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)) h3).congr_deriv ?_
  exact add_add_add_comm _ _ _ _

/-- An operator on a product with given parts. -/
private theorem exists_operator {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (N : X →L[ℝ] Z) (D D' : Y →L[ℝ] Z)
    (c : X × Y →L[ℝ] W) :
    ∃ L : X × Y →L[ℝ] Z × W, ∀ x y, L (x, y) = (N x + (D y + D' y), c (x, y)) :=
  ⟨(N.coprod (D + D')).prod c, fun _ _ => rfl⟩

variable [SigmaCompactSpace M] {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}

variable {P} in
/-- **The linearised problem exists.** -/
theorem exists_isLinearization [FiniteDimensional ℝ Λ] (hC : S.theory.IsCondition C)
    (hu : S.theory.IsField u) (hB : P.IsTermDeriv l u B) :
    ∃ L, (P.problem C).IsLinearization (l, u) L := by
  obtain ⟨_, _, -, hD⟩ :=
    exists_isEquationDeriv_eq hu P.isCompact_core fun y hy => P.metric_eq_one l hy
  obtain ⟨D, hD⟩ : ∃ D, S.IsEquationDeriv (P.metric l) u D := ⟨_, hD⟩
  obtain ⟨N, hN⟩ := P.exists_parameterDeriv hu.1 l
  obtain ⟨c, hc, hCc⟩ := hC.exists_contDiff hu
  obtain ⟨L, hL⟩ := exists_operator N D (B ∘L S.pairs.jetValue) (fderiv ℝ c (l, 0))
  refine ⟨L, fun l' J w hJ => ⟨?_, ?_⟩⟩
  · filter_upwards [hN l', hD J w hJ, hB J w hJ, Lp.coeFn_add (D J) (B (S.pairs.jetValue J)),
      Lp.coeFn_add (N l') (D J + B (S.pairs.jetValue J))] with x h1 h2 h3 h4 h5
    refine (P.hasDerivAt_sliceEquation (C := C) hu.1 hJ.isSmooth l' h3).congr_deriv ?_
    refine Eq.trans ?_ (congrArg (fun p => (p.1 : M → PairSpace) x) (hL l' J)).symm
    refine Eq.trans ?_ h5.symm
    rw [Pi.add_apply, h4, Pi.add_apply, h1, h2]
  · refine HasDerivAt.congr_deriv ?_ (congrArg Prod.snd (hL l' J)).symm
    have h1 (s : ℝ) : C (l + s • l') (u + s • w) = c (l + s • l', s • J) :=
      hCc _ (s • J) (s • w) (hJ.smul s)
    have h2 : HasDerivAt (fun s : ℝ => (l + s • l', s • J)) (l', J) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const l').const_add l).prodMk
        ((hasDerivAt_id (0 : ℝ)).smul_const J)
    refine HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall h1)
    exact ((hc.differentiable two_ne_zero) (l, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)

end Family

end FurtherProofs.MonopoleKnot.SpincBundle
