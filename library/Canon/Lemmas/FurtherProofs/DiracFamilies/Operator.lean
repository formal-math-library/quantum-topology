/-
Families of differential operators with smooth coefficients are smooth in operator norm.
-/
import Canon.Lemmas.FurtherProofs.DiracFamilies.Coefficients
import Canon.Lemmas.Analysis.DiracSystem.Scale.Family.Smooth

/-!
# Families of operators on the scale

A family of differential operators of order at most one whose coefficients are jointly smooth in
a parameter and in the point extends to bounded maps from each order of the scale of a Dirac
operator to the order below, and these depend smoothly on the parameter in operator norm.

## Main definitions and results

* `DiracSystem.Readings.IsOperatorFamily`: a family of operators with smooth coefficients.
* `DiracSystem.Readings.IsDirac.contDiffOn_of_isOperatorFamily`: smoothness in operator norm.
* `DiracSystem.Readings.IsDirac.exists_extension_of_isOperatorFamily`: the extensions.
-/

open MeasureTheory Module Set Filter UniformSpace Asymptotics
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem.Readings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {V : Set P}

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- A section is determined by its readings. -/
theorem eq_of_read {u w : S} (h : ∀ c, ∀ x ∈ X.domain c, X.read c u x = X.read c w x) :
    u = w := by
  obtain ⟨C, hC⟩ := X.norm_sq_le
  refine sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm ((hC (u - w)).trans_eq ?_) (sq_nonneg _))))
  rw [Finset.sum_eq_zero fun c _ => ?_, mul_zero]
  refine (setIntegral_congr_fun (X.isCompact_core c).measurableSet fun x hx => ?_).trans
    (integral_zero _ _)
  simp [h c x (X.core_subset c hx)]

variable (X) in
/-- The linear maps `R p` of sections are differential operators of order at most one, whose
coefficients are jointly smooth for the parameters `p` in `V`. -/
structure IsOperatorFamily (v : ι → E) (V : Set P) (R : P → S →ₗ[ℝ] S)
    (a : κ → ι → P × E → F →L[ℝ] F) (b : κ → P × E → F →L[ℝ] F) : Prop where
  /-- The coefficients of the derivatives are smooth. -/
  contDiffOn_symbol : ∀ c i, ContDiffOn ℝ ∞ (a c i) (V ×ˢ X.domain c)
  /-- The terms of order zero are smooth. -/
  contDiffOn_zeroOrder : ∀ c, ContDiffOn ℝ ∞ (b c) (V ×ˢ X.domain c)
  /-- The operators in a reading. -/
  read_apply : ∀ p ∈ V, ∀ c u, ∀ x ∈ X.domain c, X.read c (R p u) x =
    (∑ i, a c i (p, x) (fderiv ℝ (X.read c u) x (v i))) + b c (p, x) (X.read c u x)

namespace IsOperatorFamily

variable {bas : Basis ι ℝ E} {R : P → S →ₗ[ℝ] S} {a : κ → ι → P × E → F →L[ℝ] F}
  {b : κ → P × E → F →L[ℝ] F} (hR : X.IsOperatorFamily bas V R a b)

include hR

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- The images of a jointly smooth family are jointly smooth. -/
theorem contDiffOn_read_apply (hV : IsOpen V) {σ : P → S}
    (hσ : ∀ c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (σ z.1) z.2) (V ×ˢ X.domain c)) (c : κ) :
    ContDiffOn ℝ ∞ (fun z : P × E => X.read c (R z.1 (σ z.1)) z.2) (V ×ˢ X.domain c) := by
  have hVU := hV.prod (X.isOpen_domain c)
  refine ((ContDiffOn.sum (s := Finset.univ) fun i _ => (hR.contDiffOn_symbol c i).clm_apply
    (contDiffOn_fderiv_apply hVU (hσ c) (0, bas i))).add
      ((hR.contDiffOn_zeroOrder c).clm_apply (hσ c))).congr fun z hz => ?_
  rw [hR.read_apply z.1 hz.1 c _ z.2 hz.2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have h1 := (((hσ c).differentiableOn (by simp)).differentiableAt
    (hVU.mem_nhds hz)).hasFDerivAt.comp z.2
      (f := fun y => (z.1, y)) ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  refine (congrArg (fun A : E →L[ℝ] F => A (bas i)) h1.fderiv).trans ?_
  simp

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- The images of one section are jointly smooth. -/
theorem contDiffOn_read_const (hV : IsOpen V) (u : S) (c : κ) :
    ContDiffOn ℝ ∞ (fun z : P × E => X.read c (R z.1 u) z.2) (V ×ˢ X.domain c) :=
  hR.contDiffOn_read_apply hV (σ := fun _ => u)
    (fun c => (X.contDiffOn_read c u).comp contDiffOn_snd fun _ hz => hz.2) c

end IsOperatorFamily

namespace IsDirac

variable {T : End ℝ S} {a₀ : κ → ι → E → F →L[ℝ] F} {b₀ : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}
  (h : X.IsDirac bas T a₀ b₀) {R : P → S →ₗ[ℝ] S} {a : κ → ι → P × E → F →L[ℝ] F}
  {b : κ → P × E → F →L[ℝ] F}

include h

/-- Each operator of the family is bounded from an order to the one below. -/
theorem isScaleBounded_of_isOperatorFamily (hR : X.IsOperatorFamily bas V R a b) {p : P}
    (hp : p ∈ V) (m : ℕ) : h.solvableOperator.IsScaleBounded (m + 1) m (R p) := by
  have hline : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] {c : κ} {f : P × E → G},
      ContDiffOn ℝ ∞ f (V ×ˢ X.domain c) → ContDiffOn ℝ ∞ (fun x => f (p, x)) (X.domain c) :=
    fun hf => hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨hp, hx⟩
  exact h.isScaleBounded_of_firstOrder (R p) (fun c i => hline (hR.contDiffOn_symbol c i))
    (fun c => hline (hR.contDiffOn_zeroOrder c)) (fun c u x hx => hR.read_apply p hp c u x hx) m

variable [FiniteDimensional ℝ P]

/-- The partial derivatives of a family of operators are such families. -/
theorem exists_isOperatorFamily_fderiv (hV : IsOpen V) (hR : X.IsOperatorFamily bas V R a b)
    (w : P) : ∃ R' : P → S →ₗ[ℝ] S, X.IsOperatorFamily bas V R'
      (fun c i z => fderiv ℝ (a c i) z (w, 0)) fun c z => fderiv ℝ (b c) z (w, 0) := by
  classical
  have key : ∀ p ∈ V, ∀ u, ∃ u' : S, ∀ c, ∀ x ∈ X.domain c, X.read c u' x =
      (∑ i, fderiv ℝ (a c i) (p, x) (w, 0) (fderiv ℝ (X.read c u) x (bas i))) +
        fderiv ℝ (b c) (p, x) (w, 0) (X.read c u x) := fun p hp u => by
    obtain ⟨u', hu'⟩ := h.exists_read_eq_fderiv hV (σ := fun q => R q u)
      (fun c => hR.contDiffOn_read_const hV u c) hp w
    refine ⟨u', fun c x hx => (hu' c x hx).trans ?_⟩
    have hVU := hV.prod (X.isOpen_domain c)
    have hz : (p, x) ∈ V ×ˢ X.domain c := ⟨hp, hx⟩
    have hterm : ∀ {A : P × E → F →L[ℝ] F} {f : E → F}, ContDiffOn ℝ ∞ A (V ×ˢ X.domain c) →
        ContDiffOn ℝ ∞ f (X.domain c) → DifferentiableAt ℝ (fun z : P × E => A z (f z.2)) (p, x) ∧
        fderiv ℝ (fun z : P × E => A z (f z.2)) (p, x) (w, 0) =
          fderiv ℝ A (p, x) (w, 0) (f x) := fun {A f} hA hf => by
      have hf' : ContDiffOn ℝ ∞ (fun z : P × E => f z.2) (V ×ˢ X.domain c) :=
        hf.comp contDiffOn_snd fun _ hz => hz.2
      refine ⟨((hA.clm_apply hf').differentiableOn (by simp)).differentiableAt
        (hVU.mem_nhds hz), ?_⟩
      rw [fderiv_clm_apply_on hVU hA hf' hz]
      have h2 : HasFDerivAt (fun z : P × E => f z.2) _ (p, x) :=
        (((hf.differentiableOn (by simp)).differentiableAt
          ((X.isOpen_domain c).mem_nhds hx)).hasFDerivAt (x := x)).comp (p, x) hasFDerivAt_snd
      rw [h2.fderiv]
      simp
    have heq : (fun z : P × E => X.read c (R z.1 u) z.2) =ᶠ[𝓝 (p, x)] fun z =>
        (∑ i, a c i z (fderiv ℝ (X.read c u) z.2 (bas i))) + b c z (X.read c u z.2) :=
      eventuallyEq_of_mem (hVU.mem_nhds hz) fun z hz => hR.read_apply z.1 hz.1 c u z.2 hz.2
    have hd := fun i => contDiffOn_fderiv_apply (X.isOpen_domain c) (X.contDiffOn_read c u) (bas i)
    have h3 := fun i => hterm (hR.contDiffOn_symbol c i) (hd i)
    have h4 := hterm (hR.contDiffOn_zeroOrder c) (X.contDiffOn_read c u)
    rw [heq.fderiv_eq, fderiv_fun_add (DifferentiableAt.fun_sum fun i _ => (h3 i).1) h4.1,
      fderiv_fun_sum fun i _ => (h3 i).1]
    simp only [add_apply, sum_apply, (h3 _).2, h4.2]
  choose! D hD using key
  refine ⟨fun p => if hp : p ∈ V then
    { toFun := D p
      map_add' := fun u w => eq_of_read (X := X) fun c x hx => ?_
      map_smul' := fun r u => eq_of_read (X := X) fun c x hx => ?_ } else 0,
    fun c i => ?_, fun c => ?_, fun p hp c u x hx => ?_⟩
  · have hda := fderiv_add (((X.contDiffOn_read c u).differentiableOn (by simp)).differentiableAt
      ((X.isOpen_domain c).mem_nhds hx)) (((X.contDiffOn_read c w).differentiableOn
        (by simp)).differentiableAt ((X.isOpen_domain c).mem_nhds hx))
    simp only [map_add, hD p hp _ c x hx, Pi.add_apply, hda, add_apply, Finset.sum_add_distrib]
    abel
  · have hds := fderiv_const_smul (((X.contDiffOn_read c u).differentiableOn
      (by simp)).differentiableAt ((X.isOpen_domain c).mem_nhds hx)) r
    simp only [map_smul, hD p hp _ c x hx, Pi.smul_apply, hds, smul_apply, RingHom.id_apply,
      smul_add, Finset.smul_sum]
  · exact contDiffOn_fderiv_apply (hV.prod (X.isOpen_domain c)) (hR.contDiffOn_symbol c i) _
  · exact contDiffOn_fderiv_apply (hV.prod (X.isOpen_domain c)) (hR.contDiffOn_zeroOrder c) _
  · rw [dif_pos hp]
    exact hD p hp u c x hx

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ P] h in
/-- The error of linearising a family of operators in a reading. -/
theorem read_sub_sub_sum (hR : X.IsOperatorFamily bas V R a b) {δ : Type*} [Fintype δ]
    (β : Basis δ ℝ P) {R' : δ → P → S →ₗ[ℝ] S}
    (hR' : ∀ j, X.IsOperatorFamily bas V (R' j) (fun c i z => fderiv ℝ (a c i) z (β j, 0))
      fun c z => fderiv ℝ (b c) z (β j, 0)) {p q : P} (hp : p ∈ V) (hq : q ∈ V) (u : S) (c : κ)
    {x : E} (hx : x ∈ X.domain c) :
    X.read c (R q u - R p u - ∑ j, β.coord j (q - p) • R' j p u) x =
      (∑ i, (a c i (q, x) - a c i (p, x) - fderiv ℝ (a c i) (p, x) (q - p, 0))
        (fderiv ℝ (X.read c u) x (bas i))) +
      (b c (q, x) - b c (p, x) - fderiv ℝ (b c) (p, x) (q - p, 0)) (X.read c u x) := by
  have hlin : (q - p, (0 : E)) = ∑ j, β.coord j (q - p) • (β j, (0 : E)) := by
    conv_lhs => rw [← β.sum_repr (q - p)]
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have h1 : X.read c (∑ j, β.coord j (q - p) • R' j p u) x =
      (∑ i, fderiv ℝ (a c i) (p, x) (q - p, 0) (fderiv ℝ (X.read c u) x (bas i))) +
        fderiv ℝ (b c) (p, x) (q - p, 0) (X.read c u x) := by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, (hR' _).read_apply p hp c u x hx,
      hlin, sum_apply, smul_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, h1, hR.read_apply q hq c u x hx,
    hR.read_apply p hp c u x hx]
  simp only [sub_apply, Finset.sum_sub_distrib]
  abel

/-- The error of linearising a family of operators is quadratic in operator norm. -/
theorem exists_norm_sub_sub_sum_le (hV : IsOpen V) (hR : X.IsOperatorFamily bas V R a b) (m : ℕ)
    {δ : Type*} [Fintype δ] (β : Basis δ ℝ P) {R' : δ → P → S →ₗ[ℝ] S}
    (hR' : ∀ j, X.IsOperatorFamily bas V (R' j) (fun c i z => fderiv ℝ (a c i) z (β j, 0))
      fun c z => fderiv ℝ (b c) z (β j, 0)) {p : P} {r : ℝ} (hr : 0 < r)
    (hrV : Metric.closedBall p r ⊆ V) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ Metric.closedBall p r, ∀ u, ‖h.solvableOperator.embed m
      (R q u - R p u - ∑ j, β.coord j (q - p) • R' j p u)‖ ≤
        C * ‖q - p‖ ^ 2 * ‖h.solvableOperator.embed (m + 1) u‖ := by
  have hpB : p ∈ Metric.closedBall p r := Metric.mem_closedBall_self hr.le
  set A := h.solvableOperator.shiftEquiv with hA
  obtain ⟨C, hC⟩ := h.exists_norm_pow_le_of_read (m := m)
    (p := fun n : Metric.closedBall p r × {u : S // ‖(A ^ (m + 1)) u‖ ≤ 1} =>
      (‖(n.1 : P) - p‖ ^ 2)⁻¹ • (R n.1 n.2 - R p n.2 -
        ∑ j, β.coord j ((n.1 : P) - p) • R' j p n.2)) fun c => by
    have hU := X.isOpen_domain c
    have hu := h.isBddSobolev_read (m := m + 1)
      (p := fun n : Metric.closedBall p r × {u : S // ‖(A ^ (m + 1)) u‖ ≤ 1} => n.2.1)
      ⟨1, fun n => n.2.2⟩ c
    have h1 := fun i => (hu.deriv i).linearisation_clm_apply hV hU (hR.contDiffOn_symbol c i)
      (isCompact_closedBall p r) (convex_closedBall p r) hrV hpB (q := fun n => (n.1 : P))
      fun n => n.1.2
    have h2 := hu.of_succ.linearisation_clm_apply hV hU (hR.contDiffOn_zeroOrder c)
      (isCompact_closedBall p r) (convex_closedBall p r) hrV hpB (q := fun n => (n.1 : P))
      fun n => n.1.2
    refine ((IsBddSobolev.sum hU Finset.univ fun i _ => h1 i).add hU h2).congr hU fun n x hx => ?_
    rw [map_smul, Pi.smul_apply, read_sub_sub_sum hR β hR' (hrV hpB) (hrV n.1.2) _ c hx, smul_add,
      Finset.smul_sum]
    rfl
  refine ⟨max C 0, le_max_right _ _, fun q hq u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne q p with rfl | hqp
  · simp
  have hn : 0 < ‖(A ^ (m + 1)) u‖ :=
    norm_pos_iff.mpr ((LinearEquiv.map_eq_zero_iff _).not.mpr hu)
  have hpos : 0 < ‖q - p‖ ^ 2 := by positivity [sub_ne_zero.mpr hqp]
  have h1 := hC (⟨q, hq⟩, ⟨‖(A ^ (m + 1)) u‖⁻¹ • u, by
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩)
  have h2 : R q (‖(A ^ (m + 1)) u‖⁻¹ • u) - R p (‖(A ^ (m + 1)) u‖⁻¹ • u) -
      ∑ j, β.coord j (q - p) • R' j p (‖(A ^ (m + 1)) u‖⁻¹ • u) = ‖(A ^ (m + 1)) u‖⁻¹ •
        (R q u - R p u - ∑ j, β.coord j (q - p) • R' j p u) := by
    simp only [map_smul, smul_sub, Finset.smul_sum]
    simp only [smul_comm (‖(A ^ (m + 1)) u‖⁻¹)]
  dsimp only at h1
  rw [h2, map_smul, map_smul, norm_smul, norm_smul, norm_inv, norm_inv, norm_norm, norm_pow,
    norm_norm, inv_mul_le_iff₀ hpos, inv_mul_le_iff₀ hn] at h1
  rw [h.solvableOperator.norm_embed, h.solvableOperator.norm_embed]
  refine h1.trans ?_
  have h3 := mul_le_mul_of_nonneg_left (le_max_left C 0) (mul_pos hn hpos).le
  nlinarith [h3]

omit [FiniteDimensional ℝ P] in
/-- The operators of a family extend to the scale. -/
theorem exists_extension_of_isOperatorFamily (hR : X.IsOperatorFamily bas V R a b) (m : ℕ) :
    ∃ L : P → Completion S →L[ℝ] Completion S, ∀ p ∈ V, ∀ u,
      L p (h.solvableOperator.embed (m + 1) u) = h.solvableOperator.embed m (R p u) := by
  classical
  exact ⟨fun p => if hp : p ∈ V then SpectralFlow.SolvableOperator.scaleMap
    (h.isScaleBounded_of_isOperatorFamily hR hp m) else 0, fun p hp u => by
      simp only [dif_pos hp, SpectralFlow.SolvableOperator.scaleMap_embed]⟩

/-- A family of operators is of every class `C^k` in operator norm. -/
theorem contDiffOn_nat_of_isOperatorFamily (hV : IsOpen V) (hR : X.IsOperatorFamily bas V R a b)
    (k m : ℕ) {L : P → Completion S →L[ℝ] Completion S} (hL : ∀ p ∈ V, ∀ u,
      L p (h.solvableOperator.embed (m + 1) u) = h.solvableOperator.embed m (R p u)) :
    ContDiffOn ℝ k L V := by
  set β := Module.finBasis ℝ P
  have key : ∀ {R : P → S →ₗ[ℝ] S} {a : κ → ι → P × E → F →L[ℝ] F} {b : κ → P × E → F →L[ℝ] F}
      (_ : X.IsOperatorFamily bas V R a b) {L : P → Completion S →L[ℝ] Completion S}
      (_ : ∀ p ∈ V, ∀ u,
        L p (h.solvableOperator.embed (m + 1) u) = h.solvableOperator.embed m (R p u)),
      ∃ (R' : Fin (finrank ℝ P) → P → S →ₗ[ℝ] S)
        (L' : Fin (finrank ℝ P) → P → Completion S →L[ℝ] Completion S),
        (∀ j, X.IsOperatorFamily bas V (R' j) (fun c i z => fderiv ℝ (a c i) z (β j, 0))
          fun c z => fderiv ℝ (b c) z (β j, 0)) ∧
        (∀ j, ∀ p ∈ V, ∀ u, L' j p (h.solvableOperator.embed (m + 1) u) =
          h.solvableOperator.embed m (R' j p u)) ∧
        ∀ p ∈ V, HasFDerivAt L (∑ j,
          (LinearMap.toContinuousLinearMap (β.coord j)).smulRight (L' j p)) p := by
    intro R a b hR L hL
    choose R' hR' using fun j => h.exists_isOperatorFamily_fderiv hV hR (β j)
    choose L' hL' using fun j => h.exists_extension_of_isOperatorFamily (hR' j) m
    refine ⟨R', L', hR', hL', fun p hp => ?_⟩
    obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hp)
    obtain ⟨C, hC0, hC⟩ := h.exists_norm_sub_sub_sum_le hV hR m β hR' hr hrV
    refine (hasFDerivAt_iff_isLittleO (𝕜 := ℝ) (E := P)
      (F := Completion S →L[ℝ] Completion S)).mpr ?_
    refine IsBigO.trans_isLittleO (IsBigO.of_bound C ?_) (isLittleO_pow_sub_sub p one_lt_two)
    filter_upwards [Metric.closedBall_mem_nhds p hr] with q hq
    rw [norm_pow, norm_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    refine (h.solvableOperator.denseRange_embed (m + 1)).induction_on
      (p := fun y => ‖(L q - L p - (∑ j,
        (LinearMap.toContinuousLinearMap (β.coord j)).smulRight (L' j p)) (q - p)) y‖ ≤
          C * ‖q - p‖ ^ 2 * ‖y‖) y
      (isClosed_le (ContinuousLinearMap.continuous _).norm (continuous_const.mul continuous_norm))
      fun u => le_of_eq_of_le ?_ (hC q hq u)
    simp [hL q (hrV hq), hL p hp, hL' _ p hp]
  induction k generalizing R a b L with
  | zero =>
    obtain ⟨R', L', -, -, hd⟩ := key hR hL
    exact contDiffOn_zero.mpr fun p hp => (hd p hp).continuousAt.continuousWithinAt
  | succ k ih =>
    obtain ⟨R', L', hR', hL', hd⟩ := key hR hL
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 from by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hV]
    exact ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, by simp,
      (ContDiffOn.sum fun j _ => (contDiffOn_const
        (c := LinearMap.toContinuousLinearMap (β.coord j))).smulRight (ih (hR' j) (hL' j))).congr
        fun p hp => (hd p hp).fderiv⟩

/-- **A family of operators with smooth coefficients is smooth in operator norm.** -/
theorem contDiffOn_of_isOperatorFamily (hV : IsOpen V) (hR : X.IsOperatorFamily bas V R a b)
    (m : ℕ) {L : P → Completion S →L[ℝ] Completion S} (hL : ∀ p ∈ V, ∀ u,
      L p (h.solvableOperator.embed (m + 1) u) = h.solvableOperator.embed m (R p u)) :
    ContDiffOn ℝ ∞ L V :=
  contDiffOn_infty.mpr fun k => h.contDiffOn_nat_of_isOperatorFamily hV hR k m hL

end IsDirac

end DiracSystem.Readings
