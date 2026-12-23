/-
The derivative of a slice term as an operator on square integrable twisted forms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TestForms
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceSymbol
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RelativeFlow

/-!
# The Hessian of a slice term

On a closed three-manifold the derivative of a slice term at a connection is a bounded symmetric
operator on the square integrable twisted forms.  Here the forms are those on the product with an
interval; the operator does not see the component in the direction of the interval.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.formDeriv`: the derivative on smooth forms.
* `FurtherProofs.PropertyP.SliceTerm.operator`: the operator.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.coeFn_operator`: its values at smooth forms.
* `FurtherProofs.PropertyP.SliceTerm.operator_mem_symmOps`: it is symmetric.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open SeibergWitten (jetValue coeFn_jetValue)
open FarTopology.InstantonClosed (symmOps)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] {G : Type*} [Group G] [MulAction G N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]}
  {A : Fin 3 → N → ℍ[ℝ]} {w v : N → FormSpace}

/-- The components of a smooth form in the directions of the slice are a one-form. -/
theorem isConnection_succ (hw : w ∈ smoothTwisted (twistForm q) imaginaryForms he) :
    IsConnection I q fun i : Fin 3 => components w i.succ := fun i =>
  let ⟨_, h⟩ := hw
  ⟨(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ).contDiff.comp_contMDiff h.contMDiff,
    fun x => h.isCarried.mem x i.succ,
    fun g x => congrArg (fun a : FormSpace => a i.succ) (h.isCarried.smul g x)⟩

/-- On a closed manifold all smooth twisted functions are of class `L²_1`. -/
theorem mem_smoothTwisted [CompactSpace N] [T2Space N] [Fintype G] {ι V : Type*} [Fintype ι]
    {f : ι → (x : N) → TangentSpace I x} {hf : IsLocalFrameOn I E ∞ f univ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {r : G → V →L[ℝ] V}
    {V₀ : Submodule ℝ V} (ht : IsTwist f q) (hr : IsIsometricAction r V₀) {w : N → V}
    (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) (hwr : IsCarried r V₀ w) : w ∈ smoothTwisted r V₀ hf := by
  obtain ⟨J, hJ⟩ := exists_jet_of_hasCompactSupport hf hw (HasCompactSupport.of_compactSpace _)
  have h1 : jetValue hf V J =ᵐ[frameVolume f] w := by
    filter_upwards [hJ, coeFn_jetValue hf J] with x h2 h3
    rw [h3, h2]
  exact ⟨⟨J, (mem_twistedJets_iff ht hr J).2 ⟨w, h1, hwr⟩⟩, hw, hwr, hJ⟩

namespace SliceTerm

variable (S : SliceTerm he q)

variable (A) in
/-- The derivative of the term at `A` in the direction of a form on the product with an interval. -/
def formDeriv (w : N → FormSpace) : N → FormSpace :=
  selfDualForm (S.deriv A fun i => components w i.succ)

variable {S} (hA : IsConnection I q A) (hw : w ∈ smoothTwisted (twistForm q) imaginaryForms he)
  (hv : v ∈ smoothTwisted (twistForm q) imaginaryForms he)

include hA hw

theorem isCarried_formDeriv : IsCarried (twistForm q) imaginaryForms (S.formDeriv A w) where
  mem x := mem_imaginaryForms.2 fun i => Fin.cases rfl
    (fun i => (isConnection_deriv hA (isConnection_succ hw) i).2.1 x) i
  smul g x := by
    ext i : 1
    refine Fin.cases (by simp [formDeriv, selfDualForm]) (fun i => ?_) i
    exact (isConnection_deriv hA (isConnection_succ hw) i).2.2 g x

theorem formDeriv_smul (c : ℝ) : S.formDeriv A (c • w) = c • S.formDeriv A w := funext fun x => by
  have h : (fun i : Fin 3 => components (c • w) i.succ) = c • fun i => components w i.succ := rfl
  rw [formDeriv, h, S.deriv_smul c hA (isConnection_succ hw), selfDualForm_smul]
  rfl

theorem eLpNorm_formDeriv_le : eLpNorm (S.formDeriv A w) 2 (frameVolume e) ≤
    4 * S.majorant.bound * eLpNorm w 2 (frameVolume e) := by
  have hc := isConnection_succ hw
  have hm : Measurable (formSize fun i : Fin 3 => components w i.succ) :=
    Finset.measurable_fun_sum _ fun i _ => (hc i).1.continuous.enorm.measurable
  have h1 : eLpNorm (S.formDeriv A w) 2 (frameVolume e) ≤
      eLpNorm (S.majorant.toFun (formSize fun i : Fin 3 => components w i.succ)) 2
        (frameVolume e) :=
    eLpNorm_mono_enorm fun x => (enorm_selfDualForm_le _ _).trans (S.formSize_deriv_le x hA hc)
  have h2 : eLpNorm (formSize fun i : Fin 3 => components w i.succ) 2 (frameVolume e) ≤
      eLpNorm (formSize (components w)) 2 (frameVolume e) := eLpNorm_mono_enorm fun x => by
    simp only [enorm_eq_self, formSize, Fin.sum_univ_succ (n := 3)]
    exact le_add_self
  refine h1.trans ((S.majorant.eLpNorm_le hm one_le_two).trans
    ((mul_le_mul_right (h2.trans (eLpNorm_formSize_le w 2 _)) _).trans_eq ?_))
  ring

theorem memLp_formDeriv [CompactSpace N] : MemLp (S.formDeriv A w) 2 (frameVolume e) :=
  have := isLocallyFiniteMeasure_frameVolume he
  (continuous_selfDualForm fun i => (isConnection_deriv hA (isConnection_succ hw)
    i).1.continuous).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hv

theorem formDeriv_add : S.formDeriv A (w + v) = S.formDeriv A w + S.formDeriv A v :=
  funext fun x => by
    have h : (fun i : Fin 3 => components (w + v) i.succ) =
        (fun i => components w i.succ) + fun i => components v i.succ := rfl
    rw [formDeriv, h, S.deriv_add hA (isConnection_succ hw) (isConnection_succ hv),
      selfDualForm_add]
    rfl

theorem integral_inner_formDeriv :
    ∫ x, ⟪S.formDeriv A w x, v x⟫ ∂frameVolume e =
      ∫ x, ⟪w x, S.formDeriv A v x⟫ ∂frameVolume e := by
  have h := S.integral_inner_deriv hA (isConnection_succ hw) (isConnection_succ hv)
  have h1 : ∀ (b : Fin 3 → N → ℍ[ℝ]) (a : N → FormSpace) (x : N),
      ⟪selfDualForm b x, a x⟫ = ∑ i, ⟪b i x, components a i.succ x⟫ := fun b a x => by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp [selfDualForm, components]
  have h2 : ∀ (b : Fin 3 → N → ℍ[ℝ]) (a : N → FormSpace) (x : N),
      ⟪a x, selfDualForm b x⟫ = ∑ i, ⟪components a i.succ x, b i x⟫ := fun b a x => by
    rw [real_inner_comm, h1]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  simpa only [formDeriv, h1, h2] using h

omit hA hw hv

variable [CompactSpace N] [T2Space N] [Fintype G]

variable (q he) in
/-- The smooth forms as square integrable ones. -/
def smoothForm : ↥(smoothTwisted (twistForm q) imaginaryForms he) →ₗ[ℝ]
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :=
  (twistedValue (twistForm q) imaginaryForms he).toLinearMap ∘ₗ
    smoothJet (twistForm q) imaginaryForms he

omit [CompactSpace N] [T2Space N] [Fintype G] in
theorem coeFn_smoothForm (w : ↥(smoothTwisted (twistForm q) imaginaryForms he)) :
    (smoothForm he q w).1 =ᵐ[frameVolume e] w.1 := by
  filter_upwards [(isSmoothJet_smoothJet w).ae_eq, coeFn_jetValue he
    (smoothJet (twistForm q) imaginaryForms he w).1] with x h1 h2
  exact h2.trans (congrArg Prod.fst h1)

/-- The smooth twisted forms are dense in those of class `L²_1`. -/
theorem denseRange_smoothJet_twistForm (ht : IsTwist e q) :
    DenseRange (smoothJet (twistForm q) imaginaryForms he) := by
  have hτ : IsExhaustion e fun _ : N => (0 : ℝ) :=
    ⟨contMDiff_const, fun _ => (isClosed_le continuous_const continuous_const).isCompact,
      0, fun x i => by rw [frameDeriv_fun_const, abs_zero]⟩
  exact denseRange_smoothJet ht (isTwistedSymbol_sliceSymbol ht).source.isTwistedProjection hτ

/-- The smooth twisted forms are dense. -/
theorem denseRange_smoothForm (ht : IsTwist e q) : DenseRange (smoothForm he q) :=
  (denseRange_twistedValue ht (isTwistedSymbol_sliceSymbol ht).source).comp
    (denseRange_smoothJet_twistForm ht) (twistedValue _ _ he).continuous

omit [T2Space N] [Fintype G]

variable (S) in
/-- The derivative on smooth forms with values in the square integrable ones. -/
def smoothOperator (hA : IsConnection I q A) :
    ↥(smoothTwisted (twistForm q) imaginaryForms he) →ₗ[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) where
  toFun w := ⟨(memLp_formDeriv (S := S) hA w.2).toLp _, _, MemLp.coeFn_toLp _,
    isCarried_formDeriv hA w.2⟩
  map_add' w v :=
    have h := memLp_formDeriv (S := S) hA w.2
    have h' := memLp_formDeriv (S := S) hA v.2
    Subtype.ext ((MemLp.toLp_congr (memLp_formDeriv (S := S) hA (w + v).2) (h.add h')
      (ae_of_all _ (congrFun (formDeriv_add hA w.2 v.2)))).trans (MemLp.toLp_add h h'))
  map_smul' c w :=
    have h := memLp_formDeriv (S := S) hA w.2
    Subtype.ext ((MemLp.toLp_congr (memLp_formDeriv (S := S) hA (c • w).2) (h.const_smul c)
      (ae_of_all _ (congrFun (formDeriv_smul hA w.2 c)))).trans (MemLp.toLp_const_smul c h))

theorem norm_smoothOperator_le (hA : IsConnection I q A)
    (w : ↥(smoothTwisted (twistForm q) imaginaryForms he)) :
    ‖S.smoothOperator hA w‖ ≤ 4 * S.majorant.bound * ‖smoothForm he q w‖ := by
  have h0 := eLpNorm_congr_ae (p := 2) (coeFn_smoothForm w)
  have h1 := eLpNorm_formDeriv_le (S := S) hA w.2
  rw [← h0] at h1
  have h2 := ENNReal.toReal_mono (by finiteness [(Lp.memLp (smoothForm he q w).1).2]) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def,
    ← Lp.norm_toLp _ (memLp_formDeriv (S := S) hA w.2)] at h2
  exact h2

variable (S) in
/-- **The derivative of the term** as an operator on square integrable forms. -/
def operator (hA : IsConnection I q A) :
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :=
  (S.smoothOperator hA).extendOfNorm (smoothForm he q)

variable [T2Space N] [Fintype G] (ht : IsTwist e q) (hA : IsConnection I q A)

include ht

/-- Its values at smooth forms. -/
theorem coeFn_operator (hw : w ∈ smoothTwisted (twistForm q) imaginaryForms he)
    {u : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e))}
    (hu : u.1 =ᵐ[frameVolume e] w) :
    (S.operator hA u).1 =ᵐ[frameVolume e] S.formDeriv A w := by
  obtain rfl : smoothForm he q ⟨w, hw⟩ = u :=
    Subtype.ext (Lp.ext ((coeFn_smoothForm ⟨w, hw⟩).trans hu.symm))
  rw [operator, LinearMap.extendOfNorm_eq (denseRange_smoothForm ht)
    ⟨_, norm_smoothOperator_le hA⟩]
  exact MemLp.coeFn_toLp (memLp_formDeriv hA hw)

theorem coeFn_operator_twistedValue {L : TwistedJets (twistForm q) imaginaryForms he}
    (hL : IsSmoothJet L w) :
    (S.operator hA (twistedValue (twistForm q) imaginaryForms he L)).1 =ᵐ[frameVolume e]
      S.formDeriv A w := by
  refine coeFn_operator ht hA ⟨L, hL⟩ ?_
  filter_upwards [hL.ae_eq, coeFn_jetValue he L.1] with x h1 h2
  exact h2.trans (congrArg Prod.fst h1)

/-- A linear map with the values of the derivative at the smooth forms is the operator. -/
theorem eq_operator {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e))}
    (hK : ∀ w : ↥(smoothTwisted (twistForm q) imaginaryForms he),
      (K (smoothForm he q w)).1 =ᵐ[frameVolume e] S.formDeriv A w.1) : K = S.operator hA := by
  refine DFunLike.coe_injective ((denseRange_smoothForm (he := he) ht).equalizer K.continuous
    (S.operator hA).continuous (funext fun w => Subtype.ext (Lp.ext ?_)))
  exact (hK w).trans (coeFn_operator ht hA w.2 (coeFn_smoothForm w)).symm

/-- The operator of a combination of two terms. -/
theorem operator_eq_add {S' S'' : SliceTerm he q} {r r' : ℝ} (h : ∀ a, IsConnection I q a →
    ∀ i x, S.deriv A a i x = r • S'.deriv A a i x + r' • S''.deriv A a i x) :
    S.operator hA = r • S'.operator hA + r' • S''.operator hA := by
  refine (eq_operator ht hA fun w => ?_).symm
  set u := smoothForm he q w
  filter_upwards [Lp.coeFn_add (r • S'.operator hA u).1 (r' • S''.operator hA u).1,
    Lp.coeFn_smul r (S'.operator hA u).1, Lp.coeFn_smul r' (S''.operator hA u).1,
    coeFn_operator (S := S') ht hA w.2 (coeFn_smoothForm w),
    coeFn_operator (S := S'') ht hA w.2 (coeFn_smoothForm w)] with x h1 h2 h3 h4 h5
  refine h1.trans ((congrArg₂ (· + ·) (h2.trans (congrArg (r • ·) h4))
    (h3.trans (congrArg (r' • ·) h5))).trans ?_)
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [formDeriv, selfDualForm]
  · simp [formDeriv, selfDualForm, h _ (isConnection_succ w.2)]

/-- **The derivative is symmetric.** -/
theorem operator_mem_symmOps : S.operator hA ∈ symmOps _ := by
  intro u v
  refine (denseRange_smoothForm (he := he) ht).induction_on₂ (p := fun u v =>
    ⟪S.operator hA u, v⟫ = ⟪u, S.operator hA v⟫) ?_ (fun w v => ?_) u v
  · exact isClosed_eq (((S.operator hA).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((S.operator hA).continuous.comp continuous_snd))
  · have h1 := coeFn_operator (S := S) ht hA w.2 (coeFn_smoothForm w)
    have h2 := coeFn_operator (S := S) ht hA v.2 (coeFn_smoothForm v)
    refine Eq.trans (integral_congr_ae ?_) ((integral_inner_formDeriv (S := S) hA w.2 v.2).trans
      (integral_congr_ae ?_))
    · filter_upwards [h1, coeFn_smoothForm v] with x h3 h4
      exact congrArg₂ (fun a b : FormSpace => ⟪a, b⟫) h3 h4
    · filter_upwards [h2, coeFn_smoothForm w] with x h3 h4
      exact (congrArg₂ (fun a b : FormSpace => ⟪a, b⟫) h4 h3).symm

theorem norm_operator_le : ‖S.operator hA‖ ≤ 4 * S.majorant.bound :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_smoothForm ht) (by positivity)
    (norm_smoothOperator_le hA)

end SliceTerm

end FurtherProofs.PropertyP
