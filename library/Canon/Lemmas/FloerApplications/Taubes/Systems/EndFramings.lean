/-
Framings of the operator of an end have one sign.
-/
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CanonicalFraming
import Canon.Lemmas.FloerApplications.Taubes.Surface.WeightedCylinder
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.ExistsRegular
import Canon.Lemmas.FloerApplications.Taubes.Systems.LineSigns

/-!
# The signs of framings of an end

The operator of an end acts on functions that decay exponentially. After the product with an
exponential it belongs to an equation on the cylinder for square integrable functions, which has a
sign with further unknowns and equations. These are unknowns and equations for the operator of the
end, too. So each framing of this operator has a sign, which does not depend on the choices.

## Main results

* `FarFloer.Taubes.CylinderSystem.IsRegular.reads`: regular equations read the weighted unknowns and
  equations.
* `FarFloer.Taubes.IsEndPotential.isFraming`: framings on functions that decay at one rate.
* `FarFloer.Taubes.AreLoopSigns.relSign_mul_signBy_eq`: the sign of a framing is well defined.
* `FarFloer.Taubes.AreLoopSigns.exists_hasEndSign`: **framings have exactly one sign.**
-/

open Complex EmbeddedContact Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open SingularInstanton (Border relSign)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {r δ : ℝ} {b : ValueBorder (ℝ × ℝ)}

section Reads

/-- The products of test functions with an exponential decay. -/
theorem exp_neg_mul_mem_decayingFields {w : ℝ × ℝ → ℂ} (hw : w ∈ testFunctions) (r : ℝ) :
    (fun s t => Real.exp (-(r * s)) * w (s, t) : CylinderField) ∈ decayingFields δ := by
  obtain ⟨h1, h2, R, hR⟩ := hw
  have h3 : IsPeriodicField fun s t => w (s, t) := ⟨h1, h2⟩
  exact mem_decayingFields_of_forall_eq_zero (GaugeAnalysis.isPeriodicField_axis_mul
    (φ := fun s => Real.exp (-(r * s))) (by fun_prop) h3) (R := R)
      fun s t hs => by rw [hR s t hs.le, mul_zero]

variable (hr : 0 < r) (hrδ : r < δ)

/-- After the product with the exponential they are the test functions. -/
theorem weightedSquare_value_exp {w : ℝ × ℝ → ℂ} (hw : w ∈ testFunctions) :
    (weightedSquare hr hrδ).value ⟨_, exp_neg_mul_mem_decayingFields hw r⟩ = cylinderVector w := by
  rw [cylinderVector, dif_pos (memLp_onCylinder hw)]
  refine MemLp.toLp_congr (memLp_expWeight hr hrδ (exp_neg_mul_mem_decayingFields hw r)) _
    (.of_forall fun p => ?_)
  simp only [onCylinder]
  rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one, one_mul]

/-- The weighted equations are inner products of square integrable functions. -/
theorem weightedCylinder_Q (hb : b.IsTest) (f : decayingFields δ) (i : Fin b.n) :
    (b.weightedCylinder r).Q f i =
      ⟪cylinderVector (b.equation i), (weightedSquare hr hrδ).value f⟫ := by
  have hw : b.equation i ∈ testFunctions := hb _ (.inr ⟨i, rfl⟩)
  rw [cylinderVector, dif_pos (memLp_onCylinder hw), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_onCylinder hw).coeFn_toLp, (memLp_expWeight hr hrδ f.2).coeFn_toLp]
    with p h1 h2
  exact congrArg₂ (⟪·, ·⟫) h1.symm h2.symm

/-- **Regular equations read the weighted unknowns and equations.** -/
theorem CylinderSystem.IsRegular.reads {a : ℝ × ℝ → ℂ →L[ℝ] ℂ} {L : ℤˣ → ℝ → ℂ →L[ℝ] ℂ}
    (h : CylinderSystem.IsRegular ⟨a, L, b⟩) (hb : b.IsTest) :
    (weightedSquare hr hrδ).Reads (periodicMap a) (b.weightedCylinder r).ψ (b.weightedCylinder r).Q
      (b.weightedCylinder r).M (CylinderSystem.operator ⟨a, L, b⟩) := by
  have hw (i : Fin b.m) : b.unknown i ∈ testFunctions := hb _ (.inl ⟨i, rfl⟩)
  refine ⟨⟨fun i => exp_neg_mul_mem_decayingFields (hw i) r, fun x p => ?_⟩, h.isInvertible,
    .id ℝ _, by simp [ContinuousLinearMap.det], fun z u y hu hz => ?_⟩
  · have h1 : (CylinderSystem.operator ⟨a, L, b⟩ (x, p)).1 =
        periodicMap a x + ∑ i : Fin b.m, p i • cylinderVector (b.unknown i) := rfl
    exact h1.trans (congrArg (periodicMap a x + ·) (Finset.sum_congr rfl fun i _ =>
      congrArg (p i • ·) (weightedSquare_value_exp hr hrδ (hw i)).symm))
  · let v (i : Fin (b.weightedCylinder r).n) : ℝ :=
      ⟪cylinderVector (b.equation i), (weightedSquare hr hrδ).incl z.1⟫
    have h1 : (CylinderSystem.operator ⟨a, L, b⟩ z).2 =
      v + (b.weightedCylinder r).M.mulVec z.2 := rfl
    refine Eq.trans (congrArg (· + _) (funext fun i => ?_)) (h1.symm.trans (congrArg Prod.snd hz))
    exact (weightedCylinder_Q hr hrδ hb u i).trans (congrArg (⟪_, ·⟫) hu.symm)

end Reads

/-- The weighted equations are linear. -/
theorem isLinearMap_weightedCylinder (hb : b.IsTest) (r : ℝ) :
    IsLinearMap ℝ fun u : cylinderSubmodule => (b.weightedCylinder r).Q u := by
  have h1 (i : Fin b.n) (u : cylinderSubmodule) : Integrable (fun p => ⟪onCylinder (b.equation i) p,
      onCylinder (fun q => (Real.exp (r * q.1) * u.1 q.1 q.2 : ℂ)) p⟫)
        circleMetric.cylinder.volume := by
    obtain ⟨h1, h2, R, hR⟩ := hb _ (.inr ⟨i, rfl⟩)
    obtain ⟨δ, -, hu⟩ := exists_mem_decayingFields u.2
    refine ((contMDiff_onCylinder h1 h2).continuous.inner
      (contMDiff_expWeight hu r).continuous).integrable_of_hasCompactSupport
        (.intro ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) fun p hp => ?_)
    have h3 : onCylinder (b.equation i) p = 0 := hR _ _ (by
      by_contra! h
      exact hp ⟨⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, mem_univ _⟩)
    exact (congrArg (⟪·, _⟫) h3).trans (inner_zero_left _)
  refine ⟨fun u v => funext fun i => ?_, fun c u => funext fun i => ?_⟩
  · refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_)) (integral_add (h1 i u) (h1 i v))
    exact (congrArg (⟪_, ·⟫) (mul_add _ _ _)).trans (inner_add_right _ _ _)
  · refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_)) (integral_const_mul c _)
    exact (congrArg (⟪_, ·⟫) (mul_smul_comm c (Real.exp (r * p.1) : ℂ) _)).trans
      (real_inner_smul_right _ _ _)

variable {S : ℝ → ℝ → ℂ →L[ℝ] ℂ} {A B : ℝ → ℂ →L[ℝ] ℂ}

/-- **Framings on functions that decay at one rate** are framings of the operator of an end. -/
theorem IsEndPotential.isFraming (h : IsEndPotential S A B) (hn : ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential (fun t => A t - c • .id ℝ ℂ) ∧
        IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ) (hδ : 0 < δ)
    {f : Border CylinderField CylinderField} (hQ : IsLinearMap ℝ fun u : cylinderSubmodule => f.Q u)
    (hf : f.IsFraming (cylinderOperator S) (decayingFields δ) (decayingFields δ) univ) :
    f.IsFraming (cylinderOperator S) cylinderFields cylinderFields univ := by
  refine ⟨fun j => decayingFields_le hδ (hf.1 j), fun _ => trivial,
    fun u hu v hv => hQ.map_add ⟨u, hu⟩ ⟨v, hv⟩, fun c u hu => hQ.map_smul c ⟨u, hu⟩,
      fun w hw y => ?_⟩
  obtain ⟨δ', hδ', hw'⟩ := exists_mem_decayingFields hw
  -- the right-hand side and the vectors decay at a common rate
  have h0 : 0 < min δ δ' := lt_min hδ hδ'
  have hn' (c : ℝ) (hc : c ∈ Ioc 0 (min δ δ')) := hn c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  have h1 := half_pos h0
  have h2 := half_lt_self h0
  obtain ⟨h3, h4⟩ := hn' _ ⟨h1, h2.le⟩
  have h5 : f.IsFraming (cylinderOperator S) (decayingFields (min δ δ'))
      (decayingFields (min δ δ')) {q | IsLinearMap ℝ fun u : cylinderSubmodule => q u} :=
    (h.realises hn' h1 h2).isFraming_of_le (h.isFredholm h3 h4)
      (fun u hu => h.gains hn hδ u (decayingFields_le h0 hu))
      (monotone_decayingFields (min_le_left _ _)) (denseRange_expValue h1 h2 (min_le_left _ _))
      (fun q hq => (hq.mk' _ ∘ₗ Submodule.inclusion (decayingFields_le h0)).isLinear)
      ⟨hf.1, fun k => ⟨fun u v => congrFun (hQ.map_add u v) k,
        fun c u => congrFun (hQ.map_smul c u) k⟩, hf.2.2⟩
  have h6 := monotone_decayingFields (min_le_right δ δ') hw'
  obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := h5.2.2.2.2 w h6 y
  refine ⟨x, ⟨decayingFields_le h0 hx, hx'⟩, fun z hz => hu z ⟨h.gains hn' h0 _ hz.1 ?_, hz.2⟩⟩
  rw [eq_sub_of_add_eq (congrArg Prod.fst hz.2 : cylinderOperator S z.1 + ∑ j, z.2 j • f.ψ j = w)]
  exact sub_mem h6 (sum_mem fun j _ => Submodule.smul_mem _ _ (h5.1 j))

section Signs

variable (h : IsEndPotential S A B) (hn : ∀ c ∈ Ioc 0 δ,
  IsNondegeneratePotential (fun t => A t - c • .id ℝ ℂ) ∧
    IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ) (hr : r ∈ Ioo 0 δ)
  {L : ℤˣ → ℝ → ℂ →L[ℝ] ℂ}

include h hn hr

/-- **Weighted unknowns and equations** frame the operator of an end. -/
theorem IsEndPotential.isFraming_weightedCylinder (hb : b.IsTest)
    (hℓ : CylinderSystem.IsRegular ⟨fun q => S q.1 q.2 - r • .id ℝ ℂ, L, b⟩) :
    (b.weightedCylinder r).IsFraming (cylinderOperator S) (decayingFields δ) (decayingFields δ)
      univ := by
  have h1 : IsLinearMap ℝ fun u : decayingFields δ => (b.weightedCylinder r).Q u :=
    ((isLinearMap_weightedCylinder hb r).mk' _ ∘ₗ
      Submodule.inclusion (decayingFields_le (hr.1.trans hr.2))).isLinear
  obtain ⟨h2, -, h3⟩ := (hℓ.reads hr.1 hr.2 hb).isUniquelySolvable
    (h.realises_weightedSquare hn hr.1 hr.2) h1
  exact ⟨h2, fun _ => trivial, fun u hu v hv => h1.map_add ⟨u, hu⟩ ⟨v, hv⟩,
    fun c u hu => h1.map_smul c ⟨u, hu⟩, h3⟩

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ dg)

include hσ

/-- **The sign of a framing** does not depend on the weighted unknowns and equations. -/
theorem AreLoopSigns.relSign_mul_signBy_eq {g : Border CylinderField CylinderField}
    (hg : g.IsFraming (cylinderOperator S) cylinderFields cylinderFields univ)
    {b' : ValueBorder (ℝ × ℝ)} (hb : b.IsTest) (hb' : b'.IsTest)
    (hℓ : CylinderSystem.IsRegular ⟨fun q => S q.1 q.2 - r • .id ℝ ℂ, L, b⟩)
    (hℓ' : CylinderSystem.IsRegular ⟨fun q => S q.1 q.2 - r • .id ℝ ℂ, L, b'⟩) :
    relSign (cylinderOperator S) cylinderFields cylinderFields univ g (b.weightedCylinder r) *
        CylinderSystem.signBy σ₀ ⟨fun q => S q.1 q.2 - r • .id ℝ ℂ, L, b⟩ =
      relSign (cylinderOperator S) cylinderFields cylinderFields univ g (b'.weightedCylinder r) *
        CylinderSystem.signBy σ₀ ⟨fun q => S q.1 q.2 - r • .id ℝ ℂ, L, b'⟩ := by
  have hδ := hr.1.trans hr.2
  have hlin : IsLinearMap ℝ fun u : cylinderSubmodule => cylinderOperator S u :=
    SingularInstanton.IsLinearOn.isLinearMap (U0 := cylinderSubmodule)
      (isLinearOn_cylinderOperator S)
  have h1 := h.isFraming_weightedCylinder hn hr hb hℓ
  have h1' := h.isFraming_weightedCylinder hn hr hb' hℓ'
  have h2 := h.isFraming hn hδ (isLinearMap_weightedCylinder hb r) h1
  have h2' := h.isFraming hn hδ (isLinearMap_weightedCylinder hb' r) h1'
  let R := relSign (cylinderOperator S) cylinderFields cylinderFields univ
  have h3 : R (b.weightedCylinder r) (b'.weightedCylinder r) = CylinderSystem.signBy σ₀ _ *
      CylinderSystem.signBy σ₀ _ :=
    (relSign_eq_of_le (decayingFields_le hδ) h2 h2' h1 h1').symm.trans
      ((WeakSpaces.Reads.relSign_eq (h.realises_weightedSquare hn hr.1 hr.2)
        (CylinderSystem.isFredholm_of_mem hℓ.periodicMap_mem) h1 h1' (hℓ.reads hr.1 hr.2 hb)
          (hℓ'.reads hr.1 hr.2 hb')).trans (hσ.signBy_mul_signBy hℓ hℓ' rfl).symm)
  have hi {f g : Border CylinderField CylinderField}
      (hf : f.IsFraming (cylinderOperator S) cylinderFields cylinderFields univ)
      (hg : g.IsFraming (cylinderOperator S) cylinderFields cylinderFields univ) :
      f.n + g.m = g.n + f.m :=
    Border.IsFraming.index_eq (U0 := cylinderSubmodule) (T0 := cylinderSubmodule) hlin hf hg
  have h4 : R g (b.weightedCylinder r) * R (b.weightedCylinder r) (b'.weightedCylinder r) =
      R g (b'.weightedCylinder r) := SingularInstanton.relSign_mul (U0 := cylinderSubmodule)
    (T0 := cylinderSubmodule) hlin hg h2 h2' (hi hg h2) (hi h2 h2')
  change R g _ * _ = R g _ * _
  rw [← h4, h3, mul_assoc, mul_assoc, hσ.signBy_mul_self hℓ', mul_one]

end Signs

section Switched

variable {r : ℝ} {A B : ℝ → ℂ →L[ℝ] ℂ}

/-- **Regular equations** for the operator of an end. -/
theorem exists_isRegular_switchedPotential (hA : Ends.IsSymmetricLoop A)
    (hB : Ends.IsSymmetricLoop B) (hAr : IsNondegeneratePotential fun t => A t - r • .id ℝ ℂ)
    (hBr : IsNondegeneratePotential fun t => B t - r • .id ℝ ℂ) :
    ∃ b : ValueBorder (ℝ × ℝ), b.IsTest ∧
      CylinderSystem.IsRegular ⟨fun q => switchedPotential A B q.1 q.2 - r • .id ℝ ℂ,
        fun τ t => (if τ = 1 then A t else B t) - r • .id ℝ ℂ, b⟩ := by
  have h1 := (isEndPotential_switchedPotential hA hB).sub_smul r
  refine CylinderSystem.exists_isRegular h1.smooth.continuous
    (fun s => h1.smooth.comp (contDiff_const.prodMk contDiff_id)) (fun s t => h1.periodic s t)
    (fun τ => ?_) ⟨1, fun τ s t hs => congrArg (· - _) ?_⟩ <;>
  rcases Int.units_eq_one_or τ with rfl | rfl
  · simpa using ⟨isSymmetricLoop_sub_smul hA r, hAr⟩
  · simpa using ⟨isSymmetricLoop_sub_smul hB r, hBr⟩
  · have h2 : -s ≤ 0 := by simpa using zero_le_one.trans hs
    rw [switchedPotential, Real.smoothTransition.zero_of_nonpos h2, if_pos rfl]
    module
  · have h2 : 1 ≤ -s := by simpa using hs
    rw [switchedPotential, Real.smoothTransition.one_of_one_le h2, if_neg (by decide)]
    module

/-- **Framings have exactly one sign.** -/
theorem AreLoopSigns.exists_hasEndSign {δ : ℝ}
    {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
    {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ dg) (hA : Ends.IsSymmetricLoop A)
    (hδ : ∀ x ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A t - x • .id ℝ ℂ) ∧
      IsNondegeneratePotential fun t => complexPart (A t) - x • .id ℝ ℂ)
    {g : Border CylinderField CylinderField}
    (hg : g.IsFraming (cylinderOperator (switchedPotential A fun t => complexPart (A t)))
      cylinderFields cylinderFields cylinderForms) (hr : r ∈ Ioo 0 δ) :
    ∃ s, HasEndSign σ₀ r A g s ∧ s * s = 1 ∧ ∀ s', HasEndSign σ₀ r A g s' → s' = s := by
  have hB := isSymmetricLoop_complexPart hA
  have h1 := isEndPotential_switchedPotential hA hB
  obtain ⟨h2, h3⟩ := hδ r ⟨hr.1, hr.2.le⟩
  obtain ⟨b, hb, hℓ⟩ := exists_isRegular_switchedPotential hA hB h2 h3
  have hg' : g.IsFraming (cylinderOperator (switchedPotential A fun t => complexPart (A t)))
      cylinderFields cylinderFields univ := ⟨hg.1, fun _ => trivial, hg.2.2⟩
  refine ⟨_, ⟨b, hb, hℓ, rfl⟩, ?_, ?_⟩
  · have h4 := SingularInstanton.isUnit_relSign (U0 := cylinderSubmodule) (T0 := cylinderSubmodule)
      (SingularInstanton.IsLinearOn.isLinearMap (U0 := cylinderSubmodule)
        (isLinearOn_cylinderOperator _)) hg'
      (h1.isFraming hδ (hr.1.trans hr.2) (isLinearMap_weightedCylinder hb r)
        (h1.isFraming_weightedCylinder hδ hr hb hℓ))
    rw [mul_mul_mul_comm, hσ.signBy_mul_self hℓ, mul_one]
    exact Int.isUnit_mul_self h4
  · rintro _ ⟨b', hb', hℓ', rfl⟩
    exact hσ.relSign_mul_signBy_eq h1 hδ hr hg' hb' hb hℓ' hℓ

end Switched

end FarFloer.Taubes
