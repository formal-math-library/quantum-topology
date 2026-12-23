/-
Charts for the classes of solutions of a path of equations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Charts
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FormalAdjoint

/-!
# Charts of the space of solutions

The zeros of the equation with time near a solution `z` are a chart for the classes of solutions
near `z`, if they are smooth, if they are not gauge equivalent to each other and if every solution
near `z` is gauge equivalent to one of them.

## Main definitions

* `FurtherProofs.PropertyP.formValue q he`: the form of a twisted jet.
* `FurtherProofs.PropertyP.SolutionSpace.IsTranslate z x y`: the solution `y` is the sum of `z`
  and `x`.

## Main result

* `FurtherProofs.PropertyP.SolutionSpace.exists_isZeroChart`: the chart.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {A₀ : Fin 4 → M → ℍ[ℝ]} [BoundarylessManifold I M]

variable (he q) in
/-- The form of a twisted jet. -/
def formValue : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    Lp FormSpace 2 (frameVolume e) :=
  jetValue he FormSpace ∘L (twistedJets (twistForm q) imaginaryForms he).subtypeL

theorem coeFn_formValue (J : TwistedJets (twistForm q) imaginaryForms he) :
    formValue q he J =ᵐ[frameVolume e] fun x => (J.1.1 x).1 :=
  coeFn_jetValue he J.1

theorem IsSmoothJet.coeFn_formValue {J : TwistedJets (twistForm q) imaginaryForms he}
    {w : M → FormSpace} (h : IsSmoothJet J w) : formValue q he J =ᵐ[frameVolume e] w := by
  filter_upwards [FurtherProofs.PropertyP.coeFn_formValue J, h.ae_eq] with x h1 h2
  rw [h1, h2]

theorem injective_formValue [T2Space M] [SigmaCompactSpace M] :
    Function.Injective (formValue q he) :=
  (injective_jetValue he).comp Subtype.val_injective

namespace SolutionSpace

variable {Λ : Type*} [NormedAddCommGroup Λ] {P : Λ → Perturbation (I := I) e q}

/-- The solution `y` is the sum of the solution `z` and of `x`. -/
structure IsTranslate (z : SolutionSpace he P A₀)
    (x : Λ × TwistedJets (twistForm q) imaginaryForms he) (y : SolutionSpace he P A₀) : Prop where
  time_eq : y.time = z.time + x.1
  isSmoothJet : IsSmoothJet x.2 (toForm (y.form - z.form))

variable {z y y' : SolutionSpace he P A₀}
  {x x' : Λ × TwistedJets (twistForm q) imaginaryForms he}

theorem isTranslate_zero (z : SolutionSpace he P A₀) : z.IsTranslate 0 z where
  time_eq := (add_zero _).symm
  isSmoothJet := by
    rw [sub_self]
    exact .zero _ _ he

theorem IsTranslate.eq (h : z.IsTranslate x y) (h' : z.IsTranslate x y') : y = y' := by
  refine SolutionSpace.ext (h.time_eq.trans h'.time_eq.symm) ?_
  have h1 := congrArg components (h.isSmoothJet.eq h'.isSmoothJet)
  exact sub_left_injective h1

theorem IsTranslate.isSmoothJet_sub (h : z.IsTranslate x y) (h' : z.IsTranslate x' y') :
    IsSmoothJet (x'.2 - x.2) (toForm (y'.form - y.form)) := by
  have h1 := h'.isSmoothJet.sub h.isSmoothJet
  rwa [← toForm_sub, sub_sub_sub_cancel_right] at h1

theorem IsTranslate.difference_eq (h : z.IsTranslate x y) (h' : z.IsTranslate x' y') :
    y.difference y' = ((x' - x).1, formValue q he (x' - x).2) := by
  refine Prod.ext ?_ (Lp.ext ?_)
  · show y'.time - y.time = x'.1 - x.1
    rw [h.time_eq, h'.time_eq, add_sub_add_left_eq_sub]
  · exact (y.isNear_form y').memLp_two.coeFn_toLp.trans (h.isSmoothJet_sub h').coeFn_formValue.symm

theorem IsTranslate.edist_le {C : ℝ≥0} (hC : IsEmbedded he q C) (h : z.IsTranslate x y)
    (h' : z.IsTranslate x' y') :
    edist y y' ≤ (1 + ‖formValue q he‖₊ + C : ℝ≥0) * edist x x' := by
  have h1 := h'.isSmoothJet_sub h
  have h2 : ‖x.2 - x'.2‖ₑ ≤ edist x x' := by
    rw [← edist_eq_enorm_sub]
    exact le_max_right _ _
  rw [edist_def]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [h.time_eq, h'.time_eq, edist_add_left]
    refine (le_max_left _ _ : _ ≤ edist x x').trans (le_mul_of_one_le_left' ?_)
    exact_mod_cast (le_add_right (le_add_right le_rfl) : 1 ≤ 1 + ‖formValue q he‖₊ + C)
  · rw [← eLpNorm_congr_ae h1.coeFn_formValue, ← Lp.enorm_def]
    refine ((formValue q he).le_opENorm _).trans (mul_le_mul' ?_ h2)
    rw [enorm_eq_nnnorm]
    exact_mod_cast le_add_right (le_add_left le_rfl)
  · refine (h1.eLpNorm_le hC).trans (mul_le_mul' ?_ h2)
    exact_mod_cast le_add_left le_rfl

section Chart

variable {κ : Type*} [Fintype κ] {Q : κ → Perturbation (I := I) e q} [NormedSpace ℝ Λ]
  {c : κ → Λ → ℝ} (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N)
  (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) [SigmaCompactSpace M] [T2Space M] [Fintype G] {C : ℝ≥0}
  [ht : Fact (IsTwist e q)] (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (z : SolutionSpace he P A₀)

theorem equation_zero : z.equation hP hN hA₀ ht.out hC hd 0 = 0 :=
  (pathMap_inl hP ht.out _ hC hd _ _ 0).trans (by simp)

/-- The linearised equation at nearby solutions. -/
theorem IsTranslate.linearisation_eq {y : SolutionSpace he P A₀}
    {x : Λ × TwistedJets (twistForm q) imaginaryForms he} (h : z.IsTranslate x y) :
    y.linearisation hP hN hA₀ ht.out hC hd = pathDerivNear ht.out z.isSolution.isConnection hC hd hP
      (z.memLp_deformationPotential hN hA₀) z.time x := by
  have hm := y.memLp_deformationPotential hN hA₀
  obtain ⟨s, J⟩ := x
  obtain ⟨t, A, hA, hn⟩ := y
  obtain ⟨rfl, h2⟩ := h
  generalize hw : toForm (A - z.form) = w at h2
  obtain rfl : A = z.form + components w := by
    rw [← hw]
    exact (add_sub_cancel _ _).symm
  exact pathDeriv_add ht.out z.isSolution.isConnection hC hd h2 hP _ hm _ _

/-- The derivative of the equation with time near a solution. -/
theorem hasFDerivAt_equation : HasFDerivAt (z.equation hP hN hA₀ ht.out hC hd)
    (z.linearisation hP hN hA₀ ht.out hC hd) 0 :=
  hasFDerivAt_pathMap hP ht.out _ hC hd _ _

/-- **The linearised equation is continuous** in the solution. -/
theorem tendsto_linearisation {α : Type*} {𝓕 : Filter α}
    {x : α → Λ × TwistedJets (twistForm q) imaginaryForms he} {y : α → SolutionSpace he P A₀}
    (hx : Tendsto x 𝓕 (𝓝 0)) (h : ∀ᶠ a in 𝓕, z.IsTranslate (x a) (y a)) :
    Tendsto (fun a => (y a).linearisation hP hN hA₀ ht.out hC hd) 𝓕
      (𝓝 (z.linearisation hP hN hA₀ ht.out hC hd)) := by
  rw [z.isTranslate_zero.linearisation_eq hP hN hA₀ hC hd]
  refine (((continuous_pathDerivNear ht.out _ hC hd hP _ _).tendsto 0).comp hx).congr' ?_
  filter_upwards [h] with a ha
  exact (ha.linearisation_eq hP hN hA₀ hC hd).symm

/-- **The zeros near a solution are a chart** for the classes of solutions near it. -/
theorem exists_isZeroChart {P : ℝ → Perturbation (I := I) e q} {c : κ → ℝ → ℝ}
    (hP : IsPerturbationPath P Q c) (z : SolutionSpace he P A₀) {δ : ℝ} (hδ : 0 < δ)
    (hsmooth : ∀ x ∈ Metric.ball 0 δ, z.equation hP hN hA₀ ht.out hC hd x = 0 →
      ∃ y, z.IsTranslate x y)
    (habs : ∀ ε > 0, ∀ᶠ y in 𝓝 z, ∃ x ∈ Metric.ball 0 ε,
      z.equation hP hN hA₀ ht.out hC hd x = 0 ∧
        ∃ y', z.IsTranslate x y' ∧ ∃ g : nearGauge e q A₀, g • y' = y)
    (hinj : ∀ x ∈ Metric.ball 0 δ, ∀ x' ∈ Metric.ball 0 δ,
      z.equation hP hN hA₀ ht.out hC hd x = 0 → z.equation hP hN hA₀ ht.out hC hd x' = 0 →
        ∀ y y', z.IsTranslate x y → z.IsTranslate x' y' →
          (∃ g : nearGauge e q A₀, g • y = y') → x = x') :
    ∃ (U : Set (ℝ × TwistedJets (twistForm q) imaginaryForms he))
      (χ : ℝ × TwistedJets (twistForm q) imaginaryForms he → SolutionSpace he P A₀),
      Invariance.IsZeroChart (nearGauge e q A₀) edist (formValue q he) difference z U
        (z.equation hP hN hA₀ ht.out hC hd) χ ∧
      ∀ x ∈ U, z.equation hP hN hA₀ ht.out hC hd x = 0 → z.IsTranslate x (χ x) := by
  classical
  set Ψ := z.equation hP hN hA₀ ht.out hC hd
  set χ : ℝ × TwistedJets (twistForm q) imaginaryForms he → SolutionSpace he P A₀ := fun x =>
    if h : ∃ y, z.IsTranslate x y then h.choose else z
  have hχ : ∀ {x y}, z.IsTranslate x y → χ x = y := fun {x y} h => by
    have h1 : ∃ y, z.IsTranslate x y := ⟨y, h⟩
    simp only [χ, dif_pos h1]
    exact h1.choose_spec.eq h
  have hχ' : ∀ x ∈ Metric.ball 0 δ, Ψ x = 0 → z.IsTranslate x (χ x) := fun x hx h => by
    obtain ⟨y, hy⟩ := hsmooth x hx h
    rwa [hχ hy]
  have hsub : ∀ x ∈ Metric.ball 0 δ, ∀ x' ∈ Metric.ball 0 δ, Ψ x = 0 → Ψ x' = 0 →
      (χ x).difference (χ x') = ((x' - x).1, formValue q he (x' - x).2) :=
    fun x hx x' hx' h h' => (hχ' x hx h).difference_eq (hχ' x' hx' h')
  have hdist : ∀ x ∈ Metric.ball 0 δ, ∀ x' ∈ Metric.ball 0 δ, Ψ x = 0 → Ψ x' = 0 →
      edist (χ x) (χ x') ≤ (1 + ‖formValue q he‖₊ + C : ℝ≥0) * edist x x' :=
    fun x hx x' hx' h h' => (hχ' x hx h).edist_le hC (hχ' x' hx' h')
  refine ⟨Metric.ball 0 δ, χ, {
    isOpen := Metric.isOpen_ball
    zero_mem := Metric.mem_ball_self hδ
    contDiffOn := (contDiff_pathMap hP ht.out _ hC hd _ _).contDiffOn
    map_zero := z.equation_zero hP hN hA₀ hC hd
    centre := hχ z.isTranslate_zero
    fst_eq := fun x hx h => by
      show (χ x).time - z.time = x.1
      rw [(hχ' x hx h).time_eq, add_sub_cancel_left]
    continuousOn := LipschitzOnWith.continuousOn fun x hx x' hx' =>
      hdist x hx.1 x' hx'.1 hx.2 hx'.2
    dist_le := ⟨_, hdist⟩
    hasFDerivWithinAt := ⟨fun _ => formValue q he, tendsto_const_nhds, fun x hx h => by
      refine (((ContinuousLinearMap.id ℝ ℝ).prodMap (formValue q he)).hasFDerivWithinAt.comp x
        ((hasFDerivWithinAt_id x _).sub_const x) (mapsTo_univ _ _)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Metric.isOpen_ball.mem_nhds hx)] with x' h' hx' using hsub x hx x' hx' h h'
      · exact hsub x hx x hx h h⟩
    absorbing := fun N hN => by
      obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
      filter_upwards [habs ε hε] with y ⟨x, hx, h, y', hy', hg⟩
      exact ⟨x, hεN hx, h, by rwa [hχ hy']⟩
    injective := fun x hx x' hx' h h' hg =>
      hinj x hx x' hx' h h' _ _ (hχ' x hx h) (hχ' x' hx' h') hg }, hχ'⟩

end Chart

end SolutionSpace

end FurtherProofs.PropertyP
