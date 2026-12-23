/-
The crossing value of systems and tethers carried through an open embedding.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CrossingValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Transport
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.MovedSection

/-!
# The carried crossing value

An open embedding of positive Jacobian carries systems, tethers, fields and sections; the field by
the derivative, the section by the fourth power of the complex linear part.  The crossing value of
the carried data is that of the original up to a quarter of two whole numbers, one for each
system, that depend on the system and its base angles alone.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsCarriedData f I I' U`: the data agree through `f` on `U`.
* `FloerTheory.AbsoluteGrading.carriedTurns`: the whole number of one system.
* `FloerTheory.AbsoluteGrading.Tether.map`: the carried tether.

## Main results

* `FloerTheory.AbsoluteGrading.crossingValue_carried`: the carried crossing value.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.Increment
  HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk SymmetricProductSpace
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T] {d : ℕ}

/-- The velocity of a carried curve is the image of the velocity. -/
theorem velocity_map {f : S → T} {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {s : Circle}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c s)) :
    velocity (f ∘ c) s = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c s) : ℂ →L[ℝ] ℂ) (velocity c s) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c (s * Circle.exp 0)) := by simpa using hf
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  have hc' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (fun θ => c (Circle.exp θ₀ * Circle.exp θ)) 0 := by
    simp only [← Circle.exp_add]
    exact ((hc.comp (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 fun θ => θ₀ + θ from
      (contDiff_const.add contDiff_id).contMDiff)).mdifferentiable one_ne_zero) 0
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (f := fun θ => c (Circle.exp θ₀ * Circle.exp θ)) (g := f) 0 hd hc'
  rw [Circle.exp_zero, mul_one] at h
  rw [MOV.velocity_eq_mfderiv (hd.comp (f := fun θ => c (Circle.exp θ₀ * Circle.exp θ)) 0 hc'),
    MOV.velocity_eq_mfderiv hc']
  exact congrArg (fun L => L (1 : ℝ)) h

/-- The tether carried by a map. -/
def Tether.map (f : S → T) (τ : Tether S d) : Tether T d :=
  ⟨τ.base, Finsupp.mapDomain (fun γ => f ∘ γ) τ.chain⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T] [ChartedSpace ℂ T] in
/-- Carried arcs are the arcs of the carried curves. -/
theorem mapDomain_arcs (f : S → T) (g : Fin d → Circle → S) (p q : Fin d → ℝ) :
    Finsupp.mapDomain (fun γ => f ∘ γ) (arcs g p q) = arcs (fun k => f ∘ g k) p q := by
  simp only [arcs, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  rfl

omit [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T] [ChartedSpace ℂ T] in
/-- The position of a carried tether is the carried position. -/
theorem position_map (f : S → T) (τ : Tether S d) (g : Fin d → Circle → S) (θ : Fin d → ℝ) :
    position (τ.map f) (fun k => f ∘ g k) θ =
      Finsupp.mapDomain (fun γ => f ∘ γ) (position τ g θ) := by
  rw [position, position, Finsupp.mapDomain_add, mapDomain_arcs]
  rfl

/-- The data on the two surfaces agree through the map on the set: the times are equal, the pushes
agree at them, the field is carried by the derivative and the section by the fourth power of the
complex linear part. -/
structure IsCarriedData (f : OpenPartialHomeomorph S T) (I : IndexData S) (I' : IndexData T)
    (U : Set S) : Prop where
  /-- The set lies in the source. -/
  subset : U ⊆ f.source
  /-- The times. -/
  time : I'.time = I.time
  /-- The pushes. -/
  push : ∀ u, |u| = |I.time| → ∀ p ∈ U,
    I.push u p ∈ f.source ∧ I'.push u (f p) = f (I.push u p)
  /-- The fields. -/
  field : ∀ p ∈ U, I'.field (f p) =
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) (I.field p)
  /-- The sections. -/
  sect : ∀ p ∈ U, I'.sect (f p) = holFactor f p ^ 4 * I.sect p

/-- The direction of the carried field against the field turned by the complex linear part. -/
def fieldTilt (f : S → T) (V : S → ℂ) (V' : T → ℂ) (p : S) : ℂ :=
  V' (f p) / (holFactor f p * V p)

/-- Along the base angles, the turns by which the logarithm of the carried data exceeds that of
the data and that of the tilt. -/
def carriedTurns (f : S → T) (I : IndexData S) (I' : IndexData T) (g : Fin d → Circle → S)
    (base : Fin d → ℝ) : ℤ :=
  round ((fieldLog I'.field I'.sect (fun k => f ∘ g k) base base -
    fieldLog I.field I.sect g base base -
    ∑ k, 4 * Complex.log (fieldTilt f I.field I'.field (g k (Circle.exp (base k))))) /
      (2 * π * Complex.I)).re

variable [RiemannSurface S] [RiemannSurface T]

/-- The tilt is continuous where the field has no zero. -/
theorem continuousOn_fieldTilt (f : OpenPartialHomeomorph S T)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f f.source)
    (hfo : IsOrientationPreservingOn f f.source) {V : S → ℂ} {V' : T → ℂ}
    (hV : IsContinuousField V) (hV' : IsContinuousField V') :
    ContinuousOn (fieldTilt f V V') {p | p ∈ f.source ∧ V p ≠ 0} := by
  rintro x ⟨hx, hx0⟩
  refine ContinuousAt.continuousWithinAt ?_
  set c := chartAt ℂ x
  set c' := chartAt ℂ (f x)
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hc' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (f x)
  have hs : x ∈ c.source := mem_chart_source ℂ x
  have hs' : f x ∈ c'.source := mem_chart_source ℂ (f x)
  have hat : ∀ p ∈ f.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f p := fun p hp =>
    hf.contMDiffAt (f.open_source.mem_nhds hp)
  have hg : ContDiffAt ℝ 1 (c' ∘ f ∘ c.symm) (c x) := by
    obtain ⟨-, h⟩ := (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
      (by simp) (mem_maximalAtlas_real hc)) (IsManifold.maximalAtlas_subset_of_le (by simp)
      (mem_maximalAtlas_real hc')) hs hs').1 (hat x hx)
    simpa [Function.comp_def, contDiffWithinAt_univ] using h
  have hH : Continuous fun L : ℂ →L[ℝ] ℂ => clmHol L := by unfold clmHol; fun_prop
  have hden : ContinuousAt (fun p =>
      clmHol (fderiv ℝ (c' ∘ f ∘ c.symm) (c p)) * component V c p) x :=
    ((hH.continuousAt.comp (hg.continuousAt_fderiv one_ne_zero)).comp
      (c.continuousAt hs)).mul ((hV c hc).continuousAt (c.open_source.mem_nhds hs))
  have hnum : ContinuousAt (fun p => component V' c' (f p)) x :=
    ContinuousAt.comp (g := component V' c')
      ((hV' c' hc').continuousAt (c'.open_source.mem_nhds hs')) (f.continuousAt hx)
  have key : ∀ p ∈ f.source, p ∈ c.source → f p ∈ c'.source →
      clmHol (fderiv ℝ (c' ∘ f ∘ c.symm) (c p)) * component V c p =
        deriv (c' ∘ (chartAt ℂ (f p)).symm) (chartAt ℂ (f p) (f p)) * (holFactor f p * V p) := by
    intro p hp hps hps'
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ,
        L = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) := ⟨_, rfl⟩
    have hd : HasFDerivAt (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) L (chartAt ℂ p p) :=
      hL ▸ hasFDerivAt_inCharts ((hat p hp).mdifferentiableAt one_ne_zero)
    have hhol : clmHol L = holFactor f p := by rw [hL]; rfl
    rw [fderiv_chart_change (hat p hp) (IsManifold.chart_mem_maximalAtlas p) hc
      (IsManifold.chart_mem_maximalAtlas (f p)) hc' (mem_chart_source ℂ p) hps
      (mem_chart_source ℂ (f p)) hps', hd.fderiv, component]
    have e : ∀ a b : ℂ, ∀ L : ℂ →L[ℝ] ℂ, clmHol ((ContinuousLinearMap.mul ℝ ℂ a).comp
        (L.comp (ContinuousLinearMap.mul ℝ ℂ b))) = a * clmHol L * b := fun a b L => by
      have h1 : ContinuousLinearMap.mul ℝ ℂ a =
          (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ :=
        ContinuousLinearMap.ext fun v => by simp [mul_comm]
      have h2 : ContinuousLinearMap.mul ℝ ℂ b =
          (ContinuousLinearMap.toSpanSingleton ℂ b).restrictScalars ℝ :=
        ContinuousLinearMap.ext fun v => by simp [mul_comm]
      rw [h1, h2, clmHol_comp_mul]
    rw [e, chartSlope_self, chartSlope_self, hhol, mul_assoc, mul_assoc]
    congr 2
    rw [← mul_assoc, ChartChange.deriv_mul_deriv (IsManifold.chart_mem_maximalAtlas p) hc
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ p) hps (mem_chart_source ℂ p),
      ChartChange.deriv_self (mem_chart_source ℂ p), one_mul]
  refine (hnum.div hden ?_).congr ?_
  · rw [key x hx hs hs']
    exact mul_ne_zero (ChartChange.deriv_ne_zero hc' hc' hs' hs')
      (mul_ne_zero (holFactor_ne_zero (hfo x hx)) hx0)
  · filter_upwards [f.open_source.mem_nhds hx, c.open_source.mem_nhds hs,
      (f.continuousAt hx).preimage_mem_nhds (c'.open_source.mem_nhds hs')] with p hp hps hps'
    rw [Pi.div_apply, key p hp hps hps', component, fieldTilt]
    exact mul_div_mul_left _ _
      (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hc' (mem_chart_source ℂ _)
        hps')

variable {f : OpenPartialHomeomorph S T} {I : IndexData S} {I' : IndexData T} {U W : Set S}
  {W' : Set T} {z : S} {z' : T} {g g' : Fin d → Circle → S}

omit [RiemannSurface S] [RiemannSurface T] in
/-- The tilt stays in the right half plane. -/
theorem re_fieldTilt_pos (hc : IsCarriedData f I I' U)
    (hfo : IsOrientationPreservingOn f f.source) {p : S} (hp : p ∈ U) (h0 : I.field p ≠ 0) :
    0 < (fieldTilt f I.field I'.field p).re := by
  rw [fieldTilt, hc.field p hp, holFactor]
  exact re_apply_div_clmHol_pos (hfo p (hc.subset hp)) h0

omit [RiemannSurface S] [RiemannSurface T] in
/-- The ratio of the carried data is the ratio times the fourth power of the tilt. -/
theorem fieldRatio_carried (hc : IsCarriedData f I I' U)
    (hfo : IsOrientationPreservingOn f f.source) {e : Circle → S} (he : ∀ t, e t ∈ U)
    (hV0 : ∀ t, I.field (e t) ≠ 0) (t : ℝ) :
    fieldRatio I'.field I'.sect (f ∘ e) t = fieldRatio I.field I.sect e t *
      fieldTilt f I.field I'.field (e (Circle.exp t)) ^ 4 := by
  have := hV0 (Circle.exp t)
  have := holFactor_ne_zero (hfo _ (hc.subset (he (Circle.exp t))))
  simp only [fieldRatio, Function.comp_apply, fieldTilt, hc.sect _ (he _)]
  field_simp

/-- The logarithm of the carried data at any angles. -/
theorem fieldLog_carried (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f f.source)
    (hfo : IsOrientationPreservingOn f f.source) (hc : IsCarriedData f I I' U)
    (hI : IsIndexData I W z) (hI' : IsIndexData I' W' z') (hg : IsSystemData I W z g)
    (hgU : ⋃ k, range (g k) ⊆ U) (base θ : Fin d → ℝ) :
    fieldLog I'.field I'.sect (fun k => f ∘ g k) base θ = fieldLog I.field I.sect g base θ +
      ∑ k, 4 * Complex.log (fieldTilt f I.field I'.field (g k (Circle.exp (θ k)))) +
      (carriedTurns f I I' g base : ℂ) * (2 * π * Complex.I) := by
  have hU : ∀ k t, g k t ∈ U := fun k t => hgU (mem_iUnion.2 ⟨k, mem_range_self t⟩)
  have hV0 := hg.field_ne_zero
  have hw : ∀ k t, 0 < (fieldTilt f I.field I'.field (g k t)).re := fun k t =>
    re_fieldTilt_pos hc hfo (hU k t) (hV0 k t)
  have hw0 : ∀ k t, fieldTilt f I.field I'.field (g k t) ≠ 0 := fun k t e => by
    simpa [e] using hw k t
  have hwc : ∀ k, Continuous fun t : ℝ => fieldTilt f I.field I'.field (g k (Circle.exp t)) :=
    fun k => (continuousOn_fieldTilt f hf hfo hI.field hI'.field).comp_continuous
      ((hg.family.continuous k).comp Circle.exp.continuous)
      fun t => ⟨hc.subset (hU k _), hV0 k _⟩
  have hR0 : ∀ k t, fieldRatio I.field I.sect (g k) t ≠ 0 := fun k t =>
    div_ne_zero (pow_ne_zero _ (hV0 _ _)) (hg.sect_ne_zero _ _)
  have hinc : ∀ k a b, increment (fieldRatio I'.field I'.sect (f ∘ g k)) a b =
      increment (fieldRatio I.field I.sect (g k)) a b +
        (4 * Complex.log (fieldTilt f I.field I'.field (g k (Circle.exp b))) -
          4 * Complex.log (fieldTilt f I.field I'.field (g k (Circle.exp a)))) := by
    intro k a b
    rw [increment_congr fun t _ => fieldRatio_carried hc hfo (hU k) (hV0 k) t,
      increment_mul (g := fun t => fieldTilt f I.field I'.field (g k (Circle.exp t)) ^ 4)
        (continuous_fieldRatio hI.field hI.sect (hg.family.continuous k)
        (hg.sect_ne_zero k)).continuousOn (fun t _ => hR0 k t)
        ((hwc k).pow 4).continuousOn fun t _ => pow_ne_zero _ (hw0 k _),
      increment_eq (f := fun t => fieldTilt f I.field I'.field (g k (Circle.exp t)) ^ 4)
        (L := fun t => 4 * Complex.log (fieldTilt f I.field I'.field (g k (Circle.exp t))))
        (continuousOn_const.mul ((hwc k).continuousOn.clog fun t _ => Or.inl (hw k _)))
        fun t _ => by
          rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
            Complex.exp_log (hw0 k _)]]
  have hbase : Complex.exp (fieldLog I'.field I'.sect (fun k => f ∘ g k) base base -
      fieldLog I.field I.sect g base base -
      ∑ k, 4 * Complex.log (fieldTilt f I.field I'.field (g k (Circle.exp (base k))))) = 1 := by
    simp only [fieldLog, increment_self, zero_add, ← Finset.sum_sub_distrib, Complex.exp_sum]
    refine Finset.prod_eq_one fun k _ => ?_
    set u := Circle.exp (base k)
    have hs := hc.subset (hU k u)
    have hv := hg.family.velocity_ne_zero k u
    have hd := velocity_map (f := f) (hg.family.contMDiff k) (s := u)
      ((hf.contMDiffAt (f.open_source.mem_nhds hs)).mdifferentiableAt one_ne_zero)
    have hv' : velocity (f ∘ g k) u ≠ 0 := by
      rw [hd]
      exact clm_apply_ne_zero (hfo _ hs).ne' hv
    have hV' : I'.field (f (g k u)) ≠ 0 := by
      rw [hc.field _ (hU k u)]
      exact clm_apply_ne_zero (hfo _ hs).ne' (hV0 k u)
    have hhol := holFactor_ne_zero (hfo _ hs)
    have hσ := hg.sect_ne_zero k u
    have hσ' : I'.sect (f (g k u)) ≠ 0 := by
      rw [hc.sect _ (hU k u)]
      exact mul_ne_zero (pow_ne_zero _ hhol) hσ
    simp only [Function.comp_apply]
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_add,
      show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_nat_mul,
      Complex.exp_nat_mul, Complex.exp_log (div_ne_zero (pow_ne_zero _ hv') hσ'),
      Complex.exp_log (div_ne_zero (pow_ne_zero _ hv) hσ),
      Complex.exp_log (div_ne_zero hV' hv'), Complex.exp_log (div_ne_zero (hV0 k u) hv),
      Complex.exp_log (hw0 k u)]
    simp only [fieldTilt, hc.sect _ (hU k u)]
    have := hV0 k u
    field_simp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hbase
  have hn : (carriedTurns f I I' g base : ℂ) = m := by
    rw [carriedTurns, hm, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, Complex.intCast_re,
      round_intCast]
  rw [hn]
  simp only [fieldLog, increment_self, zero_add] at hm ⊢
  simp only [hinc, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hm ⊢
  linear_combination hm

omit [RiemannSurface S] [RiemannSurface T] in
/-- The turns at a point are those at the original. -/
theorem turnTerm_carried (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f f.source)
    (hfo : IsOrientationPreservingOn f f.source) (hc : IsCarriedData f I I' U)
    (hg : IsCurveFamily g) (hg' : IsCurveFamily g') (hgU : ⋃ k, range (g k) ⊆ U)
    (hgU' : ⋃ k, range (g' k) ⊆ U) {p : S} (hp : p ∈ U) :
    Index.turnTerm (fun k => f ∘ g k) (fun k => f ∘ g' k) I'.field (f p) =
      Index.turnTerm g g' I.field p := by
  classical
  have hU : ∀ {g : Fin d → Circle → S}, ⋃ k, range (g k) ⊆ U → ∀ k t, g k t ∈ f.source :=
    fun h k t => hc.subset (h (mem_iUnion.2 ⟨k, mem_range_self t⟩))
  have hvel : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → ⋃ k, range (g k) ⊆ U → ∀ k t,
      velocity (f ∘ g k) t =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (g k t) : ℂ →L[ℝ] ℂ) (velocity (g k) t) :=
    fun hg h k t => velocity_map (hg.contMDiff k)
      ((hf.contMDiffAt (f.open_source.mem_nhds (hU h k t))).mdifferentiableAt one_ne_zero)
  simp only [Index.turnTerm]
  refine if_congr (exists_congr fun i => exists_congr fun s => exists_congr fun j =>
    exists_congr fun t => ?_) rfl rfl
  simp only [Function.comp_apply]
  have hpf := hc.subset hp
  have hprod : ∀ u v w : ℂ, ∀ L : ℂ →L[ℝ] ℂ,
      (conj (L u) * L v).im * (conj (L w) * L u).im * (conj (L w) * L v).im =
        L.det ^ 3 * ((conj u * v).im * (conj w * u).im * (conj w * v).im) := fun u v w L => by
    rw [MOV.im_conj_mul_apply, MOV.im_conj_mul_apply, MOV.im_conj_mul_apply]
    ring
  have e : g i s = p → g' j t = p →
      (conj (velocity (f ∘ g i) s) * velocity (f ∘ g' j) t).im *
        (conj (I'.field (f p)) * velocity (f ∘ g i) s).im *
        (conj (I'.field (f p)) * velocity (f ∘ g' j) t).im =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ).det ^ 3 *
        ((conj (velocity (g i) s) * velocity (g' j) t).im *
          (conj (I.field p) * velocity (g i) s).im *
          (conj (I.field p) * velocity (g' j) t).im) := fun h1 h2 => by
    rw [hvel hg hgU, hvel hg' hgU', hc.field p hp, h1, h2]
    exact hprod _ _ _ _
  have hd3 := pow_pos (hfo p hpf) 3
  constructor
  · rintro ⟨e1, e2, h⟩
    have h1 := f.injOn (hU hgU i s) hpf e1
    have h2 := f.injOn (hU hgU' j t) hpf e2
    rw [e h1 h2] at h
    exact ⟨h1, h2, neg_of_mul_neg_right h hd3.le⟩
  · rintro ⟨h1, h2, h⟩
    refine ⟨by rw [h1], by rw [h2], ?_⟩
    rw [e h1 h2]
    exact mul_neg_of_pos_of_neg hd3 h

variable [Nonempty S] [Nonempty T]

/-- **The carried crossing value.** -/
theorem crossingValue_carried (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f f.source)
    (hfo : IsOrientationPreservingOn f f.source) (hc : IsCarriedData f I I' U)
    (hI : IsIndexData I W z) (hI' : IsIndexData I' W' z') (hg : IsSystemData I W z g)
    (hg' : IsSystemData I W z g') (hgU : ⋃ k, range (g k) ⊆ U) (hgU' : ⋃ k, range (g' k) ⊆ U)
    {τ τ' : Tether S d} (hτ : IsTether I.push I.time W g z τ)
    (hτ' : IsTether I.push I.time W g' z τ') (hτU : ∀ γ ∈ τ.chain.support, range γ ⊆ U)
    (hτU' : ∀ γ ∈ τ'.chain.support, range γ ⊆ U) {θ θ' : Fin d → ℝ}
    (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) (hθ' : ∀ k, g' k (Circle.exp (θ' k)) ∈ W)
    (hm : mk (fun k => g k (Circle.exp (θ k))) = mk fun k => g' k (Circle.exp (θ' k))) :
    crossingValue I' (τ.map f) (τ'.map f) (fun k => f ∘ g k) (fun k => f ∘ g' k) θ θ' =
      crossingValue I τ τ' g g' θ θ' +
        ((carriedTurns f I I' g' τ'.base - carriedTurns f I I' g τ.base : ℤ) : ℚ) / 4 := by
  classical
  have arcsU : ∀ {g : Fin d → Circle → S}, ⋃ k, range (g k) ⊆ U → ∀ p q : Fin d → ℝ,
      ∀ γ ∈ (arcs g p q).support, range γ ⊆ U := by
    intro g h p q γ hγ
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
    exact (range_arc_subset _ _ _).trans ((subset_iUnion (fun k => range (g k)) k).trans h)
  have posU : ∀ {g : Fin d → Circle → S} {τ : Tether S d}, ⋃ k, range (g k) ⊆ U →
      (∀ γ ∈ τ.chain.support, range γ ⊆ U) → ∀ θ : Fin d → ℝ,
        ∀ γ ∈ (position τ g θ).support, range γ ⊆ U := fun {g τ} h hτ θ γ hγ => by
    rcases Finset.mem_union.1 (Finsupp.support_add hγ) with h' | h'
    exacts [hτ γ h', arcsU h _ _ γ h']
  have key : ∀ {P Q : Chain S}, IsPushable I.push I.time W P → IsPushable I.push I.time W Q →
      (∀ γ ∈ P.support, range γ ⊆ U) → (∀ γ ∈ Q.support, range γ ⊆ U) →
      pairing I'.push I.time (Finsupp.mapDomain (fun γ => f ∘ γ) P)
        (Finsupp.mapDomain (fun γ => f ∘ γ) Q) = pairing I.push I.time P Q :=
    fun hP hQ hPU hQU => pairing_mapDomain f.open_source hf hfo f.injOn hI.push hI.ne_zero hP hQ
      (fun γ hγ => (hPU γ hγ).trans hc.subset)
      fun u hu δ hδ t => hc.push u hu _ (hQU δ hδ (mem_range_self t))
  have hturn : fieldTurns I'.field I'.sect (fun k => f ∘ g k) (fun k => f ∘ g' k) τ.base τ'.base
      θ θ' = fieldTurns I.field I.sect g g' τ.base τ'.base θ θ' +
        (carriedTurns f I I' g' τ'.base - carriedTurns f I I' g τ.base) := by
    rw [fieldTurns, fieldLog_carried hf hfo hc hI hI' hg hgU,
      fieldLog_carried hf hfo hc hI hI' hg' hgU',
      ← sum_eq_of_mk_eq (fun p => 4 * Complex.log (fieldTilt f I.field I'.field p)) hm]
    have e := fieldTurns_mul (base := τ.base) (base' := τ'.base) hg.family hg'.family hI.field
      hI.sect hg.field_ne_zero hg.sect_ne_zero hg'.field_ne_zero hg'.sect_ne_zero hm
    set n := carriedTurns f I I' g' τ'.base - carriedTurns f I I' g τ.base with hn
    rw [show (_ : ℂ) / (2 * π * Complex.I) =
      ((fieldTurns I.field I.sect g g' τ.base τ'.base θ θ' + n : ℤ) : ℂ) from ?_,
      Complex.intCast_re, round_intCast]
    rw [div_eq_iff Complex.two_pi_I_ne_zero, hn]
    push_cast
    linear_combination -e
  have hterm : ∀ k, Index.turnTerm (fun k => f ∘ g k) (fun k => f ∘ g' k) I'.field
      (f (g k (Circle.exp (θ k)))) = Index.turnTerm g g' I.field (g k (Circle.exp (θ k))) :=
    fun k => turnTerm_carried hf hfo hc hg.family hg'.family hgU hgU'
      (hgU (mem_iUnion.2 ⟨k, mem_range_self _⟩))
  simp only [crossingValue, interiorValue, tetherShift, position_map, hc.time]
  simp only [Tether.map, ← mapDomain_arcs, Function.comp_apply, hterm, hturn]
  rw [key (hτ.isPushable_position hg.family.continuous hg.points hθ)
      (hτ'.isPushable_position hg'.family.continuous hg'.points hθ') (posU hgU hτU θ)
      (posU hgU' hτU' θ'),
    key hτ.pushable (isPushable_arcs hg.family.continuous hg.points hτ.base_mem hθ) hτU
      (arcsU hgU _ _),
    key hτ'.pushable (isPushable_arcs hg'.family.continuous hg'.points hτ'.base_mem hθ') hτU'
      (arcsU hgU' _ _)]
  push_cast
  ring

end FloerTheory.AbsoluteGrading

end
