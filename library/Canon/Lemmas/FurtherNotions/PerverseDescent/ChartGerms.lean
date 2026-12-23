/-
Admissible maps from families of charts to all charts around a point.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SingleChart
import Canon.Lemmas.FurtherNotions.ChartChains.Chain
import Canon.Lemmas.FurtherNotions.PerverseDescent.FamilyMaps
import Canon.Lemmas.FurtherNotions.PerverseFamilies.Admissible
import Canon.Lemmas.FurtherNotions.PerverseFamilies.Uniqueness

/-!
# Admissible germs between charts

Near a critical point every family of `L₀`-charts has an admissible map to every chart which
contains the point.
-/

noncomputable section

namespace FurtherNotions.PerverseDescent

/-!
### Admissible maps to a chart

A map from the base of a family of `L₀`-charts to the base of a chart is admissible at a critical
point if it is the change of coordinates on `L₀` up to an analytic multiple of the derivative of the
function.
-/

section GermAdmissible

open TopologicalSpace Topology Set Filter Matrix
open FurtherTheory.LagrangianFloer FurtherNotions.PerverseFamilies
open scoped Manifold ContDiff

variable {n d : ℕ} {L : LagrangianPair n} {F : LZeroChartFamily L d} {c : LZeroChart L}

/-- The point of `L₀` depends holomorphically on the parameter and the coordinates. -/
theorem contMDiffAt_zeroPt (w : F.base) :
    ContMDiffAt 𝓘(ℂ, Coord d × Coord n) 𝓘(ℂ, Coord n × Coord n) ω (zeroPt F) w.1 := by
  have h := (F.contMDiffOn_symm (w.1.1, w.1.2, 0) w.2).contMDiffAt (F.isOpen_target.mem_nhds w.2)
  have h' : ContDiff ℂ ω fun u : Coord d × Coord n ↦ (u.1, u.2, (0 : Coord n)) := by fun_prop
  exact h.comp (x := w.1) (f := fun u : Coord d × Coord n ↦ (u.1, u.2, (0 : Coord n)))
    h'.contMDiff.contMDiffAt

/-- The point of `L₀` lies on `L₀`. -/
theorem zeroPt_mem (w : F.base) : zeroPt F w ∈ L.fst.carrier :=
  (F.zeroPoint w).2

/-- A map to a chart is admissible if it differs from the change of coordinates on `L₀` by an
analytic multiple of the derivative of the function. -/
theorem isAdmissibleAt_toFamily {w : F.base} (hw : w ∈ F.critical)
    (hc : zeroPt F w ∈ c.toChart.source) {ψ : Coord d × Coord n → Coord n} (hψ : AnalyticAt ℂ ψ w)
    (hu : IsUnit (fibreDeriv ψ w))
    (h : IsMultiple (fun u ↦ ψ u - (c.toChart (zeroPt F u)).1) (fibreDeriv F.potential) w.1) :
    IsAdmissibleAt F c.toFamily (fun u ↦ (0, ψ u)) w := by
  let g : Coord d × Coord n → Coord n := fun u ↦ (c.toChart (zeroPt F u)).1
  have hg : AnalyticAt ℂ g w :=
    analyticAt_fst.comp ((contMDiffAt_of_mem_maximalAtlas c.mem_maximalAtlas hc).comp w.1
      (contMDiffAt_zeroPt w)).contDiffAt.analyticAt
  have hψg : ψ w = g w := by
    obtain ⟨A, -, hA⟩ := h
    have h1 := hA.self_of_nhds
    rw [mem_critical_iff.1 hw, map_zero] at h1
    exact sub_eq_zero.1 h1
  -- the points of `L₀` in the chart
  have hz : ∀ᶠ u in 𝓝 w.1, c.toChart.symm (g u, 0) = zeroPt F u := by
    filter_upwards [F.base.isOpen.mem_nhds w.2,
      (contMDiffAt_zeroPt w).continuousAt.preimage_mem_nhds (c.toChart.open_source.mem_nhds hc)]
      with u h1 h2
    have h3 : c.toChart (zeroPt F u) = (g u, 0) :=
      Prod.ext rfl ((c.mem_fst_iff _ h2).1 (zeroPt_mem ⟨u, h1⟩))
    rw [← h3, c.toChart.left_inv h2]
  have ht : (g w, (0 : Coord n)) ∈ c.toChart.target := by
    have h3 : c.toChart (zeroPt F w) = (g w, 0) :=
      Prod.ext rfl ((c.mem_fst_iff _ hc).1 (zeroPt_mem w))
    rw [← h3]
    exact c.toChart.map_source hc
  refine ⟨⟨fun _ ↦ 0, analyticAt_const, .of_forall fun _ ↦ rfl⟩, hψ, hu, ?_, ?_⟩
  · exact (congrArg (fun q ↦ c.toChart.symm (q, 0)) hψg).trans hz.self_of_nhds
  · let κ : Coord n → Coord n × Coord n := fun q ↦
      chartAt (Coord n × Coord n) (zeroPt F w) (c.toChart.symm (q, 0))
    have hκ : AnalyticAt ℂ κ (g w) := by
      have h1 : c.toChart.symm (g w, 0) ∈ (chartAt (Coord n × Coord n) (zeroPt F w)).source := by
        rw [hz.self_of_nhds]
        exact mem_chart_source _ _
      exact ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) h1).comp
        (g w, (0 : Coord n)) (contMDiffAt_symm_of_mem_maximalAtlas c.mem_maximalAtlas
          ht)).contDiffAt.analyticAt.comp (f := fun q ↦ (q, (0 : Coord n)))
            (analyticAt_id.prod analyticAt_const)
    refine (h.comp_sub hκ hg hψ hψg).congr ?_ EventuallyEq.rfl
    filter_upwards [hz] with u hu
    exact congrArg (κ (ψ u) - chartAt (Coord n × Coord n) (zeroPt F w) ·) hu

/-- A linear combination of the partial derivatives with analytic coefficients is an analytic
multiple of the derivative. -/
theorem isMultiple_mulVec {f : Coord d × Coord n → ℂ} {h : Coord d × Coord n → Coord n}
    {A : Coord d × Coord n → Fin n → Fin n → ℂ} {z : Coord d × Coord n} (hA : AnalyticAt ℂ A z)
    (e : ∀ᶠ u in 𝓝 z, h u = of (A u) *ᵥ gradient f u) : IsMultiple h (fibreDeriv f) z := by
  let E : Fin n → Fin n → (Coord n →L[ℂ] ℂ) →L[ℂ] Coord n := fun i j ↦
    (ContinuousLinearMap.single ℂ (fun _ : Fin n ↦ ℂ) i).comp
      (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Coord n))
  refine ⟨fun u ↦ ∑ i, ∑ j, A u i j • E i j, ?_, ?_⟩
  · refine Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
    exact (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA i) j).smul analyticAt_const
  · filter_upwards [e] with u hu
    ext i
    simp only [hu, mulVec, dotProduct, of_apply, E, _root_.sum_apply, Finset.sum_apply,
      _root_.smul_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      ContinuousLinearMap.single_apply, ContinuousLinearMap.apply_apply]
    refine ((Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp)).trans ?_).symm
    · simp [Pi.single_eq_of_ne' hk]
    · simp [gradient, fibreDeriv]

/-- A change of coordinates on `L₀` up to the partial derivatives is admissible at the critical
points near a point. -/
theorem eventually_isAdmissibleAt {z : F.base} (hc : zeroPt F z ∈ c.toChart.source)
    {ψ : Coord d × Coord n → Coord n} {A : Coord d × Coord n → Fin n → Fin n → ℂ}
    (hψ : AnalyticAt ℂ ψ z) (hu : IsUnit (fibreDeriv ψ z)) (hA : AnalyticAt ℂ A z)
    (h : ∀ᶠ u in 𝓝 z.1,
      ψ u = (c.toChart (zeroPt F u)).1 + of (A u) *ᵥ gradient F.potential u) :
    ∀ᶠ w in 𝓝 z, w ∈ F.critical → IsAdmissibleAt F c.toFamily (fun u ↦ (0, ψ u)) w := by
  refine (continuous_subtype_val.tendsto z).eventually (p := fun u ↦ ∀ w : F.base, w.1 = u →
    w ∈ F.critical → IsAdmissibleAt F c.toFamily (fun u ↦ (0, ψ u)) w) ?_ |>.mono
      fun w h ↦ h w rfl
  filter_upwards [hψ.eventually_analyticAt, hA.eventually_analyticAt, h.eventually_nhds,
    (analyticAt_fibreDeriv hψ).continuousAt.eventually (Units.isOpen.mem_nhds hu),
    (contMDiffAt_zeroPt z).continuousAt.preimage_mem_nhds (c.toChart.open_source.mem_nhds hc)]
    with u h1 h2 h3 h4 h5
  rintro w rfl hw
  exact isAdmissibleAt_toFamily hw h5 h1 h4
    (isMultiple_mulVec h2 (h3.mono fun v hv ↦ sub_eq_of_eq_add' hv))

end GermAdmissible

/-!
### Admissible germs between charts

Near a critical point the members of a family of `L₀`-charts have admissible maps to each other.
These germs can be composed and inverted, and any two charts around a common point of the
Lagrangians are joined by families. So there is an admissible germ from a family to every chart
around the point.

#### Main definitions

* `FurtherNotions.PerverseDescent.HasGerm`: the existence of an admissible germ.

#### Main results

* `FurtherNotions.PerverseDescent.hasGerm_chart`: two charts around a point.
* `FurtherNotions.PerverseDescent.exists_germ`: a family and a chart.
-/

section ChartGerms

open Set Filter Topology FurtherTheory.LagrangianFloer FurtherNotions.PerverseFamilies
open scoped Manifold ContDiff

variable {n d d' d'' : ℕ} {L : LagrangianPair n} {F'' : LZeroChartFamily L d''}
  {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} {z'' : Coord d'' × Coord n}
  {z' : Coord d' × Coord n} {z : Coord d × Coord n}

/-- Near the point `z'` of the base of `F'` there is an admissible map to `F`, compatible with the
functions, which takes this point to `z`. -/
def HasGerm (F' : LZeroChartFamily L d') (z' : Coord d' × Coord n) (F : LZeroChartFamily L d)
    (z : Coord d × Coord n) : Prop :=
  ∃ fn, fn z' = z ∧ IsAdmissibleAt F' F fn z' ∧ F'.potential =ᶠ[𝓝 z'] F.potential ∘ fn

namespace HasGerm

/-- Admissible germs can be composed. -/
theorem trans (h : HasGerm F'' z'' F' z') (h' : HasGerm F' z' F z) (hz' : z' ∈ F'.base) :
    HasGerm F'' z'' F z := by
  obtain ⟨fn', rfl, ha', e'⟩ := h
  obtain ⟨fn, rfl, ha, e⟩ := h'
  exact ⟨fn ∘ fn', rfl, ha.comp ha' (F'.analyticOn_potential _ hz') e',
    e'.trans (ha'.analyticAt_fn.continuousAt.eventually e)⟩

/-- An admissible germ between two charts has an inverse. -/
theorem symm {c c' : LZeroChart L} {q q' : Coord n}
    (h : HasGerm c.toFamily (0, q) c'.toFamily (0, q')) (hq : (0, q) ∈ c.toFamily.base) :
    HasGerm c'.toFamily (0, q') c.toFamily (0, q) := by
  obtain ⟨fn, hfn, ha, e⟩ := h
  have hfn0 : ∀ u, fn u = (0, (fn (0, u.2)).2) := fun u =>
    Prod.ext (Subsingleton.elim _ _) (congrArg (fun t => (fn (t, u.2)).2) (Subsingleton.elim _ _))
  let ψ : Coord n → Coord n := fun p => (fn (0, p)).2
  have hψq : ψ q = q' := congrArg Prod.snd hfn
  have hψ : AnalyticAt ℂ ψ q := ha.analyticAt.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨i, hi⟩ := ha.isUnit
  let i' : Coord n ≃L[ℂ] Coord n := ContinuousLinearEquiv.unitsEquiv ℂ (Coord n) i
  have hd : HasFDerivAt ψ (i' : Coord n →L[ℂ] Coord n) q :=
    (hasFDerivAt_fibre (G := fun u => (fn u).2) (z := ((0 : Coord 0), q))
      ha.analyticAt.differentiableAt).congr_fderiv
        (ContinuousLinearMap.ext fun v => congrArg (fun l => l v) hi.symm)
  obtain ⟨E, hE, -, hEψ, -, hEs, -⟩ := FarTopology.SkeinFloer.exists_biholomorphism hψ hd univ_mem
  have hq't : q' ∈ E.target := by
    rw [← hψq, ← hEψ]
    exact E.map_source hE
  have hEq : E.symm q' = q := by
    rw [← hψq, ← hEψ, E.left_inv hE]
  -- the inverse map
  have hinv : ∀ᶠ v in 𝓝 ((0 : Coord 0), q'), fn (0, E.symm v.2) = v := by
    have h1 : ∀ᶠ v in 𝓝 ((0 : Coord 0), q'), v.2 ∈ E.target :=
      continuous_snd.continuousAt.eventually (E.open_target.mem_nhds hq't)
    filter_upwards [h1] with v hv
    rw [hfn0]
    refine Prod.ext (Subsingleton.elim _ _) ?_
    have h2 : ψ (E.symm v.2) = v.2 := hEψ ▸ E.right_inv hv
    exact h2
  have hEan : AnalyticAt ℂ (fun v : Coord 0 × Coord n => E.symm v.2) (0, q') :=
    (hEs _ hq't).comp_of_eq analyticAt_snd rfl
  have hfn'an : AnalyticAt ℂ (fun v : Coord 0 × Coord n => ((0 : Coord 0), E.symm v.2)) (0, q') :=
    analyticAt_const.prod hEan
  have hfn' : ((0 : Coord 0), E.symm ((0 : Coord 0), q').2) = (0, q) := Prod.ext rfl hEq
  have hunit : IsUnit (fibreDeriv (fun v : Coord 0 × Coord n => E.symm v.2) (0, q')) :=
    ⟨i⁻¹, ((hasFDerivAt_fibre hEan.differentiableAt).unique
      (E.hasFDerivAt_symm (f' := i') hq't (by rwa [hEq, hEψ]))).symm⟩
  have hfn't : Tendsto (fun v : Coord 0 × Coord n => ((0 : Coord 0), E.symm v.2)) (𝓝 (0, q'))
      (𝓝 (0, q)) := by
    have h1 := hfn'an.continuousAt.tendsto
    rwa [hfn'] at h1
  have hpot : c'.toFamily.potential =ᶠ[𝓝 ((0 : Coord 0), q')]
      c.toFamily.potential ∘ fun v => (0, E.symm v.2) := by
    filter_upwards [hfn't.eventually e, hinv] with v h1 h2
    exact ((congrArg c'.toFamily.potential h2).symm.trans h1.symm)
  have hz : zeroPt c'.toFamily (0, q') = zeroPt c.toFamily (0, q) :=
    (congrArg (zeroPt c'.toFamily) hfn).symm.trans ha.zeroPt_eq
  refine ⟨fun v => (0, E.symm v.2), hfn', ⟨⟨fun _ => 0, analyticAt_const, .of_forall fun _ => rfl⟩,
    hEan, hunit, ?_, ?_⟩, hpot⟩
  · exact (congrArg (zeroPt c.toFamily) hfn').trans hz.symm
  · rw [hz]
    set p := zeroPt c.toFamily (0, q)
    have h1 : IsMultiple (fun u => chartAt (Coord n × Coord n) p (zeroPt c'.toFamily (fn u)) -
        chartAt (Coord n × Coord n) p (zeroPt c.toFamily u)) (fibreDeriv c.toFamily.potential)
          (0, E.symm ((0 : Coord 0), q').2) := by
      rw [hfn']
      exact ha.isMultiple
    have h2 := (h1.comp (φ := fun v => ((0 : Coord 0), E.symm v.2)) hfn'an).trans
      ((isMultiple_fibreDeriv_comp (f := c.toFamily.potential) (τ := fun _ => 0)
        (ψ := fun v : Coord 0 × Coord n => E.symm v.2) (z := (0, q'))
        (c.toFamily.analyticOn_potential _ (hfn' ▸ hq)) analyticAt_const hEan hunit).congr .rfl
          (fibreDeriv_congr hpot.symm))
    refine IsMultiple.trans ⟨fun _ => -ContinuousLinearMap.id ℂ _, analyticAt_const, ?_⟩ h2
    filter_upwards [hinv] with v hv
    exact (congrArg (fun w => chartAt (Coord n × Coord n) p (zeroPt c.toFamily (0, E.symm v.2)) -
      chartAt (Coord n × Coord n) p (zeroPt c'.toFamily w)) hv.symm).trans (neg_sub _ _).symm

/-- A map of families is an admissible germ at each critical point. -/
theorem of_hom (g : F'.Hom F) {z : F'.base} (hz : z ∈ F'.critical) :
    HasGerm F' z F (g.param z.1.1, z.1.2) :=
  ⟨_, rfl, (FamilyMap.ofHom g).isAdmissibleAt z hz, (FamilyMap.ofHom g).potential_eventuallyEq z⟩

end HasGerm

open ChartChains

variable {p : L.ambient}

/-- The point of the base of a chart under a common point of the Lagrangians is critical. -/
theorem exists_critical (h₀ : p ∈ L.fst.carrier) (h₁ : p ∈ L.snd.carrier) {t : Coord d}
    (ht : p ∈ (F.chart t).toChart.source) :
    ∃ h : (t, ((F.chart t).toChart p).1) ∈ F.base,
      (⟨_, h⟩ : F.base) ∈ F.critical ∧ zeroPt F (t, ((F.chart t).toChart p).1) = p := by
  obtain ⟨h2, hd⟩ := apply_eq h₀ h₁ ht
  have h : (((F.chart t).toChart p).1, (0 : Coord n)) = (F.chart t).toChart p :=
    Prod.ext rfl h2.symm
  refine ⟨?_, hd, ?_⟩
  · exact h ▸ (F.chart t).toChart.map_source ht
  · exact (congrArg (F.chart t).toChart.symm h).trans ((F.chart t).toChart.left_inv ht)

/-- In a family the members for near parameters have admissible germs to a given one. -/
theorem eventually_hasGerm (h₀ : p ∈ L.fst.carrier) (h₁ : p ∈ L.snd.carrier) {t₀ : Coord d}
    (ht₀ : p ∈ (F.chart t₀).toChart.source) :
    ∀ᶠ t in 𝓝 t₀, p ∈ (F.chart t).toChart.source →
      HasGerm F (t, ((F.chart t).toChart p).1) (F.chart t₀).toFamily
        (0, ((F.chart t₀).toChart p).1) := by
  obtain ⟨hz, hzc, hzp⟩ := exists_critical (F := F) h₀ h₁ ht₀
  obtain ⟨ψ, A, hψ, hA, hψ0, h⟩ := exists_admissible_of_family hzc
  have hu : IsUnit (fibreDeriv ψ (t₀, ((F.chart t₀).toChart p).1)) := by
    have h1 : fibreDeriv ψ (t₀, ((F.chart t₀).toChart p).1) = 1 :=
      (hasFDerivAt_fibre hψ.differentiableAt).unique
        ((hasFDerivAt_id _).congr_of_eventuallyEq hψ0)
    exact h1 ▸ isUnit_one
  have h1 : ∀ᶠ u in 𝓝 (t₀, ((F.chart t₀).toChart p).1), ∀ hb : u ∈ F.base,
      (⟨u, hb⟩ : F.base) ∈ F.critical →
        IsAdmissibleAt F (F.chart t₀).toFamily (fun u => (0, ψ u)) u := by
    have h2 := eventually_isAdmissibleAt (F := F) (c := F.chart t₀) (z := ⟨_, hz⟩)
      (by rwa [hzp]) hψ hu hA (h.mono fun u hu => hu.2)
    rw [← F.base.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨_, hz⟩]
    exact h2.mono fun w hw _ => hw
  have hc : ContinuousAt (fun t => (t, ((F.chart t).toChart p).1)) t₀ :=
    continuousAt_id.prodMk (continuousAt_fst.comp (((continuousOn_toChart F).continuousAt
      (x := (t₀, p)) ((isOpen_source F).mem_nhds ht₀)).comp (f := fun t => (t, p)) (by fun_prop)))
  filter_upwards [hc.eventually h1, hc.eventually h.eventually_nhds] with t h2 h3 ht
  obtain ⟨hb, hbc, hbp⟩ := exists_critical (F := F) h₀ h₁ ht
  refine ⟨fun u => (0, ψ u), ?_, h2 hb hbc, h3.mono fun u hu => hu.1.symm⟩
  have h4 := h3.self_of_nhds.2
  rw [(gradient_potential hb).trans hbc, Matrix.mulVec_zero, add_zero] at h4
  exact congrArg (Prod.mk 0) (h4.trans (congrArg (fun x => ((F.chart t₀).toChart x).1) hbp))

/-- The charts for near parameters of a path in a family are joined by an admissible germ. -/
theorem hasGerm_path (h₀ : p ∈ L.fst.carrier) (h₁ : p ∈ L.snd.carrier)
    (γ : C(unitInterval, Coord d)) (h : ∀ s, p ∈ (F.chart (γ s)).toChart.source)
    (s s' : unitInterval) :
    HasGerm (F.chart (γ s)).toFamily (0, ((F.chart (γ s)).toChart p).1)
      (F.chart (γ s')).toFamily (0, ((F.chart (γ s')).toChart p).1) := by
  let P : unitInterval → unitInterval → Prop := fun s s' =>
    HasGerm (F.chart (γ s)).toFamily (0, ((F.chart (γ s)).toChart p).1)
      (F.chart (γ s')).toFamily (0, ((F.chart (γ s')).toChart p).1)
  have hb := fun s => exists_critical (F := (F.chart (γ s)).toFamily) (t := 0) h₀ h₁ (h s)
  have : Std.Symm P := ⟨fun s s' hs => hs.symm (hb s).1⟩
  refine PreconnectedSpace.induction₂ P (fun s => ?_)
    ⟨fun a b c hab hbc => hab.trans hbc (hb b).1⟩ s s'
  filter_upwards [γ.continuous.continuousAt.eventually (eventually_hasGerm h₀ h₁ (h s))] with s' hs'
  have h2 : HasGerm (F.chart (γ s')).toFamily (0, ((F.chart (γ s')).toChart p).1) F
    (γ s', ((F.chart (γ s')).toChart p).1) := .of_hom (memberHom F (γ s')) (hb s').2.1
  exact (h2.trans (hs' (h s')) (exists_critical h₀ h₁ (h s')).1).symm (hb s').1

/-- **Charts around a common point of the Lagrangians** are joined by an admissible germ. -/
theorem hasGerm_chart (h₀ : p ∈ L.fst.carrier) (h₁ : p ∈ L.snd.carrier) {c c' : LZeroChart L}
    (hc : p ∈ c.toChart.source) (hc' : p ∈ c'.toChart.source) :
    HasGerm c.toFamily (0, (c.toChart p).1) c'.toFamily (0, (c'.toChart p).1) := by
  have hb {c : LZeroChart L} (hc : p ∈ c.toChart.source) :=
    exists_critical (F := c.toFamily) (t := 0) h₀ h₁ hc
  have hr {c' c : LZeroChart L} (h : c'.IsRestriction c) (hx : p ∈ c'.toChart.source) :
      HasGerm c'.toFamily (0, (c'.toChart p).1) c.toFamily (0, (c.toChart p).1) :=
    h.eqOn hx ▸ HasGerm.of_hom (restrictionHom h) (hb hx).2.1
  have key : ∀ {c c' : LZeroChart L}, Relation.EqvGen (IsStep p) c c' →
      (p ∈ c.toChart.source ↔ p ∈ c'.toChart.source) ∧ (p ∈ c.toChart.source →
        HasGerm c.toFamily (0, (c.toChart p).1) c'.toFamily (0, (c'.toChart p).1)) := by
    intro c c' h
    induction h with
    | rel c c' h =>
      obtain ⟨h, hx⟩ | ⟨F, γ, h⟩ := h
      · exact ⟨iff_of_true hx (h.source_subset hx), fun _ => hr h hx⟩
      · exact ⟨iff_of_true (h 0) (h 1), fun _ => hasGerm_path h₀ h₁ γ h 0 1⟩
    | refl c => exact ⟨Iff.rfl, hr ⟨subset_rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
    | symm c c' _ h => exact ⟨h.1.symm, fun hc => (h.2 (h.1.2 hc)).symm (hb (h.1.2 hc)).1⟩
    | trans a b c _ _ h h' => exact ⟨h.1.trans h'.1, fun ha => (h.2 ha).trans (h'.2 (h.1.1 ha))
        (hb (h.1.1 ha)).1⟩
  exact (key (exists_chain h₀ h₁ hc hc')).2 hc

/-- An analytic multiple of the derivative is a linear combination of the partial derivatives with
analytic coefficients. -/
theorem IsMultiple.exists_mulVec {f : Coord d × Coord n → ℂ} {h : Coord d × Coord n → Coord n}
    (hh : IsMultiple h (fibreDeriv f) z) : ∃ A : Coord d × Coord n → Fin n → Fin n → ℂ,
      AnalyticAt ℂ A z ∧ ∀ᶠ u in 𝓝 z, h u = (Matrix.of (A u)).mulVec (gradient f u) := by
  obtain ⟨B, hB, e⟩ := hh
  let π : Fin n → Coord n →L[ℂ] ℂ := fun j => ContinuousLinearMap.proj j
  have hBj : ∀ j, AnalyticAt ℂ (fun u => B u (π j)) z := fun j =>
    ((ContinuousLinearMap.id ℂ ((Coord n →L[ℂ] ℂ) →L[ℂ] Coord n)).analyticAt_bilinear _).comp₂ hB
      analyticAt_const
  refine ⟨fun u i j => B u (π j) i, analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
    analyticAt_pi_iff.1 (hBj j) i, ?_⟩
  filter_upwards [e] with u hu
  have h1 : fibreDeriv f u = ∑ j, gradient f u j • π j := ContinuousLinearMap.ext fun v =>
    (fderiv_apply_eq_sum u v).trans (by simp [π])
  rw [hu, h1, map_sum]
  funext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- In a chart of the manifold at the point `p` the points of `L₀` depend analytically on the
parameter and the coordinates near those of `p`. -/
theorem analyticAt_chartAt_zeroPt {w : F.base} (hw : zeroPt F w = p) :
    AnalyticAt ℂ (fun u => chartAt (Coord n × Coord n) p (zeroPt F u)) w := by
  subst hw
  exact ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (zeroPt F w))
    (mem_chart_source _ _)).comp w.1 (contMDiffAt_zeroPt w)).contDiffAt.analyticAt

/-- **A family of charts has admissible germs to all charts** around a critical point: the function
of the family is that of the chart in other coordinates, which agree with those of the chart on `L₀`
up to the partial derivatives. -/
theorem exists_germ {z : F.base} (hz : z ∈ F.critical) {c : LZeroChart L}
    (hc : zeroPt F z ∈ c.toChart.source) :
    ∃ (ψ : Coord d × Coord n → Coord n) (A : Coord d × Coord n → Fin n → Fin n → ℂ),
      AnalyticAt ℂ ψ z ∧ AnalyticAt ℂ A z ∧ IsUnit (fibreDeriv ψ z) ∧ ∀ᶠ u in 𝓝 z.1,
        c.potential (ψ u) = F.potential u ∧
          ψ u = (c.toChart (zeroPt F u)).1 + (Matrix.of (A u)).mulVec (gradient F.potential u) := by
  obtain ⟨⟨t₀, q₀⟩, hb⟩ := z
  have hq₀ : (q₀, (0 : Coord n)) ∈ (F.chart t₀).toChart.target := hb
  set p := zeroPt F (t₀, q₀) with hp
  have h₀ : p ∈ L.fst.carrier := zeroPt_mem ⟨_, hb⟩
  have h₁ : p ∈ L.snd.carrier := (F.symm_mem_inter ⟨⟨_, hb⟩, hz⟩).2
  have ht₀ : p ∈ (F.chart t₀).toChart.source := (F.chart t₀).toChart.map_target hq₀
  have hpq : (F.chart t₀).toChart p = (q₀, 0) := (F.chart t₀).toChart.right_inv hq₀
  have h1 := (eventually_hasGerm (F := F) h₀ h₁ ht₀).self_of_nhds ht₀
  have h2 := h1.trans (hasGerm_chart h₀ h₁ ht₀ hc)
    (exists_critical (F := (F.chart t₀).toFamily) (t := 0) h₀ h₁ ht₀).1
  rw [hpq] at h2
  obtain ⟨fn, hfn, ha, e⟩ := h2
  have hfb : fn (t₀, q₀) ∈ c.toFamily.base := hfn ▸ (exists_critical (F := c.toFamily) (t := 0)
    h₀ h₁ hc).1
  -- from the chart of the manifold to the given one
  let κ : Coord n × Coord n → Coord n := fun a =>
    (c.toChart ((chartAt (Coord n × Coord n) p).symm a)).1
  have hpp : (chartAt (Coord n × Coord n) p).symm (chartAt (Coord n × Coord n) p p) = p :=
    (chartAt (Coord n × Coord n) p).left_inv (mem_chart_source _ p)
  have hκ : AnalyticAt ℂ κ (chartAt (Coord n × Coord n) p p) :=
    analyticAt_fst.comp ((contMDiffAt_of_mem_maximalAtlas c.mem_maximalAtlas (hpp.symm ▸ hc)).comp _
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
        (mem_chart_target _ p))).contDiffAt.analyticAt
  have hP : AnalyticAt ℂ (fun u => chartAt (Coord n × Coord n) p (zeroPt c.toFamily (fn u)))
      (t₀, q₀) :=
    AnalyticAt.comp (f := fn) (x := (t₀, q₀)) (analyticAt_chartAt_zeroPt (F := c.toFamily)
      (w := ⟨_, hfb⟩) ha.zeroPt_eq) ha.analyticAt_fn
  obtain ⟨A, hA, hAe⟩ := (ha.isMultiple.comp_sub hκ (analyticAt_chartAt_zeroPt (w := ⟨_, hb⟩) rfl)
    hP (congrArg _ ha.zeroPt_eq)).exists_mulVec
  refine ⟨fun u => (fn u).2, A, ha.analyticAt, hA, ha.isUnit, ?_⟩
  have hs := (mem_chart_source (Coord n × Coord n) p)
  filter_upwards [hAe, e, (contMDiffAt_zeroPt ⟨_, hb⟩).continuousAt.preimage_mem_nhds
      ((chartAt (Coord n × Coord n) p).open_source.mem_nhds hs),
    ha.analyticAt_fn.continuousAt.eventually (c.toFamily.base.isOpen.mem_nhds hfb),
    ha.analyticAt_fn.continuousAt.eventually ((contMDiffAt_zeroPt (F := c.toFamily)
      ⟨_, hfb⟩).continuousAt.preimage_mem_nhds ((chartAt (Coord n × Coord n) p).open_source.mem_nhds
        (ha.zeroPt_eq.symm ▸ hs)))] with u h4 h5 h6 h7 h8
  refine ⟨h5.symm, ?_⟩
  have h9 : c.toChart (zeroPt c.toFamily (fn u)) = ((fn u).2, 0) := c.toChart.right_inv h7
  simp only [κ] at h4
  rw [(chartAt (Coord n × Coord n) p).left_inv h6, (chartAt (Coord n × Coord n) p).left_inv h8,
    h9] at h4
  exact sub_eq_iff_eq_add'.1 h4

end ChartGerms

end FurtherNotions.PerverseDescent

end
