/-
The orbibundle of a curve bundle over an atlas of curves.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Average

/-!
# Curve bundles as orbibundles

The total space of a curve bundle is an orbibundle over every atlas of the moduli space made of
charts of curves.  One such atlas is fixed.

## Main definitions

* `GromovWitten.CurveBundle.zeroSection`: the zero section.
* `GromovWitten.CurveBundle.toOrbibundle`: the orbibundle over an atlas of charts of curves.
* `GromovWitten.curveAtlas`: an atlas of charts of curves.
* `GromovWitten.CurveBundle.orbibundle`: the orbibundle over it.

## Main results

* `GromovWitten.isOrbifoldAtlas_curveAtlas`.
-/

open Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {g n d : ℕ}

namespace CurveBundle

variable {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w)

/-- The projection is continuous. -/
theorem continuous_proj : Continuous (Total.proj : V.Total → StableNodalCurve.Moduli g n) :=
  Total.continuous_iff.2 fun _ F hN => (F.continuousOn_mk_curveFamily hN).comp continuousOn_fst
    fun _ hq => hq.1.2

/-- The zero vector over a point of the moduli space. -/
def zeroSection : StableNodalCurve.Moduli g n → V.Total :=
  Quot.lift (fun C => Total.mk (0 : V.fibre C)) fun _ _ h =>
    let ⟨e, he⟩ := mk_eq_mk_iff.1 (Quot.sound h)
    Total.mk_eq_mk_iff.2 ⟨e, he, map_zero _⟩

@[simp]
theorem zeroSection_mk (C : StableNodalCurve g n) :
    V.zeroSection (StableNodalCurve.Moduli.mk C) = Total.mk (0 : V.fibre C) :=
  rfl

/-- The zero section is continuous. -/
theorem continuous_zeroSection
    {chart : StableNodalCurve.Moduli g n → OrbifoldChart d (StableNodalCurve.Moduli g n)}
    (h0 : ∀ b, (chart b).toFun 0 = b) (X : ∀ b, CurveChart (chart b)) :
    Continuous V.zeroSection := by
  refine continuous_iff_continuousAt.2 fun b O hO => ?_
  have hz : ∀ u ∈ (chart b).source, V.zeroSection ((chart b).toFun u) = V.ofChart (X b) (u, 0) :=
    fun u hu => by rw [(X b).apply_eq u hu, zeroSection_mk, ofChart, Total.ofFrame, map_zero]
  obtain ⟨O', hO'O, hO', hbO⟩ := mem_nhds_iff.1 hO
  have hopen := (V.continuousOn_ofChart (X b)).comp (f := fun u => (u, (0 : ι → ℂ)))
    (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, trivial⟩)
    |>.isOpen_inter_preimage (V.isOpen_chartBase (X b)) hO'
  have h0b : (0 : Fin d → ℂ) ∈ V.chartBase (X b) :=
    ⟨(chart b).zero_mem, by rw [(X b).param_zero]; exact V.zero_mem_domain _ _⟩
  refine mem_map.2 (mem_of_superset (((chart b).isOpen_image _ (fun u hu => hu.1.1) hopen).mem_nhds
    ⟨0, ⟨h0b, ?_⟩, h0 b⟩) ?_)
  · change V.ofChart (X b) (0, 0) ∈ O'
    rwa [← hz 0 (chart b).zero_mem, h0]
  · rintro _ ⟨u, ⟨hu, huO⟩, rfl⟩
    exact hO'O ((hz u hu.1).symm ▸ huO)

/-- The scalars act on the coordinates of a frame with the weights. -/
theorem symm_frame_weights {C : StableNodalCurve g n} (F : CoverDiscs C)
    (hN : ∃ f P r, F.Normalises f P r) (a : Fin F.paramDim → ℂ) (t : ℂ) (y : ι → ℂ) :
    (V.frame F hN a).symm (fun i => t ^ w i * y i) = V.dilate _ t ((V.frame F hN a).symm y) := by
  rw [LinearEquiv.symm_apply_eq]
  ext1 i
  rw [V.frame_dilate, LinearEquiv.apply_symm_apply]

/-- **The orbibundle of a curve bundle** over an atlas of charts of curves. -/
def toOrbibundle {r : ℕ} {w : Fin r → ℕ} (V : CurveBundle g n w) (hw : ∀ i, 0 < w i)
    {chart : StableNodalCurve.Moduli g n → OrbifoldChart d (StableNodalCurve.Moduli g n)}
    (h0 : ∀ b, (chart b).toFun 0 = b) (X : ∀ b, CurveChart (chart b)) : Orbibundle chart w where
  Total := V.Total
  proj := ⟨_, V.continuous_proj⟩
  zero := ⟨_, V.continuous_zeroSection h0 X⟩
  scale t x := t • x
  chartAt b := (V.exists_orbibundleChart (X b)).choose
  apply_zero := h0
  exists_eq x := by
    obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    obtain ⟨-, A, -, hA⟩ := (V.exists_orbibundleChart (X (.mk C))).choose_spec 0
      (V.exists_orbibundleChart (X (.mk C))).choose.zero_mem
    obtain ⟨e, he⟩ := mk_eq_mk_iff.1 ((h0 (.mk C)).symm.trans
      ((X (.mk C)).apply_eq 0 (chart (.mk C)).zero_mem))
    refine ⟨A (V.frame _ _ _ (V.map e he v)), (hA _).trans ?_⟩
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Total.mk_eq_mk_iff.2 ⟨_, he.symm, by
      rw [LinearEquiv.symm_apply_apply, V.map_symm_map]⟩
  zero_apply b u hu := by
    obtain ⟨hub, A, -, hA⟩ := (V.exists_orbibundleChart (X b)).choose_spec u hu
    rw [hA, map_zero, ofChart, Total.ofFrame, map_zero, (X b).apply_eq u hub.1]
    rfl
  scale_apply b u hu t y := by
    obtain ⟨hub, A, hAu, hA⟩ := (V.exists_orbibundleChart (X b)).choose_spec u hu
    have h : A.symm (weightScale w t y) = fun i => t ^ w i * A.symm y i := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      ext1 i
      have h := V.average_dilate (X b) u t (A.symm y) i
      rw [← hAu] at h
      exact (h.trans (congrArg (t ^ w i * ·) (congrFun (A.apply_symm_apply y) i))).symm
    rw [hA, hA, h]
    exact congrArg Total.mk (V.symm_frame_weights _ _ _ t _).symm
  exists_linear b b' u hu u' hu' h := by
    obtain ⟨hub, A, -, hA⟩ := (V.exists_orbibundleChart (X b)).choose_spec u hu
    obtain ⟨hub', A', -, hA'⟩ := (V.exists_orbibundleChart (X b')).choose_spec u' hu'
    obtain ⟨e, he⟩ := mk_eq_mk_iff.1 (((X b).apply_eq u hub.1).symm.trans
      (h.trans ((X b').apply_eq u' hub'.1)))
    refine ⟨A.symm.trans ((((V.frame _ _ _).symm.trans ((V.map e he).trans
      (V.frame _ _ _))).toContinuousLinearEquiv).trans A'), fun y => ?_⟩
    rw [hA, hA', ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    refine Total.mk_eq_mk_iff.2 ⟨e, he, ?_⟩
    rw [LinearEquiv.eq_symm_apply]
    rfl
  weight_pos := hw

end CurveBundle

/-- The moduli space has an atlas of charts of curves. -/
theorem exists_curveAtlas (hg : 2 < 2 * g + n) :
    ∃ (weight : StableNodalCurve.Moduli g n → ℕ)
      (chart : StableNodalCurve.Moduli g n →
        OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n)),
      IsOrbifoldAtlas weight chart ∧
      (∀ C, C.nodes = 0 → weight (StableNodalCurve.Moduli.mk C) = C.automorphismCount) ∧
      ∀ x, LiftsFamilies (chart x) ∧ Nonempty (CurveChart (chart x)) :=
  exists_isOrbifoldAtlas_of (P := fun c => Nonempty (CurveChart c)) (exists_curveChart hg)

/-- The weights of the atlas of curves. -/
def curveWeight (hg : 2 < 2 * g + n) : StableNodalCurve.Moduli g n → ℕ :=
  (exists_curveAtlas hg).choose

/-- An atlas of charts of curves. -/
def curveAtlas (hg : 2 < 2 * g + n) :
    StableNodalCurve.Moduli g n → OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n) :=
  (exists_curveAtlas hg).choose_spec.choose

/-- It is an atlas. -/
theorem isOrbifoldAtlas_curveAtlas (hg : 2 < 2 * g + n) :
    IsOrbifoldAtlas (curveWeight hg) (curveAtlas hg) :=
  (exists_curveAtlas hg).choose_spec.choose_spec.1

/-- Its charts are charts of curves. -/
def curveChart (hg : 2 < 2 * g + n) (b : StableNodalCurve.Moduli g n) :
    CurveChart (curveAtlas hg b) :=
  ((exists_curveAtlas hg).choose_spec.choose_spec.2.2 b).2.some

/-- **The orbibundle of a curve bundle** over the atlas of curves. -/
def CurveBundle.orbibundle {r : ℕ} {w : Fin r → ℕ} (V : CurveBundle g n w) (hw : ∀ i, 0 < w i)
    (hg : 2 < 2 * g + n) : Orbibundle (curveAtlas hg) w :=
  V.toOrbibundle hw (isOrbifoldAtlas_curveAtlas hg).apply_zero (curveChart hg)

end GromovWitten
