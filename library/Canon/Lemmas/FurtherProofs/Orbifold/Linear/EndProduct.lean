/-
Square integrable sections over the cylindrical ends of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Cutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductLp
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FormalAdjoint

/-!
# Square integrable sections over an end

The volume of a cylindrical end is the product measure.  So the products of square integrable
functions of the time with square integrable sections over the slice span the square integrable
sections over the end.  The time is counted outwards, so that it is positive on every end.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.End.coord`: the coordinates of a point of an end.
* `FurtherProofs.Orbifold.MetricFrame.End.product`: the products.
* `FurtherProofs.Orbifold.MetricFrame.End.turn`: an identification of fibres with the sign of
  the end.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.End.isMeasureCoord`: the volume of an end.
* `FurtherProofs.Orbifold.MetricFrame.End.isProductMap_product`: the inner products.
* `FurtherProofs.Orbifold.MetricFrame.End.ae_eq_zero_of_inner_product`: density.
* `FurtherProofs.Orbifold.MetricFrame.End.sliceOperator_lpSmul`: operators on the slices
  commute with functions of the time.
* `FurtherProofs.Orbifold.MetricFrame.End.IsSliceBundle.exists_isJet_product`: products of
  smooth functions.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (HalfLineL2 IsMeasureCoord IsProductMap coeFn_halfLineToLp
  coeFn_prodLp eq_zero_of_inner_prodLp halfLineTests halfLineToLp inner_prodLp prodLp)

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame.End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X (n + 1)} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} (e : T.End J) {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Type*} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] (ρ : V ≃ₗᵢ[ℝ] S) {τ : X → ℝ} {ψ : ℝ → ℝ}

theorem sign_mul_sign_mul (t : ℝ) : e.sign * (e.sign * t) = t := by
  rw [← mul_assoc, e.sign_mul_self, one_mul]

/-- The time of a point of the end, counted outwards, and its place in the slice. -/
def coord (x : X) : ℝ × e.Slice := (e.sign * (e.map.symm x).1, (e.map.symm x).2)

/-- The point of the end with given coordinates. -/
def point (p : ℝ × e.Slice) : X := e.map (e.sign * p.1, p.2)

theorem point_coord {x : X} (hx : x ∈ e.map.target) : e.point (e.coord x) = x := by
  rw [point, coord, e.sign_mul_sign_mul]
  exact e.map.right_inv hx

theorem coord_fst (hτ : ∀ p ∈ e.map.source, τ (e.map p) = e.sign * p.1) {x : X}
    (hx : x ∈ e.map.target) : (e.coord x).1 = τ x := by
  rw [coord, ← hτ _ (e.map.map_target hx), e.map.right_inv hx]

/-- The identification of the fibres, with the sign of the end. -/
def turn : V ≃ₗᵢ[ℝ] S where
  toFun p := e.sign • ρ p
  invFun q := ρ.symm (e.sign • q)
  map_add' p q := by rw [map_add, smul_add]
  map_smul' c p := by rw [map_smul, smul_comm, RingHom.id_apply]
  left_inv p := by simp [smul_smul, e.sign_mul_self]
  right_inv q := by simp [smul_smul, e.sign_mul_self]
  norm_map' p := by
    show ‖e.sign • ρ p‖ = ‖p‖
    rw [norm_smul, Real.norm_eq_abs, e.abs_sign, one_mul, ρ.norm_map]

theorem turn_apply (p : V) : e.turn ρ p = e.sign • ρ p := rfl

variable {ρ} in
/-- The bundle on the end is also identified with the sign. -/
theorem IsSliceBundle.turn {e : T.End J} {F : MetricBundle T V} {F₁ : MetricBundle e.frame S}
    (h : e.IsSliceBundle F F₁ ρ) : e.IsSliceBundle F F₁ (e.turn ρ) := by
  obtain ⟨G, hG, hρ⟩ := h
  exact ⟨G, hG, fun hk p => (map_smul _ _ _).trans (congrArg (e.sign • ·) (hρ.turn hk p)),
    fun hk i p => (map_smul _ _ _).trans (congrArg (e.sign • ·) (hρ.form hk i p))⟩

/-- Functions on the half line may be multiplied with functions of the time. -/
private theorem exists_halfLine_mul (hτ : ∀ p ∈ e.map.source, τ (e.map p) = e.sign * p.1)
    (hψ : T.IsBoundedCutoff fun x => ψ (τ x)) (f : HalfLineL2) :
    ∃ g : HalfLineL2, ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi (0 : ℝ)),
      Nonempty e.Slice → g t = ψ t * f t := by
  rcases isEmpty_or_nonempty e.Slice with h0 | ⟨⟨y⟩⟩
  · exact ⟨f, ae_of_all _ fun t h => (not_nonempty_iff.2 h0 h).elim⟩
  obtain ⟨C, hC⟩ := hψ.exists_bound
  have h1 (t : ℝ) (ht : 0 < t) : (e.sign * t, y) ∈ e.map.source :=
    (e.mem_source_map _).2 ((e.sign_mul_sign_mul t).symm ▸ ht)
  have h2 (t : ℝ) (ht : 0 < t) : ψ (τ (e.map (e.sign * t, y))) = ψ t := by
    rw [hτ _ (h1 t ht), e.sign_mul_sign_mul]
  have h3 : ContinuousOn ψ (Ioi 0) := by
    refine ContinuousOn.congr (f := fun t => ψ (τ (e.map (e.sign * t, y)))) ?_ fun t ht =>
      (h2 t ht).symm
    exact hψ.contMDiff.continuous.comp_continuousOn (e.map.continuousOn.comp (by fun_prop) h1)
  have h4 : MemLp (fun t => ψ t * f t) 2 (MeasureTheory.volume.restrict (Ioi 0)) := by
    refine (Lp.memLp f).of_le_mul (c := C)
      ((h3.aestronglyMeasurable measurableSet_Ioi).mul (Lp.aestronglyMeasurable f)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_eq_abs, ← h2 t ht]
    exact mul_le_mul_of_nonneg_right (hC _).1 (norm_nonneg _)
  exact ⟨h4.toLp, h4.coeFn_toLp.mono fun t ht _ => ht⟩

variable [J.Boundaryless] [MeasurableSpace E'] [BorelSpace E']

/-- The change of the direction of the time keeps the volume. -/
private theorem measurePreserving_sign : MeasurePreserving
    (fun p : ℝ × e.Slice => (e.sign * p.1, p.2))
    ((MeasureTheory.volume.restrict (Ioi 0)).prod e.frame.volume)
    (e.frame.cylinder.volume.restrict e.map.source) := by
  have h1 : MeasurePreserving (fun t : ℝ => e.sign * t) MeasureTheory.volume MeasureTheory.volume :=
    ⟨by fun_prop, by
      rw [Real.map_volume_mul_left (fun h0 => by simpa [h0] using e.sign_mul_self), abs_inv,
        e.abs_sign, inv_one, ENNReal.ofReal_one, one_smul]⟩
  have h2 := (h1.prod (MeasurePreserving.id e.frame.volume)).restrict_preimage
    (s := e.map.source) e.map.open_source.measurableSet
  have h3 : Prod.map (fun t : ℝ => e.sign * t) id ⁻¹' e.map.source =
      Ioi 0 ×ˢ (univ : Set e.Slice) := by
    ext p
    rw [mem_preimage, e.mem_source_map]
    simp [e.sign_mul_sign_mul]
  rwa [h3, ← Measure.prod_restrict, Measure.restrict_univ, ← e.frame.volume_cylinder] at h2

variable [MeasurableSpace X] [BorelSpace X]

private theorem aemeasurable_point :
    AEMeasurable e.point ((MeasureTheory.volume.restrict (Ioi 0)).prod e.frame.volume) :=
  e.isIdentification.aemeasurable.comp_quasiMeasurePreserving
    e.measurePreserving_sign.quasiMeasurePreserving

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]

private theorem map_point :
    ((MeasureTheory.volume.restrict (Ioi 0)).prod e.frame.volume).map e.point =
      T.volume.restrict e.map.target := by
  rw [← e.isIdentification.map_restrict, ← e.measurePreserving_sign.map_eq]
  exact (AEMeasurable.map_map_of_aemeasurable (e.measurePreserving_sign.map_eq.symm ▸
    e.isIdentification.aemeasurable) e.measurePreserving_sign.aemeasurable).symm

/-- **The coordinates of an end** carry its volume to the product measure. -/
theorem isMeasureCoord : IsMeasureCoord T.volume
    ((MeasureTheory.volume.restrict (Ioi 0)).prod e.frame.volume) e.map.target e.coord := by
  have h1 : AEMeasurable e.coord (T.volume.restrict e.map.target) :=
    (by fun_prop : Measurable fun p : ℝ × e.Slice => (e.sign * p.1, p.2)).comp_aemeasurable
      (e.map.continuousOn_symm.aemeasurable e.map.open_target.measurableSet)
  refine ⟨e.map.open_target.measurableSet, h1, ?_⟩
  rw [← e.map_point] at h1 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h1 e.aemeasurable_point]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [e.measurePreserving_sign.quasiMeasurePreserving.ae
    (ae_restrict_mem e.map.open_source.measurableSet)] with p hp
  rw [Function.comp_apply, coord, point, e.map.left_inv hp, e.sign_mul_sign_mul]
  rfl

/-- What holds almost everywhere on the cylinder holds almost everywhere on the end. -/
theorem ae_of_comp {P : X → Prop}
    (hP : ∀ᵐ p ∂e.frame.cylinder.volume, p ∈ e.map.source → P (e.map p)) :
    ∀ᵐ x ∂T.volume, x ∈ e.map.target → P x := by
  filter_upwards [e.isMeasureCoord.ae_comp (e.measurePreserving_sign.quasiMeasurePreserving.ae
    (ae_restrict_of_ae hP))] with x h1 hx
  have h2 := h1 hx
  rw [coord, e.sign_mul_sign_mul] at h2
  rw [← e.map.right_inv hx]
  exact h2 (e.map.map_target hx)

/-- The sections `f(t) v(y)` over the end, extended by zero, where `ρ` identifies the fibres. -/
def product : Lp S 2 e.frame.volume →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] Lp V 2 T.volume :=
  (prodLp (MeasureTheory.volume.restrict (Ioi 0)) e.frame.volume S).compr₂
    ((ρ.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 T.volume).toLinearMap ∘ₗ
      e.isMeasureCoord.extend.toLinearMap)

private theorem inner_product_eq (v : Lp S 2 e.frame.volume) (f : HalfLineL2)
    (z : Lp V 2 T.volume) : ⟪e.product ρ v f, z⟫ =
      ⟪e.isMeasureCoord.extend (prodLp _ _ S v f),
        ρ.toContinuousLinearEquiv.toContinuousLinearMap.compLp z⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ρ.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp z,
    ρ.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp
      (e.isMeasureCoord.extend (prodLp _ _ S v f))] with x h1 h2
  rw [h1]
  refine (congrArg (fun p => ⟪p, z x⟫) h2).trans ?_
  rw [← ρ.inner_map_map]
  exact congrArg (fun p => ⟪p, ρ (z x)⟫) (ρ.apply_symm_apply _)

theorem coeFn_product {v : Lp S 2 e.frame.volume} {a : e.Slice → S} (hv : v =ᵐ[e.frame.volume] a)
    {f : HalfLineL2} {g : ℝ → ℝ} (hf : f =ᵐ[MeasureTheory.volume.restrict (Ioi 0)] g) :
    e.product ρ v f =ᵐ[T.volume]
      e.map.target.indicator fun x => g (e.coord x).1 • ρ.symm (a (e.coord x).2) := by
  filter_upwards [e.isMeasureCoord.coeFn_extend (prodLp _ _ S v f),
    e.isMeasureCoord.ae_comp (coeFn_prodLp v f),
    e.isMeasureCoord.ae_comp (Measure.quasiMeasurePreserving_fst.ae hf),
    e.isMeasureCoord.ae_comp (Measure.quasiMeasurePreserving_snd.ae hv),
    ρ.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp
      (e.isMeasureCoord.extend (prodLp _ _ S v f))] with x h1 h2 h3 h4 h5
  refine h5.trans ((congrArg ρ.symm h1).trans ?_)
  by_cases hx : x ∈ e.map.target
  · rw [indicator_of_mem hx, indicator_of_mem hx, h2 hx, h3 hx, h4 hx, map_smul]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]

/-- **The inner products of the products.** -/
theorem isProductMap_product : IsProductMap (e.product ρ) := fun v w f g => by
  rw [inner_product_eq]
  refine Eq.trans (congrArg (fun z => ⟪_, z⟫) (Lp.ext ?_))
    ((e.isMeasureCoord.inner_extend _ _).trans (inner_prodLp _ _ _ _))
  filter_upwards [ρ.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp (e.product ρ w g),
    ρ.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp
      (e.isMeasureCoord.extend (prodLp _ _ S w g))] with x h1 h2
  exact h1.trans ((congrArg ρ h2).trans (ρ.apply_symm_apply _))

/-- **The products span the sections over the end.** -/
theorem ae_eq_zero_of_inner_product [FiniteDimensional ℝ S] {z : Lp V 2 T.volume}
    (hz : ∀ v f, ⟪e.product ρ v f, z⟫ = 0) : ∀ᵐ x ∂T.volume, x ∈ e.map.target → z x = 0 := by
  set z' := ρ.toContinuousLinearEquiv.toContinuousLinearMap.compLp z
  have hm := (Lp.memLp z').indicator e.map.open_target.measurableSet
  obtain ⟨u, hu⟩ := e.isMeasureCoord.exists_extend_eq e.aemeasurable_point e.map_point
    (fun x => e.point_coord) (w := hm.toLp) (by
      filter_upwards [hm.coeFn_toLp] with x h1 h2
      rw [h1, indicator_of_notMem h2])
  have h1 : u = 0 := eq_zero_of_inner_prodLp fun v f => by
    rw [← e.isMeasureCoord.inner_extend, hu]
    refine Eq.trans ?_ ((e.inner_product_eq ρ v f z).symm.trans (hz v f))
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [e.isMeasureCoord.coeFn_extend (prodLp _ _ S v f), hm.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ e.map.target
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, inner_zero_left, inner_zero_left]
  rw [h1, map_zero] at hu
  filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero S 2 T.volume,
    ρ.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp z] with x h1 h2 h3 hx
  rw [← hu, h2, indicator_of_mem hx, h3] at h1
  exact (map_eq_zero_iff ρ ρ.injective).1 h1.symm

/-- Products over different ends are orthogonal. -/
theorem inner_product_of_disjoint {e' : T.End J} (h : Disjoint e.map.target e'.map.target)
    (ρ' : V ≃ₗᵢ[ℝ] S) (v : Lp S 2 e.frame.volume) (f : HalfLineL2) (w : Lp S 2 e'.frame.volume)
    (g : HalfLineL2) : ⟪e.product ρ v f, e'.product ρ' w g⟫ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [e.coeFn_product ρ (ae_eq_refl v) (ae_eq_refl f),
    e'.coeFn_product ρ' (ae_eq_refl w) (ae_eq_refl g)] with x h1 h2
  rw [h1, h2]
  by_cases hx : x ∈ e.map.target
  · rw [indicator_of_notMem (disjoint_left.1 h hx), inner_zero_right]
    rfl
  · rw [indicator_of_notMem hx, inner_zero_left]
    rfl

section Time

variable (hτ : ∀ p ∈ e.map.source, τ (e.map p) = e.sign * p.1)
  (hψ : T.IsBoundedCutoff fun x => ψ (τ x))
include hτ

/-- Products with functions of the time. -/
theorem lpSmul_product [FiniteDimensional ℝ V] {f g : HalfLineL2}
    (hg : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi (0 : ℝ)), Nonempty e.Slice → g t = ψ t * f t)
    (v : Lp S 2 e.frame.volume) :
    lpSmul V hψ (e.product ρ v f) = e.product ρ v g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSmul hψ (e.product ρ v f),
    e.coeFn_product ρ (ae_eq_refl v) (ae_eq_refl f),
    e.coeFn_product ρ (ae_eq_refl v) (ae_eq_refl g),
    e.isMeasureCoord.ae_comp (Measure.quasiMeasurePreserving_fst.ae hg)] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  by_cases hx : x ∈ e.map.target
  · rw [indicator_of_mem hx, indicator_of_mem hx, h4 hx ⟨(e.coord x).2⟩, e.coord_fst hτ hx,
      mul_smul]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

/-- **Operators on the slices commute with functions of the time.** -/
theorem sliceOperator_lpSmul [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {σ : W ≃ₗᵢ[ℝ] S} {ρ : V ≃ₗᵢ[ℝ] S}
    {K : Lp S 2 e.frame.volume →L[ℝ] Lp S 2 e.frame.volume}
    {C : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}
    (hC : PropertyP.IsSliceOperator (e.product ρ) (e.product σ) K C) (u : Lp V 2 T.volume) :
    C (lpSmul V hψ u) = lpSmul W hψ (C u) := by
  choose p hp using e.exists_halfLine_mul hτ hψ
  have h1 (v : Lp S 2 e.frame.volume) (f : HalfLineL2) :=
    e.lpSmul_product (V := V) ρ hτ hψ (hp f) v
  have h1' (v : Lp S 2 e.frame.volume) (f : HalfLineL2) :=
    e.lpSmul_product (V := W) σ hτ hψ (hp f) v
  set d := C (lpSmul V hψ u) - lpSmul W hψ (C u)
  have h2 (v : Lp S 2 e.frame.volume) (f : HalfLineL2) : ⟪e.product σ v f, d⟫ = 0 := by
    rw [inner_sub_right, hC.inner_eq, ← inner_lpSmul, h1, ← inner_lpSmul, h1', hC.inner_eq,
      sub_self]
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 (?_ : ⟪d, d⟫ = 0))
  rw [inner_sub_right, hC.eq_zero _ _ h2, ← inner_lpSmul, hC.eq_zero _ _ fun v f => ?_, sub_self]
  rw [← inner_lpSmul, h1', h2]

end Time

variable {e ρ} {F : MetricBundle T V} {F₁ : MetricBundle e.frame S}

/-- **Products of smooth functions** are smooth sections over the orbifold. -/
theorem IsSliceBundle.exists_isJet_product [FiniteDimensional ℝ V] [FiniteDimensional ℝ S]
    [T2Space X]
    (hF : e.IsSliceBundle F F₁ ρ) {a : F₁.jets} {v : e.Slice → S} (ha : F₁.IsJet a.1 v)
    (h : halfLineTests) : ∃ (K : F.jets) (u : X → V), F.IsJet K.1 u ∧ HasCompactSupport u ∧
      (∀ x ∈ tsupport u, x ∈ e.map.target ∧ (e.coord x).1 ∈ tsupport h.1) ∧
      (∀ p, ρ (e.pull u p) = h.1 (e.sign * p.1) • v p.2) ∧
      F.jetValue K = e.product ρ (F₁.jetValue a) (halfLineToLp h) := by
  set U : ℝ × e.Slice → S := fun p => h.1 (e.sign * p.1) • v p.2
  have hU : F₁.cylinder.IsSmooth U := ha.isSmooth.comp_snd.smul
    (h.2.1.contMDiff.comp (contMDiff_const.mul contMDiff_fst))
  have hs (p : ℝ × e.Slice) (hp : p ∈ tsupport U) : e.sign * p.1 ∈ tsupport h.1 :=
    closure_minimal (t := {p : ℝ × e.Slice | e.sign * p.1 ∈ tsupport h.1})
      (fun p hp => subset_tsupport _ (left_ne_zero_of_smul hp))
      ((isClosed_tsupport h.1).preimage (by fun_prop)) hp
  have hc : HasCompactSupport U := .intro
    ((h.2.2.1.isCompact.image (continuous_const_mul e.sign)).prod isCompact_univ) fun p hp =>
      image_eq_zero_of_notMem_tsupport fun hp' =>
        hp ⟨⟨_, hs p hp', e.sign_mul_sign_mul p.1⟩, mem_univ _⟩
  obtain ⟨u, hu, huc, hus, huU⟩ := hF.exists_isSmooth hU hc fun p hp =>
    (e.mem_source_map p).2 (h.2.2.2 (hs p hp))
  have hus' (x : X) (hx : x ∈ tsupport u) :
      x ∈ e.map.target ∧ (e.coord x).1 ∈ tsupport h.1 := by
    obtain ⟨p, hp, rfl⟩ := hus hx
    have hp' := (e.mem_source_map p).2 (h.2.2.2 (hs p hp))
    rw [coord, e.map.left_inv hp']
    exact ⟨e.map.map_source hp', hs p hp⟩
  obtain ⟨K, hK⟩ := hu.exists_isJet huc
  refine ⟨K, u, hK, huc, hus', huU, Lp.ext (hK.fst_ae_eq.trans (.trans (.of_forall fun x => ?_)
    (e.coeFn_product ρ ha.fst_ae_eq (coeFn_halfLineToLp h)).symm))⟩
  by_cases hx : x ∈ e.map.target
  · have h1 := huU (e.map.symm x)
    rw [pull_apply u (e.map.map_target hx), e.map.right_inv hx] at h1
    rw [indicator_of_mem hx, ← map_smul]
    exact ρ.injective (h1.trans (ρ.apply_symm_apply _).symm)
  · rw [indicator_of_notMem hx]
    exact image_eq_zero_of_notMem_tsupport fun h0 => hx (hus' x h0).1

end FurtherProofs.Orbifold.MetricFrame.End
