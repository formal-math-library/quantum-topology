import Canon.Lemmas.FurtherTheory.StolzTeichner.Bump
import Canon.Lemmas.FurtherTheory.StolzTeichner.CoreCurves
import Canon.Lemmas.FurtherTheory.StolzTeichner.PairingUnique

/-!
# The integral of two spinors over the core of a collar

## Main results

* `FurtherTheory.Collar.exists_pairingForm`: the integral is a symmetric bilinear form.
-/

open TopologicalSpace Set Filter Topology MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory

open CSManifold

variable {M N S : CSManifold.{0}}

/-- Without odd coordinates there are no odd functions except zero. -/
theorem CSManifold.eq_zero_of_odd (h : M.oddDim = 0) {U : Opens M.space} {a : M.functions U}
    (ha : (M.functions U).parity a = -a) : a = 0 := M.ext_eval fun t x hx hxU => by
  have : IsEmpty (Fin M.oddDim) := by rw [h]; infer_instance
  have h' : CliffordAlgebra.involute (t.eval hx hxU a) = t.eval hx hxU a :=
    DFunLike.congr_fun (f := CliffordAlgebra.involute) (g := AlgHom.id ℂ _)
      (ExteriorAlgebra.hom_ext (Subsingleton.elim _ _)) _
  rw [map_zero]
  exact eq_zero_of_eq_neg (h'.symm.trans ((t.eval_parity hx hxU a).symm.trans
    ((congrArg (t.eval hx hxU) ha).trans (map_neg _ _))))

/-- Over a space without odd coordinates the coefficient of a function is divided by the element of
`Spin(2)` when the chart is changed. -/
theorem CSManifold.HasCoefficient.mul_inv (hS : S.oddDim = 0) {j : Hom N M} {p : Hom M S}
    {c c' : PlaneChart M} {V : Opens S.space} {g : PlaneIsometry S V} {W : Opens M.space}
    {hW : W ≤ c.domain} {hW' : W ≤ c'.domain} {hV : W ≤ Opens.comap p.toContinuousMap V}
    (e : g.Sends p hV (c.coords.restrict hW) (c'.coords.restrict hW')) {y : N.space} (hy : j y ∈ W)
    {v : ℂ} (hv : S.HasValue (g.spin : S.functions V) (p (j y)) v) {U : Opens N.space}
    {a : N.functions U} {f : ℂ} (h : HasCoefficient a (j.pullback c'.domain c'.coords.θ) y f) :
    HasCoefficient a (j.pullback c.domain c.coords.θ) y (f * v⁻¹) := by
  obtain ⟨W₁, h₁, h₁', F, hy₁, hF, eF⟩ := h
  let r := ((M.restrict hV).comp (p.pullback V)).toAlgHom
  have hθ : M.restrict hW' c'.coords.θ = r ↑g.spin⁻¹ * M.restrict hW c.coords.θ := by
    refine (congrArg PlanePoint.θ e).trans (?_ : r g.shift.θ + r ↑g.spin⁻¹ * _ = _)
    rw [eq_zero_of_odd hS g.shift.parity_θ, map_zero, zero_add]
    rfl
  have hyV : p (j y) ∈ V := hV hy
  have hu : S.HasValue (↑g.spin⁻¹ : S.functions V) (p (j y)) v⁻¹ := by
    obtain ⟨φ, hφ⟩ := S.exists_value hyV
    rw [hφ] at hv ⊢
    exact eq_inv_of_mul_eq_one_left (by rw [← hv, ← map_mul, Units.inv_mul, map_one])
  have hu' := ((hu.pullback p).restrict hV hy).pullback j
  let O : Opens N.space := W₁ ⊓ Opens.comap j.toContinuousMap W
  have hO : O ≤ Opens.comap j.toContinuousMap W := inf_le_right
  have hyO : y ∈ O := ⟨hy₁, hy⟩
  refine ⟨O, inf_le_left.trans h₁, fun x hx => hW hx.2, N.restrict inf_le_left F *
    N.restrict hO (j.pullback W (r ↑g.spin⁻¹)), hyO, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := N.exists_value hyO
    have h₂ := hF.restrict (inf_le_left : O ≤ W₁) hyO
    have h₃ := hu'.restrict hO hyO
    rw [hφ] at h₂ h₃ ⊢
    exact (map_mul _ _ _).trans (congrArg₂ _ h₂ h₃)
  · have h₂ := congrArg (N.restrict (inf_le_left : O ≤ W₁)) eF
    have h₃ := congrArg (fun b => N.restrict hO (j.pullback W b)) hθ
    rw [map_mul, N.restrict_restrict, N.restrict_restrict] at h₂
    simp only [map_mul, j.pullback_restrict, N.restrict_restrict] at h₃
    rw [h₂, h₃, mul_assoc]

theorem CSManifold.HasCoefficient.mul_left {U V : Opens M.space} {a b : M.functions U}
    {θ : M.functions V} {x : M.space} {r c : ℂ} (hb : M.HasValue b x r)
    (h : HasCoefficient a θ x c) : HasCoefficient (b * a) θ x (r * c) := by
  obtain ⟨W, h, h', f, hx, hf, e⟩ := h
  obtain ⟨φ, hφ⟩ := M.exists_value hx
  refine ⟨W, h, h', M.restrict h b * f, hx, ?_, by rw [map_mul, e, mul_assoc]⟩
  have hb' := hb.restrict h hx
  rw [hφ] at hf hb' ⊢
  rw [map_mul, hf, hb']

/-- With one odd coordinate the multiples of odd functions are odd. -/
theorem CSManifold.mul_mem_oddFunctions (h : M.oddDim = 1) {U : Opens M.space} (b : M.functions U)
    {a : M.functions U} (ha : a ∈ M.oddFunctions U) : b * a ∈ M.oddFunctions U :=
  M.ext_eval fun t x hx hxU => by
    have h' := (t.eval_parity hx hxU a).symm.trans (congrArg (t.eval hx hxU) ha)
    rw [map_neg] at h'
    rw [t.eval_parity, map_neg, map_mul, mul_eq_smul_of_involute h _ h', map_smul, h', smul_neg]

namespace Collar

variable (hS : S.IsPoint) {Y : Collar S} (a b : Y.core.oddFunctions ⊤)

include hS

theorem exists_hasCoefficient {c : PlaneChart Y.total} (hc : c ∈ Y.atlas) {y : Y.core.space}
    (hy : Y.incl y ∈ c.domain) :
    ∃ f, HasCoefficient a.1 (Y.incl.pullback c.domain c.coords.θ) y f := by
  obtain ⟨W, h, h', b, hyW, e⟩ := exists_eq_mul_theta hS a.2 trivial hc hy
  obtain ⟨f, hf⟩ := exists_hasValue hyW b
  exact ⟨f, W, h, h', b, hyW, hf, e⟩

/-- A spinor on the core is zero if its coefficients are. -/
theorem eq_zero_of_hasCoefficient {a : Y.core.oddFunctions ⊤} (h : ∀ y, ∃ c ∈ Y.atlas,
    Y.incl y ∈ c.domain ∧ HasCoefficient a.1 (Y.incl.pullback c.domain c.coords.θ) y 0) : a = 0 :=
  Subtype.ext (Y.core.ext_eval fun t x hx hxU => by
    obtain ⟨c, hc, hxc, W, h, h', b, hxW, hb, e⟩ := h x
    have hθ := (t.eval_parity hx (h' hxW) (Y.incl.pullback c.domain c.coords.θ)).symm.trans
      (congrArg (t.eval hx (h' hxW)) (((Y.incl.pullback c.domain).map_parity _).symm.trans
        (congrArg (Y.incl.pullback c.domain).toAlgHom c.coords.parity_θ)))
    rw [map_neg, map_neg] at hθ
    rw [← t.eval_restrict h hx hxW, e, map_mul, t.eval_restrict h' hx hxW, mul_eq_smul_of_involute
      (by rw [Y.oddDim_core, hS.2.1]) _ hθ, (hasValue_iff t hx hxW).1 hb, zero_smul]
    exact (map_zero _).symm)

/-- The product of the coefficients of two spinors with the sign of the chart does not depend on the
chart. -/
theorem exists_forall_eq (y : Y.core.space) : ∃ F : ℂ, ∀ c ∈ Y.atlas, Y.incl y ∈ c.domain →
    ∀ ε, Y.HasSign c y ε → ∃ f g, HasCoefficient a.1 (Y.incl.pullback c.domain c.coords.θ) y f ∧
      HasCoefficient b.1 (Y.incl.pullback c.domain c.coords.θ) y g ∧ F = f * g * ε := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨c, hc, hy⟩ := Y.exists_chart (Y.incl y)
  obtain ⟨ε, hε⟩ := Y.exists_hasSign hc hy
  obtain ⟨f, hf⟩ := exists_hasCoefficient hS a hc hy
  obtain ⟨g, hg⟩ := exists_hasCoefficient hS b hc hy
  refine ⟨f * g * ε, fun c' hc' hy' ε' hε' => ?_⟩
  obtain ⟨f', hf'⟩ := exists_hasCoefficient hS a hc' hy'
  obtain ⟨g', hg'⟩ := exists_hasCoefficient hS b hc' hy'
  refine ⟨f', g', hf', hg', ?_⟩
  obtain ⟨V, u, W, hW, hW', hV, hyW, e⟩ := Y.isometricAt c hc c' hc' _ hy hy'
  have hyV : Y.proj (Y.incl y) ∈ V := hV hyW
  obtain ⟨v, hv⟩ := exists_hasValue hyV (u.spin : S.functions V)
  have h := Y.spin_sq hc hc' hε.self_of_nhds hε' hyW e hv
  rw [hasCoefficient_unique hS hc hy hf (hf'.mul_inv hS.2.1 e hyW hv),
    hasCoefficient_unique hS hc hy hg (hg'.mul_inv hS.2.1 e hyW hv)]
  have h' : v⁻¹ * v⁻¹ * ε = ε' := by
    rw [← _root_.mul_inv, ← sq, h]
    rcases hε.self_of_nhds.1 with rfl | rfl <;> rcases hε'.1 with rfl | rfl <;> norm_num
  rw [← h']
  ring

/-- This product is a continuous function on the core, whose integral over the core is the integral
of the two spinors. -/
theorem exists_density [MeasurableSpace Y.core.space] [BorelSpace Y.core.space] :
    ∃ (F : Y.core.oddFunctions ⊤ →ₗ[ℂ] Y.core.oddFunctions ⊤ →ₗ[ℂ] C(Y.core.space, ℂ))
      (μ : Measure Y.core.space), IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
        (∀ a b, Y.IsPairing a b (∫ y, F a b y ∂μ)) ∧
        ∀ {a b : Y.core.oddFunctions ⊤} {y : Y.core.space} {c : PlaneChart Y.total}, c ∈ Y.atlas →
          Y.incl y ∈ c.domain → ∀ {ε : ℝ}, Y.HasSign c y ε → ∀ {f g : ℂ},
            HasCoefficient a.1 (Y.incl.pullback c.domain c.coords.θ) y f →
              HasCoefficient b.1 (Y.incl.pullback c.domain c.coords.θ) y g →
                F a b y = f * g * ε := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have : CompactSpace Y.core.space :=
    isCompact_univ_iff.1 (Y.isProperMap_core.isCompact_preimage isCompact_univ)
  choose F hF using exists_forall_eq hS (Y := Y)
  have hFeq {a b : Y.core.oddFunctions ⊤} {y : Y.core.space} {c : PlaneChart Y.total}
      (hc : c ∈ Y.atlas) (hy : Y.incl y ∈ c.domain) {ε : ℝ} (hε : Y.HasSign c y ε) {f g : ℂ}
      (hf : HasCoefficient a.1 (Y.incl.pullback c.domain c.coords.θ) y f)
      (hg : HasCoefficient b.1 (Y.incl.pullback c.domain c.coords.θ) y g) :
      F a b y = f * g * ε := by
    obtain ⟨f', g', hf', hg', e⟩ := hF a b y c hc hy ε hε
    rw [e, hasCoefficient_unique hS hc hy hf hf', hasCoefficient_unique hS hc hy hg hg']
  have hcont (a b) : Continuous (F a b) := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨c, hc, hy⟩ := Y.exists_chart (Y.incl y)
    obtain ⟨ε, hε⟩ := Y.exists_hasSign hc hy
    obtain ⟨W, h, h', A, hyW, eA⟩ := exists_eq_mul_theta hS a.2 trivial hc hy
    obtain ⟨W', k, k', A', hyW', eA'⟩ := exists_eq_mul_theta hS b.2 trivial hc hy
    choose α hα using fun x : W => exists_hasValue x.2 A
    choose α' hα' using fun x : W' => exists_hasValue x.2 A'
    have hcα := continuous_value hα
    have hcα' := continuous_value hα'
    have hcont : Continuous fun x : ↥(W ⊓ W') => α ⟨x, x.2.1⟩ * α' ⟨x, x.2.2⟩ * (ε : ℂ) := by
      fun_prop
    refine ((W ⊓ W').isOpenEmbedding'.continuousAt_iff (x := ⟨y, hyW, hyW'⟩)).1
      (hcont.continuousAt.congr ?_)
    filter_upwards [continuous_subtype_val.continuousAt.eventually hε] with x hx
    exact (hFeq hc (h' x.2.1) hx ⟨W, h, h', A, x.2.1, hα _, eA⟩
      ⟨W', k, k', A', x.2.2, hα' _, eA'⟩).symm
  have hsign (y : Y.core.space) : ∃ c ∈ Y.atlas, Y.incl y ∈ c.domain ∧ ∃ ε, Y.HasSign c y ε := by
    obtain ⟨c, hc, hy⟩ := Y.exists_chart (Y.incl y)
    exact ⟨c, hc, hy, (Y.exists_hasSign hc hy).imp fun _ h => h.self_of_nhds⟩
  have hcomm (a b : Y.core.oddFunctions ⊤) (y) : F a b y = F b a y := by
    obtain ⟨c, hc, hy, ε, hε⟩ := hsign y
    obtain ⟨f, hf⟩ := exists_hasCoefficient hS a hc hy
    obtain ⟨g, hg⟩ := exists_hasCoefficient hS b hc hy
    rw [hFeq hc hy hε hf hg, hFeq hc hy hε hg hf, mul_comm f]
  have hadd (a a' b : Y.core.oddFunctions ⊤) (y) : F (a + a') b y = F a b y + F a' b y := by
    obtain ⟨c, hc, hy, ε, hε⟩ := hsign y
    obtain ⟨f, hf⟩ := exists_hasCoefficient hS a hc hy
    obtain ⟨f', hf'⟩ := exists_hasCoefficient hS a' hc hy
    obtain ⟨g, hg⟩ := exists_hasCoefficient hS b hc hy
    rw [hFeq hc hy hε hf hg, hFeq hc hy hε hf' hg, hFeq (a := a + a') hc hy hε (hf.add hf') hg,
      add_mul, add_mul]
  have hsmul (r : ℂ) (a b : Y.core.oddFunctions ⊤) (y) : F (r • a) b y = r • F a b y := by
    obtain ⟨c, hc, hy, ε, hε⟩ := hsign y
    obtain ⟨f, hf⟩ := exists_hasCoefficient hS a hc hy
    obtain ⟨g, hg⟩ := exists_hasCoefficient hS b hc hy
    rw [hFeq hc hy hε hf hg, hFeq (a := r • a) hc hy hε (hf.smul r) hg, smul_eq_mul, mul_assoc,
      mul_assoc, mul_assoc]
  obtain ⟨k, ℓ, γ, hγ', h₁, h₂, h₃⟩ := Y.exists_closedCurves
  have hγ (i) : Continuous (γ i) := continuous_iff_continuousAt.2 fun t => (hγ' i t).le
  let μ : Measure Y.core.space := ∑ i, (volume.restrict (Ioc 0 (ℓ i))).map (γ i)
  have hμ : IsFiniteMeasure μ := inferInstance
  refine ⟨LinearMap.mk₂ ℂ (fun a b => ⟨F a b, hcont a b⟩)
    (fun a a' b => ContinuousMap.ext (hadd a a' b)) (fun r a b => ContinuousMap.ext (hsmul r a b))
      (fun a b b' => ContinuousMap.ext fun y => ?_) (fun r a b => ContinuousMap.ext fun y => ?_),
        μ, hμ, ⟨fun U hU ⟨y, hy⟩ h0 => ?_⟩, fun a b => ?_, hFeq⟩
  · exact (hcomm _ _ _).trans ((hadd _ _ _ _).trans (congrArg₂ _ (hcomm _ _ _) (hcomm _ _ _)))
  · exact (hcomm _ _ _).trans ((hsmul _ _ _ _).trans (congrArg _ (hcomm _ _ _)))
  · obtain ⟨⟨i, t⟩, ht, rfl⟩ := h₂.surjOn (mem_univ y)
    rw [Measure.finsetSum_apply, Finset.sum_eq_zero_iff] at h0
    have h := h0 i (Finset.mem_univ i)
    rw [Measure.map_apply (hγ i).measurable hU.measurableSet,
      Measure.restrict_apply (hU.preimage (hγ i)).measurableSet] at h
    refine ((hU.preimage (hγ i)).inter isOpen_Ioo).measure_ne_zero volume (mem_closure_iff.1
      (closure_Ioo (h₁ i).1.ne ▸ Ico_subset_Icc_self ht) _ (hU.preimage (hγ i)) hy)
        (measure_mono_null (inter_subset_inter_right _ Ioo_subset_Ioc_self) h)
  · refine ⟨hS, k, ℓ, γ, fun i t => F a b (γ i t), h₁, h₂, fun i t c hc hy => ?_, ?_⟩
    · obtain ⟨ε, v, hε, hv⟩ := h₃ i t c hc hy
      obtain ⟨f, hf⟩ := exists_hasCoefficient hS a hc hy
      obtain ⟨g, hg⟩ := exists_hasCoefficient hS b hc hy
      exact ⟨ε, v, hε.1, hv, hε.2, f, g, hf, hg, hFeq hc hy hε hf hg⟩
    · refine (integral_finsetSum_measure fun i _ => (hcont a b).integrable_of_hasCompactSupport
        (.of_compactSpace _)).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [intervalIntegral.integral_of_le (h₁ i).1.le]
      exact integral_map (hγ i).aemeasurable (hcont a b).aestronglyMeasurable

/-- The integral of two spinors over the core of a collar over a point exists and is a symmetric
nondegenerate bilinear form. -/
theorem exists_pairingForm : ∃ B : LinearMap.BilinForm ℂ (Y.core.oddFunctions ⊤), B.IsSymm ∧
    B.Nondegenerate ∧ ∀ a b w, Y.IsPairing a b w ↔ B a b = w := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have : CompactSpace Y.core.space :=
    isCompact_univ_iff.1 (Y.isProperMap_core.isCompact_preimage isCompact_univ)
  let : MeasurableSpace Y.core.space := borel _
  have : BorelSpace Y.core.space := ⟨rfl⟩
  obtain ⟨F, μ, _, _, hB, hFeq⟩ := exists_density hS (Y := Y)
  have hint (a b : Y.core.oddFunctions ⊤) : Integrable (F a b) μ :=
    (F a b).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsign (y : Y.core.space) : ∃ c ∈ Y.atlas, Y.incl y ∈ c.domain ∧ ∃ ε, Y.HasSign c y ε := by
    obtain ⟨c, hc, hy⟩ := Y.exists_chart (Y.incl y)
    exact ⟨c, hc, hy, (Y.exists_hasSign hc hy).imp fun _ h => h.self_of_nhds⟩
  let B (a b : Y.core.oddFunctions ⊤) : ℂ := ∫ y, F a b y ∂μ
  have hBcomm (a b) : B a b = B b a := integral_congr_ae (.of_forall fun y => by
    obtain ⟨c, hc, hy, ε, hε⟩ := hsign y
    obtain ⟨f, hf⟩ := exists_hasCoefficient hS a hc hy
    obtain ⟨g, hg⟩ := exists_hasCoefficient hS b hc hy
    exact (hFeq hc hy hε hf hg).trans ((hFeq hc hy hε hg hf).trans (by rw [mul_comm g])).symm)
  have hB0 (a) (ha : ∀ b, B a b = 0) : a = 0 := by
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y, F a a y ≠ 0 := by
      by_contra! h
      refine hne (eq_zero_of_hasCoefficient hS fun y => ?_)
      obtain ⟨c, hc, hyc, ε, hε⟩ := hsign y
      obtain ⟨f, hf⟩ := exists_hasCoefficient hS a hc hyc
      have h0 := (hFeq hc hyc hε hf hf).symm.trans (h y)
      obtain rfl : f = 0 := by
        rcases hε.1 with rfl | rfl <;> simpa using h0
      exact ⟨c, hc, hyc, hf⟩
    let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj (F a a y)))
    have hLc (b) : Continuous fun x => L (F a b x) := L.continuous.comp (F a b).continuous
    have hLy : 0 < L (F a a y) := by
      change 0 < (conj (F a a y) * F a a y).re
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      positivity
    obtain ⟨χ, V, W, hyV, -, hW, hV₁, hW₀, hχ⟩ := Y.core.exists_nonneg_bump
      (U := ⟨{x | 0 < L (F a a x)}, isOpen_lt continuous_const (hLc a)⟩) (x := y) hLy
    choose r hr hr' using hχ
    let b : Y.core.oddFunctions ⊤ :=
      ⟨χ * a.1, mul_mem_oddFunctions (by rw [Y.oddDim_core, hS.2.1]) χ a.2⟩
    have hL (x) : L (F a b x) = r x * L (F a a x) := by
      obtain ⟨c, hc, hxc, ε, hε⟩ := hsign x
      obtain ⟨f, hf⟩ := exists_hasCoefficient hS a hc hxc
      have e : F a b x = r x • F a a x := by
        rw [hFeq hc hxc hε hf hf, hFeq (b := b) hc hxc hε hf (hf.mul_left (hr' x)),
          Complex.real_smul]
        ring
      rw [e, map_smul, smul_eq_mul]
    have hL0 (x) : 0 ≤ L (F a b x) := by
      rw [hL]
      have h : x ∈ _ ⊔ W := hW.ge trivial
      rcases h with h | h
      · exact mul_nonneg (hr x) (le_of_lt h)
      · have hx := (hasValue_restrict_iff le_top h).2 (hr' x)
        obtain ⟨φ, hφ⟩ := Y.core.exists_value h
        rw [hW₀, hφ, map_zero] at hx
        rw [Complex.ofReal_eq_zero.1 hx.symm, zero_mul]
    have hy₁ : r y = 1 := by
      have hx := (hasValue_restrict_iff le_top hyV).2 (hr' y)
      obtain ⟨φ, hφ⟩ := Y.core.exists_value hyV
      rw [hV₁, hφ, map_one] at hx
      exact Complex.ofReal_eq_one.1 hx.symm
    refine ((hLc b).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := y)
      (.of_compactSpace _) hL0 (by rw [hL, hy₁, one_mul]; exact hLy.ne')).ne' ?_
    exact (L.integral_comp_comm (hint a b)).trans ((congrArg L (ha b)).trans (map_zero L))
  refine ⟨LinearMap.mk₂ ℂ B (fun a a' b => ?_) (fun r a b => ?_) (fun a b b' => ?_) fun r a b => ?_,
    ⟨hBcomm⟩, ⟨hB0, fun b h => hB0 b fun a => (hBcomm b a).trans (h a)⟩,
      fun a b w => ⟨fun h => (hB a b).unique hS h, fun h => h ▸ hB a b⟩⟩
  · simp only [B, map_add, LinearMap.add_apply, ContinuousMap.add_apply,
      integral_add (hint _ _) (hint _ _)]
  · simp only [B, map_smul, LinearMap.smul_apply, ContinuousMap.smul_apply, integral_smul]
  · simp only [B, map_add, ContinuousMap.add_apply, integral_add (hint _ _) (hint _ _)]
  · simp only [B, map_smul, ContinuousMap.smul_apply, integral_smul]

end Collar

end FurtherTheory

end
