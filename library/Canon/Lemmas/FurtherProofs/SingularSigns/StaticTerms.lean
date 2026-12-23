/-
The perturbations of a family of cobordisms over the static parts of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.SingularCobordism.SlidSlices
import Canon.Lemmas.FurtherProofs.SingularCobordism.Solutions
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticGauge

/-!
# The perturbations over static slabs

Near a time with perturbations the orbifold of a cobordism is the cylinder over a slice, and a
singular connection over the cobordism is a connection over this cylinder, after a transformation
with unit values.  So the perturbations of the cobordisms of a family, at connections which are
carried along with the pieces, are the values of slice terms at forms over graphs.

## Main results

* `FurtherProofs.Orbifold.IsStaticSlab.exists_reading`: connections over a static slab.
* `FurtherProofs.Orbifold.IsStaticTerm.eventually_readForm_eq`: the perturbations of the family.
* `FurtherProofs.Orbifold.IsFamilyReading.isPathTermOf`: the perturbation at the parameter of the
  orbifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton TranslationFamily Set MeasureTheory Filter
open FurtherProofs.InstantonKnot (formMap headForm readForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.SingularCobordism

variable {n : ℕ} {K : Finset (Fin n)} {χ : Fin n → ℍ[ℝ] → ℝ} {τ : parameterSpace K} {t₀ : ℝ}

/-- Small translations move all points of the sphere by small times. -/
theorem tendsto_displacement (hχ : ∀ i, SmoothOn (χ i) (Metric.sphere 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : parameterSpace K in 𝓝 0, ∀ x ∈ Metric.sphere (0 : ℍ[ℝ]) 1, |displacement χ v x| < ε := by
  choose C hC using fun i => (isCompact_sphere (0 : ℍ[ℝ]) 1).exists_bound_of_continuousOn
    ((hχ i).continuousOn Subset.rfl)
  have h1 : Tendsto (fun v : parameterSpace K => ∑ i, |(v : Fin n → ℝ) i| * C i) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun v : parameterSpace K => ∑ i, |(v : Fin n → ℝ) i| * C i :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_subtype_val).abs.mul continuous_const
    simpa using h2.tendsto 0
  filter_upwards [h1.eventually_lt_const hε] with v hv x hx
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum fun i _ => ?_).trans_lt hv)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC i x hx) (abs_nonneg _)

/-- Properties near a parameter and a time hold for small translations of the points. -/
theorem eventually_displacement (hχ : ∀ i, SmoothOn (χ i) (Metric.sphere 0 1))
    {p : parameterSpace K × ℝ → Prop} (hp : ∀ᶠ z in 𝓝 (τ, t₀), p z) :
    ∀ᶠ z : parameterSpace K × ℝ in 𝓝 (0, t₀), ∀ x ∈ Metric.sphere (0 : ℍ[ℝ]) 1,
      p (τ + z.1, z.2 + displacement χ z.1 x) ∧ ∀ y ∈ Metric.sphere (0 : ℍ[ℝ]) 1,
        p (τ + z.1, z.2 + displacement χ z.1 x - displacement χ z.1 y) := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hp
  have hδ' : 0 < δ / 3 := by positivity
  have h1 := (continuous_fst (X := parameterSpace K) (Y := ℝ)).tendsto (0, t₀) |>.eventually
    ((tendsto_displacement hχ hδ').and (Metric.ball_mem_nhds 0 hδ))
  have h2 := (continuous_snd (X := parameterSpace K) (Y := ℝ)).tendsto (0, t₀) |>.eventually
    (Metric.ball_mem_nhds t₀ hδ')
  filter_upwards [h1, h2] with z ⟨hz, hz'⟩ hz'' x hx
  have h3 : dist (τ + z.1) τ < δ := by simpa [dist_eq_norm] using hz'
  have h6 : |z.2 - t₀| < δ / 3 := hz''
  rw [abs_lt] at h6
  have h4 := abs_lt.1 (hz x hx)
  refine ⟨h (max_lt h3 ?_), fun y hy => h (max_lt h3 ?_)⟩
  · exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have h5 := abs_lt.1 (hz y hy)
    exact abs_lt.2 ⟨by linarith, by linarith⟩

end FurtherProofs.SingularCobordism

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {n : ℕ} {K : Finset (Fin n)} {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]}
  {P : (Fin n → ℝ) → ℝ → Form → Form} {χ : Fin n → ℍ[ℝ] → ℝ} {τ : parameterSpace K}
  {r : X → ℝ × ℍ[ℝ]} {e : parameterSpace K ≃L[ℝ] Λ} {Q : Family F Λ} {θ : Λ → X → ℝ}
  {t₀ : ℝ} {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {g : Gram} {M : Form} {R' : Gram}
  {ρ : N.Slice → ℍ[ℝ]} {c : OpenPartialHomeomorph (ℝ × N.Slice) X} {u : ℝ × N.Slice → ℍ[ℝ]}
  {U : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : ℝ × N.Slice → FormSpace}
  {f : parameterSpace K × ℝ → Form → ℝ} {S : parameterSpace K × ℝ → SliceTerm N.bundle}

omit [MeasurableSpace X] [BorelSpace X] in
/-- Functions on the sphere as functions over the orbifold. -/
theorem IsSphere.isSmoothFunction {T : MetricFrame I X 3} {F : QuaternionBundle T} {M : Form}
    {ρ : X → ℍ[ℝ]} (hN : IsSphere V g M R' F ρ) {h : ℍ[ℝ] → ℝ}
    (hh : SmoothOn h (Metric.sphere 0 1)) : IsSmoothFunction I fun x => h (ρ x) := by
  intro x
  have h8 : ContDiffAt ℝ ∞ (fun y : ℍ[ℝ] => h (‖y‖⁻¹ • y)) (ρ (proj x)) :=
    hh.contDiffAt_radial isOpen_univ (univ_inter _).symm
      (mem_sphere_zero_iff_norm.2 (hN.norm_eq_one _))
  have h9 : ContMDiffAt I 𝓘(ℝ) ∞ ((fun y : ℍ[ℝ] => h (‖y‖⁻¹ • y)) ∘ (ρ ∘ proj)) x :=
    ContDiffAt.comp_contMDiffAt (x := x) h8 hN.isReading.contMDiff.contMDiffAt
  refine h9.congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp [hN.norm_eq_one]

/-- A function with unit values which is carried along by a shear. -/
private theorem smoothOn_slide {q : ℝ → ℍ[ℝ] → ℍ[ℝ]} {h : ℍ[ℝ] → ℝ} {t : ℝ}
    (hV : V ⊆ Metric.sphere 0 1) (hh : SmoothOn h (Metric.sphere 0 1))
    (hq : ∀ x ∈ V, ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] => q p.1 (‖p.2‖⁻¹ • p.2)) (t - h x, x)) :
    SmoothOn (fun y => q (t - h y) y) V := by
  intro x hx
  have h1 : ContDiffWithinAt ℝ ∞ (fun x : ℍ[ℝ] => h (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V} x :=
    hh.mono_sphere hV x hx
  have h0 : x ≠ 0 := by
    rintro rfl
    simpa using hV hx
  have h2 : ContDiffAt ℝ ∞ (fun y : ℍ[ℝ] => ‖y‖⁻¹ • y) x :=
    ((contDiffAt_norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul contDiffAt_id
  have h3 {y : ℍ[ℝ]} (hy : ‖y‖⁻¹ • y ∈ V) :
      q (t - h (‖y‖⁻¹ • y)) (‖y‖⁻¹ • y) =
        q (t - h (‖y‖⁻¹ • y)) (‖‖y‖⁻¹ • y‖⁻¹ • ‖y‖⁻¹ • y) := by
    rw [mem_sphere_zero_iff_norm.1 (hV hy), inv_one, one_smul]
  have h4 := (hq _ hx).comp_contDiffWithinAt x ((contDiffWithinAt_const.sub h1).prodMk
    h2.contDiffWithinAt)
  exact h4.congr (fun y hy => h3 hy) (h3 hx)

/-- **The perturbations near a static slab**, for connections which are carried along. -/
theorem IsStaticTerm.eventually_readForm_eq (hχ : ∀ i, SmoothOn (χ i) (Metric.sphere 0 1))
    (hs : IsStaticSlab F r t₀ N V g M R' ρ c u U b)
    (ht : IsStaticTerm W P τ e Q θ t₀ V g M R' ρ c U b f S) {q : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hq : ∀ t x, ‖q t x‖ = 1) (hq' : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ V,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] => q p.1 (‖p.2‖⁻¹ • p.2)) (t, x))
    {A' : ℝ × N.Slice → FormSpace} (hA' : N.bundle.cylinder.IsConnection A') {A : PairPath}
    (hA : ∀ᶠ t in 𝓝 t₀, ∀ y, ρ y ∈ V → A' (t, y) = WithLp.toLp 2 (Fin.cons
      ((q t (ρ y))⁻¹ * (A t).1 (ρ y) * q t (ρ y) + (q t (ρ y))⁻¹ * deriv (fun s => q s (ρ y)) t)
      (readForm R' ρ (gaugeTransform (q t) (A t).2 - M) y))) :
    ∀ᶠ z : parameterSpace K × ℝ in 𝓝 (0, t₀), ∀ y, ρ y ∈ V → ∀ i,
      readForm R' ρ (P (τ + z.1 : parameterSpace K) (z.2 + displacement χ z.1 (ρ y))
          (slide (displacement χ z.1) A (z.2 + displacement χ z.1 (ρ y))).2) y i =
        q z.2 (ρ y) * (S (τ + z.1, z.2 + displacement χ z.1 (ρ y))).toFun (N.frame.graphForm A'
          fun x => z.2 + displacement χ z.1 (ρ y) - displacement χ z.1 (ρ x)) y i *
            (q z.2 (ρ y))⁻¹ := by
  have := hs.compactSpace
  have hN := hs.isSphere
  have hV : V ⊆ Metric.sphere 0 1 := hN.eq_inter ▸ inter_subset_right
  have h1 := SingularCobordism.eventually_displacement hχ (τ := τ)
    ((((ht.isTermOf.and ht.exists_isVariation).and (ht.gaugeTransform_eq.and ht.term_eq))))
  have h2 := SingularCobordism.eventually_displacement hχ (τ := τ)
    (continuous_snd.tendsto (τ, t₀) |>.eventually (hq'.and hA))
  filter_upwards [h1, h2] with z h1 h2 y hy i
  have hy' : ρ y ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := hV hy
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := (h1 _ hy').1
  have h7 := (h2 _ hy').2
  set t := z.2 + displacement χ z.1 (ρ y)
  set h := displacement χ z.1
  have hh : SmoothOn h (Metric.sphere 0 1) := SingularCobordism.smoothOn_displacement hχ z.1
  set k : ℍ[ℝ] → ℍ[ℝ] := fun x => q (t - h x) x
  have hk : SmoothOn k V := smoothOn_slide hV hh fun x hx => (h7 x (hV hx)).1 x hx
  have hg : IsSmoothFunction (𝓡 3) fun x => t - h (ρ x) :=
    contMDiff_const.sub (hN.isSmoothFunction hh)
  have h8 (x : N.Slice) (hx : ρ x ∈ V) : N.frame.graphForm A' (fun x => t - h (ρ x)) x =
      readForm R' ρ (gaugeTransform k (slide h A t).2 - M) x :=
    hN.graphForm_eq_readForm hh hx (((h7 _ (hV hx)).1 _ hx).differentiableAt (by simp))
      ((h7 _ (hV hx)).2 x hx)
  have h9 := hN.readForm_starTwo_variation h3 h4 h5 (fun x => hq _ _) hk (hA'.graphForm hg) h8 hy i
  have h10 (j : Fin 3) : P (τ + z.1 : parameterSpace K) t (slide h A t).2 j (ρ y) =
      starTwo g (variation V (f (τ + z.1, t)) (slide h A t).2) j (ρ y) := by
    have h11 := h6 _ (hN.mem_configurationSpace (hA'.graphForm hg) h8).1 _
      (star_mem_gaugeGroup ⟨hk, fun x _ => hq _ _⟩) j _ hy
    rwa [SingularCobordism.gaugeTransform_star fun x => hq _ _] at h11
  have h12 : k (ρ y) = q z.2 (ρ y) := congrArg (q · (ρ y)) (add_sub_cancel_right _ _)
  rw [← h12, ← h9]
  simp only [readForm, h10]


omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
/-- **Connections over a static slab**, near its time, as connections over the cylinder. -/
theorem IsStaticSlab.exists_isConnection [I.Boundaryless]
    (hs : IsStaticSlab F r t₀ N V g M R' ρ c u U b) {a : X → FormSpace} (ha : F.IsConnection a) :
    ∃ A', N.bundle.cylinder.IsConnection A' ∧ ∀ᶠ t in 𝓝 t₀, ∀ y,
      A' (t, y) = formMap 1 (U (t, y)).symm (a (c (t, y))) + b (t, y) := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hs.mem_source
  let f : ContDiffBump t₀ := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  refine ⟨fun p => f p.1 • (formMap 1 (U p).symm (a (c p)) + b p),
    ⟨MetricBundle.isSmooth_iff.2 fun p => ?_, fun p i => ?_⟩, ?_⟩
  · by_cases hp : dist p.1 t₀ < δ
    · have hp' := h hp p.2
      refine MetricBundle.IsSmoothAt.smul ?_ ((hs.isBundleMap.isSmoothAt_form hp'
        (ha.1.isSmoothAt _)).add (hs.isBundleMap.isSmoothAt_shift hp'))
      exact (f.contDiff.contMDiff.comp contMDiff_fst).contMDiffAt
    · refine (MetricBundle.isSmooth_zero.isSmoothAt p).congr_of_eventuallyEq ?_
      have h1 : p.1 ∉ closure (Metric.ball t₀ (δ / 2)) := fun h1 => hp <|
        (Metric.closure_ball_subset_closedBall h1).trans_lt (by linarith)
      filter_upwards [continuous_fst.continuousAt.eventually
        (isClosed_closure.isOpen_compl.mem_nhds h1)] with z hz
      have h2 : f z.1 = 0 := by
        rw [← Function.notMem_support, f.support_eq]
        exact fun h2 => hz (subset_closure h2)
      rw [h2, zero_smul, Pi.zero_apply]
  · rw [PiLp.smul_apply, PiLp.add_apply, Quaternion.re_smul, Quaternion.re_add,
      InstantonKnot.formMap_one_apply, InstantonKnot.re_apply_of_map_mul fun x y =>
        (U p).injective (by simp [hs.isBundleMap.map_mul]), ha.2, hs.isBundleMap.re_eq_zero,
      add_zero, smul_zero]
  · filter_upwards [f.eventuallyEq_one] with t ht y
    exact (congrArg (· • _) ht).trans (one_smul _ _)

omit [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] in
/-- One-forms where the metric is a product. -/
theorem readPath_eq {R : Gram4} {x : X} {y : N.Slice} (e : (r x).2 = ρ y)
    (hR : R (r x).1 (ρ y) = productGram (R' (ρ y))) (v : PairPath) :
    InstantonKnot.readPath R r v x =
      WithLp.toLp 2 (Fin.cons ((v (r x).1).1 (ρ y)) (readForm R' ρ (v (r x).1).2 y)) := by
  refine PiLp.ext fun μ => ?_
  simp only [InstantonKnot.readPath, e, hR]
  refine Fin.cases ?_ (fun i => ?_) μ <;>
    simp [productGram, InstantonKnot.component, readForm, Fin.sum_univ_succ]

omit [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] in
/-- Electric parts of self-dual two-forms where the metric is a product. -/
theorem readValue_eq {R : Gram4} {x : X} {y : N.Slice} (e : (r x).2 = ρ y)
    (hR : R (r x).1 (ρ y) = productGram (R' (ρ y))) (v : PairPath) :
    InstantonKnot.readValue R r v x =
      WithLp.toLp 2 (Fin.cons ((v (r x).1).1 (ρ y)) (readForm R' ρ (v (r x).1).2 y)) := by
  refine PiLp.ext fun μ => ?_
  simp only [InstantonKnot.readValue, e, hR]
  refine Fin.cases ?_ (fun i => ?_) μ <;> simp [productGram, readForm]

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Connections over a static slab** as singular connections. -/
theorem IsStaticSlab.exists_reading [I.Boundaryless] {W : ℝ → Set ℍ[ℝ]} {G R : Gram4}
    {A₀ A : PairPath} (h : IsCobordism W G A₀ R F r)
    (hs : IsStaticSlab F r t₀ N V g M R' ρ c u U b) (hW : ∀ᶠ t in 𝓝 t₀, W t = V)
    {a : X → FormSpace} (ha : F.IsConnection a)
    (hA : ∀ x, (r x).2 ∈ W (r x).1 → a x = InstantonKnot.readPath R r (A - A₀) x) :
    (∀ᶠ t in 𝓝 t₀, ∀ x ∈ V, R t x = productGram (R' x)) ∧
    ∃ (q : ℝ → ℍ[ℝ] → ℍ[ℝ]) (A' : ℝ × N.Slice → FormSpace), (∀ t x, ‖q t x‖ = 1) ∧
      (∀ᶠ t in 𝓝 t₀, ∀ x ∈ V,
        ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] => q p.1 (‖p.2‖⁻¹ • p.2)) (t, x)) ∧
      N.bundle.cylinder.IsConnection A' ∧
      (∀ᶠ t in 𝓝 t₀, ∀ y,
        A' (t, y) = formMap 1 (U (t, y)).symm (a (c (t, y))) + b (t, y)) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ y, ρ y ∈ V → (∀ p, U (t, y) p = q t (ρ y) * p * (q t (ρ y))⁻¹) ∧
        A' (t, y) = WithLp.toLp 2 (Fin.cons ((q t (ρ y))⁻¹ * (A t).1 (ρ y) * q t (ρ y) +
            (q t (ρ y))⁻¹ * deriv (fun s => q s (ρ y)) t)
          (readForm R' ρ (gaugeTransform (q t) (A t).2 - M) y)) := by
  obtain ⟨hR, q, hq, hq', h1⟩ := hs.exists_gauge h hW
  obtain ⟨A', hA', h2⟩ := hs.exists_isConnection ha
  refine ⟨hR, q, A', hq, hq', hA', h2, ?_⟩
  filter_upwards [h1, h2, hR, hW, hs.mem_source] with t h1 h2 hR hW hc y hy
  obtain ⟨h3, h4⟩ := h1 y hy
  refine ⟨h3, ?_⟩
  have h5 : r (c (t, y)) = (t, ρ y) := hs.apply_eq (hc y)
  have h6 := hA (c (t, y)) (by rw [h5, hW]; exact hy)
  have h7 (p : ℍ[ℝ]) : (U (t, y)).symm p = (q t (ρ y))⁻¹ * p * q t (ρ y) := by
    have h0 : q t (ρ y) ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
    rw [LinearIsometryEquiv.symm_apply_eq, h3, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0,
      one_mul, mul_inv_cancel_right₀ h0]
  rw [h2, h4, h6, readPath_eq (congrArg Prod.snd h5) (by rw [h5]; exact hR _ hy), h5]
  refine PiLp.ext fun μ => ?_
  rw [PiLp.add_apply, InstantonKnot.formMap_one_apply, h7]
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [Fin.cons_zero, Pi.sub_apply, Prod.fst_sub, mul_sub, sub_mul]
    abel
  · simp only [Fin.cons_succ, readForm, Pi.sub_apply, Prod.snd_sub, gaugeTransform,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub, sub_mul]
    congr 1
    abel


variable {G : (Fin n → ℝ) → Gram4} {A₀ : (Fin n → ℝ) → PairPath} {R : Gram4} [I.Boundaryless]

/-- **The term of the family** at the parameter is that of the cobordism. -/
theorem IsFamilyReading.isPathTermOf (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r)
    (hQ : IsFamilyReading W G P χ τ r e Q θ) :
    IsPathTermOf F (W τ) R (A₀ τ) r (P τ) (Q.term (e τ)) := by
  intro A a ha hA x hx
  rcases hQ.isStaticTerm (r x).1 with ⟨h1, h2⟩ | ⟨N, V, g, M, R', ρ, c, u, U, b, f, S, hs, ht⟩
  · have h3 := h1.self_of_nhds
    rw [h2.self_of_nhds a ha x rfl]
    refine PiLp.ext (Fin.cases rfl fun i => ?_)
    simp [InstantonKnot.readValue, h3 _ _ _ hx]
  have hW : ∀ᶠ t in 𝓝 (r x).1, W τ t = V :=
    (Continuous.prodMk_right τ).continuousAt.eventually ht.slice_eq
  obtain ⟨hR, q, A', hq, hq', hA', h1, h2⟩ := hs.exists_reading h hW ha hA
  rw [hW.self_of_nhds] at hx
  obtain ⟨y, hy⟩ := hs.isSphere.subset_range hx
  have h3 : r (c ((r x).1, y)) = ((r x).1, ρ y) := hs.apply_eq (hs.mem_source.self_of_nhds y)
  have h4 : c ((r x).1, y) = x := h.injective (h3.trans (Prod.ext rfl hy))
  have h5 := ht.familyTerm_eq.self_of_nhds a ha y
  have h6 := ht.eventually_readForm_eq hQ.isTrivialisation.1 hs hq hq' hA'
    (h2.mono fun t h y hy => (h y hy).2) |>.self_of_nhds y (hy ▸ hx)
  have h7 : displacement χ (0 : parameterSpace K) = fun _ => 0 := by
    funext z
    simp [displacement]
  have h8 : slide (fun _ => 0) A (r x).1 = A (r x).1 := by
    refine Prod.ext ?_ ?_
    · simp [slide]
    · funext k z
      simp [slide, frameDeriv]
  have h9 : timeSlice (fun p => formMap 1 (U p).symm (a (c p)) + b p) (r x).1 =
      timeSlice A' (r x).1 := funext fun y => by
    simp only [timeSlice, h1.self_of_nhds y]
  simp only [h7, h8, add_zero, sub_zero, N.frame.graphForm_const, hy] at h6
  rw [← h4]
  simp only [h4, e.symm_apply_apply, hQ.time_eq, h9] at h5 ⊢
  rw [h5, readValue_eq hy.symm (hR.self_of_nhds _ (hy ▸ hx))]
  refine PiLp.ext fun μ => ?_
  rw [InstantonKnot.formMap_one_apply, (h2.self_of_nhds y (hy ▸ hx)).1, hy]
  refine Fin.cases ?_ (fun i => (h6 i).symm) μ
  simp [headForm]

end FurtherProofs.Orbifold
