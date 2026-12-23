/-
Changing the fibres of a chart family along a disc.
-/
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularRecentre
import Canon.Lemmas.Manifold.SupportedPerturbation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Gluable

/-!
# Changing the fibres of a chart family

A smooth family of diffeomorphisms of the fibres that is the identity at the ends changes a chart
family along a disc into another.  So the disc can be made as small a section as wanted, with the
origin as its value over a given interior point, while the fibre over this point is changed by a
given diffeomorphism.

## Main definitions and results

* `SeidelSmith.IsCentredFamily`: smooth families of diffeomorphisms that fix the origin.
* `SeidelSmith.exists_linearising_family`: a smooth function with onto derivative becomes linear.
* `SeidelSmith.isDiscChart_comp_fibre`: the changed chart family.
* `SeidelSmith.exists_recentred_chart`, `SeidelSmith.exists_recentred_joinedChart`: small sections
  with prescribed changes of one fibre, for one disc and for two consecutive discs.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)

noncomputable section

namespace SeidelSmith

/-- A smooth family of diffeomorphisms of a vector space that starts at the identity and fixes the
origin, and the family of the inverses. -/
structure IsCentredFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ Θ' : ℝ → E → E) : Prop where
  contDiff : ContDiff ℝ ∞ (Function.uncurry Θ)
  contDiff_inverse : ContDiff ℝ ∞ (Function.uncurry Θ')
  left_inv : ∀ t w, Θ' t (Θ t w) = w
  right_inv : ∀ t w, Θ t (Θ' t w) = w
  apply_zero : ∀ w, Θ 0 w = w
  map_zero : ∀ t, Θ t 0 = 0

namespace IsCentredFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Θ Θ' : ℝ → E → E}

/-- The constant family. -/
theorem const : IsCentredFamily (fun _ (w : E) => w) fun _ w => w :=
  ⟨contDiff_snd, contDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The inverses are a family of the same kind. -/
theorem symm (h : IsCentredFamily Θ Θ') : IsCentredFamily Θ' Θ :=
  ⟨h.contDiff_inverse, h.contDiff, h.right_inv, h.left_inv,
    fun w => by simpa only [h.apply_zero] using h.left_inv 0 w,
    fun t => by simpa only [h.map_zero] using h.left_inv t 0⟩

/-- The maps of the unit interval are small near the origin, uniformly. -/
theorem exists_norm_lt (h : IsCentredFamily Θ Θ') {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w, ‖w‖ < δ → ∀ t ∈ Icc (0 : ℝ) 1, ‖Θ t w‖ < ε := by
  have hev : ∀ᶠ w in 𝓝 (0 : E), ∀ t ∈ Icc (0 : ℝ) 1, ‖Θ t w‖ < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun q : E × ℝ => ‖Θ q.2 q.1‖ :=
      (h.contDiff.continuous.comp (continuous_snd.prodMk continuous_fst)).norm
    exact hc.continuousAt.eventually (eventually_lt_nhds (by simpa [h.map_zero] using hε))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨δ, hδ, fun w hw => hδ' (by simpa using hw)⟩

end IsCentredFamily

/-- Near a zero at which its derivative is onto a smooth function is linear, after one stage of a
smooth family of diffeomorphisms that fix the zero. -/
theorem exists_linearising_family {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    (hf0 : f 0 = 0) {A : E →L[ℝ] F} (hA : HasFDerivAt f A 0) (hs : Function.Surjective A) :
    ∃ Θ Θ' : ℝ → E → E, IsCentredFamily Θ Θ' ∧ ∀ᶠ w in 𝓝 0, w ∈ U ∧ f w = A (Θ 1 w) := by
  obtain ⟨S, hS⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have hAS : ∀ y, A (S y) = y := fun y => DFunLike.congr_fun hS y
  let L := toEuclidean (E := E)
  set φ := fun v => L (S (f (L.symm v) - A (L.symm v))) with hφ
  have hφs : ContDiffOn ℝ ∞ φ (L.symm ⁻¹' U) :=
    L.contDiff.comp_contDiffOn (S.contDiff.comp_contDiffOn
      ((hf.comp L.symm.contDiff.contDiffOn fun v hv => hv).sub
        (A.contDiff.comp L.symm.contDiff).contDiffOn))
  have hφ0 : φ 0 = 0 := by simp [hφ, hf0]
  have hφ' : HasFDerivAt (𝕜 := ℝ) φ 0 0 := by
    have h1 : HasFDerivAt (fun w => f w - A w) (A - A) (L.symm 0) := by
      rw [map_zero]
      exact hA.sub A.hasFDerivAt
    exact (L.hasFDerivAt.comp 0 (S.hasFDerivAt.comp 0 (h1.comp 0 L.symm.hasFDerivAt))).congr_fderiv
      (by simp)
  obtain ⟨r, hr, -, -, -, χ, -, -, hχ1, hχ0, hgs, hgl⟩ :=
    PlaneIsotopy.exists_cutoff_perturbation (hU.preimage L.symm.continuous)
      (by simpa using h0) hφs hφ0 hφ' one_pos
  set g := fun v => χ v • φ v
  obtain ⟨hΘ, hid, ⟨Θ', hΘ', hinv⟩, -⟩ := Manifold.isSupportedFamily_add (O := univ)
    (g := fun t v => Real.smoothTransition t • g v)
    ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hgs.comp contDiff_snd))
    (fun v => by simp) (isCompact_closedBall 0 (2 * r)) (subset_univ _)
    (fun t v hv => by simp [g, hχ0 v hv]) fun t v => by
      rw [fderiv_fun_const_smul ((hgs.differentiable (by simp)) v), nnnorm_smul]
      have h1 : ‖fderiv ℝ g v‖₊ ≤ 1 / 2 := norm_fderiv_le_of_lipschitz ℝ hgl
      have h2 : ‖Real.smoothTransition t‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
        exact Real.smoothTransition.le_one t
      exact (mul_le_mul' h2 h1).trans (one_mul _).le
  refine ⟨fun t w => L.symm (L w + Real.smoothTransition t • g (L w)),
    fun t w => L.symm (Θ' t (L w)),
    ⟨L.symm.contDiff.comp (hΘ.comp (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd))),
      L.symm.contDiff.comp (hΘ'.comp (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd))),
      fun t w => by simp [(hinv t (L w)).1], fun t w => by simp [(hinv t (L w)).2],
      fun w => by simp, fun t => by simp [g, hφ0]⟩, ?_⟩
  filter_upwards [L.continuous.continuousAt.preimage_mem_nhds
    (by rw [map_zero]; exact closedBall_mem_nhds 0 hr), hU.mem_nhds h0] with w hw hwU
  refine ⟨hwU, ?_⟩
  simp [g, hχ1 _ hw, hφ, hAS]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A smooth family of diffeomorphisms of the fibres that is the identity at the ends changes a
chart family into another. -/
theorem isDiscChart_comp_fibre (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {θ θ' : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ')
    (hl : ∀ q w, θ' (q, θ (q, w)) = w) (hr : ∀ q w, θ (q, θ' (q, w)) = w)
    {ρ' R' : ℝ} (hρ' : 0 < ρ') (hR : R ≤ R') (hfar : ∀ q w, R' < |q.2| → θ (q, w) = w)
    (hball : ∀ q ∈ strip, ∀ w ∈ ball (0 : Fin d → ℂ) ρ', θ (q, w) ∈ ball 0 ρ)
    (hreal : ∀ t : ℝ, ∀ w ∈ ball (0 : Fin d → ℂ) ρ',
      (θ ((0, t), w) ∈ realVectors d ↔ w ∈ realVectors d) ∧
        (θ ((1, t), w) ∈ realVectors d ↔ w ∈ realVectors d)) :
    IsDiscChart Tα Tβ x y (fun q => Φ (q.1, θ q)) (fun q => θ' (q.1, Ψ q))
      {q | (q.1, θ q) ∈ V} W ρ' R' := by
  set T : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun q => (q.1, θ q) with hT
  have hTs : ContDiff ℝ ∞ T := contDiff_fst.prodMk hθ
  have hpos : ∀ t : ℝ, R' < t → R' < |t| := fun t ht => ht.trans_le (le_abs_self t)
  have hneg : ∀ t : ℝ, t < -R' → R' < |t| := fun t ht => (lt_neg.2 ht).trans_le (neg_le_abs t)
  have hinv : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q : (ℝ × ℝ) × X => θ' (q.1, Ψ q)) W :=
    hθ'.contMDiff.comp_contMDiffOn (contMDiffOn_fst.prodMk_space h.contMDiffOn_inverse)
  exact
    { radius_pos := hρ'
      time_nonneg := h.time_nonneg.trans hR
      isOpen_source := h.isOpen_source.preimage hTs.continuous
      isOpen_target := h.isOpen_target
      subset_source := fun q hq => h.subset_source ⟨hq.1, hball _ hq.1 _ hq.2⟩
      contMDiffOn := h.contMDiffOn.comp hTs.contMDiff.contMDiffOn fun q hq => hq
      isInvertible := fun q hq => by
        refine GLUA.isInvertible_fibreDeriv (F := fun q => θ' (q.1, Ψ q)) h.isOpen_target hinv
          (((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq)).comp q
            hTs.contMDiff.contMDiffAt).mdifferentiableAt (by simp)) (h.left_inv _ hq).1 ?_
        filter_upwards [(Continuous.prodMk_right q.1).continuousAt.preimage_mem_nhds
          ((h.isOpen_source.preimage hTs.continuous).mem_nhds hq)] with v hv
        rw [(h.left_inv (q.1, θ (q.1, v)) hv).2, hl]
      contMDiffOn_inverse := hinv
      left_inv := fun q hq => ⟨(h.left_inv _ hq).1, by rw [(h.left_inv (q.1, θ q) hq).2, hl]⟩
      right_inv := fun q hq => by simpa only [mem_ofPred_eq, hr] using h.right_inv q hq
      static_pos := fun q t hq h1 h2 => by
        have e1 : θ q = q.2 := hfar q.1 q.2 (hpos _ h1)
        have e2 : θ ((q.1.1, t), q.2) = q.2 := hfar _ _ (hpos _ h2)
        simpa only [mem_ofPred_eq, hT, e1, e2] using
          h.static_pos (T q) t hq (hR.trans_lt h1) (hR.trans_lt h2)
      static_neg := fun q t hq h1 h2 => by
        have e1 : θ q = q.2 := hfar q.1 q.2 (hneg _ h1)
        have e2 : θ ((q.1.1, t), q.2) = q.2 := hfar _ _ (hneg _ h2)
        simpa only [mem_ofPred_eq, hT, e1, e2] using
          h.static_neg (T q) t hq (show q.1.2 < -R by linarith) (by linarith)
      zero_pos := fun q hq h1 => by
        have e1 : θ (q, 0) = 0 := hfar q 0 (hpos _ h1)
        have hq' : (q, θ (q, 0)) ∈ V := hq
        rw [e1] at hq' ⊢
        exact h.zero_pos q hq' (hR.trans_lt h1)
      zero_neg := fun q hq h1 => by
        have e1 : θ (q, 0) = 0 := hfar q 0 (hneg _ h1)
        have hq' : (q, θ (q, 0)) ∈ V := hq
        rw [e1] at hq' ⊢
        exact h.zero_neg q hq' (by linarith)
      edge_zero := fun t v hv =>
        (h.edge_zero t _ (hball _ ⟨by simp, mem_univ _⟩ v hv)).trans (hreal t v hv).1
      edge_one := fun t v hv =>
        (h.edge_one t _ (hball _ ⟨by simp, mem_univ _⟩ v hv)).trans (hreal t v hv).2 }


variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)}

/-- A chart family in which a disc is a section of at most a quarter of the radius can be changed
so that the disc becomes as small as wanted, the point of the disc over `q₀` becomes the origin and
the fibre over `q₀` is changed by a given diffeomorphism. -/
theorem exists_recentred_chart (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hu : IsWhitneyDisk Tα Tβ x y u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) strip)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) (hb : ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ openStrip) {Θ Θ' : ℝ → (Fin d → ℂ) → Fin d → ℂ} (hΘ : IsCentredFamily Θ Θ') :
    ∃ ρ₀ > 0, ∀ ρ' ∈ Ioc 0 ρ₀, ∃ R₀ ≥ R, ∀ R' ≥ R₀,
      ∃ θ θ' : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ,
        IsDiscChart Tα Tβ x y (fun q => Φ (q.1, θ q)) (fun q => θ' (q.1, Ψ q))
          {q | (q.1, θ q) ∈ V} W ρ' R' ∧ (∀ q w, R' < |q.2| → θ (q, w) = w) ∧
        (∀ w, θ (q₀, w) = Ψ (q₀, stripForm u q₀) + Θ' 1 w) ∧
        ∃ ξ' : StripSections d p, IsSectionOf (fun q => Φ (q.1, θ q)) ρ' ξ' u ∧
          ∀ q, ‖CR.rep ξ' q‖ ≤ ρ' / 4 := by
  have hρ := h.radius_pos
  have hΨ : ∀ q ∈ strip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ ρ / 4 := fun q hq =>
    ⟨(hξ.eq_inverse h hq).1, (hξ.eq_inverse h hq).2.symm ▸ hb q⟩
  obtain ⟨ρ₀, hρ₀, hΘρ⟩ := hΘ.symm.exists_norm_lt (show 0 < ρ / 4 by linarith)
  refine ⟨ρ₀, hρ₀, fun ρ' hρ' => ?_⟩
  obtain ⟨ε, hε, hΘε⟩ := hΘ.exists_norm_lt (show 0 < ρ' / 4 by linarith [hρ'.1])
  set m := min ε (ρ / 4) / 4 with hm_def
  have hm : 0 < m := by positivity
  have hmε : 2 * m < ε := by linarith [min_le_left ε (ρ / 4)]
  have hmρ : 2 * m < ρ / 4 := by linarith [min_le_right ε (ρ / 4)]
  -- a smooth field close to the section
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨ξ₃, hξ₃, hrep₃⟩ := GLUA.exists_isSectionOf (p := 3) h hu hsm hends
    (show ρ / 4 < ρ by linarith) hΨ
  obtain ⟨f, η, hf, hfc, hfre, -, hrepη, hclose⟩ :=
    TR.exists_smooth_section_near (by norm_num) (by norm_num) ξ₃ hm
  have hfΨ : ∀ q ∈ strip, ‖Ψ (q, stripForm u q) - f q‖ ≤ m := fun q hq => by
    have := hclose q hq
    rwa [map_sub, Pi.sub_apply, hrepη q hq, hrep₃ hq] at this
  obtain ⟨T, hT⟩ : ∃ T, ∀ q : ℝ × ℝ, T < |q.2| → f q = 0 := by
    obtain ⟨T, hT⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨T, fun q hq => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
    have := mem_closedBall_zero_iff.1 (hT hmem)
    exact absurd ((Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans this) hq.not_ge
  -- a bump near `q₀`
  set δ := min q₀.1 (1 - q₀.1) with hδ_def
  have hδ : 0 < δ := lt_min hq₀.1.1 (by linarith [hq₀.1.2])
  let β : ContDiffBump q₀ := ⟨δ / 2, δ, by linarith, by linarith⟩
  have hβ0 : ∀ q : ℝ × ℝ, δ ≤ dist q q₀ → β q = 0 := fun q hq => β.zero_of_le_dist hq
  have hβ1 : β q₀ = 1 := β.one_of_mem_closedBall (mem_closedBall_self (by positivity))
  have hβI : ∀ q, β q ∈ Icc (0 : ℝ) 1 := fun q => ⟨β.nonneg, β.le_one⟩
  have hq₀s : q₀ ∈ strip := TR.openStrip_subset_strip hq₀
  set b := Ψ (q₀, stripForm u q₀) with hb_def
  set ζ : ℝ × ℝ → Fin d → ℂ := fun q => f q + β q • (b - f q₀) with hζ_def
  have hζs : ContDiff ℝ ∞ ζ := hf.add (β.contDiff.smul contDiff_const)
  have hζ₀ : ζ q₀ = b := by simp [hζ_def, hβ1]
  have hζΨ : ∀ q ∈ strip, ‖Ψ (q, stripForm u q) - ζ q‖ ≤ 2 * m := fun q hq => by
    have e : Ψ (q, stripForm u q) - ζ q = (Ψ (q, stripForm u q) - f q) - β q • (b - f q₀) := by
      simp only [hζ_def]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hfΨ q hq
    have h2 : ‖β q • (b - f q₀)‖ ≤ m := by
      rw [norm_smul, Real.norm_of_nonneg (hβI q).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hβI q).2).trans (hfΨ q₀ hq₀s)
    linarith
  refine ⟨max R (max T (|q₀.2| + δ)), le_max_left _ _, fun R' hR' => ?_⟩
  have hRR : R ≤ R' := (le_max_left _ _).trans hR'
  have hTR : T ≤ R' := (le_max_left _ _).trans ((le_max_right _ _).trans hR')
  have hδR : |q₀.2| + δ ≤ R' := (le_max_right _ _).trans ((le_max_right _ _).trans hR')
  have hβfar : ∀ q : ℝ × ℝ, R' < |q.2| → β q = 0 := fun q hq => hβ0 q (by
    have h1 : dist q.2 q₀.2 ≤ dist q q₀ := (Prod.dist_eq (x := q) (y := q₀)) ▸ le_max_right _ _
    rw [Real.dist_eq] at h1
    linarith [abs_sub_abs_le_abs_sub q.2 q₀.2])
  have hζfar : ∀ q : ℝ × ℝ, R' < |q.2| → ζ q = 0 := fun q hq => by
    simp only [hζ_def, hβfar q hq, hT q (hTR.trans_lt hq), zero_smul, add_zero]
  set θ : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := fun q => ζ q.1 + Θ' (β q.1) q.2 with hθ_def
  set θ' : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := fun q => Θ (β q.1) (q.2 - ζ q.1) with hθ'_def
  have hβs : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin d → ℂ) => β q.1 := β.contDiff.comp contDiff_fst
  have hfar : ∀ q w, R' < |q.2| → θ (q, w) = w := fun q w hq => by
    simp only [hθ_def, hζfar q hq, hβfar q hq, hΘ.symm.apply_zero, zero_add]
  have hβedge : ∀ t : ℝ, β (0, t) = 0 ∧ β (1, t) = 0 := fun t => by
    have h0 : dist (0 : ℝ) q₀.1 ≤ dist ((0, t) : ℝ × ℝ) q₀ :=
      (Prod.dist_eq (x := ((0, t) : ℝ × ℝ)) (y := q₀)) ▸ le_max_left _ _
    have h1 : dist (1 : ℝ) q₀.1 ≤ dist ((1, t) : ℝ × ℝ) q₀ :=
      (Prod.dist_eq (x := ((1, t) : ℝ × ℝ)) (y := q₀)) ▸ le_max_left _ _
    rw [Real.dist_eq] at h0 h1
    exact ⟨hβ0 _ (((min_le_left _ _).trans (by
      simpa using le_abs_self q₀.1)).trans h0), hβ0 _ (((min_le_right _ _).trans
      (le_abs_self _)).trans h1)⟩
  have hreq : ∀ a v : Fin d → ℂ, a ∈ realVectors d →
      (a + v ∈ realVectors d ↔ v ∈ realVectors d) := fun a v ha =>
    forall_congr' fun k => by simp [ha k]
  have hchart := isDiscChart_comp_fibre h (θ := θ) (θ' := θ') (ρ' := ρ') (R' := R')
    ((hζs.comp contDiff_fst).add (hΘ.contDiff_inverse.comp (hβs.prodMk contDiff_snd)))
    (hΘ.contDiff.comp (hβs.prodMk (contDiff_snd.sub (hζs.comp contDiff_fst))))
    (fun q w => by simp only [hθ_def, hθ'_def, add_sub_cancel_left, hΘ.right_inv])
    (fun q w => by simp only [hθ_def, hθ'_def, hΘ.left_inv, add_sub_cancel])
    hρ'.1 hRR hfar (fun q hq w hw => mem_ball_zero_iff.2 (by
      have h1 := hζΨ q hq
      have h2 := (hΨ q hq).2
      have h3 := hΘρ w ((mem_ball_zero_iff.1 hw).trans_le hρ'.2) (β q) (hβI q)
      have h4 : ‖ζ q‖ ≤ ‖Ψ (q, stripForm u q)‖ + ‖Ψ (q, stripForm u q) - ζ q‖ :=
        norm_le_norm_add_norm_sub _ _
      linarith [norm_add_le (ζ q) (Θ' (β q) w)]))
    fun t w _ => by
      simp only [hθ_def, hζ_def, (hβedge t).1, (hβedge t).2, hΘ.symm.apply_zero, zero_smul,
        add_zero]
      exact ⟨hreq _ w (hfre t).1, hreq _ w (hfre t).2⟩
  have hval : ∀ q ∈ strip, ‖θ' (q, Ψ (q, stripForm u q))‖ ≤ ρ' / 4 := fun q hq =>
    (hΘε _ ((hζΨ q hq).trans_lt hmε) (β q) (hβI q)).le
  obtain ⟨ξ', hξ', hrep'⟩ := GLUA.exists_isSectionOf (p := p) hchart hu hsm hends
    (r := ρ' / 4) (by linarith [hρ'.1]) fun q hq => ⟨(hΨ q hq).1, hval q hq⟩
  refine ⟨θ, θ', hchart, hfar, fun w => by simp only [hθ_def, hζ₀, hβ1], ξ', hξ', fun q => ?_⟩
  by_cases hq : q ∈ strip
  · rw [hrep' hq]
    exact hval q hq
  · rw [CR.rep_of_notMem ξ' hq, norm_zero]
    linarith [hρ'.1]

section Joined

variable {z : X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {v : C(closedBall (0 : ℂ) 1, X)}
  [T2Space X]

/-- Joined chart families with two consecutive discs as small sections, in which the points of the
discs over `q₀` are the origins and the fibres over `q₀` are changed by given diffeomorphisms. -/
theorem exists_recentred_joinedChart (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hu : IsDiscBetween Tα Tβ J x y u) (hv : IsDiscBetween Tα Tβ J y z v) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ openStrip) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R, GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R ∧
      ∃ b₁ b₂ : Fin d → ℂ, (q₀, b₁) ∈ V₁ ∧ Φ₁ (q₀, b₁) = stripForm u q₀ ∧ (q₀, b₂) ∈ V₂ ∧
        Φ₂ (q₀, b₂) = stripForm v q₀ ∧
        ∀ Θ₁ Θ₁' Θ₂ Θ₂', IsCentredFamily Θ₁ Θ₁' → IsCentredFamily Θ₂ Θ₂' → ∀ r > 0,
          ∃ Φ₁' Φ₂' Ψ₁' Ψ₂' V₁' V₂' ρ' R', ρ' ≤ r ∧
            GLUB.IsJoinedChart Tα Tβ x y z Φ₁' Φ₂' Ψ₁' Ψ₂' V₁' V₂' W₁ W₂ ρ' R' ∧
            (∀ w, Φ₁' (q₀, w) = Φ₁ (q₀, b₁ + Θ₁' 1 w) ∧ Φ₂' (q₀, w) = Φ₂ (q₀, b₂ + Θ₂' 1 w)) ∧
            (∃ ξ : StripSections d p, IsSectionOf Φ₁' ρ' ξ u ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ' / 4) ∧
            ∃ ξ : StripSections d p, IsSectionOf Φ₂' ρ' ξ v ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ' / 4 := by
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    hT.exists_joinedChart hJ p hu hv
  obtain ⟨husm, huends⟩ := hT.smooth_of_isDiscBetween hJ hu
  obtain ⟨hvsm, hvends⟩ := hT.smooth_of_isDiscBetween hJ hv
  have hs := TR.openStrip_subset_strip hq₀
  obtain ⟨h₁V, h₁⟩ := hj.fst.right_inv (q₀, stripForm u q₀) (hξ₁.eq_inverse hj.fst hs).1
  obtain ⟨h₂V, h₂⟩ := hj.snd.right_inv (q₀, stripForm v q₀) (hξ₂.eq_inverse hj.snd hs).1
  refine ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, _, _, h₁V, h₁, h₂V, h₂,
    fun Θ₁ Θ₁' Θ₂ Θ₂' hΘ₁ hΘ₂ r hr => ?_⟩
  obtain ⟨ρ₁, hρ₁, H₁⟩ := exists_recentred_chart hj.fst hu.isWhitneyDisk
    (TR.contMDiffOn_stripForm_of_smooth husm) huends hξ₁ hb₁ hq₀ hΘ₁
  obtain ⟨ρ₂, hρ₂, H₂⟩ := exists_recentred_chart hj.snd hv.isWhitneyDisk
    (TR.contMDiffOn_stripForm_of_smooth hvsm) hvends hξ₂ hb₂ hq₀ hΘ₂
  have hρ' : 0 < min r (min ρ₁ ρ₂) := lt_min hr (lt_min hρ₁ hρ₂)
  obtain ⟨R₁, hR₁, H₁⟩ := H₁ _ ⟨hρ', (min_le_right _ _).trans (min_le_left _ _)⟩
  obtain ⟨R₂, hR₂, H₂⟩ := H₂ _ ⟨hρ', (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨θ₁, θ₁', hΦ₁, hfar₁, hθ₁, hs₁⟩ := H₁ (max R₁ R₂) (le_max_left _ _)
  obtain ⟨θ₂, θ₂', hΦ₂, hfar₂, hθ₂, hs₂⟩ := H₂ (max R₁ R₂) (le_max_right _ _)
  refine ⟨_, _, _, _, _, _, _, _, min_le_left _ _, ⟨hΦ₁, hΦ₂, fun s t t' w ht ht' => ?_⟩,
    fun w => ⟨by simp only [hθ₁], by simp only [hθ₂]⟩, hs₁, hs₂⟩
  have hR : R ≤ max R₁ R₂ := hR₁.trans (le_max_left _ _)
  simp only [mem_ofPred_eq, hfar₁ (s, t) w (ht.trans_le (le_abs_self _)),
    hfar₂ (s, t') w ((lt_neg.2 ht').trans_le (neg_le_abs _))]
  exact hj.agree s t t' w (hR.trans_lt ht) (ht'.trans_le (neg_le_neg hR))

end Joined

end SeidelSmith
