/-
The fundamental group of the plane without finitely many points of the real axis.
-/
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Published2.PuncturedPlane
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Subpath

/-!
# The fundamental group of a punctured plane is free on the standard generators

Cut the plane without finitely many points of the real axis along the vertical half-lines that go
up from the punctures.  What remains is contractible, and a meridian of a puncture whose arc stays
below the axis crosses the cuts only once.
-/

namespace Published2.PuncturedPlane

open Complex Filter Metric Set Topology MulOpposite

variable {V : Set ℂ}

/-- The plane cut along the vertical half-lines that go up from the points of `V`. -/
def cutPlane (V : Set ℂ) : Set ℂ := {z | ∀ c ∈ V, z.re = c.re → z.im < c.im}

theorem mem_cutPlane_of_im_neg (hV : ∀ v ∈ V, v.im = 0) {z : ℂ} (hz : z.im < 0) : z ∈ cutPlane V :=
  fun c hc _ => (hV c hc).symm ▸ hz

/-- The plane cut above points of the real axis is contractible: push it down below the axis. -/
theorem contractibleSpace_cutPlane (hV : ∀ v ∈ V, v.im = 0) : ContractibleSpace (cutPlane V) := by
  have hmem : ∀ (z : cutPlane V) (s : ℝ), 0 ≤ s → (z : ℂ) - s * I ∈ cutPlane V := by
    intro z s hs c hc h
    have := z.2 c hc (by simpa using h)
    simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith
  have hlow : ∀ z : ℂ, z.im < 0 → z ∈ cutPlane V := fun _ => mem_cutPlane_of_im_neg hV
  let f : C(cutPlane V, cutPlane V) := ⟨fun z => ⟨(z : ℂ) - ((|(z : ℂ).im| + 1 : ℝ) : ℂ) * I,
    hmem z _ (by positivity)⟩, by fun_prop⟩
  have hf : ∀ z : cutPlane V, (f z : ℂ).im < 0 := fun z => by
    have : (f z : ℂ).im = (z : ℂ).im - (|(z : ℂ).im| + 1) := by simp [f]
    rw [this]
    linarith [le_abs_self (z : ℂ).im]
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨-I, hlow _ (by simp)⟩, ContinuousMap.Homotopic.trans (g := f) ⟨{
    toFun := fun p => ⟨(p.2 : ℂ) - ((p.1 * (|(p.2 : ℂ).im| + 1) : ℝ) : ℂ) * I,
      hmem p.2 _ (mul_nonneg p.1.2.1 (by positivity))⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (by simp)
    map_one_left := fun z => Subtype.ext (by simp [f]) }⟩ ⟨{
    toFun := fun p => ⟨AffineMap.lineMap (f p.2 : ℂ) (-I) (p.1 : ℝ), hlow _
      ((convex_halfSpace_im_lt 0).lineMap_mem (hf p.2) (by simp) p.1.2)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (by simp)
    map_one_left := fun z => Subtype.ext (by simp) }⟩⟩

/-- Finitely many points of the real axis have a positive distance from each other. -/
theorem exists_gap (hfin : V.Finite) (hV : ∀ v ∈ V, v.im = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ V, ∀ c' ∈ V, c ≠ c' → 2 * δ < |c.re - c'.re| := by
  have := hfin.to_subtype
  have key : ∀ p : V × V, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (p.1 : ℂ) ≠ p.2 → 2 * δ < |(p.1 : ℂ).re - (p.2 : ℂ).re| := fun p => by
    by_cases h : (p.1 : ℂ) = p.2
    · exact .of_forall fun _ h' => absurd h h'
    · have hpos : 0 < |(p.1 : ℂ).re - (p.2 : ℂ).re| := abs_pos.2 (sub_ne_zero.2 fun hre =>
        h (Complex.ext hre ((hV _ p.1.2).trans (hV _ p.2.2).symm)))
      have : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero 2)).mono_left
          nhdsWithin_le_nhds
      filter_upwards [this.eventually (gt_mem_nhds hpos)] with δ hδ _ using hδ
  obtain ⟨δ, h1, h2⟩ := ((Filter.eventually_all.2 key).and eventually_mem_nhdsWithin).exists
  exact ⟨δ, h2, fun c hc c' hc' h => h1 (⟨c, hc⟩, ⟨c', hc'⟩) h⟩

/-- The crossing function of a punctured plane: the fundamental group is free on the punctures,
and the image of a loop is read off from its passages through the half-lines above them. -/
theorem exists_crossing (hfin : V.Finite) (hV : ∀ v ∈ V, v.im = 0) {b : ↥Vᶜ}
    (hb : (b : ℂ).im < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (ψ : FundamentalGroup ↥Vᶜ b ≃* FreeGroup ↥V)
      (Ψ : ∀ x y : ↥Vᶜ, Path x y → (FreeGroup ↥V)ᵐᵒᵖ),
      (∀ {x y z : ↥Vᶜ} (p : Path x y) (q : Path y z), Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q) ∧
      (∀ {x y : ↥Vᶜ} (p q : Path x y), p.Homotopic q → Ψ _ _ p = Ψ _ _ q) ∧
      (∀ {x y : ↥Vᶜ} (p : Path x y), (∀ t, (p t : ℂ) ∈ cutPlane V) → Ψ _ _ p = 1) ∧
      (∀ (c : V) {x y : ↥Vᶜ} (p : Path x y),
        (∀ t, 0 < (p t : ℂ).im ∧ |(p t : ℂ).re - (c : ℂ).re| < δ) →
        (c : ℂ).re < (x : ℂ).re → (y : ℂ).re < (c : ℂ).re → Ψ _ _ p = op (.of c)) ∧
      ∀ l : Path b b, ψ (.fromPath (.mk l)) = (Ψ _ _ l).unop := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap hfin hV
  have hemb : IsEmbedding (Subtype.val : ↥Vᶜ → ℂ) := IsEmbedding.subtypeVal
  have himg : ∀ s : Set ℂ, s ⊆ Vᶜ → (Subtype.val : ↥Vᶜ → ℂ) '' (Subtype.val ⁻¹' s) = s :=
    fun s hs => by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.2 hs
  have hsc : ∀ s : Set ℂ, s ⊆ Vᶜ → ContractibleSpace s →
      IsSimplyConnected (Subtype.val ⁻¹' s : Set ↥Vᶜ) := fun s hs h => by
    rw [← hemb.isSimplyConnected_image, himg s hs]
    have := h
    exact (inferInstance : SimplyConnectedSpace s)
  have hpc : ∀ s : Set ℂ, s ⊆ Vᶜ → IsPathConnected s →
      IsPathConnected (Subtype.val ⁻¹' s : Set ↥Vᶜ) := fun s hs h => by
    rw [hemb.isInducing.isPathConnected_iff, himg s hs]
    exact h
  have hreal : ∀ z : ℂ, z.im ≠ 0 → z ∈ Vᶜ := fun z hz hv => hz (hV z hv)
  let O : V → Set ℂ := fun c =>
    {z | 0 < z.im} ∩ ({z | (c : ℂ).re - δ < z.re} ∩ {z | z.re < (c : ℂ).re + δ})
  let R : V → Set ℂ := fun c =>
    {z | 0 < z.im} ∩ ({z | (c : ℂ).re < z.re} ∩ {z | z.re < (c : ℂ).re + δ})
  let L : V → Set ℂ := fun c =>
    {z | 0 < z.im} ∩ ({z | (c : ℂ).re - δ < z.re} ∩ {z | z.re < (c : ℂ).re})
  have hconv : ∀ x y : ℝ, Convex ℝ ({z : ℂ | 0 < z.im} ∩ ({z | x < z.re} ∩ {z | z.re < y})) :=
    fun x y => (convex_halfSpace_im_gt 0).inter
      ((convex_halfSpace_re_gt x).inter (convex_halfSpace_re_lt y))
  have hopen : ∀ x y : ℝ, IsOpen ({z : ℂ | 0 < z.im} ∩ ({z | x < z.re} ∩ {z | z.re < y})) :=
    fun x y => (isOpen_lt continuous_const continuous_im).inter
      ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const))
  have hne : ∀ x y : ℝ, x < y →
      ({z : ℂ | 0 < z.im} ∩ ({z | x < z.re} ∩ {z | z.re < y})).Nonempty := fun x y h =>
    ⟨⟨(x + y) / 2, 1⟩, show (0 : ℝ) < 1 from one_pos, show x < (x + y) / 2 by linarith, show (x + y) / 2 < y by linarith⟩
  have hsub : ∀ x y : ℝ, {z : ℂ | 0 < z.im} ∩ ({z | x < z.re} ∩ {z | z.re < y}) ⊆ Vᶜ :=
    fun x y z hz => hreal z (show 0 < z.im from hz.1).ne'
  have hYsub : cutPlane V ⊆ Vᶜ := fun z hz hv => (hz z hv rfl).ne rfl
  have huniq : ∀ (c c' : V) (z : ℂ), z ∈ O c → z ∈ O c' → c = c' := by
    rintro ⟨c, hc⟩ ⟨c', hc'⟩ z ⟨-, h1, h2⟩ ⟨-, h3, h4⟩
    by_contra h
    have := hgap c hc c' hc' fun h0 => h (Subtype.ext h0)
    simp only [mem_ofPred_eq] at h1 h2 h3 h4
    rcases abs_cases (c.re - c'.re) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> linarith
  have hLO : ∀ c, L c ⊆ O c := fun c z hz => ⟨hz.1, hz.2.1, by
    have := hz.2.2
    simp only [mem_ofPred_eq] at this ⊢
    linarith⟩
  have hRO : ∀ c, R c ⊆ O c := fun c z hz => ⟨hz.1, by
    have := hz.2.1
    simp only [mem_ofPred_eq] at this ⊢
    linarith, hz.2.2⟩
  obtain ⟨ψ, Ψ, hmul, hhom, hY, hO, hψ, -⟩ :=
    FundamentalGroup.exists_mulEquiv_cocycle_of_sheets_univ
    (Y₀ := (Subtype.val ⁻¹' cutPlane V : Set ↥Vᶜ)) (O := fun c => Subtype.val ⁻¹' O c)
    (Sm := fun c => Subtype.val ⁻¹' R c) (Sp := fun c => Subtype.val ⁻¹' L c)
    (by
      have : cutPlane V = ⋂ c ∈ V, ({z | z.re ≠ c.re} ∪ {z | z.im < c.im}) := by
        ext z
        simp only [cutPlane, mem_ofPred_eq, mem_iInter, mem_union, imp_iff_not_or]
      rw [this]
      exact (hfin.isOpen_biInter fun c _ => (isOpen_ne_fun continuous_re continuous_const).union
        (isOpen_lt continuous_im continuous_const)).preimage continuous_subtype_val)
    (fun c => (hopen _ _).preimage continuous_subtype_val)
    (eq_univ_of_forall fun z => by
      by_cases hz : (z : ℂ) ∈ cutPlane V
      · exact Or.inl hz
      · simp only [cutPlane, mem_ofPred_eq, not_forall, not_lt] at hz
        obtain ⟨c, hc, hre, him⟩ := hz
        rw [hV c hc] at him
        refine Or.inr (mem_iUnion.2 ⟨⟨c, hc⟩, lt_of_le_of_ne him fun h0 => z.2 ?_, ?_, ?_⟩)
        · rwa [Complex.ext hre (h0.symm.trans (hV c hc).symm)]
        · simpa [hre] using hδ
        · simpa [hre] using hδ)
    (hsc _ hYsub (contractibleSpace_cutPlane hV))
    (fun c => hsc _ (hsub _ _) ((hconv _ _).contractibleSpace (hne _ _ (by linarith))))
    (fun c c' h => disjoint_left.2 fun z hz hz' => h (huniq c c' z hz hz'))
    (fun c => (hopen _ _).preimage continuous_subtype_val)
    (fun c => (hopen _ _).preimage continuous_subtype_val)
    (fun c => by
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        rcases lt_trichotomy (z : ℂ).re (c : ℂ).re with h | h | h
        · exact Or.inr ⟨hz.1, hz.2.1, h⟩
        · exact absurd hz.1 (not_lt.2 (hV c c.2 ▸ (hz' c c.2 h).le))
        · exact Or.inl ⟨hz.1, h, hz.2.2⟩
      · have key : ∀ z ∈ O c, z.re ≠ (c : ℂ).re → z ∈ cutPlane V := fun z hz h c' hc' h' => by
          refine absurd (congrArg (fun x : V => (x : ℂ).re) (huniq c ⟨c', hc'⟩ z hz
            ⟨hz.1, ?_, ?_⟩)) (h' ▸ h.symm)
          · simpa [h'] using hδ
          · simpa [h'] using hδ
        rintro (hz | hz)
        · exact ⟨hRO c hz, key z (hRO c hz) (ne_of_gt hz.2.1)⟩
        · exact ⟨hLO c hz, key z (hLO c hz) (ne_of_lt hz.2.2)⟩)
    (fun c => disjoint_left.2 fun z hz hz' => lt_asymm (a := (c : ℂ).re) hz.2.1 hz'.2.2)
    (fun c => hpc _ (hsub _ _) ((hconv _ _).isPathConnected (hne _ _ (by linarith))))
    (fun c => hpc _ (hsub _ _) ((hconv _ _).isPathConnected (hne _ _ (by linarith))))
    (y₀ := b) (mem_cutPlane_of_im_neg hV hb)
  refine ⟨δ, hδ, ψ, Ψ, hmul, hhom, hY, fun c x y p hp hx hy => ?_, hψ⟩
  have hpO : ∀ t, (p t : ℂ) ∈ O c := fun t => ⟨(hp t).1, by
    have := (abs_lt.1 (hp t).2).1
    simp only [mem_ofPred_eq]
    linarith, by
    have := (abs_lt.1 (hp t).2).2
    simp only [mem_ofPred_eq]
    linarith⟩
  have hx' : (x : ℂ) ∈ O c := by simpa using hpO 0
  have hy' : (y : ℂ) ∈ O c := by simpa using hpO 1
  rw [hO c p hpO, FundamentalGroup.sideValue_of_mem (Sp := fun c => Subtype.val ⁻¹' L c)
      (fun i j z hi hj => huniq i j z (hLO i hi) (hLO j hj)) (i := c) ⟨hy'.1, hy'.2.1, hy⟩,
    FundamentalGroup.sideValue_of_forall_notMem fun c' hc' => ?_, inv_one, mul_one]
  have := huniq c c' x hx' (hLO c' hc')
  subst this
  exact lt_asymm hx hc'.2.2

/-- A circle about a puncture that starts below the axis crosses the half-lines above the punctures
once, namely that of its centre, from the right to the left. -/
theorem exists_circle_times (hV : ∀ v ∈ V, v.im = 0) {c e : ℂ} (he : e.im < 0)
    (h : closedBall c (dist e c) ∩ V = {c}) {δ : ℝ} (hδ : 0 < δ) (γ : unitInterval → ℂ)
    (hγ : ∀ t, γ t = c + exp (2 * Real.pi * t * I) * (e - c)) :
    ∃ t₁ t₂ : unitInterval, t₁ ≤ t₂ ∧ (∀ t ≤ t₁, γ t ∈ cutPlane V) ∧
      (∀ t, t₁ ≤ t → t ≤ t₂ → 0 < (γ t).im ∧ |(γ t).re - c.re| < δ) ∧
      (∀ t, t₂ ≤ t → γ t ∈ cutPlane V) ∧ c.re < (γ t₁).re ∧ (γ t₂).re < c.re := by
  have hc : c.im = 0 := hV c (h.symm ▸ mem_singleton c : c ∈ closedBall c _ ∩ V).2
  set r := ‖e - c‖ with hr
  set φ := arg (e - c) with hφ
  have him : (e - c).im < 0 := by rw [sub_im, hc, sub_zero]; exact he
  have hφ0 : φ < 0 := arg_neg_iff.2 him
  have hφπ : -Real.pi < φ := neg_pi_lt_arg _
  have hr0 : 0 < r := norm_pos_iff.2 fun h0 => by simp [h0] at him
  have hpi := Real.pi_pos
  have hpol : e - c = r * exp (φ * I) := (norm_mul_exp_arg_mul_I _).symm
  have hval : ∀ t : unitInterval, γ t = c + r * exp ((φ + 2 * Real.pi * t : ℝ) * I) := fun t => by
    rw [hγ, hpol, ofReal_add, add_mul, exp_add]
    push_cast
    ring
  have hre : ∀ t, (γ t).re = c.re + r * Real.cos (φ + 2 * Real.pi * t) := fun t => by
    rw [hval, add_re, re_ofReal_mul, exp_ofReal_mul_I_re]
  have him' : ∀ t, (γ t).im = r * Real.sin (φ + 2 * Real.pi * t) := fun t => by
    rw [hval, add_im, im_ofReal_mul, exp_ofReal_mul_I_im, hc, zero_add]
  -- off the top the circle runs in the cut plane
  have hcut : ∀ t : unitInterval, (Real.cos (φ + 2 * Real.pi * t) = 0 →
      Real.sin (φ + 2 * Real.pi * t) < 0) → γ t ∈ cutPlane V := fun t ht c' hc' hcc => by
    have h1 : c' = c := by
      refine mem_singleton_iff.1 (h ▸ ⟨mem_closedBall.2 ?_, hc'⟩)
      have h2 : c' - c = ((r * Real.cos (φ + 2 * Real.pi * t) : ℝ) : ℂ) :=
        Complex.ext (by rw [sub_re, ← hcc, hre, ofReal_re]; ring)
          (by rw [sub_im, hV c' hc', hc, ofReal_im, sub_zero])
      rw [dist_eq, dist_eq, h2, norm_real, norm_mul, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right hr0.le (Real.abs_cos_le_one _)
    rw [him', hV c' hc']
    refine mul_neg_of_pos_of_neg hr0 (ht ?_)
    have := hre t
    rw [hcc, h1, left_eq_add, mul_eq_zero] at this
    exact this.resolve_left hr0.ne'
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ s : ℝ, |s - (Real.pi / 2 - φ) / (2 * Real.pi)| < ε →
      0 < r * Real.sin (φ + 2 * Real.pi * s) ∧ |r * Real.cos (φ + 2 * Real.pi * s)| < δ := by
    have e0 : φ + 2 * Real.pi * ((Real.pi / 2 - φ) / (2 * Real.pi)) = Real.pi / 2 := by
      field_simp
      ring
    have h1 : ∀ᶠ s in 𝓝 ((Real.pi / 2 - φ) / (2 * Real.pi)),
        0 < r * Real.sin (φ + 2 * Real.pi * s) :=
      (by fun_prop : Continuous fun s => r * Real.sin (φ + 2 * Real.pi * s)).continuousAt.eventually
        (lt_mem_nhds (by beta_reduce; rwa [e0, Real.sin_pi_div_two, mul_one]))
    have h2 : ∀ᶠ s in 𝓝 ((Real.pi / 2 - φ) / (2 * Real.pi)),
        |r * Real.cos (φ + 2 * Real.pi * s)| < δ :=
      (by fun_prop : Continuous fun s =>
        |r * Real.cos (φ + 2 * Real.pi * s)|).continuousAt.eventually
        (gt_mem_nhds (by beta_reduce; rwa [e0, Real.cos_pi_div_two, mul_zero, abs_zero]))
    exact Metric.eventually_nhds_iff.1 (h1.and h2)
  set s₀ := (Real.pi / 2 - φ) / (2 * Real.pi) with hs₀
  have e0 : φ + 2 * Real.pi * s₀ = Real.pi / 2 := by
    rw [hs₀]
    field_simp
    ring
  have hs1 : 1 / 4 < s₀ := by
    rw [hs₀, lt_div_iff₀ (by positivity)]
    linarith
  have hs2 : s₀ < 3 / 4 := by
    rw [hs₀, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1 / 4 :=
    ⟨min ε (1 / 4) / 2, by positivity, (half_lt_self (by positivity)).trans_le (min_le_left _ _),
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)⟩
  refine ⟨⟨s₀ - η, by linarith, by linarith⟩, ⟨s₀ + η, by linarith, by linarith⟩,
    show s₀ - η ≤ s₀ + η by linarith, fun t ht => hcut t fun h0 => ?_, fun t h1 h2 => ?_,
    fun t ht => hcut t fun h0 => ?_, ?_, ?_⟩
  · have ht' : (t : ℝ) ≤ s₀ - η := ht
    have ht0 := t.2.1
    by_contra hsin
    have h1 : 0 ≤ φ + 2 * Real.pi * t := by
      by_contra h1
      exact hsin (Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 h1) (by nlinarith))
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by nlinarith⟩).ne' h0
  · have := hball t (abs_lt.2 ⟨by linarith [show s₀ - η ≤ t from h1],
      by linarith [show (t : ℝ) ≤ s₀ + η from h2]⟩)
    rw [him', hre, add_sub_cancel_left]
    exact this
  · have ht' : s₀ + η ≤ t := ht
    have ht1 := t.2.2
    by_contra hsin
    have h1 : φ + 2 * Real.pi * t ≤ Real.pi := by
      by_contra h1
      refine hsin ?_
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by linarith)
    exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by linarith)).ne h0
  · have hcos : 0 < Real.cos (φ + 2 * Real.pi * (s₀ - η)) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    rw [hre]
    exact lt_add_of_pos_right _ (mul_pos hr0 hcos)
  · have hcos : Real.cos (φ + 2 * Real.pi * (s₀ + η)) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
    rw [hre]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hr0 hcos)

/-- The fundamental group of the plane without finitely many points of the real axis is free, and
the meridians of the points whose arcs stay below the axis form a basis. -/
theorem exists_mulEquiv_freeGroup (hfin : V.Finite) (hV : ∀ v ∈ V, v.im = 0) {b : ↥Vᶜ}
    (hb : (b : ℂ).im < 0) :
    ∃ ψ : FundamentalGroup ↥Vᶜ b ≃* FreeGroup ↥V, ∀ (c : V) (e : ↥Vᶜ) (a : Path b e)
      (h : closedBall (c : ℂ) (dist (e : ℂ) c) ∩ V = {(c : ℂ)}), (∀ t, (a t : ℂ).im < 0) →
      ψ (.fromPath (.mk (meridian a h))) = .of c := by
  obtain ⟨δ, hδ, ψ, Ψ, hmul, hhom, hone, hcross, hψ⟩ := exists_crossing hfin hV hb
  refine ⟨ψ, fun c e a h ha => ?_⟩
  have he : (e : ℂ).im < 0 := by simpa using ha 1
  have hcast : ∀ {x y x' y' : ↥Vᶜ} (p : Path x y) (hx : x' = x) (hy : y' = y),
      Ψ _ _ (p.cast hx hy) = Ψ _ _ p := by
    rintro _ _ _ _ p rfl rfl
    rfl
  have key : ∀ κ : Path e e, (∀ t, (κ t : ℂ) = c + exp (2 * Real.pi * t * I) * (e - c)) →
      Ψ _ _ κ = op (.of c) := fun κ hκ => by
    obtain ⟨t₁, t₂, h12, h1, h2, h3, h4, h5⟩ := exists_circle_times hV he h hδ _ hκ
    have hsub : ∀ (P : ℂ → Prop) {s t : unitInterval}, s ≤ t →
        (∀ u, s ≤ u → u ≤ t → P (κ u)) → ∀ u, P (κ.subpath s t u) := fun P s t hst hP u => by
      obtain ⟨v, hv, hv'⟩ := κ.range_subpath_of_le s t hst ▸ mem_range_self u
      exact hv' ▸ hP v hv.1 hv.2
    rw [← hcast κ κ.source κ.target, ← Path.subpath_zero_one,
      ← hhom _ _ ⟨.subpathTransSubpath κ 0 t₂ 1⟩, hmul, ← hhom _ _ ⟨.subpathTransSubpath κ 0 t₁ t₂⟩,
      hmul, hone _ (hsub _ t₁.2.1 fun u _ hu => h1 u hu),
      hone _ (hsub _ t₂.2.2 fun u hu _ => h3 u hu), one_mul, mul_one,
      hcross c _ (hsub (fun z => 0 < z.im ∧ |z.re - (c : ℂ).re| < δ) h12 h2) h4 h5]
  rw [hψ, meridian, hmul, hmul, hone a fun t => mem_cutPlane_of_im_neg hV (ha t),
    hone a.symm fun t => mem_cutPlane_of_im_neg hV (ha _), one_mul, mul_one, key _ fun t => rfl,
    unop_op]

/-- The fundamental group of the plane without finitely many points of the real axis is free on the
standard generators. -/
theorem exists_mulEquiv_standardGenerator (hfin : V.Finite) (hV : ∀ v ∈ V, v.im = 0) {b : ↥Vᶜ}
    (hb : (b : ℂ).im < 0) :
    ∃ ψ : FundamentalGroup ↥Vᶜ b ≃* FreeGroup ↥V, ∀ (c : V) (ρ : ℝ) (hρ : 0 < ρ)
      (h : closedBall (c : ℂ) ρ ∩ V = {(c : ℂ)}), ψ (standardGenerator hV hb hρ h) = .of c := by
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_freeGroup hfin hV hb
  refine ⟨ψ, fun c ρ hρ h => hψ c _ _ _ fun t => ?_⟩
  exact (convex_halfSpace_im_lt 0).lineMap_mem hb (by simpa [hV c c.2] using hρ) t.2

/-- A meridian of a puncture whose arc stays below the axis represents the standard generator. -/
theorem mk_meridian_eq_standardGenerator (hfin : V.Finite) (hV : ∀ v ∈ V, v.im = 0) {b e : ↥Vᶜ}
    (hb : (b : ℂ).im < 0) {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : closedBall c ρ ∩ V = {c})
    (a : Path b e) (h' : closedBall c (dist (e : ℂ) c) ∩ V = {c}) (ha : ∀ t, (a t : ℂ).im < 0) :
    .fromPath (.mk (meridian a h')) = standardGenerator hV hb hρ h := by
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_freeGroup hfin hV hb
  have hc : c ∈ V := (h.symm ▸ mem_singleton c : c ∈ closedBall c ρ ∩ V).2
  refine ψ.injective ((hψ ⟨c, hc⟩ e a h' ha).trans (hψ ⟨c, hc⟩ _ _ _ fun t => ?_).symm)
  exact (convex_halfSpace_im_lt 0).lineMap_mem hb (by simpa [hV c hc] using hρ) t.2

end Published2.PuncturedPlane
