/-
What converges along curves that converge with all derivatives.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Transform
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise

/-!
# Limits with all derivatives

Along maps that converge with all derivatives, for targets that converge, the gradients, the energy
densities and the actions of half circles converge, and no energy appears in the limit.

## Main results

* `KnotContact.Compactness.TendstoSmoothlyOn.tendsto_gradientSize`,
  `KnotContact.Compactness.TendstoSmoothlyOn.tendsto_density`: gradients and densities.
* `KnotContact.Compactness.TendstoSmoothlyOn.tendsto_halfAction`: actions.
* `KnotContact.Compactness.TendstoSmoothlyOn.energy_le`: energies.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section

namespace KnotContact.Compactness

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {S D : Set E} {f : ℕ → E → F} {g : E → F}

theorem TendstoSmoothlyOn.comp (h : TendstoSmoothlyOn S D f g) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : TendstoSmoothlyOn S D (fun n => f (φ n)) g :=
  fun k U hU x hx => by
    obtain ⟨t, ht, h'⟩ := h k U hU x hx
    exact ⟨t, ht, hφ.eventually h'⟩

theorem TendstoSmoothlyOn.mono (h : TendstoSmoothlyOn S D f g) {D' : Set E} (hD : D' ⊆ D) :
    TendstoSmoothlyOn S D' f g := fun k => (h k).mono (inter_subset_inter_left S hD)

/-- The values converge. -/
theorem TendstoSmoothlyOn.tendstoLocallyUniformlyOn (h : TendstoSmoothlyOn S D f g) :
    TendstoLocallyUniformlyOn f g atTop (D ∩ S) := by
  have h1 := (continuousMultilinearCurryFin0 ℝ E F).isometry.uniformContinuous
    |>.comp_tendstoLocallyUniformlyOn (h 0)
  refine (h1.congr fun n x _ => ?_).congr_right fun x _ => ?_ <;> rfl

/-- The differentials converge. -/
theorem TendstoSmoothlyOn.tendstoLocallyUniformlyOn_fderivWithin (h : TendstoSmoothlyOn S D f g)
    (hS : UniqueDiffOn ℝ S) : TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (f n) S)
      (fderivWithin ℝ g S) atTop (D ∩ S) := by
  have e : ∀ (f : E → F), ∀ x ∈ D ∩ S, continuousMultilinearCurryFin1 ℝ E F
      (iteratedFDerivWithin ℝ 1 f S x) = fderivWithin ℝ f S x := fun f x hx => by
    ext v
    rw [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply (hS x hx.2)]
    rfl
  exact (((continuousMultilinearCurryFin1 ℝ E F).isometry.uniformContinuous
    |>.comp_tendstoLocallyUniformlyOn (h 1)).congr fun n x hx => e (f n) x hx).congr_right (e g)

/-- Values at points that converge converge. -/
theorem tendsto_prod_nhdsWithin {α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ℕ → α → β} {f : α → β} {s : Set α} (h : TendstoLocallyUniformlyOn F f atTop s)
    (hf : ContinuousOn f s) {x : α} (hx : x ∈ s) :
    Tendsto (fun y : ℕ × α => F y.1 y.2) (atTop ×ˢ 𝓝[s] x) (𝓝 (f x)) :=
  tendsto_comp_of_locally_uniform_limit_within (F := fun y : ℕ × α => F y.1) (g := Prod.snd)
    (hf x hx) tendsto_snd fun u hu => by
      obtain ⟨t, ht, h'⟩ := h u hu x hx
      exact ⟨t, ht, tendsto_fst.eventually h'⟩

/-- The differential of a smooth map of a part of a closed domain is continuous. -/
theorem continuousOn_fderivWithin {u : E → F} (hu : ContDiffOn ℝ ∞ u (D ∩ S)) (hD : IsOpen D)
    (hS : UniqueDiffOn ℝ S) : ContinuousOn (fderivWithin ℝ u S) (D ∩ S) := by
  have h1 := (hu.continuousOn_fderivWithin (inter_comm S D ▸ hS.inter hD) (by simp))
  refine h1.congr fun x hx => ?_
  rw [inter_comm, fderivWithin_inter (hD.mem_nhds hx.1)]

end General

theorem isOpen_punctured : IsOpen punctured :=
  isOpen_ne_fun continuous_snd continuous_const

variable {𝒯 : Set Target} {L : Set Phase} {S D : Set ℂ} {T : ℕ → Target} {T' : Target}
  {u : ℕ → ℂ → Phase} {w : ℂ → Phase}

/-- The weights of targets that converge, and their differentials, at points that converge. -/
theorem TendstoTarget.tendsto_weight (h : TendstoTarget T T')
    (hT' : ContDiffOn ℝ ∞ T'.weight punctured) {x : Phase} (hx : x ∈ punctured) :
    Tendsto (fun y : ℕ × Phase => (T y.1).weight y.2) (atTop ×ˢ 𝓝 x) (𝓝 (T'.weight x)) ∧
      Tendsto (fun y : ℕ × Phase => fderiv ℝ (T y.1).weight y.2) (atTop ×ˢ 𝓝 x)
        (𝓝 (fderiv ℝ T'.weight x)) := by
  have h1 := h.2.tendstoLocallyUniformlyOn
  have h2 := h.2.tendstoLocallyUniformlyOn_fderivWithin uniqueDiffOn_univ
  have h3 := continuousOn_fderivWithin (S := univ) (by rwa [inter_univ]) isOpen_punctured
    uniqueDiffOn_univ (u := T'.weight)
  simp only [inter_univ, fderivWithin_univ] at h1 h2 h3
  have h4 := tendsto_prod_nhdsWithin h1 hT'.continuousOn hx
  have h5 := tendsto_prod_nhdsWithin h2 h3 hx
  rw [isOpen_punctured.nhdsWithin_eq hx] at h4 h5
  exact ⟨h4, h5⟩

/-- The structures of targets that converge, at points that converge. -/
theorem TendstoTarget.tendsto_acs (h : TendstoTarget T T')
    (hT' : ContDiffOn ℝ ∞ T'.acs punctured) {x : Phase} (hx : x ∈ punctured) :
    Tendsto (fun y : ℕ × Phase => (T y.1).acs y.2) (atTop ×ˢ 𝓝 x) (𝓝 (T'.acs x)) := by
  have h1 := h.1.tendstoLocallyUniformlyOn
  rw [inter_univ] at h1
  have h2 := tendsto_prod_nhdsWithin h1 hT'.continuousOn hx
  rwa [isOpen_punctured.nhdsWithin_eq hx] at h2

/-- The values and the differentials of maps that converge, at points that converge. -/
theorem TendstoSmoothlyOn.tendsto_prod (h : TendstoSmoothlyOn S D u w)
    (hw : ContDiffOn ℝ ∞ w (D ∩ S)) (hD : IsOpen D) (hS : UniqueDiffOn ℝ S) {z : ℂ}
    (hz : z ∈ D ∩ S) :
    Tendsto (fun y : ℕ × ℂ => u y.1 y.2) (atTop ×ˢ 𝓝[D ∩ S] z) (𝓝 (w z)) ∧
      Tendsto (fun y : ℕ × ℂ => fderivWithin ℝ (u y.1) S y.2) (atTop ×ˢ 𝓝[D ∩ S] z)
        (𝓝 (fderivWithin ℝ w S z)) :=
  ⟨tendsto_prod_nhdsWithin h.tendstoLocallyUniformlyOn hw.continuousOn hz,
    tendsto_prod_nhdsWithin (h.tendstoLocallyUniformlyOn_fderivWithin hS)
      (continuousOn_fderivWithin hw hD hS) hz⟩

/-- The constant sequence of one point. -/
theorem tendsto_const_prod {α : Type*} [TopologicalSpace α] {s : Set α} {x : α} (hx : x ∈ s) :
    Tendsto (fun n : ℕ => (n, x)) atTop (atTop ×ˢ 𝓝[s] x) :=
  tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin hx))

/-- **The gradients converge.** -/
theorem TendstoSmoothlyOn.tendsto_gradientSize (h : TendstoSmoothlyOn S D u w)
    (hw : ContDiffOn ℝ ∞ w (D ∩ S)) (hD : IsOpen D) (hS : UniqueDiffOn ℝ S) {z : ℂ}
    (hz : z ∈ D ∩ S) (h0 : w z ∈ punctured) :
    Tendsto (fun y : ℕ × ℂ => gradientSize S (u y.1) y.2) (atTop ×ˢ 𝓝[D ∩ S] z)
      (𝓝 (gradientSize S w z)) := by
  obtain ⟨h1, h2⟩ := h.tendsto_prod hw hD hS hz
  have hA : ∀ p : Phase →L[ℝ] Space, Continuous fun A : ℂ →L[ℝ] Phase => ‖p.comp A‖ := fun p =>
    (continuous_const.clm_comp continuous_id).norm
  exact (((hA _).tendsto _).comp h2).add ((((continuous_snd.tendsto _).comp h1).norm.inv₀
    (norm_ne_zero_iff.2 h0)).mul (((hA _).tendsto _).comp h2))

/-- **The energy densities converge.** -/
theorem TendstoSmoothlyOn.tendsto_density (h : TendstoSmoothlyOn S D u w)
    (hw : ContDiffOn ℝ ∞ w (D ∩ S)) (hD : IsOpen D) (hS : UniqueDiffOn ℝ S)
    (hT : TendstoTarget T T') (hT' : ContDiffOn ℝ ∞ T'.weight punctured) {z : ℂ}
    (hz : z ∈ D ∩ S) (h0 : w z ∈ punctured) :
    Tendsto (fun y : ℕ × ℂ => (T y.1).density S (u y.1) y.2) (atTop ×ˢ 𝓝[D ∩ S] z)
      (𝓝 (T'.density S w z)) := by
  obtain ⟨h1, h2⟩ := h.tendsto_prod hw hD hS hz
  obtain ⟨h3, h4⟩ := hT.tendsto_weight hT' h0
  have h5 : Tendsto (fun y : ℕ × ℂ => (y.1, u y.1 y.2)) (atTop ×ˢ 𝓝[D ∩ S] z)
    (atTop ×ˢ 𝓝 (w z)) := tendsto_fst.prodMk h1
  have hc : Continuous fun p : (ℝ × (Phase →L[ℝ] ℝ)) × Phase × (ℂ →L[ℝ] Phase) =>
      p.1.2 (p.2.2 1) * ⟪p.2.1.2, (p.2.2 Complex.I).1⟫ -
        p.1.2 (p.2.2 Complex.I) * ⟪p.2.1.2, (p.2.2 1).1⟫ +
          p.1.1 * (⟪(p.2.2 1).2, (p.2.2 Complex.I).1⟫ - ⟪(p.2.2 Complex.I).2, (p.2.2 1).1⟫) := by
    fun_prop
  have h6 := (hc.tendsto ((T'.weight (w z), fderiv ℝ T'.weight (w z)), w z,
    fderivWithin ℝ w S z)).comp (((h3.comp h5).prodMk_nhds (h4.comp h5)).prodMk_nhds
      (h1.prodMk_nhds h2))
  exact h6

/-- The form of a target along a path in the domain of a map. -/
theorem Target.continuousOn_form {T : Target} (hT : ContDiffOn ℝ ∞ T.weight punctured)
    {u : ℂ → Phase} (hu : ContDiffOn ℝ ∞ u (D ∩ S)) (hD : IsOpen D) (hS : UniqueDiffOn ℝ S)
    (h0 : MapsTo u (D ∩ S) punctured) {γ γ' : ℝ → ℂ} {K : Set ℝ} (hγ : ContinuousOn γ K)
    (hγ' : ContinuousOn γ' K) (hm : MapsTo γ K (D ∩ S)) :
    ContinuousOn (fun t => T.form (u (γ t)) (fderivWithin ℝ u S (γ t) (γ' t))) K := by
  have h1 : ContinuousOn (fun t => u (γ t)) K := hu.continuousOn.comp hγ hm
  have h2 : ContinuousOn (fun t => fderivWithin ℝ u S (γ t)) K :=
    (continuousOn_fderivWithin hu hD hS).comp hγ hm
  exact (hT.continuousOn.comp h1 fun t ht => h0 (hm ht)).mul
    ((continuous_snd.comp_continuousOn h1).inner
      (continuous_fst.comp_continuousOn (h2.clm_apply hγ')))

/-- What holds near each point of a compact set holds on the set. -/
theorem eventually_forall_of_isCompact {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {p : ℕ → α → Prop}
    (h : ∀ x ∈ K, ∀ᶠ y : ℕ × α in atTop ×ˢ 𝓝[K] x, p y.1 y.2) :
    ∀ᶠ n in atTop, ∀ x ∈ K, p n x := by
  refine hK.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ x ∈ s, p n x) (by simp)
    (fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx))
    (fun s t hs ht => (hs.and ht).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x)) fun x hx => ?_
  exact mem_prod_iff_right.1 (h x hx)

/-- **The actions converge**, also for half circles that converge. -/
theorem TendstoSmoothlyOn.tendsto_halfAction (h : TendstoSmoothlyOn upperHalf D u w)
    (hw : ContDiffOn ℝ ∞ w (D ∩ upperHalf)) (hw' : MapsTo w (D ∩ upperHalf) punctured)
    (hu : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (u n) (D ∩ upperHalf) ∧
      MapsTo (u n) (D ∩ upperHalf) punctured) (hD : IsOpen D)
    (hT : TendstoTarget T T') (hT' : ContDiffOn ℝ ∞ T'.weight punctured)
    (hTn : ∀ n, ContDiffOn ℝ ∞ (T n).weight punctured) {x r : ℕ → ℝ} {x₀ r₀ : ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hr : Tendsto r atTop (𝓝 r₀)) (hr₀ : 0 < r₀)
    (hc : ∀ z ∈ upperHalf, ‖z - x₀‖ = r₀ → z ∈ D) :
    Tendsto (fun n => (T n).halfAction (u n) (x n) (r n)) atTop (𝓝 (T'.halfAction w x₀ r₀)) := by
  have hS : UniqueDiffOn ℝ upperHalf := uniqueDiffOn_upperHalf
  set γ : ℝ × ℝ × ℝ → ℂ := fun p => p.1 + p.2.1 * Complex.exp (p.2.2 * Complex.I) with hγ
  set γ' : ℝ × ℝ × ℝ → ℂ := fun p => p.2.1 * Complex.exp (p.2.2 * Complex.I) * Complex.I with hγ'
  have hγc : Continuous γ := by fun_prop
  have hγc' : Continuous γ' := by fun_prop
  set K := Icc (0 : ℝ) Real.pi
  have hpar : ∀ t ∈ K, Tendsto (fun y : ℕ × ℝ => (x y.1, r y.1, y.2)) (atTop ×ˢ 𝓝[K] t)
      (𝓝 (x₀, r₀, t)) := fun t _ => (hx.comp tendsto_fst).prodMk_nhds
    ((hr.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds))
  have hmem : ∀ t ∈ K, γ (x₀, r₀, t) ∈ D ∩ upperHalf := fun t ht => by
    have h1 := halfCircle_mem hr₀.le ht x₀
    refine ⟨hc _ h1 ?_, h1⟩
    simp [γ, Complex.norm_exp, hr₀.le]
  have hev : ∀ t ∈ K, ∀ᶠ y : ℕ × ℝ in atTop ×ˢ 𝓝[K] t, γ (x y.1, r y.1, y.2) ∈ D ∩ upperHalf :=
    fun t ht => by
      filter_upwards [((hγc.tendsto _).comp (hpar t ht)).eventually (hD.mem_nhds (hmem t ht).1),
        tendsto_fst.eventually (hr.eventually (lt_mem_nhds hr₀)),
        tendsto_snd.eventually self_mem_nhdsWithin] with y h1 h2 h3
      exact ⟨h1, halfCircle_mem (le_of_lt h2) h3 _⟩
  set F : ℕ → ℝ → ℝ := fun n t => (T n).form (u n (γ (x n, r n, t)))
    (fderivWithin ℝ (u n) upperHalf (γ (x n, r n, t)) (γ' (x n, r n, t))) with hF
  set F' : ℝ → ℝ := fun t => T'.form (w (γ (x₀, r₀, t)))
    (fderivWithin ℝ w upperHalf (γ (x₀, r₀, t)) (γ' (x₀, r₀, t))) with hF'
  have hlim : ∀ t ∈ K, Tendsto (fun y : ℕ × ℝ => F y.1 y.2) (atTop ×ˢ 𝓝[K] t) (𝓝 (F' t)) :=
    fun t ht => by
      obtain ⟨h1, h2⟩ := h.tendsto_prod hw hD hS (hmem t ht)
      have h3 : Tendsto (fun y : ℕ × ℝ => (y.1, γ (x y.1, r y.1, y.2))) (atTop ×ˢ 𝓝[K] t)
          (atTop ×ˢ 𝓝[D ∩ upperHalf] (γ (x₀, r₀, t))) := tendsto_fst.prodMk
        (tendsto_nhdsWithin_iff.2 ⟨(hγc.tendsto _).comp (hpar t ht), hev t ht⟩)
      have h4 := (hT.tendsto_weight hT' (hw' (hmem t ht))).1.comp
        (tendsto_fst.prodMk (h1.comp h3))
      have hc : Continuous fun p : Phase × (ℂ →L[ℝ] Phase) × ℂ => ⟪p.1.2, (p.2.1 p.2.2).1⟫ := by
        fun_prop
      have h5 := (hc.tendsto _).comp ((h1.comp h3).prodMk_nhds ((h2.comp h3).prodMk_nhds
        ((hγc'.tendsto _).comp (hpar t ht))))
      exact h4.mul h5
  have hline : ∀ a r : ℝ, Continuous fun t : ℝ => (a, r, t) := fun a r => by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (T'.continuousOn_form hT' hw hD hS
    hw' (hγc.comp (hline x₀ r₀)).continuousOn (hγc'.comp (hline x₀ r₀)).continuousOn hmem)
  have hsub : uIoc (0 : ℝ) Real.pi ⊆ K := uIoc_subset_uIcc.trans (uIcc_of_le Real.pi_pos.le).subset
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C + 1) ?_ ?_
    intervalIntegrable_const (ae_of_all _ fun t ht => ?_)
  · filter_upwards [hu, eventually_forall_of_isCompact isCompact_Icc
      (p := fun n t => γ (x n, r n, t) ∈ D ∩ upperHalf) hev] with n hn hn'
    exact ((Target.continuousOn_form (hTn n) hn.1 hD hS hn.2 (hγc.comp (hline _ _)).continuousOn
      (hγc'.comp (hline (x n) (r n))).continuousOn hn').aestronglyMeasurable
        measurableSet_Icc).mono_measure (Measure.restrict_mono hsub le_rfl)
  · exact (eventually_forall_of_isCompact isCompact_Icc (p := fun n t => ‖F n t‖ ≤ C + 1)
      fun t ht => (hlim t ht).norm.eventually_le_const ((hC t ht).trans_lt (lt_add_one C))).mono
        fun n hn => ae_of_all _ fun t ht => hn t (hsub ht)
  · exact (hlim t (hsub ht)).comp (tendsto_const_prod (hsub ht))

theorem tendstoSmoothlyOn_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S D : Set E) (g : E → F) :
    TendstoSmoothlyOn S D (fun _ => g) g := fun _ _ hU _ _ =>
  ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hU⟩

/-- The energy density of a map is continuous. -/
theorem Target.continuousOn_density {T : Target} (hT : ContDiffOn ℝ ∞ T.weight punctured)
    {u : ℂ → Phase} (hu : ContDiffOn ℝ ∞ u (D ∩ S)) (hD : IsOpen D) (hS : UniqueDiffOn ℝ S)
    (h0 : MapsTo u (D ∩ S) punctured) : ContinuousOn (T.density S u) (D ∩ S) := fun z hz => by
  have h := (tendstoSmoothlyOn_const S D u).tendsto_density hu hD hS (T := fun _ => T)
    ⟨tendstoSmoothlyOn_const _ _ _, tendstoSmoothlyOn_const _ _ _⟩ hT hz (h0 hz)
  exact (tendsto_map'_iff.2 h).mono_left (map_snd_prod atTop (𝓝[D ∩ S] z)).ge

/-- **No energy appears in the limit.** -/
theorem TendstoSmoothlyOn.energy_le (h : TendstoSmoothlyOn S D u w)
    (hw : ContDiffOn ℝ ∞ w (D ∩ S)) (hw' : MapsTo w (D ∩ S) punctured) (hD : IsOpen D)
    (hS : UniqueDiffOn ℝ S) (hS' : IsClosed S) (hT : TendstoTarget T T')
    (hT' : ContDiffOn ℝ ∞ T'.weight punctured) (hTn : ∀ n, ContDiffOn ℝ ∞ (T n).weight punctured)
    (hu : ∀ z ∈ D ∩ S, ∃ r > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (u n) (ball z r ∩ S) ∧
      MapsTo (u n) (ball z r ∩ S) punctured) {E : ℝ≥0∞}
    (hE : ∀ K ⊆ D, IsCompact K → ∃ᶠ n in atTop, (T n).energy S K (u n) ≤ E) :
    T'.energy S D w ≤ E := by
  have key : ∀ K ⊆ D, IsCompact K → T'.energy S K w ≤ E := fun K hKD hK => by
    have hKS : IsCompact (K ∩ S) := hK.inter_right hS'
    have hmeas : ∀ᶠ n in atTop, ∀ z ∈ K ∩ S, ContinuousWithinAt ((T n).density S (u n)) S z :=
      eventually_forall_of_isCompact hKS fun z hz => by
        obtain ⟨r, hr, h⟩ := hu z ⟨hKD hz.1, hz.2⟩
        filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually
          (inter_mem_nhdsWithin _ (ball_mem_nhds z hr))] with y hy hy'
        have h1 := Target.continuousOn_density (hTn y.1) hy.1 isOpen_ball hS hy.2 y.2
          ⟨hy'.2, hy'.1.2⟩
        rwa [inter_comm, continuousWithinAt_inter (isOpen_ball.mem_nhds hy'.2)] at h1
    obtain ⟨N, hN⟩ := eventually_atTop.1 hmeas
    have hlim : ∀ z ∈ K ∩ S, ENNReal.ofReal (T'.density S w z) = liminf (fun n =>
        ENNReal.ofReal ((T (n + N)).density S (u (n + N)) z)) atTop := fun z hz => by
      have hz' : z ∈ D ∩ S := ⟨hKD hz.1, hz.2⟩
      have h1 := (h.tendsto_density hw hD hS hT hT' hz' (hw' hz')).comp (tendsto_const_prod hz')
      exact ((ENNReal.continuous_ofReal.tendsto _).comp
        (h1.comp (tendsto_add_atTop_nat N))).liminf_eq.symm
    calc T'.energy S K w = ∫⁻ z in K ∩ S, liminf (fun n =>
          ENNReal.ofReal ((T (n + N)).density S (u (n + N)) z)) atTop :=
        setLIntegral_congr_fun hKS.measurableSet hlim
      _ ≤ liminf (fun n => (T (n + N)).energy S K (u (n + N))) atTop :=
        lintegral_liminf_le' fun n => ENNReal.measurable_ofReal.comp_aemeasurable
          (ContinuousOn.aemeasurable (fun z hz => (hN (n + N) (Nat.le_add_left N n) z hz).mono
            inter_subset_right) hKS.measurableSet)
      _ = liminf (fun n => (T n).energy S K (u n)) atTop :=
        liminf_nat_add (fun n => (T n).energy S K (u n)) N
      _ ≤ E := liminf_le_of_frequently_le (hE K hKD hK)
  obtain ⟨F, hF, hFD, hFU, hFm⟩ := hD.exists_iUnion_isClosed
  have hball : Monotone fun n : ℕ => closedBall (0 : ℂ) n := fun m n hmn =>
    closedBall_subset_closedBall (Nat.cast_le.2 hmn)
  have hmono : Monotone fun n : ℕ => F n ∩ closedBall (0 : ℂ) n := hFm.inter hball
  have hU : D ∩ S = ⋃ n : ℕ, (F n ∩ closedBall 0 n) ∩ S := by
    rw [← iUnion_inter, iUnion_inter_of_monotone hFm hball, hFU, iUnion_closedBall_nat, inter_univ]
  rw [Target.energy, hU, setLIntegral_iUnion_of_directed _
    (directed_of_isDirected_le fun m n hmn => inter_subset_inter_left S (hmono hmn))]
  exact iSup_le fun n => key _ (inter_subset_left.trans (hFD n))
    ((isCompact_closedBall 0 _).inter_left (hF n))

end KnotContact.Compactness

end
