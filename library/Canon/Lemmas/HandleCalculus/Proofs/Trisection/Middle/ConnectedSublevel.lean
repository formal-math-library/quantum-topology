/-
Connected sublevels with low critical points are models.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.PrescribedValues
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Builder
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.LowPoints
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.SaddleBelow
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.LevelCharts
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.MorseSublevel

/-!
# Connected sublevels with low critical points

On an oriented closed four-manifold let the open sublevel at zero of a Morse function be connected
and its critical points there low, whatever those outside.  The values inside are made distinct,
the minima there are cancelled until one is left, and the closed sublevel is a model.

## Main results

* `HandleCalculus.Trisect.exists_distinct_values_below`
* `HandleCalculus.Trisect.exists_one_minimum_of_connected`
* `HandleCalculus.Trisect.exists_model_image_of_connected`
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [CompactSpace M] {f : M → ℝ}

/-- The critical values below a regular level are made distinct by a small change which is
constant near the critical points and keeps the sign. -/
theorem exists_distinct_values_below (hf : IsMorseFunction (𝓡 4) f)
    (hidx : ∀ p, IsCriticalPoint (𝓡 4) f p → ∃ i, HasMorseIndex 4 f p i)
    (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ 0) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 4) g ∧
      (∀ p, IsCriticalPoint (𝓡 4) g p ↔ IsCriticalPoint (𝓡 4) f p) ∧
      (∀ p, IsCriticalPoint (𝓡 4) f p → ∃ a, g =ᶠ[𝓝 p] fun x => a + f x) ∧
      (∀ x, (g x < 0 ↔ f x < 0) ∧ (g x ≤ 0 ↔ f x ≤ 0)) ∧
      InjOn g {p | IsCriticalPoint (𝓡 4) f p ∧ f p < 0} := by
  classical
  obtain ⟨X, hX⟩ := exists_isGradientLike_of_forall_isMorseChart hf fun p hp =>
    let ⟨i, hi⟩ := hidx p hp; ⟨i, hi.2⟩
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.1
  set C : Set M := {p | IsCriticalPoint (𝓡 4) f p ∧ f p < 0}
  have hCf : C.Finite := hf.finite_setOf_isCriticalPoint.subset fun p hp => hp.1
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ p ∈ C, f p < -(3 * δ) := by
    rcases C.eq_empty_or_nonempty with hC | hne
    · exact ⟨1, one_pos, fun p hp => absurd hp (by simp [hC])⟩
    obtain ⟨m, hm, hmax⟩ := hCf.exists_maximalFor f C hne
    refine ⟨-f m / 4, by linarith [hm.2], fun p hp => ?_⟩
    rcases le_total (f m) (f p) with h | h
    · linarith [hmax hp h, hm.2]
    · linarith [hm.2]
  set ρ : M → ℝ := fun x => Real.smoothTransition (-f x / δ - 1)
  have hρ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ρ :=
    Real.smoothTransition.contDiff.contMDiff.comp
      ((((contDiff_neg.div_const δ).sub contDiff_const).contMDiff).comp hf.1)
  have hρ0 : ∀ x, -δ ≤ f x → ρ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hδ]; linarith)
  have hρ1 : ∀ x, f x ≤ -(2 * δ) → ρ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith)
  obtain ⟨-, h₀, -, -, hh₀, -, hinj, hloc⟩ := exists_locallyConst_injOn (I := 𝓡 4) hCf
    fun p _ => BoundarylessManifold.isInteriorPoint
  set h : M → ℝ := fun x => ρ x * h₀ x
  have hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h := hρ.mul hh₀
  have hconst : ∀ p, IsCriticalPoint (𝓡 4) f p → h =ᶠ[𝓝 p] fun _ => h p := fun p hp => by
    rcases (hc p hp).lt_or_gt with hlt | hgt
    · have h3 := hδC p ⟨hp, hlt⟩
      filter_upwards [(hf.1.continuous.tendsto p).eventually (eventually_lt_nhds
        (show f p < -(2 * δ) by linarith)), hloc p ⟨hp, hlt⟩] with y hy hy'
      simp only [h, hρ1 y hy.le, hρ1 p (by linarith), hy']
    · filter_upwards [(hf.1.continuous.tendsto p).eventually (eventually_gt_nhds
        (show -δ < f p by linarith))] with y hy
      simp [h, hρ0 y hy.le, hρ0 p (by linarith)]
  -- the rates away from the points near which the change is constant
  set K : Set M := {x | ∀ᶠ y in 𝓝 x, h y = h x}ᶜ
  have hKcl : IsClosed K := by
    refine (isOpen_iff_mem_nhds.2 fun x hx => ?_).isClosed_compl
    filter_upwards [hx.eventually_nhds, hx] with y hy hy'
    exact hy.mono fun z hz => hz.trans hy'.symm
  set a : M → ℝ := fun x => differential (𝓡 4) 𝓘(ℝ, ℝ) f x (X x)
  set b : M → ℝ := fun x => differential (𝓡 4) 𝓘(ℝ, ℝ) h x (X x)
  have ha : Continuous a := continuous_differential_apply hX.1 hf.1
  have hb : Continuous b := continuous_differential_apply hX.1 hh
  have hapos : ∀ x ∈ K, 0 < a x := fun x hx =>
    hX.2.1 x fun hcr => hx (hconst x hcr)
  obtain ⟨t₁, ht₁, hrate⟩ : ∃ t₁ > 0, ∀ t, |t| ≤ t₁ → ∀ x ∈ K, 0 < a x + t * b x := by
    obtain ⟨B, hB⟩ := (hKcl.isCompact).exists_bound_of_continuousOn hb.continuousOn
    rcases K.eq_empty_or_nonempty with hK | hne
    · exact ⟨1, one_pos, fun t _ x hx => absurd hx (by simp [hK])⟩
    obtain ⟨m, hm, hmin⟩ := hKcl.isCompact.exists_isMinOn hne ha.continuousOn
    refine ⟨a m / (|B| + 1), div_pos (hapos m hm) (by positivity), fun t ht x hx => ?_⟩
    have h1 : |b x| ≤ |B| := ((Real.norm_eq_abs _).symm.le.trans (hB x hx)).trans (le_abs_self B)
    have h2 : |t * b x| < a m := by
      rw [abs_mul]
      calc |t| * |b x| ≤ a m / (|B| + 1) * |B| :=
            mul_le_mul ht h1 (abs_nonneg _) ((abs_nonneg t).trans ht)
        _ < a m := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [hapos m hm]
    linarith [(abs_lt.1 h2).1, show a m ≤ a x from hmin hx]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuous.continuousOn
  -- a small multiple separating the values
  have hbad : {t : ℝ | ∃ p ∈ C, ∃ q ∈ C, p ≠ q ∧ f p + t * h p = f q + t * h q}.Finite := by
    refine ((hCf.prod hCf).image fun w : M × M => (f w.2 - f w.1) / (h w.1 - h w.2)).subset ?_
    rintro t ⟨p, hp, q, hq, hpq, e⟩
    refine ⟨(p, q), ⟨hp, hq⟩, ?_⟩
    have hne : h p - h q ≠ 0 := fun e' => hpq (hinj hp hq (by
      have h1 := hδC p hp
      have h2 := hδC q hq
      simpa [h, hρ1 p (by linarith), hρ1 q (by linarith)] using sub_eq_zero.1 e'))
    show (f q - f p) / (h p - h q) = t
    rw [div_eq_iff hne]
    linarith
  obtain ⟨t, ⟨ht0, htt⟩, htbad⟩ : ∃ t ∈ Ioo 0 (min t₁ (δ / (|B| + 1))), t ∉
      {t : ℝ | ∃ p ∈ C, ∃ q ∈ C, p ≠ q ∧ f p + t * h p = f q + t * h q} :=
    ((Ioo_infinite (lt_min ht₁ (div_pos hδ (by positivity)))).sdiff hbad).nonempty
  set g : M → ℝ := fun x => f x + t * h x
  have hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g := hf.1.add (contMDiff_const.mul hh)
  have hgeq : ∀ x ∉ K, g =ᶠ[𝓝 x] fun y => t * h x + f y := fun x hx => by
    filter_upwards [not_not.1 hx] with y hy
    simp only [g, hy]
    ring
  have haff : ∀ x c, IsCriticalPoint (𝓡 4) (fun y => c + f y) x ↔ IsCriticalPoint (𝓡 4) f x :=
    fun x c => by
      simpa using isCriticalPoint_affine_iff (hf.1.mdifferentiableAt (by simp)) c
        (c := 1) one_ne_zero
  have hcrit : ∀ p, IsCriticalPoint (𝓡 4) g p ↔ IsCriticalPoint (𝓡 4) f p := fun p => by
    by_cases hp : p ∈ K
    · refine iff_of_false (fun hcr => ?_) fun hcr => hp (hconst p hcr)
      have h1 := hrate t (by rw [abs_of_pos ht0]; exact (htt.trans_le (min_le_left _ _)).le) p hp
      have h2 := differential_add_mul hφ hf.1 hh t p
      rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => f y + t * h y) p = 0 from hcr.2] at h2
      simp only [zero_apply] at h2
      linarith
    · exact (isCriticalPoint_iff_of_eventuallyEq (hgeq p hp)).trans (haff p _)
  have hgc : ∀ p, IsCriticalPoint (𝓡 4) f p → ∃ a, g =ᶠ[𝓝 p] fun x => a + f x := fun p hp =>
    ⟨_, hgeq p fun hK => hK (hconst p hp)⟩
  refine ⟨g, ⟨hg, fun p hp => ?_⟩, hcrit, hgc, fun x => ?_, fun p hp q hq e => ?_⟩
  · obtain ⟨c, hc'⟩ := hgc p ((hcrit p).1 hp)
    exact isNondegenerateCriticalPoint_const_add_mul (r := c) one_ne_zero
      (hf.2 p ((hcrit p).1 hp)) (hc'.trans (Eventually.of_forall fun y => by simp))
  · rcases lt_or_ge (f x) (-δ) with hx | hx
    · have hlt : g x < 0 := by
        have h1 : |h x| ≤ |B| :=
          ((Real.norm_eq_abs _).symm.le.trans (hB x trivial)).trans (le_abs_self B)
        have h2 : t * |h x| < δ := by
          calc t * |h x| ≤ t * |B| := mul_le_mul_of_nonneg_left h1 ht0.le
            _ ≤ δ / (|B| + 1) * |B| :=
              mul_le_mul_of_nonneg_right (htt.trans_le (min_le_right _ _)).le (abs_nonneg B)
            _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
        have h3 := mul_le_mul_of_nonneg_left (le_abs_self (h x)) ht0.le
        show f x + t * h x < 0
        linarith
      exact ⟨iff_of_true hlt (by linarith), iff_of_true hlt.le (by linarith)⟩
    · have e : g x = f x := by simp [g, h, hρ0 x hx]
      rw [e]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · by_contra hpq
    exact htbad ⟨p, hp, q, hq, hpq, e⟩

/-- With distinct values and low critical points below a regular level whose open sublevel is
connected, the minima below are cancelled until at most one is left, keeping the sublevel. -/
theorem exists_one_minimum_of_connected (hf : IsMorseFunction (𝓡 4) f)
    (hidx : ∀ p, IsCriticalPoint (𝓡 4) f p → ∃ i, HasMorseIndex 4 f p i)
    (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ 0)
    (hlow : ∀ p i, IsCriticalPoint (𝓡 4) f p → HasMorseIndex 4 f p i → f p < 0 → i ≤ 1)
    (hinj : InjOn f {p | IsCriticalPoint (𝓡 4) f p ∧ f p < 0})
    (hconn : IsPreconnected {x | f x < 0}) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 4) g ∧
      (∀ p, IsCriticalPoint (𝓡 4) g p → IsCriticalPoint (𝓡 4) f p ∧ g =ᶠ[𝓝 p] f) ∧
      (∀ z, 0 ≤ f z → g =ᶠ[𝓝 z] f) ∧ (∀ z, g z < 0 ↔ f z < 0) ∧
      {p | IsCriticalPoint (𝓡 4) g p ∧ g p < 0 ∧ HasMorseIndex 4 g p 0}.Subsingleton := by
  classical
  induction hn : hf.finite_setOf_isCriticalPoint.toFinset.card using Nat.strong_induction_on
    generalizing f with
  | _ k ih =>
  by_cases hsub : {p | IsCriticalPoint (𝓡 4) f p ∧ f p < 0 ∧ HasMorseIndex 4 f p 0}.Subsingleton
  · exact ⟨f, hf, fun p hp => ⟨hp, .refl _ _⟩, fun z _ => .refl _ _, fun z => .rfl, hsub⟩
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hf fun p hp =>
    let ⟨i, hi⟩ := hidx p hp; ⟨i, hi.2⟩
  obtain ⟨X, φ, hX, hφ, -, -, hbr, -⟩ :=
    hX₀.exists_branches_to_ends (n := 3) hf (by norm_num) isClosed_empty fun _ hx => hx.elim
  have hzero : ∀ {p i}, IsLinearZero X p i → IsCriticalPoint (𝓡 4) f p ∧ HasMorseIndex 4 f p i :=
    fun {p i} h => have hp := hX.isCriticalPoint_of_field_eq_zero h.field_eq_zero
      ⟨hp, (hX.hasMorseIndex_iff hp).2 h⟩
  obtain ⟨p₁, ⟨h₁, h₁c, h₁'⟩, p₂, ⟨h₂, h₂c, h₂'⟩, hne⟩ := not_subsingleton_iff.1 hsub
  obtain ⟨p, p', q, x, x', hp, hp', hq, hqc, hpp', hxp, hxq, hx'p, hx'q⟩ :=
    exists_saddle_between_minima_below hX hf hφ (c := 0)
      (fun z i hz hzc => hlow z i (hzero hz).1 (hzero hz).2 hzc) hconn hbr
      ((hX.hasMorseIndex_iff h₁).1 h₁') ((hX.hasMorseIndex_iff h₂).1 h₂') h₁c h₂c hne
  have hbelow : ∀ {z y}, Tendsto (fun t => φ t y) atBot (𝓝 z) →
      Tendsto (fun t => φ t y) atTop (𝓝 q) → f z < 0 := fun {z y} h1 h2 => by
    have hm := hX.monotone_height hφ hf.1 y
    have e1 := hm.le_of_tendsto ((hf.1.continuous.tendsto z).comp h1) 0
    have e2 := hm.ge_of_tendsto ((hf.1.continuous.tendsto q).comp h2) 0
    exact (e1.trans e2).trans_lt hqc
  have hpc := hbelow hxp hxq
  have hp'c := hbelow hx'p hx'q
  -- the minimum with the larger value goes
  obtain ⟨r, g, hr, hg, hgc, hgf, hgup, hgsub⟩ : ∃ (r : M) (g : M → ℝ), IsLinearZero X r 0 ∧
      IsMorseFunction (𝓡 4) g ∧
      (∀ z, IsCriticalPoint (𝓡 4) g z ↔ IsCriticalPoint (𝓡 4) f z ∧ z ≠ r ∧ z ≠ q) ∧
      (∀ z, IsCriticalPoint (𝓡 4) g z → g =ᶠ[𝓝 z] f) ∧
      (∀ z, 0 ≤ f z → g =ᶠ[𝓝 z] f) ∧ ∀ z, g z < 0 ↔ f z < 0 := by
    rcases lt_or_gt_of_ne fun e =>
      hpp' (hinj ⟨(hzero hp).1, hpc⟩ ⟨(hzero hp').1, hp'c⟩ e) with h | h
    · obtain ⟨g, h1, h2, h3, h4, h5⟩ := Cerf.exists_cancel_minimum_below hX hf hφ hp' hp hq hx'p
        hx'q hxp hxq h hp'c hqc
      exact ⟨p', g, hp', h1, h2, h3, h4, h5⟩
    · obtain ⟨g, h1, h2, h3, h4, h5⟩ := Cerf.exists_cancel_minimum_below hX hf hφ hp hp' hq hxp
        hxq hx'p hx'q h hpc hqc
      exact ⟨p, g, hp, h1, h2, h3, h4, h5⟩
  have hval : ∀ z, IsCriticalPoint (𝓡 4) g z → g z = f z := fun z hz => (hgf z hz).eq_of_nhds
  obtain ⟨g', hg', hc', hup', hsub', hone⟩ := ih _ (by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
      · simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hz ⊢
        exact ((hgc z).1 hz).1
      · have := h ((Set.Finite.mem_toFinset _).2 (hzero hr).1)
        rw [Set.Finite.mem_toFinset] at this
        exact ((hgc r).1 this).2.1 rfl) hg
    (fun z hz => let ⟨i, hi⟩ := hidx z ((hgc z).1 hz).1
      ⟨i, (Cerf.hasMorseIndex_congr (hgf z hz)).2 hi⟩)
    (fun z hz => by rw [hval z hz]; exact hc z ((hgc z).1 hz).1)
    (fun z i hz hi hzc => hlow z i ((hgc z).1 hz).1 ((Cerf.hasMorseIndex_congr (hgf z hz)).1 hi)
      ((hgsub z).1 hzc))
    (fun u hu v hv e => hinj ⟨((hgc u).1 hu.1).1, (hgsub u).1 hu.2⟩
      ⟨((hgc v).1 hv.1).1, (hgsub v).1 hv.2⟩ (by rwa [← hval u hu.1, ← hval v hv.1]))
    (by rwa [show {z | g z < 0} = {z | f z < 0} from Set.ext hgsub]) rfl
  refine ⟨g', hg', fun z hz => ?_, fun z hz => ?_, fun z => (hsub' z).trans (hgsub z), hone⟩
  · obtain ⟨hzg, hze⟩ := hc' z hz
    exact ⟨((hgc z).1 hzg).1, hze.trans (hgf z hzg)⟩
  · exact (hup' z (not_lt.1 fun h => hz.not_gt ((hgsub z).1 h))).trans (hgup z hz)

/-- A connected sublevel with regular level and only low critical points inside is the image of a
model. -/
theorem exists_model_image_of_connected (o : ManifoldOrientation (𝓡 4) M)
    (hf : IsMorseFunction (𝓡 4) f) (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ 0)
    (hlow : ∀ p, IsCriticalPoint (𝓡 4) f p → f p < 0 → IsLowPoint f p)
    (hconn : IsConnected {x | f x < 0}) :
    ∃ (k : ℕ) (g : E4 → M), IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k) ∧
      InjOn g (Trisection.model k) ∧ g '' Trisection.model k = {x | f x ≤ 0} := by
  obtain ⟨f', hf', hiff, hkeep, hside⟩ := exists_morseCharts_keep_sign hf hc
  have hneg : ∀ x, f' x < 0 ↔ f x < 0 := fun x => by
    rcases lt_trichotomy (f x) 0 with h | h | h
    · exact iff_of_true ((hside x).1 h) h
    · exact iff_of_false ((hside x).2.2 h).not_lt h.not_lt
    · exact iff_of_false ((hside x).2.1 h).not_gt h.not_gt
  have hnonpos : ∀ x, f' x ≤ 0 ↔ f x ≤ 0 := fun x => by
    rcases lt_trichotomy (f x) 0 with h | h | h
    · exact iff_of_true ((hside x).1 h).le h.le
    · exact iff_of_true ((hside x).2.2 h).le h.le
    · exact iff_of_false ((hside x).2.1 h).not_ge h.not_ge
  have hidx : ∀ p, IsCriticalPoint (𝓡 4) f' p → ∃ i, HasMorseIndex 4 f' p i :=
    fun p hp => (hkeep p ((hiff p).1 hp)).2.2
  have hc' : ∀ p, IsCriticalPoint (𝓡 4) f' p → f' p ≠ 0 := fun p hp => by
    rw [(hkeep p ((hiff p).1 hp)).1]
    exact hc p ((hiff p).1 hp)
  have hlow' : ∀ p i, IsCriticalPoint (𝓡 4) f' p → HasMorseIndex 4 f' p i → f' p < 0 → i ≤ 1 := by
    intro p i hp hi hneg'
    obtain ⟨hi4, χ, hχ⟩ := hi
    exact ((hlow p ((hiff p).1 hp) ((hneg p).1 hneg')).congr
      (hkeep p ((hiff p).1 hp)).2.1).index_le_one hf'.1 hχ hi4
  obtain ⟨f₁, hf₁, hiff₁, hgerm, hsign, hinj⟩ := exists_distinct_values_below hf' hidx hc'
  have hidx₁ : ∀ p, IsCriticalPoint (𝓡 4) f₁ p → ∀ i,
      HasMorseIndex 4 f₁ p i ↔ HasMorseIndex 4 f' p i := fun p hp i => by
    obtain ⟨a, ha⟩ := hgerm p ((hiff₁ p).1 hp)
    exact ⟨fun hi => hi.of_eventuallyEq_affine (a := -a) one_pos
        (ha.mono fun y hy => by simp only [hy]; ring),
      fun hi => hi.of_eventuallyEq_affine (a := a) one_pos
        (ha.trans (Eventually.of_forall fun y => by simp))⟩
  obtain ⟨g, hg, hgc, hgup, hgsub, hone⟩ := exists_one_minimum_of_connected hf₁
    (fun p hp => let ⟨i, hi⟩ := hidx p ((hiff₁ p).1 hp); ⟨i, (hidx₁ p hp i).2 hi⟩)
    (fun p hp e => by
      rcases (hc' p ((hiff₁ p).1 hp)).lt_or_gt with h | h
      · exact ((hsign p).1.2 h).ne e
      · exact h.not_ge ((hsign p).2.1 e.le))
    (fun p i hp hi hneg' => hlow' p i ((hiff₁ p).1 hp) ((hidx₁ p hp i).1 hi) ((hsign p).1.1 hneg'))
    (fun u hu v hv e => hinj ⟨(hiff₁ u).1 hu.1, (hsign u).1.1 hu.2⟩
      ⟨(hiff₁ v).1 hv.1, (hsign v).1.1 hv.2⟩ e)
    (by
      rw [show {x | f₁ x < 0} = {x | f x < 0} from
        Set.ext fun x => (hsign x).1.trans (hneg x)]
      exact hconn.isPreconnected)
  have hgidx : ∀ p, IsCriticalPoint (𝓡 4) g p → ∀ i,
      HasMorseIndex 4 g p i ↔ HasMorseIndex 4 f' p i := fun p hp i =>
    (Cerf.hasMorseIndex_congr (hgc p hp).2).trans (hidx₁ p (hgc p hp).1 i)
  obtain ⟨k, G, hG, hGi, hGe⟩ := exists_model_image_of_one_minimum o hg
    (fun p hp => let ⟨i, hi⟩ := hidx p ((hiff₁ p).1 (hgc p hp).1); ⟨i, (hgidx p hp i).2 hi⟩)
    (fun p hp e => by
      rw [(hgc p hp).2.eq_of_nhds] at e
      rcases (hc' p ((hiff₁ p).1 (hgc p hp).1)).lt_or_gt with h | h
      · exact ((hsign p).1.2 h).ne e
      · exact h.not_ge ((hsign p).2.1 e.le))
    (fun p i hp hi hneg' => hlow' p i ((hiff₁ p).1 (hgc p hp).1) ((hgidx p hp i).1 hi)
      ((hsign p).1.1 ((hgsub p).1 hneg')))
    hone (let ⟨x, hx⟩ := hconn.nonempty; ⟨x, (hgsub x).2 ((hsign x).1.2 ((hneg x).2 hx))⟩)
  refine ⟨k, G, hG, hGi, hGe.trans (Set.ext fun x => ?_)⟩
  show g x ≤ 0 ↔ f x ≤ 0
  rw [← hnonpos, ← (hsign x).2]
  rcases lt_or_ge (f₁ x) 0 with h | h
  · exact iff_of_true ((hgsub x).2 h).le h.le
  · rw [(hgup x h).eq_of_nhds]

end HandleCalculus.Trisect

end
