/-
The classes of discs near a disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CylinderWords

/-!
# The classes of discs near a disc

When discs converge to a disc, with their punctures, their boundary arcs have its classes for large
indices.

## Main results

* `KnotContact.LinkCoordinates.HasRoom.hasClasses`: a disc near another one, whose punctures may be
  elsewhere, has its classes.
* `KnotContact.LinkCoordinates.HasClasses.of_tendstoDisc`: convergent discs have the classes of
  their limit.
-/

open Set Filter Topology Metric Quaternion

noncomputable section

namespace KnotContact.LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- Coordinates of boundary points near one with the coordinates `v₀` converge if it is known which
turns they are off. -/
theorem HasCoordinates.tendsto_add_turns {y : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {v₀ : Fin 3 → ℝ}
    (h₀ : S.HasCoordinates y g v₀) (hne : (adPair g).1 ≠ -imQuat (direction y)) {α : Type*}
    {l : Filter α} {x : α → Phase} {g' : α → sphere (0 : ℍ[ℝ]) 1} {v : α → Fin 3 → ℝ}
    {n : Fin 3 → ℤ} (hx : ∀ᶠ s in l, x s ∈ conormalCone K ∪ fibreCone p)
    (hv : ∀ᶠ s in l, S.HasCoordinates (x s) (g' s) (v s) ∧ dist (v s) (v₀ + turns n) ≤ 2)
    (hy : Tendsto (fun s => unitCovector (x s)) l (𝓝 (unitCovector y)))
    (hg : Tendsto g' l (𝓝 g)) : Tendsto v l (𝓝 (v₀ + turns n)) := by
  have hδ : 0 < ‖(adPair g).1 + imQuat (direction y)‖ :=
    norm_pos_iff.2 fun h => hne (eq_neg_of_add_eq_zero_left h)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, hη, h⟩ := exists_hasCoordinates_near S hδ (lt_min (half_pos hε) one_pos)
  filter_upwards [hx, hv, hy.eventually (closedBall_mem_nhds _ hη),
    hg.eventually (closedBall_mem_nhds _ hη)] with s h₁ h₂ h₃ h₄
  obtain ⟨v', hv', hd⟩ := h y (x s) g (g' s) v₀ h₀ h₁ le_rfl h₃ h₄
  obtain ⟨m, hm⟩ := hv'.exists_turns h₂.1
  have h₅ : dist (v s) (v₀ + turns m) ≤ min (ε / 2) 1 := by rwa [hm, dist_add_right]
  obtain rfl : m = n := (nearTurns_eq (by
    rw [dist_comm]
    exact h₅.trans ((min_le_right _ _).trans (by norm_num)))).symm.trans (nearTurns_eq (by
      rw [dist_comm]
      exact h₂.2.trans (by norm_num)))
  exact h₅.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

variable {k : ℕ} {b : Fin k → ℝ} {e : Fin k → S.FramedChord} {c : S.FramedChord}
  {A : Fin (k + 1) → Fin 3 → ℤ} {w : ℂ → Phase}

/-- A disc near another one has its classes.  The punctures `a i` of the new disc are carried to the
punctures `b i` of the given one by the shifts `ψ z`. -/
theorem HasRoom.hasClasses {G : ℂ → sphere (0 : ℍ[ℝ]) 1} {lift : ℝ → Fin 3 → ℝ} {η s₀ R₀ : ℝ}
    (h : S.HasRoom w b e c A G lift η s₀ R₀) (hs₀ : 0 < s₀) {a : Fin k → ℝ} {u : ℂ → Phase}
    (hu : S.IsFramedDisc u a e c) {ψ : ℂ → ℝ} (hψ : Continuous ψ)
    (htop : ∀ᶠ z in cocompact ℂ, ψ z = 0) (hψa : ∀ i, ∀ᶠ z in 𝓝 (a i : ℂ), ψ z = b i - a i)
    (hψb : ∀ t : ℝ, (∀ i, t ≠ a i) → ∀ i, t + ψ t ≠ b i)
    (hd : ∀ z ∈ upperHalf, (∀ i, z ≠ a i) →
      dist (unitCovector (u z)) (unitCovector (w (z + ψ z))) ≤ η) :
    S.HasClasses u a e c A := by
  have hreal (t : ℝ) : (t : ℂ) ∈ upperHalf := (Complex.ofReal_im t).ge
  have hoff {t : ℝ} (ht : ∀ i, t ≠ a i) (i : Fin k) : (t : ℂ) ≠ a i := fun hi =>
    ht i (Complex.ofReal_injective hi)
  have hex (t : ℝ) : ∃ v, (∀ i, t ≠ a i) →
      S.HasCoordinates (u t) (G (t + ψ t)) v ∧ dist v (lift (t + ψ t)) ≤ 1 / 2 := by
    by_cases ht : ∀ i, t ≠ a i
    · have := h.near (t + ψ t) (hψb t ht) (u t) (hu.boundary t ht) (by
        simpa using hd t (hreal t) (hoff ht))
      exact this.imp fun v hv _ => by simpa using hv
    · exact ⟨0, fun h => absurd h ht⟩
  choose L hL using hex
  have hne (z : ℂ) (hz : z ∈ upperHalf) (hza : ∀ i, z ≠ a i) :
      (adPair (G (z + ψ z))).1 ≠ -imQuat (direction (u z)) := by
    refine h.ne (z + ψ z) (by simpa [upperHalf] using hz) (fun i hi => ?_) (u z) (hd z hz hza)
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = t := ⟨b i - ψ z, by
      rw [Complex.ofReal_sub, ← hi, add_sub_cancel_right]⟩
    exact hψb t (fun j hj => hza j (congrArg _ hj)) i (by exact_mod_cast hi)
  -- the limits at the ends
  have key {l : Filter ℝ} {f : S.FramedChord} {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) {v₀ : Fin 3 → ℝ}
      (hv₀ : S.HasCoordinates (f.curve θ) f.frame v₀) {n : Fin 3 → ℤ}
      (hl : ∀ᶠ t : ℝ in l, (∀ i, t ≠ a i) ∧ G (t + ψ t) = f.frame ∧
        dist (lift (t + ψ t)) (v₀ + turns n) ≤ 3 / 2)
      (hy : Tendsto (fun t : ℝ => unitCovector (u t)) l (𝓝 (f.curve θ))) :
      Tendsto L l (𝓝 (v₀ + turns n)) := by
    have hd := direction_eq_of_norm_eq_one (f.norm_eq_one θ hθ)
    refine hv₀.tendsto_add_turns (g' := fun t : ℝ => G (t + ψ t)) (by rw [hd]; exact f.ne θ hθ)
      (hl.mono fun t ht => hu.boundary t ht.1) (hl.mono fun t ht => ⟨(hL t ht.1).1, ?_⟩) ?_
      (tendsto_const_nhds.congr' (hl.mono fun t ht => ht.2.1.symm))
    · linarith [dist_triangle (L t) (lift (t + ψ t)) (v₀ + turns n), (hL t ht.1).2, ht.2.2]
    · rwa [show unitCovector (f.curve θ) = f.curve θ from Prod.ext rfl hd]
  have hnear (i : Fin k) : ∀ᶠ z : ℂ in 𝓝 (a i : ℂ), ψ z = b i - a i ∧ ‖z - a i‖ ≤ s₀ :=
    (hψa i).and (Eventually.mono (closedBall_mem_nhds _ hs₀) fun z => mem_closedBall_iff_norm.1)
  have hframe {i : Fin k} {z : ℂ} (hz : ψ z = b i - a i ∧ ‖z - a i‖ ≤ s₀) :
      G (z + ψ z) = (e i).frame := by
    refine h.frame_eq i _ ?_
    rw [hz.1, show (z + (b i - a i : ℝ) - b i : ℂ) = z - a i by push_cast; ring]
    exact hz.2
  have hside (i : Fin k) {I : Set ℝ} (hI : a i ∉ I) : ∀ᶠ t : ℝ in 𝓝[I] a i, t ∈ I ∧
      (∀ j, t ≠ a j) ∧ G (t + ψ t) = (e i).frame ∧ t + ψ t - b i = t - a i ∧ |t - a i| ≤ s₀ := by
    have h₁ : ∀ᶠ t in 𝓝[I] a i, ∀ j, t ≠ a j := eventually_all.2 fun j => by
      by_cases hj : a i = a j
      · exact eventually_mem_nhdsWithin.mono fun t ht h => hI (hj ▸ h ▸ ht)
      · exact (eventually_ne_nhds hj).filter_mono nhdsWithin_le_nhds
    filter_upwards [h₁, self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Complex.continuous_ofReal.continuousAt.eventually (hnear i))] with t h₂ h₃ h₄
    refine ⟨h₃, h₂, hframe h₄, by rw [h₄.1]; ring, ?_⟩
    have h₅ := h₄.2
    rwa [← Complex.ofReal_sub, Complex.norm_real] at h₅
  have h0 : (0 : ℝ) ∈ Icc 0 Real.pi := left_mem_Icc.2 Real.pi_pos.le
  have hπ : Real.pi ∈ Icc 0 Real.pi := right_mem_Icc.2 Real.pi_pos.le
  have hz (v : Fin 3 → ℝ) : v + turns 0 = v := by ext; simp [turns]
  refine ⟨fun z => G (z + ψ z), L, h.continuous.comp (by fun_prop), hne, ?_,
    fun i => (hnear i).mono fun z => hframe, fun t ht => ⟨?_, (hL t ht).1⟩, ?_, ?_,
    fun i => ⟨?_, ?_⟩⟩
  · filter_upwards [htop, tendsto_norm_cocompact_atTop.eventually_ge_atTop R₀] with z h₁ h₂
    rw [h₁, Complex.ofReal_zero, add_zero, h.frame_top z h₂]
  · have h₁ : ∀ᶠ s in 𝓝 t, ∀ i, s ≠ a i := eventually_all.2 fun i => eventually_ne_nhds (ht i)
    have h₂ : Tendsto (fun s : ℝ => s + ψ s) (𝓝 t) (𝓝 (t + ψ t)) :=
      (show Continuous fun s : ℝ => s + ψ s by fun_prop).tendsto t
    have h₃ := h₂.eventually (h.arc _ (hψb t ht) (u t) (L t) (by simpa using (hL t ht).1)
      (by simpa using hd t (hreal t) (hoff ht)))
    rw [ContinuousAt, ← hz (L t)]
    refine (hL t ht).1.tendsto_add_turns (g' := fun s : ℝ => G (s + ψ s))
      (hne t (hreal t) (hoff ht)) (h₁.mono fun s hs => hu.boundary s hs) ?_ ?_ ?_
    · filter_upwards [h₁, h₃] with s h₄ h₅
      refine ⟨(hL s h₄).1, ?_⟩
      rw [hz]
      linarith [dist_triangle4 (L s) (lift (s + ψ s)) (lift (t + ψ t)) (L t), (hL s h₄).2,
        (hL t ht).2, h₅.1, dist_comm (L t) (lift (t + ψ t))]
    · exact (continuousAt_unitCovector (hu.fibre_ne_zero t (hreal t) (hoff ht))).tendsto.comp
        ((hu.continuousOn t ⟨hreal t, hoff ht⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨Complex.continuous_ofReal.continuousAt, h₁.mono fun s hs => ⟨hreal s, hoff hs⟩⟩))
    · exact (h.continuous.comp (f := fun s : ℝ => (s + ψ s : ℂ)) (by fun_prop)).tendsto t
  · rw [← hz c.left]
    refine key hπ c.left_mem ?_ hu.tendsto_atBot_atTop.1
    filter_upwards [(tendsto_ofReal_farEnd.2.mono_right inf_le_left).eventually htop,
      eventually_le_atBot (-R₀), eventually_all.2 fun i => eventually_lt_atBot (a i)]
      with t h₁ h₂ h₃
    refine ⟨fun i => (h₃ i).ne, ?_⟩
    rw [h₁, Complex.ofReal_zero, add_zero, add_zero, hz]
    refine ⟨h.frame_top t ?_, (h.bot t h₂).trans (by norm_num)⟩
    rw [Complex.norm_real]
    exact (le_neg_of_le_neg h₂).trans (neg_le_abs t)
  · refine key h0 c.right_mem ?_ hu.tendsto_atBot_atTop.2
    filter_upwards [(tendsto_ofReal_farEnd.1.mono_right inf_le_left).eventually htop,
      eventually_ge_atTop R₀, eventually_all.2 fun i => eventually_gt_atTop (a i)] with t h₁ h₂ h₃
    refine ⟨fun i => (h₃ i).ne', ?_⟩
    rw [h₁, Complex.ofReal_zero, add_zero, add_zero]
    refine ⟨h.frame_top t ?_, (h.top t h₂).1.trans (by norm_num)⟩
    rw [Complex.norm_real]
    exact h₂.trans (le_abs_self t)
  · refine key hπ (e i).left_mem ((hside i self_notMem_Iio).mono fun t ht =>
      ⟨ht.2.1, ht.2.2.1, (h.left i _ ?_ ?_).trans (by norm_num)⟩) (hu.tendsto_left_right i).1
    · linarith [ht.2.2.2.1, mem_Iio.1 ht.1]
    · rw [ht.2.2.2.1]
      exact ht.2.2.2.2
  · rw [← hz (e i).right]
    refine key h0 (e i).right_mem ((hside i self_notMem_Ioi).mono fun t ht =>
      ⟨ht.2.1, ht.2.2.1, ?_⟩) (hu.tendsto_left_right i).2
    rw [hz]
    refine (h.right i _ ?_ ?_).trans (by norm_num)
    · linarith [ht.2.2.2.1, mem_Ioi.1 ht.1]
    · rw [ht.2.2.2.1]
      exact ht.2.2.2.2

/-- Small shifts that carry the points `a i` to near points `b i` and are zero away from these. -/
private theorem exists_shift {s : ℝ} (hs : 0 < s) (hb : ∀ i j, i ≠ j → 3 * s ≤ |b i - b j|)
    (a : Fin k → ℝ) : ∃ ψ : ℂ → ℝ, Continuous ψ ∧ (∀ z, |ψ z| ≤ ∑ i, |b i - a i|) ∧
      (∀ i (z : ℂ), ‖z - b i‖ ≤ s → ψ z = b i - a i) ∧
      ∀ z : ℂ, (∀ i, 2 * s ≤ ‖z - b i‖) → ψ z = 0 := by
  have h₀ {z : ℂ} {i : Fin k} (h : 2 * s ≤ ‖z - b i‖) :
      max 0 (min 1 (2 - ‖z - b i‖ / s)) = 0 := by
    rw [max_eq_left]
    exact (min_le_right _ _).trans (by rwa [sub_nonpos, le_div_iff₀ hs])
  refine ⟨fun z => ∑ i, max 0 (min 1 (2 - ‖z - b i‖ / s)) * (b i - a i), by fun_prop, fun z => ?_,
    fun i z hz => ?_, fun z hz => Finset.sum_eq_zero fun i _ => by rw [h₀ (hz i), zero_mul]⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (le_max_left _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (max_le zero_le_one (min_le_left _ _))
  · refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
    · rw [h₀, zero_mul]
      have h₁ := hb i j hj.symm
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (b i : ℂ) z (b j)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h₂
      linarith
    · rw [min_eq_left, max_eq_right zero_le_one, one_mul]
      have := (div_le_one hs).2 hz
      linarith

open Compactness (TendstoDisc)

/-- **Discs near a disc have its classes.** -/
theorem HasClasses.of_tendstoDisc (hb : StrictMono b) (hw : S.IsFramedDisc w b e c)
    (hA : S.HasClasses w b e c A) {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase}
    (hu : ∀ n, S.IsFramedDisc (u n) (a n) e c)
    (h : TendstoDisc (fun n => {z | z ∈ upperHalf ∧ ∀ i, z ≠ a n i}) a u b w) :
    ∀ᶠ n in atTop, S.HasClasses (u n) (a n) e c A := by
  obtain ⟨G, lift, η, hη, s₀, hs₀, R₀, hroom⟩ := hA.exists_hasRoom hb hw
  obtain ⟨t₀, ht₀, hpoint⟩ := h.near_point
  obtain ⟨s, hs, hss, hst⟩ : ∃ s > 0, 3 * s ≤ s₀ ∧ 2 * s ≤ t₀ :=
    ⟨min (s₀ / 3) (t₀ / 2), by positivity, by linarith [min_le_left (s₀ / 3) (t₀ / 2)], by
      linarith [min_le_right (s₀ / 3) (t₀ / 2)]⟩
  have hsep (i j : Fin k) (hij : i ≠ j) : 6 * s ≤ |b i - b j| := by
    obtain h₁ | h₁ := hij.lt_or_gt
    · rw [abs_sub_comm]
      linarith [hroom.sep i j h₁, le_abs_self (b j - b i)]
    · linarith [hroom.sep j i h₁, le_abs_self (b i - b j)]
  -- the limit is uniformly continuous near its punctures
  let Z : Set ℂ := {z | z ∈ upperHalf ∧ (∀ i, s / 2 ≤ ‖z - b i‖) ∧ ‖z‖ ≤ R₀}
  have hZ : UniformContinuousOn (fun z => unitCovector (w z)) Z := by
    have h₁ : IsClosed Z := by
      simp only [Z, ofPred_and, ofPred_forall]
      exact (isClosed_le continuous_const Complex.continuous_im).inter
        ((isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le continuous_norm continuous_const))
    have h₂ (z : ℂ) (hz : z ∈ Z) (i : Fin k) : z ≠ b i := by
      rintro rfl
      have := hz.2.1 i
      rw [sub_self, norm_zero] at this
      linarith
    refine (Metric.isCompact_of_isClosed_isBounded h₁ ((isBounded_closedBall (x := (0 : ℂ))
      (r := R₀)).subset fun z hz => mem_closedBall_zero_iff.2
        hz.2.2)).uniformContinuousOn_of_continuous fun z hz => ?_
    exact (continuousAt_unitCovector (hw.fibre_ne_zero z hz.1 (h₂ z hz))).comp_continuousWithinAt
      ((hw.continuousOn z ⟨hz.1, h₂ z hz⟩).mono fun z hz => ⟨hz.1, h₂ z hz⟩)
  obtain ⟨δ, hδ, hδη⟩ := Metric.uniformContinuousOn_iff.1 hZ (η / 2) (half_pos hη)
  have hsum : Tendsto (fun n => ∑ i, |b i - a n i|) atTop (𝓝 0) := by
    have h₁ := tendsto_finsetSum Finset.univ fun i _ => (tendsto_const_nhds (x := b i)).sub
      (h.tendsto_point i) |>.abs
    simpa using h₁
  filter_upwards [hsum.eventually_lt_const (lt_min hδ (half_pos hs)),
    h.near s hs (η / 4) (by positivity), hpoint (η / 2) (by positivity)] with n h₁ h₂ h₃
  obtain ⟨ψ, hψ, hψs, hψa, hψ₀⟩ := exists_shift hs (fun i j hij => by linarith [hsep i j hij]) (a n)
  have hba (i : Fin k) : |b i - a n i| < s / 2 :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (b i - a n i)) (Finset.mem_univ i)).trans_lt
      (h₁.trans_le (min_le_right _ _))
  have hψ' (z : ℂ) : |ψ z| < min δ (s / 2) := (hψs z).trans_lt h₁
  have hshift {i : Fin k} {z : ℂ} (hz : ‖z - b i‖ ≤ s) :
      z + ψ z = z - a n i + b i ∧ ‖z - a n i‖ ≤ 2 * s := by
    refine ⟨by rw [hψa i z hz]; push_cast; ring, ?_⟩
    have h₄ := norm_sub_le_norm_sub_add_norm_sub z (b i : ℂ) (a n i)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h₄
    linarith [hba i]
  have hne (z : ℂ) (hz : ∀ i, z ≠ a n i) (j : Fin k) : z + ψ z ≠ b j := fun hj => by
    by_cases hi : ∃ i, ‖z - b i‖ ≤ s
    · obtain ⟨i, hi⟩ := hi
      obtain ⟨h₄, h₅⟩ := hshift hi
      obtain rfl | hij := eq_or_ne j i
      · exact hz j (sub_eq_zero.1 (add_eq_right.1 (h₄.symm.trans hj)))
      · rw [← sub_eq_iff_eq_add.2 (hj.symm.trans h₄), ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] at h₅
        linarith [hsep j i hij]
    · push Not at hi
      have h₄ := hi j
      rw [← hj, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h₄
      linarith [(hψ' z).trans_le (min_le_right _ _)]
  refine hroom.hasClasses hs₀ (hu n) hψ ?_ (fun i => ?_) (fun t ht i hi => ?_) fun z hz hza => ?_
  · filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop R₀] with z hz
    refine hψ₀ z fun i => ?_
    have h₄ := norm_sub_norm_le z (b i : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h₄
    linarith [hroom.lt i]
  · have h₄ : ∀ᶠ z : ℂ in 𝓝 (a n i : ℂ), ‖z - b i‖ < s := by
      refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      linarith [hba i]
    exact h₄.mono fun z hz => hψa i z hz.le
  · exact hne t (fun i hi => ht i (Complex.ofReal_injective hi)) i (by exact_mod_cast hi)
  · have hw' := hw.fibre_ne_zero (z + ψ z) (by simpa [upperHalf] using hz) (hne z hza)
    by_cases hi : ∃ i, ‖z - b i‖ ≤ s
    · obtain ⟨i, hi⟩ := hi
      have h₄ := h₃ i z ⟨hz, hza⟩ ((hshift hi).2.trans hst)
      rw [← (hshift hi).1] at h₄
      linarith [dist_unitCovector_le_relDist (x := u n z) hw']
    · push Not at hi
      have h₄ := h₂ z ⟨hz, hza⟩ fun i => (hi i).le
      have h₅ : dist (unitCovector (w z)) (unitCovector (w (z + ψ z))) ≤ η / 2 := by
        by_cases hj : ∀ j, 2 * s ≤ ‖z - b j‖
        · rw [hψ₀ z hj, Complex.ofReal_zero, add_zero, dist_self]
          exact (half_pos hη).le
        push Not at hj
        obtain ⟨j, hj⟩ := hj
        have hψz : ‖(ψ z : ℂ)‖ < min δ (s / 2) := by
          rw [Complex.norm_real]
          exact hψ' z
        have h₅ : ‖z‖ ≤ R₀ - s := by
          have := norm_sub_norm_le z (b j : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs] at this
          linarith [hroom.lt j]
        refine (hδη z ⟨hz, fun i => by linarith [hi i], by linarith⟩ (z + ψ z)
          ⟨by simpa [upperHalf] using hz, fun i => ?_, ?_⟩ ?_).le
        · have := norm_sub_norm_le (z - b i) (-(ψ z : ℂ))
          rw [sub_neg_eq_add, sub_add_eq_add_sub, norm_neg] at this
          linarith [hi i, hψz.trans_le (min_le_right _ _)]
        · linarith [norm_add_le z (ψ z : ℂ), hψz.trans_le (min_le_right _ _)]
        · rw [dist_self_add_right]
          exact hψz.trans_le (min_le_left _ _)
      have h₆ := dist_unitCovector_le_relDist (x := u n z) (y := w z) (hw.fibre_ne_zero z hz ?_)
      · linarith [dist_triangle (unitCovector (u n z)) (unitCovector (w z))
          (unitCovector (w (z + ψ z)))]
      · rintro i rfl
        have := hi i
        rw [sub_self, norm_zero] at this
        linarith

end KnotContact.LinkCoordinates
