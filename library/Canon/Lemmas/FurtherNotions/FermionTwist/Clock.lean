import Canon.Lemmas.FurtherNotions.FermionTwist.Signs
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Int.Order.Units

/-!
# Compact spaces with a time

The components with ends of a compact space of dimension one with a time are intervals.  The proof
follows the curves that are parametrised by time.

## Main definitions

* `FurtherNotions.Clock E`: a time on a space of dimension one with ends `E`.

## Main results

* `FurtherNotions.Clock.existsUnique_end`: a component with an end has exactly one end of the other
  sign.
* `FurtherNotions.Clock.exists_spinor`: signs between near points are trivial on such a component.
-/

open Set Filter Topology

noncomputable section

namespace FurtherNotions

variable {K : Type*} [TopologicalSpace K] {E : ℤˣ → Set K}

/-- The times between `-r` and `r` that are taken near the point `x`, if the ends of sign `1` are
starts and those of sign `-1` are not. -/
def timesNear (E : ℤˣ → Set K) (x : K) (r : ℝ) : Set ℝ :=
  {t | |t| ≤ r ∧ ∀ η, x ∈ E η → 0 ≤ ((η : ℤ) : ℝ) * t}

/-- A time on a space of dimension one with ends: differences of time between near points that fit
together and make a neighbourhood of each point an interval, which begins or stops at the point if
it is an end. -/
structure Clock (E : ℤˣ → Set K) where
  /-- The difference of time between two points. -/
  time : K → K → ℝ
  time_add : ∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, time x z = time x y + time y z
  exists_curve : ∀ x, ∀ N ∈ 𝓝 x, ∃ r > 0, ∃ q : ℝ → K, ContinuousOn q (timesNear E x r) ∧
    (∀ t ∈ timesNear E x r, q t ∈ N ∧ time x (q t) = t) ∧
      ∀ᶠ y in 𝓝 x, time x y ∈ timesNear E x r ∧ |time x y| < r ∧ q (time x y) = y

namespace Clock

variable (T : Clock E) (τ : SignSystem K)

/-- The point `y` with the time and the sign that are transported to it from the point `a`. -/
def near (a : K × ℝ × ℤˣ) (y : K) : K × ℝ × ℤˣ :=
  (y, a.2.1 + T.time a.1 y, a.2.2 * τ.sign a.1 y)

/-- A curve that is parametrised by time and transports signs. -/
def IsCurve (I : Set ℝ) (γ : ℝ → K × ℝ × ℤˣ) : Prop :=
  ∀ t ∈ I, (γ t).2.1 = t ∧ Tendsto γ (𝓝[I] t) ((𝓝 (γ t).1).map (T.near τ (γ t)))

/-- Two points with times and signs are joined by a curve. -/
def Joined (a b : K × ℝ × ℤˣ) : Prop :=
  ∃ γ, T.IsCurve τ (uIcc a.2.1 b.2.1) γ ∧ γ a.2.1 = a ∧ γ b.2.1 = b

variable {T τ} {I J : Set ℝ} {γ γ' : ℝ → K × ℝ × ℤˣ} {a b c : K × ℝ × ℤˣ} {x y : K} {η : ℤˣ}

theorem time_self (x : K) : T.time x x = 0 := by
  simpa using (T.time_add x).self_of_nhds.self_of_nhds

theorem near_self (a : K × ℝ × ℤˣ) : T.near τ a a.1 = a := by
  rw [near, time_self, τ.sign_self, add_zero, mul_one]

theorem eventually_near_near (a : K × ℝ × ℤˣ) :
    ∀ᶠ y in 𝓝 a.1, ∀ᶠ z in 𝓝 y, T.near τ (T.near τ a y) z = T.near τ a z := by
  filter_upwards [T.time_add a.1, τ.sign_mul a.1] with y h h'
  filter_upwards [h, h'] with z h h'
  simp only [near, h, h', mul_assoc, add_assoc]

namespace IsCurve

theorem mono (h : T.IsCurve τ I γ) (hJ : J ⊆ I) : T.IsCurve τ J γ := fun t ht =>
  ⟨(h t (hJ ht)).1, (h t (hJ ht)).2.mono_left (nhdsWithin_mono t hJ)⟩

theorem congr (h : T.IsCurve τ I γ) (e : EqOn γ γ' I) : T.IsCurve τ I γ' := fun t ht => by
  rw [← e ht]
  exact ⟨(h t ht).1, (h t ht).2.congr' (eventually_nhdsWithin_of_forall e)⟩

theorem union (hI : IsClosed I) (hJ : IsClosed J) (h : T.IsCurve τ I γ) (h' : T.IsCurve τ J γ) :
    T.IsCurve τ (I ∪ J) γ := by
  have key {I} (hI : IsClosed I) (h : T.IsCurve τ I γ) (t) :
      Tendsto γ (𝓝[I] t) ((𝓝 (γ t).1).map (T.near τ (γ t))) := by
    by_cases ht : t ∈ I
    · exact (h t ht).2
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (hI.closure_eq.symm ▸ ht)]
      exact tendsto_bot
  refine fun t ht => ⟨ht.elim (fun ht => (h t ht).1) fun ht => (h' t ht).1, ?_⟩
  rw [nhdsWithin_union]
  exact (key hI h t).sup (key hJ h' t)

theorem tendsto_point (h : T.IsCurve τ I γ) {t : ℝ} (ht : t ∈ I) :
    Tendsto (fun t => (γ t).1) (𝓝[I] t) (𝓝 (γ t).1) :=
  Tendsto.comp (y := (𝓝 (γ t).1).map (T.near τ (γ t))) (tendsto_map'_iff.2 tendsto_id) (h t ht).2

/-- Curves that meet agree. -/
theorem eqOn [T2Space K] (hI : IsPreconnected I) (h : T.IsCurve τ I γ) (h' : T.IsCurve τ I γ')
    {t : ℝ} (ht : t ∈ I) (e : γ t = γ' t) : EqOn γ γ' I := by
  refine fun u hu => (hI.induction₂ (fun t u => γ t = γ' t ↔ γ u = γ' u) (fun t ht => ?_)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ht hu).1 e
  have hn (γ) (h : T.IsCurve τ I γ) : ∀ᶠ u in 𝓝[I] t, γ u = T.near τ (γ t) (γ u).1 :=
    (h t ht).2.eventually (p := fun a => a = T.near τ (γ t) a.1)
      (eventually_map.2 (.of_forall fun _ => rfl))
  by_cases e : γ t = γ' t
  · obtain ⟨r, -, q, -, -, hq⟩ := T.exists_curve (γ t).1 univ univ_mem
    filter_upwards [hn γ h, hn γ' h', (h.tendsto_point ht).eventually hq,
      (e ▸ h'.tendsto_point ht).eventually hq, self_mem_nhdsWithin] with u h₁ h₂ h₃ h₄ hu
    refine iff_of_true e ?_
    have e₁ := congrArg (fun a => a.2.1) h₁
    have e₂ := congrArg (fun a => a.2.1) h₂
    rw [(h u hu).1] at e₁
    rw [(h' u hu).1, ← e] at e₂
    rw [h₁, h₂, e, ← h₃.2.2, ← h₄.2.2, add_left_cancel (e₁.symm.trans e₂)]
  · by_cases hp : (γ t).1 = (γ' t).1
    · filter_upwards [hn γ h, hn γ' h'] with u h₁ h₂
      refine iff_of_false e fun e' => e (Prod.ext hp (Prod.ext ((h t ht).1.trans (h' t ht).1.symm)
        ?_))
      have := congrArg (fun a => a.2.2) (h₁.symm.trans (e'.trans h₂))
      simp only [near, hp, e'] at this
      exact mul_right_cancel this
    · filter_upwards [((h.tendsto_point ht).prodMk_nhds (h'.tendsto_point ht)).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds hp)] with u hu
      exact iff_of_false e fun e' => hu (congrArg Prod.fst e')

end IsCurve

theorem Joined.symm (h : T.Joined τ a b) : T.Joined τ b a := by
  obtain ⟨γ, h, ha, hb⟩ := h
  exact ⟨γ, uIcc_comm a.2.1 _ ▸ h, hb, ha⟩

theorem Joined.trans [T2Space K] (h : T.Joined τ a b) (h' : T.Joined τ b c) : T.Joined τ a c := by
  classical
  obtain ⟨γ, h, ha, hb⟩ := h
  obtain ⟨γ', h', hb', hc⟩ := h'
  let I := uIcc a.2.1 b.2.1
  let J := uIcc b.2.1 c.2.1
  have e : EqOn γ γ' (I ∩ J) := (h.mono inter_subset_left).eqOn
    (ordConnected_uIcc.inter ordConnected_uIcc).isPreconnected (h'.mono inter_subset_right)
      ⟨right_mem_uIcc, left_mem_uIcc⟩ (hb.trans hb'.symm)
  have eI : EqOn γ (I.piecewise γ γ') I := fun t ht => (I.piecewise_eq_of_mem _ _ ht).symm
  have eJ : EqOn γ' (I.piecewise γ γ') J := fun t ht => by
    by_cases hI : t ∈ I
    · exact (e ⟨hI, ht⟩).symm.trans (eI hI)
    · exact (I.piecewise_eq_of_notMem _ _ hI).symm
  exact ⟨I.piecewise γ γ', ((h.congr eI).union isClosed_Icc isClosed_Icc (h'.congr eJ)).mono
    uIcc_subset_uIcc_union_uIcc, (eI left_mem_uIcc).symm.trans ha,
    (eJ right_mem_uIcc).symm.trans hc⟩

theorem Joined.eq (h : T.Joined τ a b) (e : a.2.1 = b.2.1) : a = b := by
  obtain ⟨γ, -, ha, hb⟩ := h
  rw [← ha, e, hb]

/-- The time and the sign at the beginning of a curve can be chosen. -/
theorem Joined.move {u : ℝ} {ε : ℤˣ} (h : T.Joined τ (x, 0, 1) (y, u, ε)) (t : ℝ) (δ : ℤˣ) :
    T.Joined τ (x, t, δ) (y, t + u, δ * ε) := by
  obtain ⟨γ, h, hx, hy⟩ := h
  let f (a : K × ℝ × ℤˣ) : K × ℝ × ℤˣ := (a.1, t + a.2.1, δ * a.2.2)
  have hf (a : K × ℝ × ℤˣ) (y) : f (T.near τ a y) = T.near τ (f a) y :=
    Prod.ext rfl (Prod.ext (add_assoc _ _ _).symm (mul_assoc _ _ _).symm)
  have ht {v : ℝ} (hv : v ∈ uIcc t (t + u)) : v - t ∈ uIcc 0 u := by
    rwa [← mem_preimage (f := (· - t)), preimage_sub_const_uIcc, zero_add, add_comm u]
  refine ⟨fun v => f (γ (v - t)), fun v hv => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (congrArg (t + ·) (h _ (ht hv)).1).trans (add_sub_cancel t v)
  · rw [← show f ∘ T.near τ (γ (v - t)) = T.near τ (f (γ (v - t))) from funext (hf _), ← map_map]
    exact tendsto_map.comp ((h _ (ht hv)).2.comp
      ((continuous_sub_right t).continuousWithinAt.tendsto_nhdsWithin fun _ => ht))
  · exact (congrArg f ((congrArg γ (sub_self t)).trans hx)).trans
      (congrArg (Prod.mk x) (Prod.ext (add_zero t) (mul_one δ)))
  · exact congrArg f ((congrArg γ (add_sub_cancel_left t u)).trans hy)

/-- A point is joined to those near it, and to points at all possible times. -/
theorem exists_joined (x : K) : ∃ r > 0,
    (∀ᶠ y in 𝓝 x, |T.time x y| < r ∧ T.Joined τ (x, 0, 1) (T.near τ (x, 0, 1) y)) ∧
      ∀ t ∈ timesNear E x r, ∃ b, T.Joined τ (x, 0, 1) b ∧ b.2.1 = t := by
  obtain ⟨r, hr, q, hq, hqt, hn⟩ := T.exists_curve x _ (T.eventually_near_near (τ := τ) (x, 0, 1))
  have hI : OrdConnected (timesNear E x r) := by
    refine ⟨fun t ht u hu v hv => ⟨abs_le.2 ⟨(abs_le.1 ht.1).1.trans hv.1,
      hv.2.trans (abs_le.1 hu.1).2⟩, fun η hη => ?_⟩⟩
    have h₁ := ht.2 η hη
    have h₂ := hu.2 η hη
    rcases Int.units_eq_one_or η with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at h₁ ⊢
      exact h₁.trans hv.1
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        Left.nonneg_neg_iff] at h₂ ⊢
      exact hv.2.trans h₂
  have e {t} (ht : t ∈ timesNear E x r) : (T.near τ (x, 0, 1) (q t)).2.1 = t :=
    (zero_add _).trans (hqt t ht).2
  have key {t} (ht : t ∈ timesNear E x r) : T.Joined τ (x, 0, 1) (T.near τ (x, 0, 1) (q t)) := by
    refine ⟨fun t => T.near τ (x, 0, 1) (q t), IsCurve.mono (fun t ht => ⟨e ht,
      (tendsto_map.congr' (hqt t ht).1).comp (hq t ht)⟩) (hI.uIcc_subset ?_ ((e ht).symm ▸ ht)),
        ?_, congrArg (T.near τ _) (congrArg q (e ht))⟩
    · exact ⟨abs_zero.trans_le hr.le, fun _ _ => (mul_zero _).ge⟩
    · have h₀ := hn.self_of_nhds.2.2
      rw [time_self] at h₀
      exact (congrArg (T.near τ _) h₀).trans (near_self (x, 0, 1))
  exact ⟨r, hr, hn.mono fun y hy => ⟨hy.2.1, hy.2.2 ▸ key hy.1⟩, fun t ht => ⟨_, key ht, e ht⟩⟩

theorem eventually_joined (x : K) :
    ∀ᶠ y in 𝓝 x, ∀ t ε, T.Joined τ (x, t, ε) (T.near τ (x, t, ε) y) := by
  obtain ⟨r, -, h, -⟩ := T.exists_joined (τ := τ) x
  filter_upwards [h] with y hy t ε
  simpa only [near, zero_add, one_mul] using hy.2.move t ε

theorem joined_self (a : K × ℝ × ℤˣ) : T.Joined τ a a := by
  simpa only [near_self] using (T.eventually_joined (τ := τ) a.1).self_of_nhds a.2.1 a.2.2

/-- A curve runs from an end into the space. -/
theorem Joined.nonneg (h : T.Joined τ a b) (ha : a.1 ∈ E η) :
    0 ≤ ((η : ℤ) : ℝ) * (b.2.1 - a.2.1) := by
  obtain ⟨γ, h, h₀, -⟩ := h
  obtain ⟨r, -, q, -, -, hq⟩ := T.exists_curve a.1 univ univ_mem
  have h₁ : ∀ᶠ t in 𝓝[uIcc a.2.1 b.2.1] a.2.1, 0 ≤ ((η : ℤ) : ℝ) * (t - a.2.1) := by
    have h₂ := (h _ left_mem_uIcc).2
    rw [h₀] at h₂
    have h₃ : ∀ᶠ b in (𝓝 a.1).map (T.near τ a), 0 ≤ ((η : ℤ) : ℝ) * (b.2.1 - a.2.1) :=
      eventually_map.2 (hq.mono fun y hy =>
        (hy.1.2 η ha).trans_eq (congrArg _ (add_sub_cancel_left a.2.1 _).symm))
    filter_upwards [h₂.eventually h₃, self_mem_nhdsWithin] with t ht ht'
    rwa [(h t ht').1] at ht
  have h₂ : Tendsto (fun s : ℝ => a.2.1 + s • (b.2.1 - a.2.1)) (𝓝[>] 0)
      (𝓝[uIcc a.2.1 b.2.1] a.2.1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    exact (convex_uIcc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ⟨hs.1.le, hs.2⟩
  obtain ⟨s, hs, hs₀⟩ := ((h₂.eventually h₁).and self_mem_nhdsWithin).exists
  rw [add_sub_cancel_left, smul_eq_mul, mul_left_comm] at hs
  exact nonneg_of_mul_nonneg_right hs hs₀

variable [T2Space K]

/-- A curve that begins at an end does not return to a point. -/
theorem Joined.unique (hx : x ∈ E η) (h : T.Joined τ (x, 0, 1) a) (h' : T.Joined τ (x, 0, 1) b)
    (e : a.1 = b.1) : a = b := by
  obtain ⟨y, t, δ⟩ := a
  obtain ⟨_, u, ε⟩ := b
  obtain rfl := e
  have k := h.move (u - t) (ε * δ)
  rw [sub_add_cancel, mul_assoc, Int.units_mul_self, mul_one] at k
  have k' := h'.trans k.symm
  have h₁ := k'.nonneg hx
  have h₂ := k'.symm.nonneg hx
  simp only [zero_sub, sub_zero, mul_neg, Left.nonneg_neg_iff] at h₁ h₂
  have h₃ := (mul_eq_zero.1 (h₂.antisymm h₁)).resolve_left (by simp)
  have h₄ := congrArg (fun a => a.2.2) (k'.eq h₃.symm)
  obtain rfl := sub_eq_zero.1 h₃
  rw [eq_inv_of_mul_eq_one_left h₄.symm, Int.units_inv_eq_self]

/-- A curve that begins at an end of a compact space reaches an end of the other sign. -/
theorem exists_joined_end [CompactSpace K] (hx : x ∈ E η) :
    ∃ b, T.Joined τ (x, 0, 1) b ∧ b.1 ∈ E (-η) := by
  let A : Set ℝ := {t | ∃ b, T.Joined τ (x, 0, 1) b ∧ b.2.1 = ((η : ℤ) : ℝ) * t}
  have : Nonempty A := ⟨0, _, joined_self _, (mul_zero _).symm⟩
  choose b hb using fun t : A => t.2
  obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map (fun t => (b t).1) atTop)
  rw [← MapClusterPt, mapClusterPt_iff_frequently] at hz
  obtain ⟨r, hr, hn, ht⟩ := T.exists_joined (τ := τ) z
  have hη : ((η : ℤ) : ℝ) * η = 1 := by exact_mod_cast Int.units_coe_mul_self η
  have key (t : A) (h : T.Joined τ (z, 0, 1) (T.near τ (z, 0, 1) (b t).1)) :
      ∃ ε, T.Joined τ (x, 0, 1) (z, (η : ℤ) * t.1 - T.time z (b t).1, ε) := by
    have h' := h.move ((η : ℤ) * t.1 - T.time z (b t).1) ((b t).2.2 * τ.sign z (b t).1)
    rw [zero_add, one_mul, sub_add_cancel, mul_assoc, Int.units_mul_self, mul_one] at h'
    rw [← (hb t).2] at h' ⊢
    exact ⟨_, (hb t).1.trans h'.symm⟩
  obtain ⟨t, ht'⟩ := (hz _ hn).exists
  obtain ⟨ε, hε⟩ := key t ht'.2
  refine ⟨_, hε, ?_⟩
  by_contra hE
  obtain ⟨⟨w, u, δ⟩, hw, hu⟩ := ht ((η : ℤ) * r) ⟨by
    rcases Int.units_eq_one_or η with rfl | rfl <;> simp [abs_of_pos hr], fun η' hη' => by
      have : η' = η := by
        by_contra hne
        exact hE (Int.units_ne_iff_eq_neg.1 hne ▸ hη')
      rw [this, ← mul_assoc, hη, one_mul]
      exact hr.le⟩
  have h' := hε.trans (hw.move _ ε)
  obtain ⟨t', ⟨ht₁, ht₂⟩, ht₃⟩ := ((hz _ hn).and_eventually (eventually_ge_atTop
    (⟨(η : ℤ) * ((η : ℤ) * t.1 - T.time z (b t).1) + r, _, h', by
      rw [mul_add, ← mul_assoc, hη, one_mul]; exact congrArg _ hu⟩ : A))).exists
  obtain ⟨ε', hε'⟩ := key t' ht₂
  have e : (η : ℤ) * t.1 - T.time z (b t).1 = (η : ℤ) * t'.1 - T.time z (b t').1 :=
    congrArg (fun a => a.2.1) (hε.unique hx hε' rfl)
  have ht₄ : (η : ℤ) * ((η : ℤ) * t.1 - T.time z (b t).1) + r ≤ t'.1 := ht₃
  rw [e, mul_sub, ← mul_assoc, hη, one_mul] at ht₄
  have := abs_lt.1 ht₁
  rcases Int.units_eq_one_or η with rfl | rfl <;> simp at ht₄ <;> linarith

theorem eventually_joined_iff (a : K × ℝ × ℤˣ) (y : K) : ∀ᶠ z in 𝓝 y, ∀ ε,
    (∃ t, T.Joined τ a (z, t, ε * τ.sign y z)) ↔ ∃ t, T.Joined τ a (y, t, ε) := by
  filter_upwards [T.eventually_joined (τ := τ) y] with z hz ε
  refine ⟨fun ⟨t, h⟩ => ⟨t - T.time y z, ?_⟩, fun ⟨t, h⟩ => ⟨_, h.trans (hz t ε)⟩⟩
  have := hz (t - T.time y z) ε
  rw [near, sub_add_cancel] at this
  exact h.trans this.symm

/-- The points to which curves from the point `x` run form its component. -/
theorem exists_joined_iff : (∃ ε t, T.Joined τ (x, 0, 1) (y, t, ε)) ↔ y ∈ connectedComponent x := by
  constructor
  · rintro ⟨ε, t, γ, h, hx, hy⟩
    have hγ : ContinuousOn (fun t => (γ t).1) (uIcc 0 t) := fun _ => h.tendsto_point
    exact (ordConnected_uIcc.isPreconnected.image _ hγ).subset_connectedComponent
      ⟨0, left_mem_uIcc, congrArg Prod.fst hx⟩ ⟨t, right_mem_uIcc, congrArg Prod.fst hy⟩
  · have h (y) : ∀ᶠ z in 𝓝 y, ((∃ ε t, T.Joined τ (x, 0, 1) (z, t, ε)) ↔
        ∃ ε t, T.Joined τ (x, 0, 1) (y, t, ε)) := by
      filter_upwards [eventually_joined_iff (T := T) (x, 0, 1) y] with z hz
      exact ((Equiv.mulRight (τ.sign y z)).surjective.exists).trans (exists_congr hz)
    exact fun hy => IsClopen.connectedComponent_subset
      (s := {y | ∃ ε t, T.Joined τ (x, 0, 1) (y, t, ε)})
      ⟨isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun y hy => (h y).mono fun z hz => mt hz.1 hy),
        isOpen_iff_eventually.2 fun y hy => (h y).mono fun z hz => hz.2 hy⟩
          ⟨1, 0, joined_self _⟩ hy

/-- On the component of an end there is exactly one end of the other sign. -/
theorem existsUnique_end [CompactSpace K] (T : Clock E) (hx : x ∈ E η) :
    ∃! y, y ∈ E (-η) ∧ y ∈ connectedComponent x := by
  let τ : SignSystem K := ⟨fun _ _ => 1, fun _ => rfl, fun _ => .of_forall fun _ => .of_forall
    fun _ => rfl⟩
  obtain ⟨b, hb, hbE⟩ := exists_joined_end (T := T) (τ := τ) hx
  refine ⟨b.1, ⟨hbE, exists_joined_iff.1 ⟨_, _, hb⟩⟩, fun y ⟨hy, hyx⟩ => ?_⟩
  obtain ⟨ε, t, h⟩ := (exists_joined_iff (T := T) (τ := τ)).2 hyx
  have h₁ := (hb.symm.trans h).nonneg hbE
  have h₂ := (h.symm.trans hb).nonneg hy
  refine congrArg Prod.fst ((h.symm.trans hb).eq ?_)
  rcases Int.units_eq_one_or η with rfl | rfl <;> simp at h₁ h₂ <;> exact le_antisymm ‹_› ‹_›

/-- The signs between near points are trivial on the component of an end. -/
theorem exists_spinor (T : Clock E) (τ : SignSystem K) (hx : x ∈ E η) :
    ∃ h : K → ℝ, (∀ y, ∀ᶠ z in 𝓝 y, h z = τ.sign y z • h y) ∧
      (∀ y, h y = 0 ∨ h y = 1 ∨ h y = -1) ∧ ∀ y, h y ≠ 0 ↔ y ∈ connectedComponent x := by
  classical
  let P (y : K) (ε : ℤˣ) : Prop := ∃ t, T.Joined τ (x, 0, 1) (y, t, ε)
  have hP (y) : ¬ (P y 1 ∧ P y (-1)) := fun ⟨⟨t, h₁⟩, ⟨u, h₂⟩⟩ => by
    simpa using congrArg (fun a => a.2.2) (h₁.unique hx h₂ rfl)
  have hP' (y) : y ∈ connectedComponent x ↔ P y 1 ∨ P y (-1) := by
    refine exists_joined_iff.symm.trans ⟨?_, fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩)⟩
    rintro ⟨ε, h⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [.inl h, .inr h]
  refine ⟨fun y => (if P y 1 then 1 else 0) - if P y (-1) then 1 else 0, fun y => ?_, fun y => ?_,
    fun y => ?_⟩
  · filter_upwards [eventually_joined_iff (T := T) (x, 0, 1) y] with z hz
    have h₁ : P z (τ.sign y z) ↔ P y 1 := one_mul (τ.sign y z) ▸ hz 1
    have h₂ : P z (-τ.sign y z) ↔ P y (-1) := neg_one_mul (τ.sign y z) ▸ hz (-1)
    rw [← h₁, ← h₂]
    rcases Int.units_eq_one_or (τ.sign y z) with h | h <;> simp [h]
  · beta_reduce
    split_ifs <;> simp
  · rw [hP']
    have := hP y
    by_cases h₁ : P y 1 <;> by_cases h₂ : P y (-1) <;> simp_all

end Clock

end FurtherNotions

end
