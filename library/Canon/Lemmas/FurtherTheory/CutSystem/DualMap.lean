/-
The dual map of an annulus, for curves crossing its middle curve once.
-/
import Canon.Lemmas.Surface.GenusTwoCrossings
import Canon.Lemmas.Surface.TwistTransvection.Crossing

/-!
# The dual map of an open annulus

The dual map of an annulus in a space runs once round the circle on the way across, and is
constant outside.  It tells curves apart: it has a continuous logarithm off any curve isotopic to
the middle curve, and none along a curve that crosses the middle curve once.  The annulus is only
an open embedding; for smooth ones there is `Surface.odd_degree_dualMap`.

## Main results

* `FurtherTheory.CurveSurgery.exists_dualMap`: the dual map.
* `FurtherTheory.CurveSurgery.not_isotopic_of_isPreconnected_compl`: disjoint curves that do not
  separate together are not isotopic.
* `FurtherTheory.CurveSurgery.odd_degree_dualMap`: its degree along a curve that crosses once.
* `FurtherTheory.CurveSurgery.one_le_geometricIntersection_of_crossOnce`,
  `FurtherTheory.CurveSurgery.not_isotopic_of_crossOnce`: such curves cannot be made disjoint, and
  are not isotopic.
-/

open Set Metric Topology Function Surface Real

noncomputable section

namespace FurtherTheory.CurveSurgery

/-- The argument of a map to the circle that omits `-1` is continuous. -/
theorem continuous_arg_of_ne_neg_one {X : Type*} [TopologicalSpace X] {v : X → Circle}
    (hv : Continuous v) (h : ∀ x, v x ≠ -1) : Continuous fun x => Complex.arg (v x) := by
  refine continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (f := fun x => (v x : ℂ))
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨fun he => h x ?_,
      Circle.coe_ne_zero _⟩)) (continuous_subtype_val.comp hv).continuousAt
  rw [← Circle.exp_arg (v x), he]
  exact Circle.ext (by simp)

variable {S : Type*} [TopologicalSpace S] {A : Circle × ℝ → S}

/-- **The dual map of an open annulus**: it runs once round the circle on the way across, and is
constant outside. -/
theorem exists_dualMap [T2Space S] (hA : IsOpenEmbedding A) :
    ∃ d : C(S, Circle), (∀ p, d (A p) = Circle.exp (π * (1 + max (-1) (min 1 p.2)))) ∧
      ∀ x ∉ range A, d x = 1 := by
  let h : Circle × ℝ → Circle := fun p => Circle.exp (π * (1 + max (-1) (min 1 p.2)))
  have hc : Continuous h := by fun_prop
  have h1 : ∀ p : Circle × ℝ, p.2 ∉ Ioo (-1 : ℝ) 1 → h p = 1 := fun p hp => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hp
    rcases hp with hp | hp
    · have : max (-1) (min 1 p.2) = -1 := by rw [min_eq_right (by linarith), max_eq_left hp]
      simp [h, this]
    · have : max (-1) (min 1 p.2) = 1 := by rw [min_eq_left hp, max_eq_right (by norm_num)]
      simp only [h, this]
      rw [show π * (1 + 1) = 2 * π by ring, Circle.exp_two_pi]
  classical
  let d : S → Circle := fun x => if hx : ∃ p, A p = x then h hx.choose else 1
  have hd : ∀ p, d (A p) = h p := fun p => by
    have hx : ∃ q, A q = A p := ⟨p, rfl⟩
    simp only [d, dif_pos hx]
    exact congrArg h (hA.injective hx.choose_spec)
  have hd1 : ∀ x ∉ range A, d x = 1 := fun x hx => dif_neg hx
  refine ⟨⟨d, continuous_iff_continuousAt.2 fun x => ?_⟩, hd, hd1⟩
  by_cases hx : x ∈ range A
  · obtain ⟨p, rfl⟩ := hx
    exact hA.continuousAt_iff.1 ((funext hd : d ∘ A = h) ▸ hc.continuousAt)
  · have hK : IsClosed (A '' (univ ×ˢ Icc (-1) 1)) :=
      ((isCompact_univ.prod isCompact_Icc).image hA.continuous).isClosed
    refine (continuousAt_const (y := (1 : Circle))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
    by_cases hyA : y ∈ range A
    · obtain ⟨p, rfl⟩ := hyA
      rw [hd, h1 p fun hp => hy ⟨p, ⟨mem_univ _, Ioo_subset_Icc_self hp⟩, rfl⟩]
    · exact (hd1 y hyA).symm

/-- The dual map of an open annulus is `-1` exactly on the middle curve. -/
theorem dualMap_eq_neg_one_iff {d : C(S, Circle)}
    (hd : ∀ p, d (A p) = Circle.exp (π * (1 + max (-1) (min 1 p.2)))) (hd1 : ∀ x ∉ range A, d x = 1)
    {x : S} : d x = -1 ↔ x ∈ A '' (univ ×ˢ {0}) := by
  have h1 : (1 : Circle) ≠ -1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  constructor
  · intro h
    by_cases hx : x ∈ range A
    · obtain ⟨p, rfl⟩ := hx
      refine ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩
      rw [hd] at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_neg_one_iff.1 h
      have h2 : max (-1) (min 1 p.2) = 2 * (m : ℝ) := by
        have := pi_pos
        nlinarith
      have h3 : -1 ≤ max (-1) (min 1 p.2) := le_max_left _ _
      have h4 : max (-1) (min 1 p.2) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      obtain rfl : m = 0 := by
        have a : (-1 : ℝ) < m := by linarith
        have b : (m : ℝ) < 1 := by linarith
        have a' : (-1 : ℤ) < m := by exact_mod_cast a
        have b' : m < 1 := by exact_mod_cast b
        omega
      rw [Int.cast_zero, mul_zero] at h2
      rcases le_total p.2 (-1) with h5 | h5
      · rw [min_eq_right (by linarith), max_eq_left h5] at h2
        norm_num at h2
      rcases le_total 1 p.2 with h6 | h6
      · rw [min_eq_left h6, max_eq_right (by norm_num)] at h2
        norm_num at h2
      · rwa [min_eq_right h6, max_eq_right h5] at h2
    · exact (h1 ((hd1 x hx).symm.trans h)).elim
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    rw [hd, mem_singleton_iff.1 hp, Circle.exp_eq_neg_one_iff]
    exact ⟨0, by simp⟩

/-- **Curves that do not separate together are not isotopic.**  If the middle curve of an annulus
and a disjoint curve lie in a set with connected complement, they are not isotopic. -/
theorem not_isotopic_of_isPreconnected_compl [T2Space S] (hA : IsOpenEmbedding A) {b K : Set S}
    (hK : ∀ p, A p ∈ K ↔ p.2 = 0) (hbK : b ⊆ K) (hab : Disjoint (A '' (univ ×ˢ {0})) b)
    (hconn : IsPreconnected Kᶜ) : ¬ IsotopicWithCompactSupport (A '' (univ ×ˢ {0})) b := by
  intro h
  obtain ⟨k, hk, hk0, -, hk1⟩ := h.symm
  obtain ⟨d, hd, hd1⟩ := exists_dualMap hA
  have hdn := fun x => dualMap_eq_neg_one_iff hd hd1 (x := x)
  -- the dual map has a logarithm off the other curve
  let u : C((bᶜ : Set S), Circle) := d.comp ⟨Subtype.val, continuous_subtype_val⟩
  let v : C((bᶜ : Set S), Circle) :=
    ⟨fun x => d (k 1 x), d.continuous.comp ((k 1).continuous.comp continuous_subtype_val)⟩
  have huv : u.Homotopic v :=
    ⟨{ toFun := fun p => d (k p.1 p.2)
       continuous_toFun := d.continuous.comp
         (hk.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
       map_zero_left := fun x => by simp [hk0, u]
       map_one_left := fun x => rfl }⟩
  have hv : ∀ x, v x ≠ -1 := fun x hx => by
    have : k 1 x ∈ k 1 '' b := hk1 ▸ (hdn _).1 hx
    exact x.2 ((k 1).injective.mem_set_image.1 this)
  obtain ⟨θ, hθ⟩ : Bruschlinsky.IsNull u := (Bruschlinsky.isNull_iff_of_homotopic huv).2
    ⟨⟨fun x => Complex.arg (v x), continuous_arg_of_ne_neg_one v.continuous hv⟩,
      fun x => (Circle.exp_arg _).symm⟩
  have hAb : ∀ p, A p ∈ bᶜ := fun p hp =>
    disjoint_left.1 hab ⟨p, ⟨mem_univ _, (hK p).1 (hbK hp)⟩, rfl⟩ hp
  have hKb : ∀ x : ↥Kᶜ, (x : S) ∈ bᶜ := fun x hx => x.2 (hbK hx)
  -- across the annulus the logarithm grows
  have h1 := Circle.isCoveringMap_exp.const_of_comp
    (g := fun s : ℝ => θ ⟨A (1, s), hAb _⟩ - π * (1 + max (-1) (min 1 s)))
    (by
      have : Continuous fun s : ℝ => (⟨A (1, s), hAb _⟩ : (bᶜ : Set S)) :=
        (hA.continuous.comp (by fun_prop)).subtype_mk _
      fun_prop)
    (fun s t => by
      have : ∀ s : ℝ, Circle.exp (θ ⟨A (1, s), hAb _⟩ - π * (1 + max (-1) (min 1 s))) = 1 :=
        fun s => by rw [Circle.exp_sub, ← hθ, ← hd (1, s)]; exact div_self' _
      rw [this, this]) (1 / 2) (-1 / 2)
  -- off the curves it differs from the argument by a constant
  have : PreconnectedSpace ↥Kᶜ := isPreconnected_iff_preconnectedSpace.1 hconn
  have hdK : ∀ x : ↥Kᶜ, d x ≠ -1 := fun x hx => by
    obtain ⟨p, ⟨-, hp⟩, hpx⟩ := (hdn x).1 hx
    exact x.2 (hpx ▸ (hK p).2 hp)
  have h2 := Circle.isCoveringMap_exp.const_of_comp
    (g := fun x : ↥Kᶜ => θ ⟨x, hKb x⟩ - Complex.arg (d x))
    ((θ.continuous.comp (continuous_subtype_val.subtype_mk _)).sub
      (continuous_arg_of_ne_neg_one (d.continuous.comp continuous_subtype_val) hdK))
    (fun x y => by
      have : ∀ x : ↥Kᶜ, Circle.exp (θ ⟨x, hKb x⟩ - Complex.arg (d x)) = 1 :=
        fun x => by rw [Circle.exp_sub, ← hθ, Circle.exp_arg]; exact div_self' _
      rw [this, this])
    ⟨A (1, 1 / 2), fun h => by norm_num [hK] at h⟩ ⟨A (1, -1 / 2), fun h => by norm_num [hK] at h⟩
  have hπ := pi_pos
  have h3 : Complex.arg (d (A (1, 1 / 2))) = -(π / 2) := by
    rw [hd, show π * (1 + max (-1) (min 1 (1 / 2))) = -(π / 2) + 2 * π by norm_num; ring,
      Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.arg_exp (by linarith) (by linarith)]
  have h4 : Complex.arg (d (A (1, -1 / 2))) = π / 2 := by
    rw [hd, show π * (1 + max (-1) (min 1 (-1 / 2))) = π / 2 by norm_num; ring,
      Circle.arg_exp (by linarith) (by linarith)]
  norm_num [h3, h4] at h1 h2
  linarith

/-- A function of the plane that vanishes on the vertical axis only and takes both signs changes
its sign along the horizontal axis. -/
theorem exists_sign_change {σ : ℝ × ℝ → ℝ} (hσ : Continuous σ) (h0 : ∀ p, σ p = 0 ↔ p.1 = 0)
    (hp : ∃ p, 0 < σ p) (hn : ∃ p, σ p < 0) :
    (∀ s, 0 < s → 0 < σ (s, 0) ∧ σ (-s, 0) < 0) ∨ ∀ s, 0 < s → σ (s, 0) < 0 ∧ 0 < σ (-s, 0) := by
  have key : ∀ s : Set ℝ, IsPreconnected s → 0 ∉ s →
      (∀ p : ℝ × ℝ, p.1 ∈ s → 0 < σ p) ∨ ∀ p : ℝ × ℝ, p.1 ∈ s → σ p < 0 := by
    intro s hs h
    by_contra! hc
    obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := hc
    obtain ⟨r, hr, hr0⟩ := (hs.prod isPreconnected_univ).intermediate_value
      (mk_mem_prod hp (mem_univ p.2)) (mk_mem_prod hq (mem_univ q.2)) hσ.continuousOn ⟨hp', hq'⟩
    exact h ((h0 r).1 hr0 ▸ hr.1)
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hn
  have hp0 : p.1 ≠ 0 := fun h => hp.ne' ((h0 p).2 h)
  have hq0 : q.1 ≠ 0 := fun h => hq.ne ((h0 q).2 h)
  rcases key (Ioi 0) isPreconnected_Ioi self_notMem_Ioi with h1 | h1 <;>
    rcases key (Iio 0) isPreconnected_Iio self_notMem_Iio with h2 | h2
  · exact (hq0.lt_or_gt.elim (fun h => (h2 q h).not_gt hq) fun h => (h1 q h).not_gt hq).elim
  · exact Or.inl fun s hs => ⟨h1 _ hs, h2 _ (neg_neg_iff_pos.2 hs)⟩
  · exact Or.inr fun s hs => ⟨h1 _ hs, h2 _ (neg_neg_iff_pos.2 hs)⟩
  · exact (hp0.lt_or_gt.elim (fun h => (h2 p h).not_gt hp) fun h => (h1 p h).not_gt hp).elim

/-- The dual map of an annulus has odd degree along a closed curve that crosses the middle curve
once. -/
theorem odd_degree_dualMap [T2Space S] (hA : IsOpenEmbedding A) {d : C(S, Circle)}
    (hd : ∀ p, d (A p) = Circle.exp (π * (1 + max (-1) (min 1 p.2)))) (hd1 : ∀ x ∉ range A, d x = 1)
    {γ : C(Circle, S)} (hγ : Injective γ) (h : CrossOnce (range γ) (A '' (univ ×ˢ {0}))) :
    Odd (Circle.degree (d.comp γ)) := by
  have hdn := fun x => dualMap_eq_neg_one_iff hd hd1 (x := x)
  have hγe : IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  obtain ⟨φ, hφ, hab, ha, hb, hφA⟩ := h.exists_chart_subset
    (hA.isOpenMap _ (isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)))) (by
      rintro _ ⟨-, p, ⟨-, hp⟩, rfl⟩
      exact ⟨p, ⟨mem_univ _, by rw [mem_singleton_iff.1 hp]; norm_num⟩, rfl⟩)
  -- the height of the points of the chart
  have hre : ∀ p, φ p ∈ range A := fun p => image_subset_range _ _ (hφA ⟨p, rfl⟩)
  let pre : ℝ × ℝ → Circle × ℝ := fun p => hA.isEmbedding.toHomeomorph.symm ⟨φ p, hre p⟩
  have hpre : ∀ p, A (pre p) = φ p := fun p =>
    congrArg Subtype.val (hA.isEmbedding.toHomeomorph.apply_symm_apply ⟨φ p, hre p⟩)
  have hprec : Continuous pre :=
    hA.isEmbedding.toHomeomorph.symm.continuous.comp (hφ.continuous.subtype_mk _)
  have hpre1 : ∀ p, (pre p).2 ∈ Ioo (-1 : ℝ) 1 := fun p => by
    obtain ⟨q, ⟨-, hq⟩, hqe⟩ := hφA ⟨p, rfl⟩
    rwa [← hA.injective (hqe.trans (hpre p).symm)]
  have hσ0 : ∀ p, (pre p).2 = 0 ↔ p.1 = 0 := fun p => by
    change _ ↔ p ∈ {p : ℝ × ℝ | p.1 = 0}
    rw [← hb, mem_preimage, ← hpre p]
    exact ⟨fun h => ⟨_, ⟨mem_univ _, h⟩, rfl⟩,
      fun ⟨q, hq, hqe⟩ => by rw [← hA.injective hqe]; exact hq.2⟩
  have hex : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ p, (pre p).2 = s := by
    have hc : Continuous fun s => A ((pre (0, 0)).1, s) := hA.continuous.comp (by fun_prop)
    have h0 : A ((pre (0, 0)).1, 0) ∈ range φ := by
      have : ((pre (0, 0)).1, (0 : ℝ)) = pre (0, 0) := Prod.ext rfl ((hσ0 (0, 0)).2 rfl).symm
      rw [this, hpre]
      exact mem_range_self _
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hφ.isOpen_range.mem_nhds h0)] with s hs
    obtain ⟨p, hp⟩ := hs
    exact ⟨p, by rw [hA.injective ((hpre p).trans hp)]⟩
  have hsign := exists_sign_change (σ := fun p => (pre p).2) (continuous_snd.comp hprec) hσ0
    (by
      obtain ⟨s, ⟨p, hp⟩, hs⟩ := ((hex.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      exact ⟨p, hp.trans_gt hs⟩)
    (by
      obtain ⟨s, ⟨p, hp⟩, hs⟩ := ((hex.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
      exact ⟨p, hp.trans_lt hs⟩)
  -- the parameter of the curve near the crossing
  have hmem : ∀ s : ℝ, φ (s, 0) ∈ range γ := fun s => by
    rw [← mem_preimage, ha]
    rfl
  let ζ : ℝ → Circle := fun s => hγe.toHomeomorph.symm ⟨φ (s, 0), hmem s⟩
  have hζ : ∀ s, γ (ζ s) = φ (s, 0) := fun s =>
    congrArg Subtype.val (hγe.toHomeomorph.apply_symm_apply ⟨φ (s, 0), hmem s⟩)
  have hζc : Continuous ζ :=
    hγe.toHomeomorph.symm.continuous.comp ((hφ.continuous.comp (by fun_prop)).subtype_mk _)
  have him : ∀ s, (d (γ (ζ s)) : ℂ).im = -Real.sin (π * (pre (s, 0)).2) := fun s => by
    have h1 := hpre1 (s, 0)
    rw [hζ, ← hpre, hd, min_eq_right h1.2.le, max_eq_right h1.1.le, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im, mul_add, mul_one, add_comm, Real.sin_add_pi]
  have hnear : ∀ U ∈ 𝓝 (ζ 0), ∃ s, 0 < s ∧ ζ s ∈ U ∧ ζ (-s) ∈ U := fun U hU => by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ζ s ∈ U := hζc.continuousAt.preimage_mem_nhds hU
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), ζ (-s) ∈ U :=
      (hζc.comp continuous_neg).continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨s, hs, h1, h2⟩
  have hsin : ∀ s, ((pre (s, 0)).2 < 0 → 0 < (d (γ (ζ s)) : ℂ).im) ∧
      (0 < (pre (s, 0)).2 → (d (γ (ζ s)) : ℂ).im < 0) := fun s => by
    have h1 := hpre1 (s, 0)
    have hπ := pi_pos
    rw [him]
    exact ⟨fun h => neg_pos.2 (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith [h1.1])),
      fun h => neg_neg_iff_pos.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [h1.2]))⟩
  refine Circle.odd_degree_of_unique_crossing (z₀ := ζ 0)
    ((hdn _).2 (by
      rw [hζ, ← mem_preimage, hb]
      rfl)) (fun z hz => hγ (by
        have : γ z ∈ range γ ∩ A '' (univ ×ˢ {0}) := ⟨mem_range_self z, (hdn _).1 hz⟩
        rw [hab] at this
        rw [hζ]
        exact this)) ?_ ?_
  · intro U hU
    obtain ⟨s, hs, h1, h2⟩ := hnear U hU
    exact hsign.elim (fun h => ⟨_, h2, (hsin _).1 (h s hs).2⟩) fun h => ⟨_, h1, (hsin _).1 (h s hs).1⟩
  · intro U hU
    obtain ⟨s, hs, h1, h2⟩ := hnear U hU
    exact hsign.elim (fun h => ⟨_, h1, (hsin _).2 (h s hs).1⟩) fun h => ⟨_, h2, (hsin _).2 (h s hs).2⟩

/-- **Curves that cross once cannot be pulled apart.**  A simple closed curve that crosses the
middle curve of an annulus once has intersection number at least one with it. -/
theorem one_le_geometricIntersection_of_crossOnce [T2Space S] (hA : IsOpenEmbedding A) {b : Set S}
    (hb : IsSimpleClosedCurve b) (h : CrossOnce b (A '' (univ ×ˢ {0}))) :
    1 ≤ geometricIntersection b (A '' (univ ×ˢ {0})) := by
  obtain ⟨γ, hγ, rfl⟩ := hb
  obtain ⟨d, hd, hd1⟩ := exists_dualMap hA
  refine one_le_geometricIntersection_of_ne_neg_one d ⟨γ, hγ.continuous⟩
    (fun x hx h => hx ((dualMap_eq_neg_one_iff hd hd1).1 h)) fun hnull => ?_
  have hodd := odd_degree_dualMap hA hd hd1 (γ := ⟨γ, hγ.continuous⟩) hγ.injective h
  rw [Circle.degree_eq_zero_iff_nullhomotopic.2 hnull] at hodd
  exact absurd hodd (by decide)

/-- Curves that cross once are not isotopic, when one of them is the middle of an annulus. -/
theorem not_isotopic_of_crossOnce [T2Space S] (hA : IsOpenEmbedding A) {b : Set S}
    (h : CrossOnce b (A '' (univ ×ˢ {0}))) :
    ¬ IsotopicWithCompactSupport (A '' (univ ×ˢ {0})) b := by
  rintro ⟨k, hk, hk0, -, rfl⟩
  obtain ⟨d, hd, hd1⟩ := exists_dualMap hA
  let γ : C(Circle, S) := ⟨fun z => k 1 (A (z, 0)),
    (k 1).continuous.comp (hA.continuous.comp (by fun_prop))⟩
  have hr : range γ = k 1 '' (A '' (univ ×ˢ {0})) := by
    rw [prod_singleton, image_image, image_image, image_univ]
    rfl
  have hodd := odd_degree_dualMap hA hd hd1 (γ := γ)
    (fun z w e => congrArg Prod.fst (hA.injective ((k 1).injective e))) (hr ▸ h)
  have hnull : (d.comp γ).Nullhomotopic := by
    refine ⟨-1, ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => d (k p.1 (A (p.2, 0)))
      continuous_toFun := d.continuous.comp
        (hk.comp (continuous_fst.prodMk (hA.continuous.comp (by fun_prop))))
      map_zero_left := fun z => ?_
      map_one_left := fun z => rfl }⟩⟩
    rw [hk0]
    exact (dualMap_eq_neg_one_iff hd hd1).2 ⟨(z, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  rw [Circle.degree_eq_zero_iff_nullhomotopic.2 hnull] at hodd
  exact absurd hodd (by decide)

end FurtherTheory.CurveSurgery
