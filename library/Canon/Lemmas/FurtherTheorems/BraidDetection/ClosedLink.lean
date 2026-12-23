/-
A tangle with matched vertical ends closes up to a link.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.LinkOfArcs
import Canon.Lemmas.FurtherTheory.TangleClosure.ClosureLink
import Canon.Lemmas.FurtherTheorems.BraidDetection.ClosedArcs

/-!
# The closure of a tangle

When the ends of a tangle at the top lie over those at the bottom and the tangle is vertical there,
the glued tangle is near each of its points a smooth arc, so it is the image of a link.

## Main results

* `FurtherTheorems.BraidDetection.exists_link_of_vertical_ends`: the link.
-/

open Set Filter Topology Metric Function Knot Skein FurtherTheory.TangleClosure
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.BraidDetection

variable {n c : ℕ} {T : BalancedTangle n c}

/-- A curve of `D × ℝ` which is embedded in the solid torus and misses the rest of a closed set is
a local arc of it. -/
theorem isLocalArc_of_curve {γ : ℝ → ℂ × ℝ} (hγ : ContDiff ℝ ∞ γ) {t a : ℝ} (ha : 0 < a)
    (hlt : ∀ s ∈ Ioo (t - a) (t + a), ‖(γ s).1‖ < 1)
    (hd : ∀ s ∈ Ioo (t - a) (t + a), deriv γ s ≠ 0)
    (hinj : InjOn (fun s => closureMap (γ s)) (Icc (t - a) (t + a))) {B : Set (ℂ × ℝ)}
    (hB : IsCompact B) (hdisj : ∀ s ∈ Ioo (t - a) (t + a), ∀ y ∈ B, closureMap y ≠ closureMap (γ s))
    {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C = (fun s => closureMap (γ s)) '' Icc (t - a) (t + a) ∪ closureMap '' B) :
    IsLocalArc (𝓡 3) C (closureMap (γ t)) := by
  have hs : ContDiff ℝ ∞ fun s => closureMap (γ s) := contDiff_closureMap.comp hγ
  refine isLocalArc_of_union ha hs.continuous.continuousOn hs.contMDiff.contMDiffOn
    (fun s hs' h0 => ?_) hinj (hB.image contDiff_closureMap.continuous).isClosed ?_ hC
  · refine deriv_closureMap_comp_ne_zero (hγ.differentiable (by simp) s) (hlt s hs') (hd s hs') ?_
    rw [mfderiv_eq_fderiv] at h0
    rw [← fderiv_apply_one_eq_deriv, show fderiv ℝ (fun s => closureMap (γ s)) s = 0 from h0]
    rfl
  · rw [Set.disjoint_left]
    rintro _ ⟨s, hs', rfl⟩ ⟨y, hy, hys⟩
    exact hdisj s hs' y hy hys

/-- Only one point of a tangle is glued to an inner point of the cylinder. -/
theorem eq_of_closureMap_eq_inner {x y : ℂ × ℝ} (hx : x ∈ openCylinder) (hy : y ∈ T.carrier)
    (h : closureMap y = closureMap x) : y = x := by
  obtain ⟨h1, k, hk⟩ := (closureMap_eq_iff (norm_lt_of_mem_carrier hy)
    (mem_ball_zero_iff.1 hx.1)).1 h
  have h2 := (carrier_spec T hy).2.1
  have h3 := hx.2
  have hk0 : k = 0 := by
    have h4 : (-1 : ℝ) < k := by linarith [h2.1, h3.2]
    have h5 : (k : ℝ) < 1 := by linarith [h2.2, h3.1]
    have h6 : -1 < k := by exact_mod_cast h4
    have h7 : k < 1 := by exact_mod_cast h5
    omega
  exact Prod.ext h1 (by simpa [hk0] using hk)

/-- Inside an arc of the tangle the closure is a local arc. -/
theorem isLocalArc_arc (T : BalancedTangle n c) (i : Fin n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsLocalArc (𝓡 3) (closureMap '' T.carrier) (closureMap (T.arc i t)) := by
  obtain ⟨a, ha, hsub⟩ := (nhds_basis_Icc_pos t).mem_iff.1 (isOpen_Ioo.mem_nhds ht)
  set B : Set (ℂ × ℝ) := (⋃ l ∈ {l | l ≠ Sum.inl i}, curve T l '' curveDomain n c l) ∪
    T.arc i '' (Icc 0 1 \ Ioo (t - a) (t + a)) with hB
  have hBT : B ⊆ T.carrier := by
    rw [carrier_eq_iUnion_curve]
    refine union_subset (iUnion₂_subset fun l _ => subset_iUnion_of_subset l subset_rfl) ?_
    exact subset_iUnion_of_subset (.inl i) (image_mono sdiff_subset)
  have hmem : ∀ s ∈ Icc (t - a) (t + a), T.arc i s ∈ openCylinder := fun s hs =>
    T.arc_mem_openCylinder i s (hsub hs)
  have hcar : ∀ s ∈ Icc (t - a) (t + a), T.arc i s ∈ T.carrier := fun s hs =>
    Or.inl (mem_iUnion.2 ⟨i, s, Ioo_subset_Icc_self (hsub hs), rfl⟩)
  refine isLocalArc_of_curve (T.arc_contDiff i) ha
    (fun s hs => mem_ball_zero_iff.1 (hmem s (Ioo_subset_Icc_self hs)).1)
    (fun s hs => T.arc_deriv_ne_zero i s (Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hs))))
    (fun s hs s' hs' h => (T.arc_injective i i s (Ioo_subset_Icc_self (hsub hs)) s'
      (Ioo_subset_Icc_self (hsub hs')) (eq_of_closureMap_eq_inner (hmem s' hs') (hcar s hs) h)).2)
    (B := B) (((toFinite _).isCompact_biUnion fun l _ => isCompact_curve T l).union
      ((isCompact_Icc.diff isOpen_Ioo).image (T.arc_contDiff i).continuous))
    (fun s hs y hy h => ?_) ?_
  · obtain rfl := eq_of_closureMap_eq_inner (hmem s (Ioo_subset_Icc_self hs)) (hBT hy) h
    have hs1 := Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hs))
    rcases hy with hy | ⟨u, hu, he⟩
    · obtain ⟨l, hl, u, hu, he⟩ := mem_iUnion₂.1 hy
      rcases l with l | l
      · exact hl (by rw [(T.arc_injective l i u hu s hs1 he).1])
      · exact T.arc_ne_circle i l s hs1 u he.symm
    · exact hu.2 ((T.arc_injective i i u hu.1 s hs1 he).2 ▸ hs)
  · rw [← image_image closureMap (T.arc i), ← image_union]
    congr 1
    refine Subset.antisymm (fun x hx => ?_) (union_subset (image_subset_iff.2 hcar) hBT)
    rw [carrier_eq_iUnion_curve] at hx
    obtain ⟨l, u, hu, rfl⟩ := mem_iUnion.1 hx
    by_cases hl : l = Sum.inl i
    · subst hl
      by_cases hu' : u ∈ Ioo (t - a) (t + a)
      · exact Or.inl ⟨u, Ioo_subset_Icc_self hu', rfl⟩
      · exact Or.inr (Or.inr ⟨u, ⟨hu, hu'⟩, rfl⟩)
    · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨l, hl, mem_image_of_mem _ hu⟩))

/-- On a closed component of the tangle the closure is a local arc. -/
theorem isLocalArc_circle (T : BalancedTangle n c) (j : Fin c) (t : ℝ) :
    IsLocalArc (𝓡 3) (closureMap '' T.carrier) (closureMap (T.circle j t)) := by
  set B : Set (ℂ × ℝ) := (⋃ l ∈ {l | l ≠ Sum.inr j}, curve T l '' curveDomain n c l) ∪
    T.circle j '' Icc (t + 1 / 4) (t + 3 / 4) with hB
  have hcar : ∀ s, T.circle j s ∈ T.carrier := fun s => Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩)
  have hBT : B ⊆ T.carrier := by
    refine union_subset ?_ (image_subset_iff.2 fun s _ => hcar s)
    rw [carrier_eq_iUnion_curve]
    exact iUnion₂_subset fun l _ => subset_iUnion_of_subset l subset_rfl
  refine isLocalArc_of_curve (T.circle_contDiff j) (a := 1 / 4) (by norm_num)
    (fun s _ => mem_ball_zero_iff.1 (T.circle_mem_openCylinder j s).1)
    (fun s _ => T.circle_deriv_ne_zero j s) (fun s hs s' hs' h => ?_)
    (B := B) (((toFinite _).isCompact_biUnion fun l _ => isCompact_curve T l).union
      (isCompact_Icc.image (T.circle_contDiff j).continuous))
    (fun s hs y hy h => ?_) ?_
  · obtain ⟨-, k, hk⟩ := circle_eq_of_closureMap_eq T h
    obtain rfl : k = 0 := by
      have h1 : (-1 : ℝ) < k := by linarith [hs.1, hs'.2]
      have h2 : (k : ℝ) < 1 := by linarith [hs.2, hs'.1]
      have h3 : -1 < k := by exact_mod_cast h1
      have h4 : k < 1 := by exact_mod_cast h2
      omega
    simpa [sub_eq_zero] using hk
  · rcases hy with hy | ⟨u, hu, rfl⟩
    · obtain ⟨l, hl, u, hu, rfl⟩ := mem_iUnion₂.1 hy
      rcases l with l | l
      · have := eq_of_closureMap_eq_inner (T.circle_mem_openCylinder j s)
          (Or.inl (mem_iUnion.2 ⟨l, u, hu, rfl⟩)) h
        exact T.arc_ne_circle l j u hu s this
      · exact hl (by rw [(circle_eq_of_closureMap_eq T h).1])
    · obtain ⟨-, k, hk⟩ := circle_eq_of_closureMap_eq T h
      have h1 : (0 : ℝ) < k := by linarith [hs.2, hu.1]
      have h2 : (k : ℝ) < 1 := by linarith [hs.1, hu.2]
      have h3 : 0 < k := by exact_mod_cast h1
      have h4 : k < 1 := by exact_mod_cast h2
      omega
  · rw [← image_image closureMap (T.circle j), ← image_union]
    congr 1
    refine Subset.antisymm (fun x hx => ?_)
      (union_subset (image_subset_iff.2 fun s _ => hcar s) hBT)
    rw [carrier_eq_iUnion_curve] at hx
    obtain ⟨l, u, hu, rfl⟩ := mem_iUnion.1 hx
    by_cases hl : l = Sum.inr j
    · subst hl
      set v := u - ⌊u - (t - 1 / 4)⌋ with hv
      have hvu : T.circle j v = T.circle j u := by
        rw [hv, ← mul_one (⌊u - (t - 1 / 4)⌋ : ℝ)]
        exact (T.circle_periodic j).sub_int_mul_eq _
      have h1 := Int.floor_le (u - (t - 1 / 4))
      have h2 := Int.lt_floor_add_one (u - (t - 1 / 4))
      show T.circle j u ∈ _
      rw [← hvu]
      rcases le_total v (t + 1 / 4) with h3 | h3
      · exact Or.inl ⟨v, ⟨by linarith, h3⟩, rfl⟩
      · exact Or.inr (Or.inr ⟨v, ⟨h3, by linarith⟩, rfl⟩)
    · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨l, hl, mem_image_of_mem _ hu⟩))

/-- Near an end point at which it is vertical a tangle consists of a vertical segment. -/
theorem exists_column {i : Fin n} {b : Bool}
    (hV : ∀ᶠ s in 𝓝 (bif b then (1 : ℝ) else 0), (T.arc i s).1 = (endPoint T (i, b)).1) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), (∀ h ∈ Icc (0 : ℝ) 1, |h - (endPoint T (i, b)).2| ≤ a →
      ((endPoint T (i, b)).1, h) ∈ T.carrier) ∧ ∃ U : Set (ℂ × ℝ), IsOpen U ∧
        (∀ h : ℝ, |h - (endPoint T (i, b)).2| ≤ a → ((endPoint T (i, b)).1, h) ∈ U) ∧
          ∀ x ∈ T.carrier ∩ U, x.1 = (endPoint T (i, b)).1 := by
  obtain ⟨β, hβ, hβ01, he⟩ : ∃ β : ℝ, β = (bif b then 1 else 0) ∧ (β = 0 ∨ β = 1) ∧
      endPoint T (i, b) = T.arc i β := ⟨_, rfl, by cases b <;> simp, rfl⟩
  have hβI : β ∈ Icc (0 : ℝ) 1 := by rcases hβ01 with h | h <;> simp [h]
  have hε : (T.arc i β).2 = 0 ∨ (T.arc i β).2 = 1 := he ▸ (endPoint_mem T (i, b)).2
  rw [← hβ] at hV
  rw [he] at hV ⊢
  obtain ⟨δ, hδ, hδV⟩ := Metric.eventually_nhds_iff.1 hV
  obtain ⟨U, hU, hUT⟩ := exists_nhds_curve T (.inl i) (t₁ := β) hβI hδ
  -- a parameter inside the arc, near its end
  obtain ⟨s₁, hs₁, hs₁β⟩ : ∃ s₁ ∈ Ioo (0 : ℝ) 1, |s₁ - β| < δ := by
    have h1 := lt_min hδ one_pos
    have h2 := min_le_left δ 1
    have h3 := min_le_right δ 1
    rcases hβ01 with rfl | rfl
    · exact ⟨min δ 1 / 2, ⟨by linarith, by linarith⟩, by
        rw [sub_zero, abs_of_pos (by linarith)]; linarith⟩
    · exact ⟨1 - min δ 1 / 2, ⟨by linarith, by linarith⟩, by
        rw [abs_lt]; constructor <;> linarith⟩
  have hh₁ := (T.arc_mem_openCylinder i s₁ hs₁).2
  have hpos : 0 < |(T.arc i s₁).2 - (T.arc i β).2| := abs_pos.2 (sub_ne_zero.2 fun h => by
    rcases hε with h' | h' <;> rw [h, h'] at hh₁
    exacts [lt_irrefl _ hh₁.1, lt_irrefl _ hh₁.2])
  have hcol : ∀ᶠ h in 𝓝 (T.arc i β).2, ((T.arc i β).1, h) ∈ interior U :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU))
  obtain ⟨r, hr, hrU⟩ := Metric.eventually_nhds_iff.1 hcol
  refine (eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds hr).and
    (eventually_le_nhds hpos))).mono fun a ha => ⟨fun h hh hha => ?_, interior U, isOpen_interior,
      fun h hha => hrU (by rw [Real.dist_eq]; linarith [ha.1]), ?_⟩
  · obtain ⟨s, hs, hsh⟩ := intermediate_value_uIcc (a := β) (b := s₁)
      (continuous_snd.comp (T.arc_contDiff i).continuous).continuousOn (show h ∈ uIcc _ _ by
        have h1 := hha.trans ha.2
        simp only [comp_apply]
        rcases hε with h' | h' <;> rw [h'] at h1 ⊢
        · rw [sub_zero, sub_zero, abs_of_nonneg hh.1, abs_of_pos hh₁.1] at h1
          exact mem_uIcc.2 (Or.inl ⟨hh.1, h1⟩)
        · rw [abs_of_nonpos (by linarith [hh.2]), abs_of_neg (by linarith [hh₁.2])] at h1
          exact mem_uIcc.2 (Or.inr ⟨by linarith, hh.2⟩))
    have hs01 : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hβI (Ioo_subset_Icc_self hs₁) hs
    have hsβ : dist s β < δ := by
      rw [Real.dist_eq]
      exact (abs_sub_left_of_mem_uIcc hs).trans_lt hs₁β
    rw [← hδV hsβ, ← hsh]
    exact Or.inl (mem_iUnion.2 ⟨i, s, hs01, rfl⟩)
  · rintro x ⟨hx, hxU⟩
    rw [carrier_eq_iUnion_curve] at hx
    obtain ⟨l, u, hu, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨rfl, k, hk, hk0⟩ := hUT l u hu (interior_subset hxU)
    obtain rfl : k = 0 := by
      by_contra h
      exact absurd (hk0 h) (by simp)
    exact hδV (by simpa [Real.dist_eq] using hk)

/-- The points of a tangle are compact. -/
theorem isCompact_carrier (T : BalancedTangle n c) : IsCompact T.carrier := by
  rw [carrier_eq_iUnion_curve]
  exact isCompact_iUnion fun l => isCompact_curve T l

/-- Where vertical ends are glued the closure is a local arc. -/
theorem isLocalArc_end {i i' : Fin n} {b b' : Bool} {z : ℂ} (h₀ : endPoint T (i, b) = (z, 0))
    (h₁ : endPoint T (i', b') = (z, 1))
    (hV : ∀ i b, ∀ᶠ s in 𝓝 (bif b then (1 : ℝ) else 0), (T.arc i s).1 = (endPoint T (i, b)).1) :
    IsLocalArc (𝓡 3) (closureMap '' T.carrier) (closureMap (z, 0)) := by
  have hz : ‖z‖ < 1 := by
    have := (endPoint_mem T (i, b)).1
    rw [h₀] at this
    exact mem_ball_zero_iff.1 this
  obtain ⟨a, ⟨⟨hc₀, U₀, hU₀, hzU₀, hTU₀⟩, hc₁, U₁, hU₁, hzU₁, hTU₁⟩, ha, ha2⟩ :=
    (((exists_column (hV i b)).and (exists_column (hV i' b'))).and
      ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))).exists
  have ha : 0 < a := ha
  rw [h₀] at hc₀ hzU₀ hTU₀
  rw [h₁] at hc₁ hzU₁ hTU₁
  simp only [sub_zero] at hc₀ hzU₀ hc₁ hzU₁
  set V : Set (ℂ × ℝ) := U₀ ∩ {x | x.2 < a} ∪ U₁ ∩ {x | 1 - a < x.2} with hVdef
  have hVo : IsOpen V := (hU₀.inter (isOpen_lt continuous_snd continuous_const)).union
    (hU₁.inter (isOpen_lt continuous_const continuous_snd))
  have hwhole : ∀ {x y : ℝ} {k : ℤ}, x = y + k → |x - y| < 1 → x = y := fun {x y k} hk hlt => by
    have h1 : |(k : ℝ)| < 1 := by rwa [hk, add_sub_cancel_left] at hlt
    have h2 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    simpa [h2] using hk
  refine isLocalArc_of_curve (γ := fun s => (z, s)) (t := 0) (a := a)
    (contDiff_const.prodMk contDiff_id) ha (fun _ _ => hz) (fun s _ h => ?_)
    (fun s hs s' hs' h => ?_) (B := T.carrier \ V) ((isCompact_carrier T).diff hVo)
    (fun s hs y hy h => ?_) ?_
  · have h1 := ((hasDerivAt_const s z).prodMk (hasDerivAt_id s)).deriv
    rw [show deriv (fun s => (z, s)) s = _ from h1] at h
    exact one_ne_zero (congrArg Prod.snd h)
  · obtain ⟨-, k, hk⟩ := (closureMap_eq_iff (p := (z, s)) (q := (z, s')) hz hz).1 h
    refine hwhole hk ?_
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  · obtain ⟨hy1, k, hk⟩ := (closureMap_eq_iff (q := (z, s)) (norm_lt_of_mem_carrier hy.1) hz).1 h
    have hk : y.2 = s + k := hk
    have hy1 : y.1 = z := hy1
    obtain ⟨hs1, hs2⟩ := hs
    have hy2 := (carrier_spec T hy.1).2.1
    have hk1 : (-1 : ℝ) < k := by linarith [hy2.1]
    have hk2 : (k : ℝ) < 2 := by linarith [hy2.2]
    have hk3 : -1 < k := by exact_mod_cast hk1
    have hk4 : k < 2 := by exact_mod_cast hk2
    refine hy.2 ?_
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · left
      have h3 : y = (z, s) := Prod.ext hy1 (by simpa using hk)
      rw [h3]
      exact ⟨hzU₀ s (abs_le.2 ⟨by linarith, by linarith⟩), by show s < a; linarith⟩
    · right
      have h3 : y = (z, s + 1) := Prod.ext hy1 (by simpa using hk)
      rw [h3]
      exact ⟨hzU₁ (s + 1) (abs_le.2 ⟨by linarith, by linarith⟩), by
        show 1 - a < s + 1; linarith⟩
  · rw [zero_sub, zero_add]
    refine Subset.antisymm ?_ (union_subset ?_ (image_mono sdiff_subset))
    · rintro _ ⟨x, hx, rfl⟩
      have hx2 := (carrier_spec T hx).2.1
      by_cases hxV : x ∈ V
      · left
        rcases hxV with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨x.2, ⟨by linarith [hx2.1], le_of_lt h2⟩, ?_⟩
          rw [← show x.1 = z from hTU₀ x ⟨hx, h1⟩]
        · have h2 : 1 - a < x.2 := h2
          refine ⟨x.2 - 1, ⟨by linarith, by linarith [hx2.2]⟩, ?_⟩
          show closureMap (z, x.2 - 1) = _
          rw [← show x.1 = z from hTU₁ x ⟨hx, h1⟩, ← closureMap_add_int (x.1, x.2 - 1) 1]
          simp
      · exact Or.inr ⟨x, ⟨hx, hxV⟩, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      rcases le_total 0 s with h | h
      · exact ⟨(z, s), hc₀ s ⟨h, by linarith [hs.2]⟩ (by rw [abs_of_nonneg h]; exact hs.2), rfl⟩
      · refine ⟨(z, s + 1), hc₁ (s + 1) ⟨by linarith [hs.1], by linarith⟩ ?_, ?_⟩
        · rw [add_sub_cancel_right, abs_of_nonpos h]
          linarith [hs.1]
        · have := closureMap_add_int (z, s) 1
          simpa using this

/-- **A tangle with matched vertical ends closes up to a link.** -/
theorem exists_link_of_vertical_ends (hP : T.HasMatchedEnds)
    (hV : ∀ i b, ∀ᶠ s in 𝓝 (bif b then (1 : ℝ) else 0), (T.arc i s).1 = (endPoint T (i, b)).1) :
    ∃ (m : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      L.carrier = closureMap '' T.carrier := by
  refine FurtherTheory.ColouredRelExists.exists_link_of_isLocalArc
    ((isCompact_carrier T).image contDiff_closureMap.continuous) ?_
  have hend : ∀ z : ℂ, (z, (0 : ℝ)) ∈ T.carrier →
      IsLocalArc (𝓡 3) (closureMap '' T.carrier) (closureMap (z, 0)) := fun z hz => by
    obtain ⟨⟨i, b⟩, h₀⟩ := (mem_carrier_iff_endPoint T (Or.inl rfl)).1 hz
    obtain ⟨⟨i', b'⟩, h₁⟩ := (mem_carrier_iff_endPoint T (Or.inr rfl)).1 ((hP z).1 hz)
    exact isLocalArc_end h₀ h₁ hV
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨-, -, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩ | ⟨-, -, -, -, h | h⟩⟩ := carrier_spec T hx
  · exact isLocalArc_arc T i ht
  · exact isLocalArc_circle T j t
  · obtain ⟨z, h'⟩ := x
    obtain rfl : h' = 0 := h
    exact hend z hx
  · obtain ⟨z, h'⟩ := x
    obtain rfl : h' = 1 := h
    have := closureMap_add_int (z, 0) 1
    simp only [zero_add, Int.cast_one] at this
    rw [this]
    exact hend z ((hP z).2 hx)

end FurtherTheorems.BraidDetection

end
