/-
Domains bounded by circles: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Surface.CircleDomain
import Canon.Lemmas.Topology.FiniteClosedPieces
import Canon.Published2.CircleDomain.Basic

/-!
# Circle domains

A `Surface.CircleDomain n` is a system of `n` circles of the plane, each with a preferred side that
contains the other circles.  It bounds the open domain `inner` of the points on the preferred sides
of all the circles, and `carrier` is the closure of `inner`.  The official
`Published2.CircleDomain.IsCircleDomain` is about subsets of the Riemann sphere and allows lines as
circles and single points as boundary components.

## Main results

* `Published2.Links.CircleDomain.isCircleDomain_inner`: the open domain is an official circle
  domain.
* `Published2.Links.CircleDomain.exists_inner_eq_iff`: the open domains bounded by `n` circles are
  the official circle domains whose boundary in the plane consists of `n` disjoint circles.
* `Published2.Links.CircleDomain.closure_inner`: the closed domain is the closure of the open one.
-/

open Set Metric Topology

namespace Published2.Links.CircleDomain

open Published2.CircleDomain

/-- A round open annulus is connected. -/
theorem isPreconnected_annulus (c : ℂ) {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {z : ℂ | a < ‖z - c‖ ∧ ‖z - c‖ < b} := by
  have h : {z : ℂ | a < ‖z - c‖ ∧ ‖z - c‖ < b} =
      (fun p : ℝ × ℂ => c + p.1 • p.2) '' Ioo a b ×ˢ sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨h₁, h₂⟩
      have hz : ‖z - c‖ ≠ 0 := (ha.trans_lt h₁).ne'
      refine ⟨(‖z - c‖, ‖z - c‖⁻¹ • (z - c)), ⟨⟨h₁, h₂⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz]
      · simp only [smul_inv_smul₀ hz, add_sub_cancel]
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have : ‖c + t • u - c‖ = t := by
        rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
          Real.norm_of_nonneg (ha.trans ht.1.le)]
      exact ⟨this.symm ▸ ht.1, this.symm ▸ ht.2⟩
  rw [h]
  exact (isPreconnected_Ioo.prod
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _)).image _ (by fun_prop)

/-- A circle in a connected open subset of the plane cuts it into an inner and an outer part which
are connected. -/
theorem isPreconnected_inter_side {V : Set ℂ} (hV : IsOpen V) (hc : IsPreconnected V) {c : ℂ}
    {r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1) (hS : sphere c r ⊆ V) :
    IsPreconnected (V ∩ {z | 0 < s * (r ^ 2 - ‖z - c‖ ^ 2)}) := by
  set G : Set ℂ := {z | 0 < s * (r ^ 2 - ‖z - c‖ ^ 2)} with hG
  have hGo : IsOpen G := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_sphere c r).exists_thickening_subset_open hV hS
  set N : Set ℂ := {z | r - min δ r < ‖z - c‖ ∧ ‖z - c‖ < r + min δ r} with hN
  have hε : 0 < min δ r := lt_min hδ hr
  have hNo : IsOpen N :=
    (isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt (by fun_prop) continuous_const)
  have hNV : N ⊆ V := fun z hz => hδV <| mem_thickening_iff.2 <| by
    have h0 : 0 < ‖z - c‖ := (sub_nonneg.2 (min_le_right δ r)).trans_lt hz.1
    refine ⟨c + (r / ‖z - c‖) • (z - c), ?_, ?_⟩
    · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
    · have : z - (c + (r / ‖z - c‖) • (z - c)) = (1 - r / ‖z - c‖) • (z - c) := by
        rw [sub_smul, one_smul]; abel
      rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, ← abs_of_pos h0, ← abs_mul,
        abs_of_pos h0, sub_mul, one_mul, div_mul_cancel₀ _ h0.ne', abs_sub_lt_iff]
      constructor <;> linarith [hz.1, hz.2, min_le_left δ r]
  have hA : IsPreconnected (N ∩ G) := by
    rcases hs with rfl | rfl
    · convert isPreconnected_annulus c (a := r - min δ r) (b := r) (by simp) using 1
      ext z
      have h0 := norm_nonneg (z - c)
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁.1, by simp only [hG, mem_ofPred_eq, one_mul, sub_pos] at h₂; nlinarith⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨h₁, h₂.trans (lt_add_of_pos_right r hε)⟩, by
          simp only [hG, mem_ofPred_eq, one_mul, sub_pos]; gcongr⟩
    · convert isPreconnected_annulus c (a := r) (b := r + min δ r) hr.le using 1
      ext z
      have h0 := norm_nonneg (z - c)
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨by simp only [hG, mem_ofPred_eq] at h₂; nlinarith, h₁.2⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨(sub_lt_self r hε).trans h₁, h₂⟩, by
          simp only [hG, mem_ofPred_eq]; nlinarith⟩
  have hAV : N ∩ G ⊆ V ∩ G := inter_subset_inter_left _ hNV
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → V ∩ G ⊆ u ∪ v → V ∩ G ∩ (u ∩ v) = ∅ →
      N ∩ G ⊆ u → V ∩ G ⊆ u ∨ V ∩ G ⊆ v := fun u v hu hv huv hd hAu => by
    have hcov : V ⊆ (u ∩ G ∪ N ∪ {z | s * (r ^ 2 - ‖z - c‖ ^ 2) < 0}) ∪ v ∩ G := fun z hz => by
      rcases lt_trichotomy (s * (r ^ 2 - ‖z - c‖ ^ 2)) 0 with h | h | h
      · exact Or.inl (Or.inr h)
      · refine Or.inl (Or.inl (Or.inr ?_))
        have : ‖z - c‖ = r := by
          have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
          have := (mul_eq_zero.1 h).resolve_left hs0
          nlinarith [norm_nonneg (z - c)]
        exact ⟨by linarith, by linarith⟩
      · exact (huv ⟨hz, h⟩).imp (fun hu => Or.inl (Or.inl ⟨hu, h⟩)) fun hv => ⟨hv, h⟩
    have hdis : V ∩ ((u ∩ G ∪ N ∪ {z | s * (r ^ 2 - ‖z - c‖ ^ 2) < 0}) ∩ (v ∩ G)) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun z ⟨hz, h, hv, hzG⟩ => ?_
      have hno : z ∉ u := fun hu => eq_empty_iff_forall_notMem.1 hd z ⟨⟨hz, hzG⟩, hu, hv⟩
      rcases h with (h | h) | h
      · exact hno h.1
      · exact hno (hAu ⟨h, hzG⟩)
      · exact lt_asymm (b := (0 : ℝ)) h hzG
    refine (isPreconnected_iff_subset_of_disjoint.1 hc _ _ (((hu.inter hGo).union hNo).union
      (isOpen_lt (by fun_prop) continuous_const)) (hv.inter hGo) hcov hdis).imp ?_ ?_
    · rintro h z ⟨hz, hzG⟩
      rcases h hz with (h | h) | h
      · exact h.1
      · exact hAu ⟨h, hzG⟩
      · exact (lt_asymm (b := (0 : ℝ)) h hzG).elim
    · exact fun h z hz => (h hz.1).1
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hd
  rcases isPreconnected_iff_subset_of_disjoint.1 hA u v hu hv (hAV.trans huv)
    (subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ hAV)) with h | h
  · exact key u v hu hv huv hd h
  · exact (key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) h).symm

variable {n : ℕ} (P : Surface.CircleDomain n)

/-- The closed domain bounded by a system of circles is the closure of the open one. -/
theorem closure_inner : closure P.inner = P.carrier := by
  refine (closure_minimal P.inner_subset_carrier P.isClosed_carrier).antisymm fun z hz => ?_
  by_cases hzi : z ∈ P.inner
  · exact subset_closure hzi
  obtain ⟨k, hk⟩ := P.mem_sdiff_inner.1 ⟨hz, hzi⟩
  rw [mem_sphere, dist_eq_norm] at hk
  have hr := P.radius_pos k
  -- the points of the radius through `z` on the preferred side
  let γ : ℝ → ℂ := fun t => P.centre k + (1 - P.side k * t) • (z - P.centre k)
  have hγ : Continuous γ := by fun_prop
  have h0 : γ 0 = z := by simp [γ]
  have hlim : Filter.Tendsto γ (𝓝[>] 0) (𝓝 z) :=
    h0 ▸ (hγ.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have hother : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j ≠ k, 0 < P.defining j (γ t) := by
    refine (Filter.eventually_all.2 fun j => ?_).filter_mono le_rfl
    by_cases hj : j = k
    · exact .of_forall fun t h => absurd hj h
    · filter_upwards [hlim.eventually ((P.continuous_defining j).continuousAt.eventually
        (lt_mem_nhds (P.defining_pos_of_ne (Ne.symm hj) hk)))] with t ht _ using ht
  filter_upwards [hother, Ioo_mem_nhdsGT (zero_lt_two' ℝ)] with t ht ht' j
  by_cases hj : j = k
  · subst hj
    have : ‖γ t - P.centre j‖ ^ 2 = (1 - P.side j * t) ^ 2 * P.radius j ^ 2 := by
      simp only [γ]
      rw [add_sub_cancel_left, norm_smul, hk, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [Surface.CircleDomain.defining, this]
    have h2 : 0 < P.radius j ^ 2 * t := by have := ht'.1; positivity
    rcases P.side_eq j with h | h <;> rw [h]
    · nlinarith [mul_pos h2 (sub_pos.2 ht'.2)]
    · nlinarith [mul_pos h2 ht'.1]
  · exact ht j hj

/-- The boundary of the open domain in the plane consists of the circles. -/
theorem frontier_inner : frontier P.inner = ⋃ k, sphere (P.centre k) (P.radius k) := by
  ext z
  rw [frontier, closure_inner, P.isOpen_inner.interior_eq, P.mem_sdiff_inner, mem_iUnion]

/-- The open domain bounded by a system of circles is connected. -/
theorem isConnected_inner : IsConnected P.inner := by
  have key : ∀ s : Finset (Fin n), IsOpen {z | ∀ k ∈ s, 0 < P.defining k z} ∧
      IsPreconnected {z | ∀ k ∈ s, 0 < P.defining k z} := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using isPreconnected_univ
    | insert k s hk ih =>
      have h : {z | ∀ j ∈ insert k s, 0 < P.defining j z} =
          {z | ∀ j ∈ s, 0 < P.defining j z} ∩
            {z | 0 < P.side k * (P.radius k ^ 2 - ‖z - P.centre k‖ ^ 2)} := by
        ext z
        simp only [Finset.forall_mem_insert, mem_inter_iff, mem_ofPred_eq, and_comm]
        rfl
      rw [h]
      refine ⟨ih.1.inter (isOpen_lt continuous_const (P.continuous_defining k)),
        isPreconnected_inter_side ih.1 ih.2 (P.radius_pos k) (P.side_eq k) fun z hz j hj => ?_⟩
      rw [mem_sphere, dist_eq_norm] at hz
      exact P.defining_pos_of_ne (fun e : k = j => hk (e ▸ hj)) hz
  refine ⟨?_, by simpa [Surface.CircleDomain.inner] using (key Finset.univ).2⟩
  rw [← closure_nonempty_iff, closure_inner]
  rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨k⟩⟩
  · exact ⟨0, fun k => isEmptyElim k⟩
  · exact (NormedSpace.sphere_nonempty.2 (P.radius_pos k).le).mono (P.sphere_subset_carrier k)

/-- The circles of a system are disjoint. -/
theorem disjoint_sphere {j k : Fin n} (h : j ≠ k) :
    Disjoint (sphere (P.centre j) (P.radius j)) (sphere (P.centre k) (P.radius k)) :=
  disjoint_left.2 fun z hj hk => by
    rw [mem_sphere, dist_eq_norm] at hj hk
    exact (P.defining_pos_of_ne h hj).ne' (P.defining_eq_zero_iff.2 hk)

/-- **The open domain bounded by a system of circles is a circle domain** of the Riemann sphere. -/
theorem isCircleDomain_inner : IsCircleDomain ((↑) '' P.inner) := by
  set U : Set (OnePoint ℂ) := (↑) '' P.inner with hU
  have hpre : ((↑) : ℂ → OnePoint ℂ) ⁻¹' frontier U = ⋃ k, sphere (P.centre k) (P.radius k) := by
    rw [OnePoint.isOpenMap_coe.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe, hU,
      preimage_image_eq _ OnePoint.coe_injective, frontier_inner]
  let F : Set (Set (OnePoint ℂ)) := range (fun k => (↑) '' sphere (P.centre k) (P.radius k)) ∪
    {A | A = {OnePoint.infty} ∧ OnePoint.infty ∈ frontier U}
  have hF : frontier U = ⋃₀ F := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      refine ⟨fun h => ⟨_, Or.inr ⟨rfl, h⟩, rfl⟩, ?_⟩
      rintro ⟨A, ⟨k, rfl⟩ | ⟨-, h⟩, hA⟩
      · exact absurd hA (OnePoint.infty_notMem_image_coe)
      · exact h
    | coe z =>
      rw [← mem_preimage, hpre, mem_iUnion]
      refine ⟨fun ⟨k, hk⟩ => ⟨_, Or.inl ⟨k, rfl⟩, mem_image_of_mem _ hk⟩, ?_⟩
      rintro ⟨A, ⟨k, rfl⟩ | ⟨rfl, -⟩, hA⟩
      · exact ⟨k, OnePoint.coe_injective.mem_set_image.1 hA⟩
      · exact absurd hA (OnePoint.coe_ne_infty z)
  have hcomp : ∀ A ∈ F, ∀ x ∈ A, connectedComponentIn (frontier U) x = A := fun A hA x hx => by
    rw [hF]
    refine Set.Finite.connectedComponentIn_sUnion ?_ ?_ ?_ ?_ hA hx
    · exact (finite_range _).union ((finite_singleton {OnePoint.infty}).subset fun A hA => hA.1)
    · rintro A (⟨k, rfl⟩ | ⟨rfl, -⟩)
      · exact OnePoint.isClosed_image_coe.2 ⟨isClosed_sphere, isCompact_sphere _ _⟩
      · exact isClosed_singleton
    · rintro A (⟨k, rfl⟩ | ⟨rfl, -⟩)
      · exact (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _).image _
          OnePoint.continuous_coe.continuousOn
      · exact isPreconnected_singleton
    · rintro A (⟨j, rfl⟩ | ⟨rfl, -⟩) B (⟨k, rfl⟩ | ⟨rfl, -⟩) hAB
      · exact (disjoint_image_iff OnePoint.coe_injective).2
          (disjoint_sphere P fun e => hAB (by rw [e]))
      · exact disjoint_singleton_right.2 OnePoint.infty_notMem_image_coe
      · exact disjoint_singleton_left.2 OnePoint.infty_notMem_image_coe
      · exact absurd rfl hAB
  refine ⟨OnePoint.isOpen_image_coe.2 P.isOpen_inner,
    (isConnected_inner P).image _ OnePoint.continuous_coe.continuousOn, fun x hx => ?_⟩
  obtain ⟨A, hA, hxA⟩ := hF.subset hx
  rw [hcomp A hA x hxA]
  rcases hA with ⟨k, rfl⟩ | ⟨rfl, -⟩
  · exact Or.inl (Or.inl ⟨_, _, P.radius_pos k, rfl⟩)
  · exact Or.inr (congrArg _ (mem_singleton_iff.1 hxA).symm)

/-- **The circle domains agree.**  A subset of the plane is the open domain bounded by a system of
`n` circles if and only if it is a circle domain of the Riemann sphere and its boundary in the plane
consists of `n` disjoint circles. -/
theorem exists_inner_eq_iff {V : Set ℂ} : (∃ P : Surface.CircleDomain n, P.inner = V) ↔
    IsCircleDomain ((↑) '' V) ∧ ∃ (c : Fin n → ℂ) (r : Fin n → ℝ), (∀ k, 0 < r k) ∧
      Pairwise (fun j k => Disjoint (sphere (c j) (r j)) (sphere (c k) (r k))) ∧
        frontier V = ⋃ k, sphere (c k) (r k) := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨isCircleDomain_inner P, P.centre, P.radius, P.radius_pos,
      fun j k h => disjoint_sphere P h, frontier_inner P⟩
  · rintro ⟨⟨hV, hVc, -⟩, c, r, hr, hd, hf⟩
    rw [OnePoint.isOpen_image_coe] at hV
    have hVc' : IsConnected V := ⟨hVc.nonempty.of_image,
      (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 hVc.2⟩
    have hmem : ∀ k z, r k ^ 2 - ‖z - c k‖ ^ 2 = 0 ↔ z ∈ sphere (c k) (r k) := fun k z => by
      rw [mem_sphere, dist_eq_norm, sub_eq_zero, sq_eq_sq₀ (hr k).le (norm_nonneg _), eq_comm]
    have hnot : ∀ k, ∀ z ∈ V, r k ^ 2 - ‖z - c k‖ ^ 2 ≠ 0 := fun k z hz h =>
      disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hV)
        (hf ▸ mem_iUnion.2 ⟨k, (hmem k z).1 h⟩) hz
    -- the side of each circle on which the domain lies
    have hside : ∀ k, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ V, 0 < s * (r k ^ 2 - ‖z - c k‖ ^ 2) :=
      fun k => by
        have hcont : Continuous fun z => r k ^ 2 - ‖z - c k‖ ^ 2 := by fun_prop
        rcases hVc'.2.subset_or_subset (isOpen_lt continuous_const hcont)
          (isOpen_lt hcont continuous_const)
          (disjoint_left.2 fun z h₁ h₂ => lt_asymm (α := ℝ) h₁ h₂)
          (fun z hz => (lt_or_gt_of_ne (hnot k z hz)).symm) with h | h
        · exact ⟨1, Or.inl rfl, fun z hz => (one_mul (r k ^ 2 - ‖z - c k‖ ^ 2)).symm ▸ h hz⟩
        · exact ⟨-1, Or.inr rfl, fun z hz => by
            rw [neg_one_mul, neg_pos]; exact h hz⟩
    choose s hs hsV using hside
    let P : Surface.CircleDomain n := ⟨c, r, s, hr, hs, fun k j hkj z hz => by
      have hz' : z ∈ sphere (c k) (r k) := mem_sphere_iff_norm.2 hz
      have hcl : V ⊆ {z | 0 ≤ s j * (r j ^ 2 - ‖z - c j‖ ^ 2)} := fun z hz => (hsV j z hz).le
      refine lt_of_le_of_ne (closure_minimal hcl (isClosed_le continuous_const (by fun_prop))
        (frontier_subset_closure (hf ▸ mem_iUnion.2 ⟨k, hz'⟩))) fun h => ?_
      have hs0 : s j ≠ 0 := by rcases hs j with h | h <;> simp [h]
      exact disjoint_left.1 (hd hkj) hz' ((hmem j z).1 ((mul_eq_zero.1 h.symm).resolve_left hs0))⟩
    have hVP : V ⊆ P.inner := fun z hz k => hsV k z hz
    refine ⟨P, Subset.antisymm ?_ hVP⟩
    refine (isConnected_inner P).2.subset_of_closure_inter_subset hV
      (hVc'.nonempty.mono fun z hz => ⟨hVP hz, hz⟩) fun z hz => by_contra fun hzV => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hf.subset ⟨hz.1, fun h => hzV (interior_subset h)⟩)
    exact (hz.2 k).ne' (P.defining_eq_zero_iff.2 (mem_sphere_iff_norm.1 hk))

end Published2.Links.CircleDomain
