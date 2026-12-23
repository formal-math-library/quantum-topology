/-
Points of polytopes as means of the centres of chains of faces.
-/
import Canon.Lemmas.Links3.Convex.PolytopeFaces
import Canon.Published3.Convex.FaceChain

/-!
# Chains of faces

Every point of a polytope is a mean of the centres of a chain of faces, in one way only.

## Main results

* `Published3.Polytope.exists_chain`: the mean exists.
* `Published3.Polytope.chain_unique`: it is unique, also in a complex of polytopes.
-/

open Set

namespace Published3.Polytope

/-- A finite chain has a greatest member. -/
theorem exists_top {E κ : Type*} {K : κ → Set E} {C : Finset κ} (hC : C.Nonempty)
    (hchain : ∀ a ∈ C, ∀ b ∈ C, K a ⊆ K b ∨ K b ⊆ K a) : ∃ a ∈ C, ∀ b ∈ C, K b ⊆ K a := by
  classical
  obtain ⟨_, hm, hmax⟩ := (C.image K).exists_maximal (hC.image K)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hm
  exact ⟨a, ha, fun b hb => (hchain a ha b hb).elim (hmax (Finset.mem_image_of_mem K hb)) id⟩

/-- A weighted sum after one weight has been made smaller. -/
theorem sum_update {κ M : Type*} [DecidableEq κ] [AddCommGroup M] [Module ℝ M] {C : Finset κ}
    {a : κ} (ha : a ∈ C) (w : κ → ℝ) (r : ℝ) (f : κ → M) :
    ∑ b ∈ C, Function.update w a (w a - r) b • f b = ∑ b ∈ C, w b • f b - r • f a := by
  rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase C (fun b => w b • f b) ha,
    Function.update_self, sub_smul, Finset.sum_congr rfl fun b hb => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]]
  abel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset E} {F : Set E}

/-- The centre of a polytope is the mean of vertices of which it is the convex hull. -/
theorem exists_vertices (hs : s.Nonempty) : ∃ V : Finset E, V.Nonempty ∧
    convexHull ℝ (V : Set E) = convexHull ℝ (s : Set E) ∧
      polytopeCentre (convexHull ℝ (s : Set E)) = ∑ v ∈ V, (V.card : ℝ)⁻¹ • v := by
  have hfin : ((convexHull ℝ (s : Set E)).extremePoints ℝ).Finite :=
    s.finite_toSet.subset extremePoints_convexHull_subset
  have hK := s.finite_toSet.isCompact_convexHull ℝ
  refine ⟨hfin.toFinset, hfin.toFinset_nonempty.2
    (hK.extremePoints_nonempty (convexHull_nonempty_iff.2 hs)), ?_, ?_⟩
  · rw [hfin.coe_toFinset, ← (hfin.isClosed_convexHull ℝ).closure_eq]
    exact closure_convexHull_extremePoints hK (convex_convexHull ℝ _)
  · rw [polytopeCentre, finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.smul_sum,
      ncard_eq_toFinset_card _ hfin]

/-- The centre of a polytope lies in it. -/
theorem centre_mem (hs : s.Nonempty) :
    polytopeCentre (convexHull ℝ (s : Set E)) ∈ convexHull ℝ (s : Set E) := by
  obtain ⟨V, hV, h, hc⟩ := exists_vertices hs
  rw [hc, ← h]
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by simp [hV.ne_empty])])
    fun v hv => subset_convexHull ℝ _ hv

/-- The centre of a polytope lies in no smaller face. -/
theorem eq_of_centre_mem (hs : s.Nonempty) (hF : IsExposed ℝ (convexHull ℝ (s : Set E)) F)
    (h : polytopeCentre (convexHull ℝ (s : Set E)) ∈ F) : F = convexHull ℝ (s : Set E) := by
  obtain ⟨V, hV, hVs, hc⟩ := exists_vertices hs
  refine hF.subset.antisymm ?_
  rw [hc] at h
  rw [← hVs] at hF ⊢
  have hcard : (V.card : ℝ) ≠ 0 := by simp [hV.ne_empty]
  exact convexHull_min (fun v hv => mem_of_sum_mem hF (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard])
    (fun v hv => subset_convexHull ℝ _ hv) h hv (inv_ne_zero hcard))
    (hF.convex (convex_convexHull ℝ _))

/-- **Existence.**  Every point of a polytope is a mean of the centres of a chain of faces. -/
theorem exists_chain [FiniteDimensional ℝ E] (s : Finset E) (hs : s.Nonempty) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ (C : Finset (Set E)) (w : Set E → ℝ), (∀ F ∈ C, F.Nonempty) ∧
      (∀ F ∈ C, IsExposed ℝ (convexHull ℝ (s : Set E)) F) ∧ IsChain (· ⊆ ·) (C : Set (Set E)) ∧
      (∀ F ∈ C, 0 ≤ w F) ∧ ∑ F ∈ C, w F = 1 ∧ ∑ F ∈ C, w F • polytopeCentre F = x := by
  classical
  induction s using Finset.strongInduction generalizing x with | H s ih => ?_
  set P := convexHull ℝ (s : Set E) with hP
  -- a smaller face with the point
  have hface : ∀ G, IsExposed ℝ P G → G ≠ P → ∀ y ∈ G, ∃ (C : Finset (Set E)) (w : Set E → ℝ),
      (∀ F ∈ C, F.Nonempty) ∧ (∀ F ∈ C, IsExposed ℝ G F) ∧ IsChain (· ⊆ ·) (C : Set (Set E)) ∧
      (∀ F ∈ C, 0 ≤ w F) ∧ ∑ F ∈ C, w F = 1 ∧ ∑ F ∈ C, w F • polytopeCentre F = y := by
    intro G hG hne y hy
    have hGs : G = convexHull ℝ (s.filter (· ∈ G) : Set E) := by
      rw [Finset.coe_filter]
      exact eq_convexHull_inter hG
    have hlt : s.filter (· ∈ G) ⊂ s := (Finset.filter_subset _ _).ssubset_of_ne fun h => hne (by
      rw [hGs, h])
    have hnon : (s.filter (· ∈ G)).Nonempty := by
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), ← hGs]
      exact ⟨y, hy⟩
    have := ih _ hlt hnon (x := y) (hGs ▸ hy)
    rwa [← hGs] at this
  by_cases hsmall : ∃ G, IsExposed ℝ P G ∧ x ∈ G ∧ G ≠ P
  · obtain ⟨G, hG, hxG, hne⟩ := hsmall
    obtain ⟨C, w, h1, h2, h⟩ := hface G hG hne x hxG
    exact ⟨C, w, h1, fun F hF => isExposed_trans hG (h2 F hF), h⟩
  push Not at hsmall
  set c := polytopeCentre P
  have hcP : c ∈ P := centre_mem hs
  rcases eq_or_ne x c with rfl | hxc
  · exact ⟨{P}, fun _ => 1, by simpa using ⟨_, hx⟩, by simpa using IsExposed.refl P,
      by simp, by simp, by simp, by simp [c]⟩
  -- the last point of the ray from the centre through `x`
  obtain ⟨t, ⟨ht0, ht⟩, htmax⟩ : ∃ t, IsGreatest {t : ℝ | 0 ≤ t ∧ x + t • (x - c) ∈ P} t := by
    have hK : IsCompact P := s.finite_toSet.isCompact_convexHull ℝ
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
    refine IsCompact.exists_isGreatest ?_ ⟨0, le_rfl, by simpa⟩
    refine (isCompact_Icc (a := 0) (b := (R + R) / ‖x - c‖)).of_isClosed_subset
      (isClosed_Ici.inter (hK.isClosed.preimage (by fun_prop))) fun t ht => ⟨ht.1, ?_⟩
    rw [le_div_iff₀ hpos, ← abs_of_nonneg ht.1, ← Real.norm_eq_abs, ← norm_smul]
    calc ‖t • (x - c)‖ = ‖(x + t • (x - c)) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hR _ ht.2) (hR _ hx))
  set y := x + t • (x - c) with hy
  obtain ⟨G, hG, hyG, hne⟩ : ∃ G, IsExposed ℝ P G ∧ y ∈ G ∧ G ≠ P := by
    by_contra! h
    obtain ⟨ε, hε, hb⟩ := exists_beyond (y := c) ht fun F hF hyF => h F hF hyF ▸ hcP
    have : t + ε * (1 + t) ≤ t := htmax ⟨by positivity, by
      convert hb using 1
      rw [hy]
      module⟩
    nlinarith
  obtain ⟨C, w, h1, h2, hchain, hw, hw1, hwy⟩ := hface G hG hne y hyG
  have hPC : P ∉ C := fun h => hne (hG.subset.antisymm (h2 P h).subset)
  have ht1 : (0 : ℝ) < 1 + t := by positivity
  obtain ⟨w', hP', hC'⟩ : ∃ w' : Set E → ℝ, w' P = (1 + t)⁻¹ * t ∧
      ∀ F ∈ C, w' F = (1 + t)⁻¹ * w F :=
    ⟨fun F => if F = P then (1 + t)⁻¹ * t else (1 + t)⁻¹ * w F, if_pos rfl,
      fun F hF => if_neg (ne_of_mem_of_not_mem hF hPC)⟩
  refine ⟨insert P C, w', (Finset.forall_mem_insert _ _ _).2 ⟨⟨x, hx⟩, h1⟩,
    (Finset.forall_mem_insert _ _ _).2 ⟨IsExposed.refl P, fun F hF => isExposed_trans hG (h2 F hF)⟩,
    ?_, (Finset.forall_mem_insert _ _ _).2 ⟨?_, fun F hF => ?_⟩, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact hchain.insert fun F hF _ => Or.inr ((h2 F hF).subset.trans hG.subset)
  · rw [hP']
    positivity
  · rw [hC' F hF]
    exact mul_nonneg (by positivity) (hw F hF)
  · rw [Finset.sum_insert hPC, hP', Finset.sum_congr rfl hC', ← Finset.mul_sum, hw1]
    field_simp
    ring
  · rw [Finset.sum_insert hPC, hP', Finset.sum_congr rfl fun F hF => by rw [hC' F hF, mul_smul],
      ← Finset.smul_sum, hwy, hy]
    match_scalars <;> field_simp
    ring

section Unique

variable {κ : Type*} {K : κ → Set E} (hpoly : ∀ a, ∃ s : Finset E, s.Nonempty ∧
  K a = convexHull ℝ (s : Set E))

include hpoly

/-- The mean of centres with given weights lies in the greatest polytope. -/
theorem mean_mem {C : Finset κ} {w : κ → ℝ} {a : κ} (hw : ∀ b ∈ C, 0 ≤ w b) (h0 : 0 < ∑ b ∈ C, w b)
    (htop : ∀ b ∈ C, K b ⊆ K a) :
    ∑ b ∈ C, ((∑ b ∈ C, w b)⁻¹ * w b) • polytopeCentre (K b) ∈ K a := by
  have hconv : Convex ℝ (K a) := by
    obtain ⟨s, -, h⟩ := hpoly a
    exact h ▸ convex_convexHull ℝ _
  refine hconv.sum_mem (fun b hb => mul_nonneg (inv_nonneg.2 h0.le) (hw b hb))
    (by rw [← Finset.mul_sum, inv_mul_cancel₀ h0.ne']) fun b hb => htop b hb ?_
  obtain ⟨s, hs, h⟩ := hpoly b
  exact h ▸ centre_mem hs

/-- A face with a mean of centres has the centre of every polytope with a positive weight. -/
theorem centre_mem_of_mean_mem {C : Finset κ} {w : κ → ℝ} {a b : κ} {F : Set E}
    (hw : ∀ b ∈ C, 0 ≤ w b) (h0 : 0 < ∑ b ∈ C, w b) (htop : ∀ b ∈ C, K b ⊆ K a)
    (hF : IsExposed ℝ (K a) F) (hb : b ∈ C) (hwb : w b ≠ 0)
    (hx : ∑ b ∈ C, ((∑ b ∈ C, w b)⁻¹ * w b) • polytopeCentre (K b) ∈ F) :
    polytopeCentre (K b) ∈ F := by
  refine mem_of_sum_mem hF (fun b hb => mul_nonneg (inv_nonneg.2 h0.le) (hw b hb))
    (by rw [← Finset.mul_sum, inv_mul_cancel₀ h0.ne']) (fun b hb => htop b hb ?_) hx hb
    (mul_ne_zero (inv_ne_zero h0.ne') hwb)
  obtain ⟨s, hs, h⟩ := hpoly b
  exact h ▸ centre_mem hs

variable (hmeet : ∀ a b, IsExposed ℝ (K a) (K a ∩ K b))
include hmeet

/-- The greatest polytopes of two means that agree are the same; one half of this. -/
theorem top_subset {C C' : Finset κ} {w w' : κ → ℝ} {a a' : κ} (ha : a ∈ C)
    (htop : ∀ b ∈ C, K b ⊆ K a) (htop' : ∀ b ∈ C', K b ⊆ K a') (hw : ∀ b ∈ C, 0 < w b)
    (hw' : ∀ b ∈ C', 0 < w' b) (hsum : ∑ b ∈ C, w b = ∑ b ∈ C', w' b)
    (hpoint : ∑ b ∈ C, w b • polytopeCentre (K b) = ∑ b ∈ C', w' b • polytopeCentre (K b)) :
    K a ⊆ K a' := by
  have h0 := Finset.sum_pos hw ⟨a, ha⟩
  have hx := mean_mem hpoly (fun b hb => (hw b hb).le) h0 htop
  have hx' := mean_mem hpoly (fun b hb => (hw' b hb).le) (hsum ▸ h0) htop'
  have hmem := centre_mem_of_mean_mem hpoly (fun b hb => (hw b hb).le) h0 htop (hmeet a a') ha
    (hw a ha).ne' ⟨hx, by
      simp only [mul_smul, ← Finset.smul_sum] at hx' ⊢
      rwa [hpoint, hsum]⟩
  have hF := hmeet a a'
  obtain ⟨s, hs, h⟩ := hpoly a
  rw [h] at hF hmem ⊢
  exact inter_eq_left.1 (eq_of_centre_mem hs hF hmem)

variable (hinj : Function.Injective K)
include hinj

/-- Two means that agree give the greatest polytope the same weight; one half of this. -/
theorem weight_le {C C' : Finset κ} {w w' : κ → ℝ} {a : κ} (ha : a ∈ C) (ha' : a ∈ C')
    (hchain : ∀ a ∈ C, ∀ b ∈ C, K a ⊆ K b ∨ K b ⊆ K a) (htop : ∀ b ∈ C, K b ⊆ K a)
    (htop' : ∀ b ∈ C', K b ⊆ K a) (hw : ∀ b ∈ C, 0 ≤ w b) (hw' : ∀ b ∈ C', 0 ≤ w' b)
    (hsum : ∑ b ∈ C, w b = ∑ b ∈ C', w' b)
    (hpoint : ∑ b ∈ C, w b • polytopeCentre (K b) = ∑ b ∈ C', w' b • polytopeCentre (K b)) :
    w' a ≤ w a := by
  classical
  by_contra! hlt
  let u : κ → ℝ := Function.update w' a (w' a - w a)
  have hu : ∀ b ∈ C', 0 ≤ u b := fun b hb => by
    rcases eq_or_ne b a with rfl | h
    · simpa [u] using hlt.le
    · simpa [u, h] using hw' b hb
  have hua : u a ≠ 0 := by simpa [u, sub_eq_zero] using hlt.ne'
  have hR : ∑ b ∈ C', u b = ∑ b ∈ C.erase a, w b := by
    have h := sum_update ha' w' (w a) fun _ => (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at h
    rw [h, ← hsum, ← Finset.add_sum_erase _ _ ha, add_sub_cancel_left]
  have hX : ∑ b ∈ C', u b • polytopeCentre (K b) =
      ∑ b ∈ C.erase a, w b • polytopeCentre (K b) := by
    rw [sum_update ha', ← hpoint, ← Finset.add_sum_erase _ _ ha, add_sub_cancel_left]
  have hR0 : 0 < ∑ b ∈ C', u b :=
    Finset.sum_pos' hu ⟨a, ha', (hu a ha').lt_of_ne' hua⟩
  have hD : (C.erase a).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hR
    exact hR0.ne' hR
  obtain ⟨b, hb, hbtop⟩ := exists_top hD fun c hc d hd =>
    hchain c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd)
  have hb' := Finset.mem_erase.1 hb
  have hF : IsExposed ℝ (K a) (K b) := inter_eq_right.2 (htop b hb'.2) ▸ hmeet a b
  have hz := mean_mem hpoly (C := C.erase a) (w := w) (a := b)
    (fun c hc => hw c (Finset.mem_of_mem_erase hc)) (hR ▸ hR0) hbtop
  have hmem := centre_mem_of_mean_mem hpoly hu hR0 htop' hF ha' hua (by
    simp only [mul_smul, ← Finset.smul_sum] at hz ⊢
    rwa [hX, hR])
  obtain ⟨s, hs, h⟩ := hpoly a
  rw [h] at hF hmem
  exact hb'.1 (hinj ((eq_of_centre_mem hs hF hmem).trans h.symm))

/-- **Uniqueness.**  A point is a mean of the centres of a chain in one way only. -/
theorem chain_unique {C C' : Finset κ} {w w' : κ → ℝ}
    (hchain : ∀ a ∈ C, ∀ b ∈ C, K a ⊆ K b ∨ K b ⊆ K a)
    (hchain' : ∀ a ∈ C', ∀ b ∈ C', K a ⊆ K b ∨ K b ⊆ K a) (hw : ∀ b ∈ C, 0 < w b)
    (hw' : ∀ b ∈ C', 0 < w' b) (hsum : ∑ b ∈ C, w b = ∑ b ∈ C', w' b)
    (hpoint : ∑ b ∈ C, w b • polytopeCentre (K b) = ∑ b ∈ C', w' b • polytopeCentre (K b)) :
    C = C' ∧ ∀ a ∈ C, w a = w' a := by
  classical
  induction C using Finset.strongInduction generalizing C' with | H C ih => ?_
  rcases C.eq_empty_or_nonempty with rfl | hC
  · rcases C'.eq_empty_or_nonempty with rfl | hC'
    · simp
    · exact absurd hsum (by simpa using (Finset.sum_pos hw' hC').ne)
  have h0 := Finset.sum_pos hw hC
  have hC' : C'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact h0.ne' hsum
  obtain ⟨a, ha, htop⟩ := exists_top hC hchain
  obtain ⟨a', ha', htop'⟩ := exists_top hC' hchain'
  obtain rfl : a = a' := hinj <|
    (top_subset hpoly hmeet ha htop htop' hw hw' hsum hpoint).antisymm
      (top_subset hpoly hmeet ha' htop' htop hw' hw hsum.symm hpoint.symm)
  have hwa : w a = w' a :=
    (weight_le hpoly hmeet hinj ha' ha hchain' htop' htop (fun b hb => (hw' b hb).le)
      (fun b hb => (hw b hb).le) hsum.symm hpoint.symm).antisymm
    (weight_le hpoly hmeet hinj ha ha' hchain htop htop' (fun b hb => (hw b hb).le)
      (fun b hb => (hw' b hb).le) hsum hpoint)
  have h := ih (C.erase a) (Finset.erase_ssubset ha) (C' := C'.erase a)
    (fun c hc d hd => hchain c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd))
    (fun c hc d hd => hchain' c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd))
    (fun c hc => hw c (Finset.mem_of_mem_erase hc))
    (fun c hc => hw' c (Finset.mem_of_mem_erase hc)) ?_ ?_
  · refine ⟨by rw [← Finset.insert_erase ha, h.1, Finset.insert_erase ha'], fun b hb => ?_⟩
    rcases eq_or_ne b a with rfl | hba
    · exact hwa
    · exact h.2 b (Finset.mem_erase.2 ⟨hba, hb⟩)
  · rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha', hwa] at hsum
    exact add_left_cancel hsum
  · rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha', hwa] at hpoint
    exact add_left_cancel hpoint

end Unique

end Published3.Polytope
