import Canon.Lemmas.FurtherNotions.EmbeddedCut.UpperPart
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Pieces of a manifold between transverse levels

A manifold `M` in `V × [x₀, x₁]` which, rescaled, lies in `Sub(V)` is cut along levels to which it
is transverse. The pieces lie in `Sub(V)`, the slices in `Sub₀(V)`, and the pieces of a simplex of
the semisimplicial space `SemiCob(n)^V` depend continuously on the whole manifold and the levels.

## Main results

* `FurtherNotions.EmbeddedCut.piece_mem`, `FurtherNotions.EmbeddedCut.slice_mem`: pieces and slices.
* `FurtherNotions.EmbeddedCut.isTransverseAt_piece`: a piece is transverse to its ends, too.
* `FurtherNotions.EmbeddedCut.isSemiCob_iff`: the simplices.
* `FurtherNotions.EmbeddedCut.continuous_piece`: the pieces vary continuously.
-/

open Set Function Topology Filter Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.EmbeddedCut

universe u

section Rescaling

variable {V : Type u} {x₀ x₁ a b : ℝ}

/-- Rescaling and cutting. -/
theorem rescale_inter_slab (hx : x₀ < x₁) (a b : ℝ) (M : Set (V × ℝ)) :
    rescale V x₀ x₁ (M ∩ slab V a b) =
      rescale V x₀ x₁ M ∩ slab V ((a - x₀) / (x₁ - x₀)) ((b - x₀) / (x₁ - x₀)) := by
  have h : 0 < x₁ - x₀ := sub_pos.2 hx
  ext ⟨v, s⟩
  simp only [rescale, slab, mem_preimage, mem_inter_iff, mem_Icc, div_le_iff₀ h, le_div_iff₀ h,
    mul_comm s, sub_le_iff_le_add', le_sub_iff_add_le']

/-- A piece of a piece is a piece. -/
theorem piece_piece (h₀ : x₀ ≤ a) (h₁ : b ≤ x₁) (hx : x₀ < x₁) (M : Set (V × ℝ)) :
    rescale V ((a - x₀) / (x₁ - x₀)) ((b - x₀) / (x₁ - x₀)) (rescale V x₀ x₁ (M ∩ slab V x₀ x₁) ∩
      slab V ((a - x₀) / (x₁ - x₀)) ((b - x₀) / (x₁ - x₀))) = rescale V a b (M ∩ slab V a b) := by
  have h : x₁ - x₀ ≠ 0 := (sub_pos.2 hx).ne'
  rw [← rescale_inter_slab hx, rescale_rescale, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h,
    add_sub_cancel, add_sub_cancel, inter_assoc, slab_inter_slab, Icc_inter_Icc, sup_of_le_right h₀,
    inf_of_le_right h₁]
  rfl

end Rescaling

section Transverse

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {M N : Set (V × ℝ)} {a b c : ℝ}

/-- Transversality is a local condition. -/
theorem isTransverseAt_inter {A : Set (V × ℝ)} (h : IsTransverseAt V M c)
    (hA : ∀ x ∈ M, x.2 = c → ∀ᶠ p in 𝓝[M] x, p ∈ A) : IsTransverseAt V (M ∩ A) c := by
  intro x hx hxc
  obtain ⟨γ, hγ, hγ0, hγM, hγ'⟩ := h x hx.1 hxc
  have h1 : Tendsto γ (𝓝[≥] 0) (𝓝[M] x) := tendsto_nhdsWithin_iff.2
    ⟨hγ0 ▸ hγ.continuous.continuousAt.mono_left nhdsWithin_le_nhds, hγM⟩
  exact ⟨γ, hγ, hγ0, hγM.and (h1.eventually (hA x hx.1 hxc)), hγ'⟩

/-- A rescaled set is transverse to the levels that come from transverse levels. -/
theorem isTransverseAt_rescale_iff (hab : a ≠ b) {s : ℝ} :
    IsTransverseAt V (rescale V a b M) s ↔ IsTransverseAt V M (a + (b - a) * s) := by
  refine ⟨fun h => ?_, isTransverseAt_rescale hab⟩
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h1 : IsTransverseAt V (rescale V (-a / (b - a)) ((1 - a) / (b - a)) (rescale V a b M))
      (a + (b - a) * s) := by
    refine isTransverseAt_rescale (fun h0 => ?_) ?_
    · linarith [(div_left_inj' hba).1 h0]
    · convert h using 1
      field_simp
      ring
  rw [rescale_rescale, mul_div_cancel₀ _ hba, mul_div_cancel₀ _ hba, add_neg_cancel,
    add_sub_cancel] at h1
  simpa [rescale] using h1

variable [FiniteDimensional ℝ V] {n : ℕ} [NeZero n]

/-- A piece of a member of `Sub(V)` between two levels is transverse to each transverse level,
also if this is one of the two. -/
theorem isTransverseAt_inter_slab (hN : N ∈ properSubmanifolds V n) (hc : c ∈ Ioo 0 1)
    (h : IsTransverseAt V N c) (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) :
    IsTransverseAt V (N ∩ slab V a b) c := by
  obtain ⟨hK, -, cs, hM, hval, -⟩ := id hN
  rintro x ⟨hx, -⟩ rfl
  have hi := isInteriorPoint_of_mem_Ioo (x := ⟨x, hx⟩) hN hval hc
  obtain ⟨γ, hγ, hγ0, hγN, hγ'⟩ := exists_curve_of_mfderiv_height_ne_zero hval.contMDiff hi
    (mfderiv_height_ne_zero hval hi (by rwa [Subtype.range_coe]))
  rw [Subtype.range_coe] at hγN
  have hd := (hγ.differentiable (by simp) 0).hasDerivAt
  have h1 := ((ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.comp_hasDerivAt 0 hd).sub_const x.2
  have h2 := eventually_nhdsWithin_sign_eq_of_deriv_pos (by rwa [h1.deriv]) (by simp [hγ0])
  simp only [sub_zero] at h2
  have hcont : ContinuousAt (fun s => (γ s).2) 0 :=
    (continuous_snd.comp hγ.continuous).continuousAt
  rcases hcb.lt_or_eq with hcb | rfl
  · refine ⟨γ, hγ, hγ0, ?_, hγ'.ne'⟩
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hcont.eventually_lt_const (by rwa [hγ0] : (γ 0).2 < b))] with s h3 h4 h5
    exact ⟨hγN s, hac.trans (sub_nonneg.1 (sign_nonneg_iff.1 (h3 ▸ sign_nonneg_iff.2 h4))), h5.le⟩
  · refine ⟨fun s => γ (-s), hγ.comp contDiff_neg, by simpa using hγ0, ?_, ?_⟩
    · have h3 : Tendsto (-·) (𝓝[≥] (0 : ℝ)) (𝓝[≤] 0) := by
        simpa using tendsto_neg_nhdsGE (a := (0 : ℝ))
      refine h3.eventually (p := fun s => γ s ∈ N ∩ slab V a x.2) ?_
      filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hcont.eventually_const_lt (by rwa [hγ0] : a < (γ 0).2))] with s h3 h4 h5
      exact ⟨hγN s, h5.le, sub_nonpos.1 (sign_nonpos_iff.1 (h3 ▸ sign_nonpos_iff.2 h4))⟩
    · rw [deriv_comp_neg, neg_zero]
      exact neg_ne_zero.2 hγ'.ne'

end Transverse

section Pieces

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  [NeZero n] {M : Set (V × ℝ)} {x₀ x₁ a b c : ℝ}

/-- A piece of a manifold between two levels is transverse to each transverse level, also if this
is one of the two. -/
theorem isTransverseAt_piece (hM : M ⊆ slab V x₀ x₁)
    (hN : rescale V x₀ x₁ M ∈ properSubmanifolds V n) (h : IsTransverseAt V M c) (h₀ : x₀ ≤ a)
    (hac : a ≤ c) (hcb : c ≤ b) (h₁ : b ≤ x₁) (hab : a < b) :
    IsTransverseAt V (M ∩ slab V a b) c := by
  have hx : 0 < x₁ - x₀ := by linarith
  by_cases hc : x₀ < c ∧ c < x₁
  · have e : x₀ + (x₁ - x₀) * ((c - x₀) / (x₁ - x₀)) = c := by
      rw [mul_div_cancel₀ _ hx.ne', add_sub_cancel]
    rw [← e, ← isTransverseAt_rescale_iff (by linarith)] at h ⊢
    rw [rescale_inter_slab (by linarith)]
    refine isTransverseAt_inter_slab hN ⟨div_pos ?_ hx, (div_lt_one hx).2 ?_⟩ h
      ((div_le_div_iff_of_pos_right hx).2 ?_) ((div_le_div_iff_of_pos_right hx).2 ?_)
      ((div_lt_div_iff_of_pos_right hx).2 ?_) <;> linarith
  refine isTransverseAt_inter h fun x hxM hxc => ?_
  have h2 : ContinuousAt Prod.snd x := continuous_snd.continuousAt
  rcases not_and_or.1 hc with hc | hc
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h2.eventually_lt_const
      (by linarith : x.2 < b))] with p hp hpb
    exact ⟨by linarith [(hM hp).1], hpb.le⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h2.eventually_const_lt
      (by linarith : a < x.2))] with p hp hpa
    exact ⟨hpa.le, by linarith [(hM hp).2]⟩

/-- A piece of a manifold between two transverse levels lies in `Sub(V)`. -/
theorem piece_mem (hM : M ⊆ slab V x₀ x₁) (hN : rescale V x₀ x₁ M ∈ properSubmanifolds V n)
    (ha : IsTransverseAt V M a) (hb : IsTransverseAt V M b) (h₀ : x₀ ≤ a) (h₁ : b ≤ x₁)
    (hab : a < b) : rescale V a b (M ∩ slab V a b) ∈ properSubmanifolds V n := by
  have hx : x₀ < x₁ := by linarith
  have hb₀ : x₀ < b := by linarith
  -- the part below `b`
  have hL : rescale V x₀ b (M ∩ slab V x₀ b) ∈ properSubmanifolds V n := by
    rcases h₁.eq_or_lt with rfl | h₁
    · rwa [inter_eq_left.2 hM]
    have hx' := sub_pos.2 hx
    rw [← piece_piece le_rfl h₁.le hx, sub_self, zero_div, inter_eq_left.2 hM]
    exact lowerPart_mem hN ⟨div_pos (sub_pos.2 hb₀) hx', (div_lt_one hx').2 (by linarith)⟩
      (isTransverseAt_rescale hx.ne (by rwa [mul_div_cancel₀ _ hx'.ne', add_sub_cancel]))
  rcases h₀.eq_or_lt with rfl | h₀
  · exact hL
  have hb' := sub_pos.2 hb₀
  rw [← piece_piece h₀.le le_rfl hb₀, div_self hb'.ne']
  refine upperPart_mem hL ⟨div_pos (sub_pos.2 h₀) hb', (div_lt_one hb').2 (by linarith)⟩
    (isTransverseAt_rescale hb₀.ne ?_)
  rw [mul_div_cancel₀ _ hb'.ne', add_sub_cancel]
  exact isTransverseAt_piece hM hN ha le_rfl h₀.le hab.le h₁ hb₀

/-- The slice at a transverse level lies in `Sub₀(V)`. -/
theorem slice_mem (hM : M ⊆ slab V x₀ x₁) (hN : rescale V x₀ x₁ M ∈ properSubmanifolds V n)
    (h₀ : IsTransverseAt V M x₀) (hc : IsTransverseAt V M c) (hc₀ : x₀ ≤ c) (hc₁ : c ≤ x₁) :
    {v | (v, c) ∈ M} ∈ closedSubmanifolds V n := by
  rcases hc₀.eq_or_lt with rfl | hc₀
  · simpa [rescale] using endSlice_mem_closedSubmanifolds hN (.inl rfl)
  · have h := endSlice_mem_closedSubmanifolds (piece_mem hM hN h₀ hc le_rfl hc₁ hc₀) (.inr rfl)
    simpa [rescale, slab, hc₀.le] using h

end Pieces

section Simplices

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  [NeZero n] {m : ℕ}

/-- **The simplices of `SemiCob(n)^V_•`.** For `k > 0` a `k`-simplex is a sequence of `k + 1` times
and a manifold that, rescaled, lies in `Sub(V)` and is transverse to all these times. -/
theorem isSemiCob_iff {t : Fin (m + 1 + 1) → ℝ} {M : Set (V × ℝ)} :
    IsSemiCob V n t M ↔ StrictMono t ∧ M ⊆ slab V (t 0) (t (Fin.last _)) ∧
      rescale V (t 0) (t (Fin.last _)) M ∈ properSubmanifolds V n ∧
      ∀ i, IsTransverseAt V M (t i) := by
  constructor
  · rintro ⟨ht, hM, -, h⟩
    have h0 := h 0 (Fin.last _) Fin.last_pos
    rw [inter_eq_left.2 hM] at h0
    exact ⟨ht, hM, h0.1, fun i => h0.2 i (Fin.zero_le i) (Fin.le_last i)⟩
  · rintro ⟨ht, hM, hN, h⟩
    have h₀ (i) : t 0 ≤ t i := ht.monotone (Fin.zero_le i)
    have h₁ (i) : t i ≤ t (Fin.last _) := ht.monotone (Fin.le_last i)
    exact ⟨ht, hM, fun i => slice_mem hM hN (h 0) (h i) (h₀ i) (h₁ i),
      fun i j hij => ⟨piece_mem hM hN (h i) (h j) (h₀ i) (h₁ j) (ht hij), fun l hil hlj =>
        isTransverseAt_piece hM hN (h l) (h₀ i) (ht.monotone hil) (ht.monotone hlj) (h₁ j)
          (ht hij)⟩⟩

/-- **The pieces of a simplex vary continuously**, if its times and the whole rescaled manifold
do. -/
theorem continuous_piece {T : Type*} [TopologicalSpace T] {f : T → SemiCob V n (m + 1)}
    (ht : Continuous fun x => (f x).1.1)
    (hf : Continuous fun x => (⟨_, ((f x).2.2.2.2 0 (Fin.last _) Fin.last_pos).1⟩ :
      properSubmanifolds V n)) {i j : Fin (m + 1 + 1)} (hij : i < j) :
    Continuous fun x => (⟨_, ((f x).2.2.2.2 i j hij).1⟩ : properSubmanifolds V n) := by
  have ht' (i) : Continuous fun x => (f x).1.1 i := (continuous_apply i).comp ht
  have hlt {i j} (hij : i < j) (x) : 0 < (f x).1.1 j - (f x).1.1 i := sub_pos.2 ((f x).2.1 hij)
  have h01 {i j k} (hij : i < j) (hjk : j < k) (x) :
      ((f x).1.1 j - (f x).1.1 i) / ((f x).1.1 k - (f x).1.1 i) ∈ Ioo 0 1 :=
    ⟨div_pos (hlt hij x) (hlt (hij.trans hjk) x), (div_lt_one (hlt (hij.trans hjk) x)).2
      (sub_lt_sub_right ((f x).2.1 hjk) _)⟩
  have htr {i j k} (hij : i < j) (hjk : j < k) (x) :
      IsTransverseAt V (rescale V ((f x).1.1 i) ((f x).1.1 k)
        ((f x).1.2 ∩ slab V ((f x).1.1 i) ((f x).1.1 k)))
        (((f x).1.1 j - (f x).1.1 i) / ((f x).1.1 k - (f x).1.1 i)) := by
    refine isTransverseAt_rescale ((f x).2.1 (hij.trans hjk)).ne ?_
    rw [mul_div_cancel₀ _ (hlt (hij.trans hjk) x).ne', add_sub_cancel]
    exact ((f x).2.2.2.2 i k (hij.trans hjk)).2 j hij.le hjk.le
  have hdiv {i j k} (hik : i < k) : Continuous fun x =>
      ((f x).1.1 j - (f x).1.1 i) / ((f x).1.1 k - (f x).1.1 i) :=
    ((ht' j).sub (ht' i)).div ((ht' k).sub (ht' i)) fun x => (hlt hik x).ne'
  -- the pieces that begin at the first time
  have hL {j} (hj : 0 < j) :
      Continuous fun x => (⟨_, ((f x).2.2.2.2 0 j hj).1⟩ : properSubmanifolds V n) := by
    rcases (Fin.le_last j).eq_or_lt with rfl | hj'
    · exact hf
    refine continuous_lowerPart (hdiv Fin.last_pos) hf (h01 hj hj') (htr hj hj') fun x => ?_
    have h := piece_piece le_rfl ((f x).2.1 hj').le ((f x).2.1 Fin.last_pos) (f x).1.2
    rw [sub_self, zero_div] at h
    exact h.symm
  rcases (Fin.zero_le i).eq_or_lt with rfl | hi
  · exact hL hij
  refine continuous_upperPart (hdiv (hi.trans hij)) (hL (hi.trans hij)) (h01 hi hij) (htr hi hij)
    fun x => ?_
  have h := piece_piece ((f x).2.1 hi).le le_rfl ((f x).2.1 (hi.trans hij)) (f x).1.2
  rw [div_self (hlt (hi.trans hij) x).ne'] at h
  exact h.symm

end Simplices

end FurtherNotions.EmbeddedCut
