/-
Arcs of a closed curve.
-/
import Canon.Lemmas.Jordan.Arc

/-!
# Arcs of a closed curve

A closed curve that crosses from one open part of a space to another one in two points only is cut
by these points into an arc in each part. An arc is cut short at both ends.

## Main results

* `InstantonKnot.isArc_of_periodic`: the two arcs.
* `InstantonKnot.exists_middle`: an arc without its ends.
-/

open Set Topology Function
open Jordan (IsArc)

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [TopologicalSpace X]

/-- **A closed curve that crosses twice.** -/
theorem isArc_of_periodic {l : ℝ → X} (hl : Continuous l) {T : ℝ} (hp : Periodic l T)
    (hi : ∀ s t, l s = l t → ∃ n : ℤ, s = t + n * T) (hT : 0 < T) {U V : Set X}
    (hU : IsOpen (l ⁻¹' U)) (hV : IsOpen (l ⁻¹' V)) (hUV : Disjoint U V) {x y : X}
    (hx : x ∈ range l) (hy : y ∈ range l) (hxy : x ≠ y) (hxU : x ∉ U ∪ V) (hyU : y ∉ U ∪ V)
    (h : range l ⊆ {x, y} ∪ (U ∪ V)) (h1 : (range l ∩ U).Nonempty) (h2 : (range l ∩ V).Nonempty) :
    IsArc ({x, y} ∪ range l ∩ U) x y ∧ IsArc ({x, y} ∪ range l ∩ V) x y := by
  obtain ⟨t₀, rfl⟩ := hx
  -- shift the parameter
  let k : ℝ → X := fun t => l (t₀ + t)
  have hk : Continuous k := by fun_prop
  have hkp : Periodic k T := fun t => (congrArg l (add_assoc t₀ t T).symm).trans (hp _)
  have hk0 : k 0 = l t₀ := congrArg l (add_zero t₀)
  have hkr : range k = range l := (Equiv.addLeft t₀).surjective.range_comp l
  have hki : ∀ s t, |s - t| < T → k s = k t → s = t := fun s t hst hk => by
    obtain ⟨n, hn⟩ := hi _ _ hk
    have h3 : s - t = n * T := by linarith
    rw [h3, abs_mul, abs_of_pos hT, mul_lt_iff_lt_one_left hT] at hst
    have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hst)
    rw [h4, Int.cast_zero, zero_mul] at h3
    linarith
  obtain ⟨t₁, ⟨h3, h4⟩, rfl⟩ : ∃ t₁ ∈ Ioo 0 T, k t₁ = y := by
    obtain ⟨t, rfl⟩ := hkr ▸ hy
    obtain ⟨s, hs, hst⟩ := hkp.exists_mem_Ico₀ hT t
    exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => hxy (by rw [hst, ← h, hk0]), hs.2⟩, hst.symm⟩
  have hoff : ∀ t ∈ Ioo 0 t₁ ∪ Ioo t₁ T, k t ∈ U ∪ V := fun t ht => by
    have h5 : t ∈ Ioo 0 T := ht.elim (fun h => ⟨h.1, h.2.trans h4⟩) fun h => ⟨h3.trans h.1, h.2⟩
    refine (h (hkr ▸ mem_range_self t)).resolve_left ?_
    rintro (h6 | h6)
    · exact h5.1.ne' (hki t 0 (by rw [sub_zero, abs_of_pos h5.1]; exact h5.2) (h6.trans hk0.symm))
    · obtain rfl := hki t t₁ (abs_lt.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩) h6
      exact ht.elim (fun h => h.2.false) fun h => h.1.false
  have hcov : ∀ x ∈ range l, x = k 0 ∨ x = k t₁ ∨ x ∈ k '' Ioo 0 t₁ ∨ x ∈ k '' Ioo t₁ T := by
    rw [← hkr]
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, hst⟩ := hkp.exists_mem_Ico₀ hT t
    rw [hst]
    rcases hs.1.eq_or_lt with rfl | h5
    · exact .inl rfl
    rcases lt_trichotomy s t₁ with h6 | rfl | h6
    exacts [.inr (.inr (.inl ⟨s, ⟨h5, h6⟩, rfl⟩)), .inr (.inl rfl),
      .inr (.inr (.inr ⟨s, ⟨h6, hs.2⟩, rfl⟩))]
  have hside : ∀ J ⊆ Ioo 0 t₁ ∪ Ioo t₁ T, IsPreconnected J → J ⊆ k ⁻¹' U ∨ J ⊆ k ⁻¹' V :=
    fun J hJ hc => isPreconnected_iff_subset_of_disjoint.1 hc _ _
      (hU.preimage (by fun_prop : Continuous fun t => t₀ + t))
      (hV.preimage (by fun_prop : Continuous fun t => t₀ + t)) (fun t ht => hoff t (hJ ht))
      (eq_empty_of_forall_notMem fun t ht => disjoint_left.1 hUV ht.2.1 ht.2.2)
  have key : ∀ A B : Set X, Disjoint A B → l t₀ ∉ A ∪ B → k t₁ ∉ A ∪ B → Ioo 0 t₁ ⊆ k ⁻¹' A →
      Ioo t₁ T ⊆ k ⁻¹' B → IsArc ({l t₀, k t₁} ∪ range l ∩ A) (l t₀) (k t₁) ∧
        IsArc ({l t₀, k t₁} ∪ range l ∩ B) (l t₀) (k t₁) := fun A B hAB h5 h6 h7 h8 => by
    rw [← hk0] at h5 ⊢
    have h9 : ∀ t ∈ Ioo 0 t₁, k t ∈ range l ∩ A := fun t ht => ⟨hkr ▸ mem_range_self t, h7 ht⟩
    have h10 : ∀ t ∈ Ioo t₁ T, k t ∈ range l ∩ B := fun t ht => ⟨hkr ▸ mem_range_self t, h8 ht⟩
    have hkT : k T = k 0 := by simpa using hkp 0
    constructor
    · rw [show {k 0, k t₁} ∪ range l ∩ A = k '' Icc 0 t₁ from subset_antisymm ?_ ?_]
      · exact .of_Icc h3 hk.continuousOn fun s hs t ht hst => hki s t
          (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩) hst
      · rintro x ((rfl | rfl) | ⟨hx, hxA⟩)
        · exact ⟨0, left_mem_Icc.2 h3.le, rfl⟩
        · exact ⟨t₁, right_mem_Icc.2 h3.le, rfl⟩
        · rcases hcov x hx with rfl | rfl | h11 | ⟨t, ht, rfl⟩
          · exact absurd (.inl hxA) h5
          · exact absurd (.inl hxA) h6
          · exact image_mono Ioo_subset_Icc_self h11
          · exact absurd (h10 t ht).2 (disjoint_left.1 hAB hxA)
      · rintro _ ⟨t, ht, rfl⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h11
        exacts [.inl (.inl rfl), .inl (.inr rfl), .inr (h9 t h11)]
    · rw [show {k 0, k t₁} ∪ range l ∩ B = k '' Icc t₁ T from subset_antisymm ?_ ?_]
      · refine .symm (hkT ▸ .of_Icc h4 hk.continuousOn fun s hs t ht hst => hki s t
          (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩) hst)
      · rintro x ((rfl | rfl) | ⟨hx, hxB⟩)
        · exact ⟨T, right_mem_Icc.2 h4.le, hkT⟩
        · exact ⟨t₁, left_mem_Icc.2 h4.le, rfl⟩
        · rcases hcov x hx with rfl | rfl | ⟨t, ht, rfl⟩ | h11
          · exact absurd (.inr hxB) h5
          · exact absurd (.inr hxB) h6
          · exact absurd hxB (disjoint_left.1 hAB (h9 t ht).2)
          · exact image_mono Ioo_subset_Icc_self h11
      · rintro _ ⟨t, ht, rfl⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h11
        exacts [.inl (.inr rfl), .inl (.inl hkT), .inr (h10 t h11)]
  have hne : ∀ A B : Set X, Disjoint A B → l t₀ ∉ A ∪ B → k t₁ ∉ A ∪ B → Ioo 0 t₁ ⊆ k ⁻¹' A →
      Ioo t₁ T ⊆ k ⁻¹' A → ¬ (range l ∩ B).Nonempty := fun A B hAB h5 h6 h7 h8 ⟨x, hx, hxB⟩ => by
    rcases hcov x hx with rfl | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    exacts [h5 (.inr (hk0 ▸ hxB)), h6 (.inr hxB), disjoint_left.1 hAB (h7 ht) hxB,
      disjoint_left.1 hAB (h8 ht) hxB]
  rcases hside _ subset_union_left isPreconnected_Ioo with h5 | h5 <;>
    rcases hside _ subset_union_right isPreconnected_Ioo with h6 | h6
  · exact absurd h2 (hne U V hUV hxU hyU h5 h6)
  · exact key U V hUV hxU hyU h5 h6
  · exact (key V U hUV.symm (union_comm U V ▸ hxU) (union_comm U V ▸ hyU) h5 h6).symm
  · exact absurd h1 (hne V U hUV.symm (union_comm U V ▸ hxU) (union_comm U V ▸ hyU) h5 h6)

/-- **An arc without its ends.**  Two disjoint arcs at the ends of an arc leave an arc between
them. -/
theorem exists_middle [T2Space X] {A A₀ A₁ : Set X} {x x' y y' : X} (h : IsArc A x y)
    (h₀ : IsArc A₀ x x') (h₁ : IsArc A₁ y y') (h₀A : A₀ ⊆ A) (h₁A : A₁ ⊆ A)
    (hd : Disjoint A₀ A₁) : ∃ α : C(unitInterval, X), Injective α ∧ α 0 = x' ∧ α 1 = y' ∧
      range α = {x', y'} ∪ A \ (A₀ ∪ A₁) := by
  obtain ⟨γ, hγ, hi, rfl, rfl, rfl⟩ := h
  -- the arcs at the ends are images of intervals
  have key : ∀ (B : Set X) (p p' : X) (a : ℝ), a ∈ Icc (0 : ℝ) 1 → γ a = p → IsArc B p p' →
      B ⊆ γ '' Icc 0 1 → ∃ b ∈ Icc (0 : ℝ) 1, γ b = p' ∧ B = γ '' uIcc a b := by
    rintro B p p' a ha rfl ⟨δ, hδ, hδi, rfl, hδ0, rfl⟩ hB
    let f : ℝ → ℝ := fun t => invFunOn γ (Icc 0 1) (δ t)
    have hf : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Icc (0 : ℝ) 1 ∧ γ (f t) = δ t := fun t ht =>
      invFunOn_pos (hB (mem_image_of_mem δ ht))
    have hfc : ContinuousOn f (Icc 0 1) := (Jordan.continuousOn_invFunOn isCompact_Icc hγ hi).comp
      hδ fun t ht => hB (mem_image_of_mem δ ht)
    have hf0 : f 0 = a := hi (hf 0 (by simp)).1 ha ((hf 0 (by simp)).2.trans hδ0)
    refine ⟨f 1, (hf 1 (by simp)).1, (hf 1 (by simp)).2, ?_⟩
    have h1 : f '' Icc 0 1 = uIcc a (f 1) := by
      have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
      rw [← hf0]
      refine subset_antisymm ?_ (h01 ▸ intermediate_value_uIcc (h01.symm ▸ hfc))
      rintro _ ⟨t, ht, rfl⟩
      have hfi : InjOn f (Icc 0 1) := fun s hs t ht hst =>
        hδi hs ht ((hf s hs).2.symm.trans ((congrArg γ hst).trans (hf t ht).2))
      rcases hfc.strictMonoOn_of_injOn_Icc' zero_le_one hfi with h2 | h2
      · exact mem_uIcc_of_le (h2.monotoneOn (by simp) ht ht.1) (h2.monotoneOn ht (by simp) ht.2)
      · exact mem_uIcc_of_ge (h2.antitoneOn ht (by simp) ht.2) (h2.antitoneOn (by simp) ht ht.1)
    rw [← h1, image_image]
    exact image_congr fun t ht => (hf t ht).2.symm
  obtain ⟨b₀, hb₀, rfl, rfl⟩ := key A₀ _ _ 0 (by simp) rfl h₀ h₀A
  obtain ⟨b₁, hb₁, rfl, rfl⟩ := key A₁ _ _ 1 (by simp) rfl h₁ h₁A
  rw [uIcc_of_le hb₀.1, uIcc_of_ge hb₁.2] at *
  have hb : b₀ < b₁ := not_le.1 fun hb =>
    disjoint_left.1 hd ⟨b₀, ⟨hb₀.1, le_rfl⟩, rfl⟩ ⟨b₀, ⟨hb, hb₀.2⟩, rfl⟩
  have hs : Icc b₀ b₁ ⊆ Icc 0 1 := Icc_subset_Icc hb₀.1 hb₁.2
  obtain ⟨δ, hδ, hδi, hδr, hδ0, hδ1⟩ := IsArc.of_Icc hb (hγ.mono hs) (hi.mono hs)
  refine ⟨⟨_, hδ.domRestrict⟩, hδi.injective, hδ0, hδ1, ?_⟩
  refine (range_domRestrict δ _).trans (hδr.trans (subset_antisymm ?_ ?_))
  · rintro _ ⟨t, ht, rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h2
    · exact .inl (.inl rfl)
    · exact .inl (.inr rfl)
    · refine .inr ⟨⟨t, hs ht, rfl⟩, ?_⟩
      rintro (⟨s, hs', hst⟩ | ⟨s, hs', hst⟩)
      · rw [hi ⟨hs'.1, hs'.2.trans hb₀.2⟩ (hs ht) hst] at hs'
        exact h2.1.not_ge hs'.2
      · rw [hi ⟨hb₁.1.trans hs'.1, hs'.2⟩ (hs ht) hst] at hs'
        exact h2.2.not_ge hs'.1
  · rintro x ((rfl | rfl) | ⟨⟨t, ht, rfl⟩, h2⟩)
    · exact ⟨b₀, left_mem_Icc.2 hb.le, rfl⟩
    · exact ⟨b₁, right_mem_Icc.2 hb.le, rfl⟩
    · refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · exact not_lt.1 fun h3 => h2 (.inl ⟨t, ⟨ht.1, h3.le⟩, rfl⟩)
      · exact not_lt.1 fun h3 => h2 (.inr ⟨t, ⟨h3.le, ht.2⟩, rfl⟩)

end FurtherProofs.InstantonKnot
