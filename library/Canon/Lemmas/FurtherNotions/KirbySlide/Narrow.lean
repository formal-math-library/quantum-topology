/-
Narrower bands in a framed link.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.SubBand

/-!
# Narrow bands

A band of a framed link may be replaced by a lengthwise part of it: the link changes by an isotopy.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_sublink`: some of the bands of a framed link form a framed
  link.
* `FurtherNotions.RelativeHandlebody.exists_isotopicB_narrow`: the isotopy to a lengthwise part.
-/

open Set Function Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- Some of the bands of a framed link form a framed link. -/
theorem exists_sublink (hb : IsBandFamily I b) (T : Set (Fin n)) :
    ∃ C : FramedLink I M, (C : Set M) = ⋃ k ∈ T, band b k := by
  classical
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin T
  refine ⟨⟨⋃ k ∈ T, band b k, m, _, hb.reindex (σ := fun j => (σ.symm j : Fin n))
    (Subtype.val_injective.comp σ.symm.injective), ?_⟩, rfl⟩
  rw [bandSet_eq_iUnion]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k, hk, hx⟩
    refine ⟨σ ⟨k, hk⟩, ?_⟩
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p, hp, by simp⟩
  · rintro ⟨j, p, hp, rfl⟩
    exact ⟨σ.symm j, (σ.symm j).2, p, hp, rfl⟩

/-- **Narrow bands.**  A framed link is isotopic to the link in which one band is replaced by the
lengthwise part between two heights. -/
theorem exists_isotopicB_narrow (hb : IsBandFamily I b) (i : Fin n) {a c : ℝ} (ha : -1 ≤ a)
    (hac : a < c) (hc : c ≤ 1) {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    ∃ L' : FramedLink I M, L.IsotopicB L' ∧
      (L' : Set M) = (⋃ k ∈ ({i}ᶜ : Set (Fin n)), band b k) ∪ b i '' (univ ×ˢ Icc a c) := by
  classical
  set m : ℝ → Fin n → ℝ := fun u k => if k = i then u * ((a + c) / 2) else 0 with hm
  set r : ℝ → Fin n → ℝ := fun u k => if k = i then 1 - u + u * ((c - a) / 2) else 1 with hr
  set F : ℝ → Fin n → ℝ × ℝ → M := fun u k q => b k (widthAffine (m u k) (r u k) q) with hF
  have hrpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, 0 < r u k := fun u hu k => by
    by_cases hk : k = i
    · simp only [hr, hk, if_true]
      nlinarith [hu.1, hu.2, mul_nonneg hu.1 (sub_nonneg.2 hac.le)]
    · simp [hr, hk]
  have hlev : ∀ t, |t| ≤ 1 → (a + c) / 2 + (c - a) / 2 * t ∈ Icc a c := fun t ht => by
    have h1 := abs_le.1 ht
    constructor <;> nlinarith
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k t, |t| ≤ 1 → |m u k + r u k * t| ≤ 1 := fun u hu k t ht => by
    by_cases hk : k = i
    · have h1 := hlev t ht
      have h2 := abs_le.1 ht
      simp only [hm, hr, hk, if_true]
      rw [show u * ((a + c) / 2) + (1 - u + u * ((c - a) / 2)) * t =
        (1 - u) * t + u * ((a + c) / 2 + (c - a) / 2 * t) by ring, abs_le]
      constructor <;> nlinarith [hu.1, hu.2, h1.1, h1.2]
    · simpa [hm, hr, hk] using ht
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u) := fun u hu => by
    refine ⟨fun k => (hb.1 k).comp (contDiff_widthAffine _ _).contMDiff, fun k s t => hb.2.1 k s _,
      fun k s t ht => injective_mfderiv_comp_widthAffine (hb.1 k) _ (hrpos u hu k).ne' _
        (hb.2.2.1 k s _ (hle u hu k t ht)), fun k l s t s' t' ht ht' h => ?_,
      fun k s t ht => hb.2.2.2.2 k s _ (hle u hu k t ht)⟩
    obtain ⟨rfl, h2, h3⟩ := hb.2.2.2.1 k l s _ s' _ (hle u hu k t ht) (hle u hu l t' ht') h
    exact ⟨rfl, mul_left_cancel₀ (hrpos u hu k).ne' (add_left_cancel h2), h3⟩
  have h0 : F 0 = b := by
    funext k ⟨s, t⟩
    by_cases hk : k = i <;> simp [hF, hm, hr, hk]
  have hF1 : bandSet (F 1) = (⋃ k ∈ ({i}ᶜ : Set (Fin n)), band b k) ∪ b i '' (univ ×ˢ Icc a c) := by
    ext x
    simp only [bandSet, mem_ofPred_eq, mem_union, mem_iUnion]
    constructor
    · rintro ⟨k, s, t, ht, rfl⟩
      by_cases hk : k = i
      · subst hk
        exact Or.inr ⟨_, ⟨mem_univ s, by simpa [hm, hr] using hlev t ht⟩, rfl⟩
      · exact Or.inl ⟨k, hk, (s, t), ⟨mem_univ _, abs_le.1 ht⟩, by simp [hF, hm, hr, hk]⟩
    · rintro (⟨k, hk, ⟨s, t⟩, ⟨-, ht⟩, rfl⟩ | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩)
      · exact ⟨k, s, t, abs_le.2 ht, by simp [hF, hm, hr, show k ≠ i from hk]⟩
      · have h1 : 0 < c - a := sub_pos.2 hac
        refine ⟨i, s, (t - (a + c) / 2) / ((c - a) / 2), ?_, ?_⟩
        · rw [abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
          constructor <;> linarith [ht.1, ht.2]
        · simp only [hF, hm, hr, if_true, widthAffine_apply]
          congr 2
          field_simp
          ring
  refine ⟨⟨bandSet (F 1), n, F 1, hfam 1 ⟨zero_le_one, le_rfl⟩, rfl⟩,
    FramedLink.BandIsotopic.isotopic ⟨n, F, fun k => ?_, hfam, by rw [h0, hL], rfl⟩, hF1⟩
  refine (hb.1 k).comp (ContDiff.contMDiff ?_)
  by_cases hk : k = i
  · simp only [hm, hr, hk, if_true, widthAffine]
    fun_prop
  · simp only [hm, hr, hk, if_false, widthAffine]
    fun_prop

end FurtherNotions.RelativeHandlebody

end
