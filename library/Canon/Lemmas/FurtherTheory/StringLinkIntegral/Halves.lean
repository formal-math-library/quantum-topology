/-
The strands of a product of string links, cut where the factors meet.
-/
import Canon.Lemmas.Tangle.MorsePieces.Levels
import Canon.Lemmas.Tangle.StringProduct
import Canon.Tangle.StringLink

/-!
# The two halves of a product of string links

In a product of two string links over the same points every strand runs first through the upper
factor and then through the lower one. Each factor is a slab of the product: its strands, moved up,
are the parts of the strands of the product between two levels, after a change of parameter.

## Main definitions and results

* `FurtherTheory.StringLinkIntegral.IsSlab`: a tangle is the part of another between two levels.
* `FurtherTheory.StringLinkIntegral.exists_isSlab`: the two factors of a product are slabs of it.
-/

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Set TangleB
open scoped ContDiff

/-- A smooth arc that starts at the start of another one and runs inside its image is the other one
up to some parameter, after an increasing change of parameter. -/
theorem exists_isIncrDiffeo_of_start {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : ℝ → E} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hαi : InjOn α (Icc (0 : ℝ) 1))
    (hβi : InjOn β (Icc (0 : ℝ) 1)) (hαd : ∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0)
    (hβd : ∀ t ∈ Icc (0 : ℝ) 1, deriv β t ≠ 0)
    (hsub : β '' Icc (0 : ℝ) 1 ⊆ α '' Icc (0 : ℝ) 1) (h0 : β 0 = α 0) :
    ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 ≤ 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, β t = α (φ t) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set g : ℝ → ℝ := fun t => Function.invFunOn α (Icc (0 : ℝ) 1) (β t) with hg
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1 :=
    fun t ht => Function.invFunOn_mem (hsub (mem_image_of_mem β ht))
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, α (g t) = β t :=
    fun t ht => Function.invFunOn_eq (hsub (mem_image_of_mem β ht))
  have hg0 : g 0 = 0 := hαi (hmem 0 z0) z0 ((heq 0 z0).trans h0)
  have hmono : StrictMonoOn g (Icc (0 : ℝ) 1) :=
    (continuousOn_invFunOn_comp hα.continuous hβ.continuous hαi hsub).strictMonoOn_of_injOn_Icc
      zero_le_one (hg0.trans_le (hmem 1 z1).1) fun t ht t' ht' h =>
        hβi ht ht' (by rw [← heq t ht, ← heq t' ht', h])
  have hc : 0 < g 1 := hg0.symm.trans_lt (hmono z0 z1 zero_lt_one)
  set c := g 1
  have hcm : ∀ t ∈ Icc (0 : ℝ) 1, c * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg hc.le ht.1, mul_le_one₀ (hmem 1 z1).2 ht.1 ht.2⟩
  obtain ⟨φ, hφ, hφ0, hφ1, hφe⟩ := exists_isIncrDiffeo_of_image_subset
    (α := fun t => α (c * t)) (hα.comp (contDiff_const.mul contDiff_id)) hβ
    (fun t ht t' ht' h => mul_left_cancel₀ hc.ne' (hαi (hcm t ht) (hcm t' ht') h)) hβi
    (fun t ht => by
      rw [deriv_comp_mul_left]
      exact smul_ne_zero hc.ne' (hαd _ (hcm t ht))) hβd
    (by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨g t / c, ⟨div_nonneg (hmem t ht).1 hc.le,
        (div_le_one hc).2 (hmono.monotoneOn ht z1 ht.2)⟩, ?_⟩
      change α (c * (g t / c)) = β t
      rw [mul_div_cancel₀ _ hc.ne', heq t ht])
    (by rw [mul_zero, h0]) (by rw [mul_one, heq 1 z1])
  refine ⟨fun t => c * φ t, ⟨contDiff_const.mul hφ.contDiff, fun t => ?_, fun y => ?_⟩,
    (congrArg (c * ·) hφ0).trans (mul_zero c),
    ((congrArg (c * ·) hφ1).trans (mul_one c)).trans_le (hmem 1 z1).2, hφe⟩
  · rw [deriv_const_mul _ (hφ.hasDerivAt t).differentiableAt]
    exact mul_pos hc (hφ.deriv_pos t)
  · obtain ⟨t, ht⟩ := hφ.surjective (y / c)
    exact ⟨t, (congrArg (c * ·) ht).trans (mul_div_cancel₀ y hc.ne')⟩

/-- A smooth arc that ends at the end of another one and runs inside its image is the other one
from some parameter on, after an increasing change of parameter. -/
theorem exists_isIncrDiffeo_of_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : ℝ → E} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hαi : InjOn α (Icc (0 : ℝ) 1))
    (hβi : InjOn β (Icc (0 : ℝ) 1)) (hαd : ∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0)
    (hβd : ∀ t ∈ Icc (0 : ℝ) 1, deriv β t ≠ 0)
    (hsub : β '' Icc (0 : ℝ) 1 ⊆ α '' Icc (0 : ℝ) 1) (h1 : β 1 = α 1) :
    ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 1 = 1 ∧ 0 ≤ φ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, β t = α (φ t) := by
  have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have hr : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  obtain ⟨φ, hφ, hφ0, hφ1, hφe⟩ := exists_isIncrDiffeo_of_start
    (α := fun t => α (1 - t)) (β := fun t => β (1 - t)) (hα.comp hr) (hβ.comp hr)
    (fun t ht t' ht' h => sub_right_injective (hαi (hI ht) (hI ht') h))
    (fun t ht t' ht' h => sub_right_injective (hβi (hI ht) (hI ht') h))
    (fun t ht => by
      rw [deriv_comp_const_sub]
      exact neg_ne_zero.2 (hαd _ (hI ht)))
    (fun t ht => by
      rw [deriv_comp_const_sub]
      exact neg_ne_zero.2 (hβd _ (hI ht)))
    (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨u, hu, e⟩ := hsub (mem_image_of_mem β (hI ht))
      exact ⟨1 - u, hI hu, by simpa using e⟩)
    (by simpa using h1)
  refine ⟨fun t => 1 - φ (1 - t), hφ.revParam_conj true, ?_, ?_, fun t ht => ?_⟩
  · simp [hφ0]
  · simpa using hφ1
  · simpa using hφe (1 - t) (hI ht)

variable {m : ℕ}

/-- The tangle `T'`, moved up by `δ`, is the part of the tangle `T` between the levels `δ` and
`δ + T'.height`: the increasing change of parameter `φ i` makes the `i`-th strand of `T'` a part of
the `i`-th strand of `T`, and these parts contain all points of `T` between the two levels. -/
structure IsSlab (T' T : TangleB m 0) (δ : ℝ) (φ : Fin m → ℝ → ℝ) : Prop where
  diffeo : ∀ i, IsIncrDiffeo (φ i)
  mem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, φ i s ∈ Icc (0 : ℝ) 1
  arc_eq : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, T.arc i (φ i s) = T'.arc i s + (0, 0, δ)
  onto : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arcHeight i t ∈ Ioo δ (δ + T'.height) →
    ∃ s ∈ Icc (0 : ℝ) 1, φ i s = t

/-- The value of an increasing change of parameter between its values at `0` and `1` is taken
between `0` and `1`. -/
theorem exists_mem_Icc_of_isIncrDiffeo {φ : ℝ → ℝ} (hφ : IsIncrDiffeo φ) {t : ℝ} (h0 : φ 0 ≤ t)
    (h1 : t ≤ φ 1) : ∃ s ∈ Icc (0 : ℝ) 1, φ s = t := by
  obtain ⟨s, rfl⟩ := hφ.surjective t
  exact ⟨s, ⟨hφ.strictMono.le_iff_le.1 h0, hφ.strictMono.le_iff_le.1 h1⟩, rfl⟩

/-- The factors of a product of string links are slabs of it: the first one is the part above the
height of the second one, and the second one is the part below. Every strand of the product is
the strand of the upper part followed by that of the lower part. -/
theorem exists_isSlab {p : Fin m → ℝ} {T₁ T₂ T : TangleB m 0} (h₁ : T₁.IsStringLink p)
    (h₂ : T₂.IsStringLink p) (hT : T.IsStringLink p) (h : IsProduct T₁ T₂ T) :
    ∃ φ ψ : Fin m → ℝ → ℝ, IsSlab T₁ T T₂.height φ ∧ IsSlab T₂ T 0 ψ ∧
      ∀ i, φ i 0 = 0 ∧ φ i 1 = ψ i 0 ∧ ψ i 1 = 1 := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinj : ∀ (L : TangleB m 0) i, InjOn (L.arc i) (Icc (0 : ℝ) 1) := fun L i t ht t' ht' e =>
    (L.arc_injective i i t ht t' ht' e).2
  have hsub := fun i => union_subset_iff.1 (h.subset_arc_of_descending h₁.2 h₂.2 i (hT.2 i).1)
  have hφ : ∀ i, ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 ≤ 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, T₁.arc i t + (0, 0, T₂.height) = T.arc i (φ t) := fun i =>
    exists_isIncrDiffeo_of_start (T.arc_contDiff i) ((T₁.arc_contDiff i).add contDiff_const)
      (hinj T i) (fun t ht t' ht' e => hinj T₁ i ht ht' (add_right_cancel e))
      (T.arc_deriv_ne_zero i)
      (fun t ht => by
        rw [deriv_add_const]
        exact T₁.arc_deriv_ne_zero i t ht)
      ((image_image _ _ _).symm.trans_subset (hsub i).2)
      (by
        rw [(h₁.2 i).1, (hT.2 i).1, h.2.2.1]
        simp)
  have hψ : ∀ i, ∃ ψ : ℝ → ℝ, IsIncrDiffeo ψ ∧ ψ 1 = 1 ∧ 0 ≤ ψ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, T₂.arc i t = T.arc i (ψ t) := fun i =>
    exists_isIncrDiffeo_of_end (T.arc_contDiff i) (T₂.arc_contDiff i) (hinj T i) (hinj T₂ i)
      (T.arc_deriv_ne_zero i) (T₂.arc_deriv_ne_zero i) (hsub i).1 (by rw [(h₂.2 i).2, (hT.2 i).2])
  choose φ hφ hφ0 hφ1 hφe using hφ
  choose ψ hψ hψ1 hψ0 hψe using hψ
  have hφm : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, φ i s ∈ Icc (0 : ℝ) 1 := fun i s hs =>
    ⟨(hφ0 i).symm.trans_le ((hφ i).strictMono.monotone hs.1),
      ((hφ i).strictMono.monotone hs.2).trans (hφ1 i)⟩
  have hψm : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ψ i s ∈ Icc (0 : ℝ) 1 := fun i s hs =>
    ⟨(hψ0 i).trans ((hψ i).strictMono.monotone hs.1),
      ((hψ i).strictMono.monotone hs.2).trans_eq (hψ1 i)⟩
  have hmid : ∀ i, φ i 1 = ψ i 0 := fun i => by
    refine hinj T i (hφm i 1 z1) (hψm i 0 z0) ?_
    rw [← hφe i 1 z1, ← hψe i 0 z0, (h₁.2 i).2, (h₂.2 i).1]
    simp
  refine ⟨φ, ψ, ⟨hφ, hφm, fun i s hs => (hφe i s hs).symm, fun i t ht hh => ?_⟩,
    ⟨hψ, hψm, fun i s hs => by rw [← hψe i s hs]; simp, fun i t ht hh => ?_⟩,
    fun i => ⟨hφ0 i, hmid i, hψ1 i⟩⟩
  · refine exists_mem_Icc_of_isIncrDiffeo (hφ i) ((hφ0 i).trans_le ht.1) ?_
    by_contra hlt
    obtain ⟨s, hs, rfl⟩ := exists_mem_Icc_of_isIncrDiffeo (hψ i) (t := t)
      ((hmid i).symm.trans_le (not_le.1 hlt).le) (ht.2.trans_eq (hψ1 i).symm)
    have h1 : T.arcHeight i (ψ i s) = T₂.arcHeight i s :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hψe i s hs).symm
    exact not_lt.2 (T₂.arcHeight_mem_Icc i hs).2 (h1 ▸ hh.1)
  · refine exists_mem_Icc_of_isIncrDiffeo (hψ i) ?_ (ht.2.trans_eq (hψ1 i).symm)
    by_contra hlt
    obtain ⟨s, hs, rfl⟩ := exists_mem_Icc_of_isIncrDiffeo (hφ i) (t := t)
      ((hφ0 i).trans_le ht.1) ((not_le.1 hlt).le.trans_eq (hmid i).symm)
    have h1 : T.arcHeight i (φ i s) = T₁.arcHeight i s + T₂.height :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hφe i s hs).symm
    have h2 := (T₁.arcHeight_mem_Icc i hs).1
    have h3 := hh.2
    rw [h1] at h3
    linarith

end FurtherTheory.StringLinkIntegral

end
