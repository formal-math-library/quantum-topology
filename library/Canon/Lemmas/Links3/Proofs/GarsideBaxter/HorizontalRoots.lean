/-
The horizontal roots of a Coxeter element of an affine Coxeter group.
-/
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Arc
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Basic
import Canon.Lemmas.Links3.Coxeter.HorizontalRoot
import Canon.Lemmas.Links3.Proofs.Coxeter.ArtinRoots
import Canon.Lemmas.Links3.Proofs.Coxeter.RootReflections
import Canon.Published3.Coxeter.HorizontalRoot

/-!
# Horizontal roots of an affine Coxeter element

The proofs about an affine Coxeter element `c` call a positive root horizontal if its Euler form
with the radical vector `δ` vanishes. These are the positive roots of the horizontal reflections,
those orthogonal to the direction of the Coxeter axis of `c`: if `c v - v = t δ`, then `v` pairs
with a root `α` to `t` times the Euler form of `δ` and `α`, and some `v` has `t ≠ 0`.

A horizontal system of `c` is a set of horizontal roots with the combinatorics of oriented cycles.
It is the set of the simple horizontal roots.

## Main results

* `Published3.Links.HorizontalRoots.isHorizontalRoot_iff`
* `Published3.Links.HorizontalRoots.coe_simples_eq`
-/

open GarsideBaxter

namespace Published3.Links.HorizontalRoots

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}

section

variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM in
/-- A vector is in the direction of the axis if the Coxeter element moves it by a multiple of the
radical vector. -/
theorem mem_axisDirection_iff {v : B → ℝ} :
    v ∈ Coxeter.axisDirection M (M.toCoxeterSystem.wordProd l) ↔
      ∃ t : ℝ, t • nullVector M =
        M.titsRepresentation (M.toCoxeterSystem.wordProd l) v - v := by
  rw [← Submodule.mem_span_singleton, ← ker_cartanForm_eq_span_nullVector hM, LinearMap.mem_ker,
    RootReflections.cartanForm_eq, LinearMap.smul_apply, smul_eq_zero_iff_right two_ne_zero]
  rfl

include hl hmem in
/-- A vector moved by a multiple of the radical vector pairs with every vector to that multiple of
the Euler form. -/
theorem bilinearForm_eq_of_smul_eq {v α : B → ℝ} {t : ℝ}
    (h : t • nullVector M = M.titsRepresentation (M.toCoxeterSystem.wordProd l) v - v) :
    2 * Coxeter.bilinearForm M v α = t * nullForm M l α := by
  have h1 := eulerForm_coxeter_sub M hl hmem α v
  rw [← h, map_smul, eulerForm_nullVector_right hmem, cartanForm_comm,
    RootReflections.cartanForm_eq] at h1
  simp only [smul_eq_mul, LinearMap.smul_apply] at h1
  linarith

include hM hl hmem in
/-- Some vector is moved by a nonzero multiple of the radical vector. -/
theorem exists_smul_eq : ∃ (v : B → ℝ) (t : ℝ), t ≠ 0 ∧
    t • nullVector M = M.titsRepresentation (M.toCoxeterSystem.wordProd l) v - v := by
  obtain ⟨p, κ, -, hκ, h⟩ := exists_transvection hM hl hmem
  obtain ⟨s⟩ := hM.1.nonempty
  refine ⟨∑ n ∈ Finset.range p, M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n)
    (projectiveRoot M l s), κ * nullVector M s, (mul_pos hκ (nullVector_pos hM s)).ne', ?_⟩
  have hterm : ∀ n : ℕ, M.titsRepresentation (M.toCoxeterSystem.wordProd l)
      (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) (projectiveRoot M l s)) =
      M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ (n + 1)) (projectiveRoot M l s) :=
    fun n => by rw [pow_succ', map_mul, Module.End.mul_apply]
  have h1 := h 1 (projectiveRoot M l s)
  rw [mul_one, zpow_natCast, eulerForm_projectiveRoot M hl hmem] at h1
  rw [map_sum, Finset.sum_congr rfl fun n _ => hterm n, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub fun n => M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n)
      (projectiveRoot M l s), h1]
  simp

include hM hl hmem in
/-- **The horizontal roots of the proofs are the positive roots of the horizontal reflections.** -/
theorem isHorizontalRoot_iff {α : B → ℝ} : IsHorizontalRoot M l α ↔
    α ∈ Coxeter.rootsAlong M (Coxeter.horizontalRootSystem M (M.toCoxeterSystem.wordProd l)) ∧
      0 ≤ α := by
  have key : nullForm M l α = 0 ↔
      ∀ v ∈ Coxeter.axisDirection M (M.toCoxeterSystem.wordProd l),
        Coxeter.bilinearForm M v α = 0 := by
    refine ⟨fun h v hv => ?_, fun h => ?_⟩
    · obtain ⟨t, ht⟩ := (mem_axisDirection_iff hM).1 hv
      have := bilinearForm_eq_of_smul_eq hl hmem (α := α) ht
      rw [h, mul_zero] at this
      linarith
    · obtain ⟨v, t, ht, hv⟩ := exists_smul_eq hM hl hmem
      have := bilinearForm_eq_of_smul_eq hl hmem (α := α) hv
      rw [h v ((mem_axisDirection_iff hM).2 ⟨t, hv⟩), mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left ht
  rw [IsHorizontalRoot, key, CoxeterRoots.isRoot_iff_mem_rootSystem,
    Coxeter.mem_rootsAlong_horizontalRootSystem]
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

include hM hl hmem in
/-- Every simple of a horizontal system vanishes at a coordinate of a rotation. -/
theorem exists_coordAt_eq_zero_of_mem (H : HorizontalSystem M l) {g : B → ℝ}
    (hg : g ∈ H.simples) : ∃ (n : ℤ) (s : B), coordAt M l n s g = 0 := by
  obtain ⟨n, s, h⟩ := H.exists_coordAt {g} (Finset.singleton_subset_iff.2 hg) fun x hx => by
    rw [Finset.mem_singleton] at hx
    subst hx
    refine ⟨1, fun h1 => ?_⟩
    obtain ⟨t, ht⟩ := H.eq_smul_nullVector_of_shift_eq hmem hM hl (Finset.mem_singleton.1 h1)
    have h2 := (H.isRoot x hg).cartanForm_self
    rw [(cartanForm_self_eq_zero_iff hM).2 ⟨t, ht⟩] at h2
    norm_num at h2
  exact ⟨n, s, h g (Finset.mem_singleton_self g)⟩

include hM hl hmem in
/-- Let the simple `g` vanish at a coordinate of a rotation. A nonnegative combination of other
positive horizontal roots, if it is not zero and vanishes there, involves another simple. -/
theorem exists_combination_of_mem_span (H : HorizontalSystem M l) {n : ℤ} {s : B} {g x : B → ℝ}
    (hg : g ∈ H.zeroSet n s)
    (hx : x ∈ Submodule.span NNReal ({β | IsHorizontalRoot M l β} \ {g})) :
    0 ≤ coordAt M l n s x ∧ (coordAt M l n s x = 0 → ∃ b : (B → ℝ) → ℝ, (∀ h, 0 ≤ b h) ∧
      x = ∑ h ∈ H.zeroSet n s, b h • h ∧
        (x = 0 ∨ ∃ h ∈ H.zeroSet n s, h ≠ g ∧ 0 < b h)) := by
  induction hx using Submodule.span_induction with
  | mem β hβ =>
    refine ⟨(hβ.1.apply_coxeter_pow hM hl hmem n).2.1 s, fun hz => ?_⟩
    obtain ⟨b, hb, h⟩ := H.exists_combination_zeroSet hβ.1.1 hβ.1.2.1 hβ.1.2.2 hz
    refine ⟨b, hb, h, Or.inr ?_⟩
    by_contra! hne
    rw [Finset.sum_eq_single_of_mem g hg fun h hh hn => by
      rw [le_antisymm (hne h hh hn) (hb h), zero_smul]] at h
    have h1 := hβ.1.1.cartanForm_self
    rw [h, map_smul, map_smul, LinearMap.smul_apply,
      (H.isRoot g (Finset.mem_filter.1 hg).1).cartanForm_self, smul_eq_mul, smul_eq_mul] at h1
    have h2 : b g = 1 := by nlinarith [hb g]
    exact hβ.2 (by rw [h, h2, one_smul]; rfl)
  | zero => exact ⟨by simp, fun _ => ⟨0, fun _ => le_rfl, by simp, Or.inl rfl⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨by rw [map_add]; exact add_nonneg hx.1 hy.1, fun hz => ?_⟩
    rw [map_add] at hz
    obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg hx.1 hy.1).1 hz
    obtain ⟨b, hb, hbx, hx'⟩ := hx.2 hx0
    obtain ⟨d, hd, hdy, hy'⟩ := hy.2 hy0
    refine ⟨b + d, fun h => add_nonneg (hb h) (hd h), ?_, ?_⟩
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← hbx, ← hdy]
    · rcases hx' with hx' | ⟨h, hh, hne, hpos⟩
      · rcases hy' with hy' | ⟨h, hh, hne, hpos⟩
        · exact Or.inl (by rw [hx', hy', add_zero])
        · exact Or.inr ⟨h, hh, hne, add_pos_of_nonneg_of_pos (hb h) hpos⟩
      · exact Or.inr ⟨h, hh, hne, add_pos_of_pos_of_nonneg hpos (hd h)⟩
  | smul r x _ hx =>
    have hr : coordAt M l n s (r • x) = r * coordAt M l n s x := map_smul _ (r : ℝ) x
    refine ⟨hr ▸ mul_nonneg r.2 hx.1, fun hz => ?_⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨0, fun _ => le_rfl, by simp, Or.inl (zero_smul _ x)⟩
    · obtain ⟨b, hb, hbx, hx'⟩ := hx.2 ((mul_eq_zero.1 (hr ▸ hz)).resolve_left
        (NNReal.coe_ne_zero.2 hr0))
      refine ⟨fun h => r * b h, fun h => mul_nonneg r.2 (hb h), ?_, hx'.imp (fun h => ?_) ?_⟩
      · simp only [mul_smul, ← Finset.smul_sum, ← hbx]
        rfl
      · rw [h, smul_zero]
      · rintro ⟨h, hh, hne, hpos⟩
        exact ⟨h, hh, hne, mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr0)) hpos⟩

include hM hl hmem in
/-- **The simples of a horizontal system are the simple horizontal roots.** -/
theorem coe_simples_eq (H : HorizontalSystem M l) : (H.simples : Set (B → ℝ)) =
    Coxeter.simpleHorizontalRoots M (M.toCoxeterSystem.wordProd l) := by
  have hset : {β ∈ Coxeter.rootsAlong M
      (Coxeter.horizontalRootSystem M (M.toCoxeterSystem.wordProd l)) | 0 ≤ β} =
        {β | IsHorizontalRoot M l β} :=
    Set.ext fun β => (isHorizontalRoot_iff hM hl hmem).symm
  refine Set.Subset.antisymm (fun g hg => ?_) fun α hα => ?_
  · have hhor : IsHorizontalRoot M l g := ⟨H.isRoot g hg, H.nonneg g hg, H.defect g hg⟩
    refine ⟨((isHorizontalRoot_iff hM hl hmem).1 hhor).1, hhor.2.1, fun hspan => ?_⟩
    rw [hset] at hspan
    obtain ⟨n, s, hz⟩ := exists_coordAt_eq_zero_of_mem hM hl hmem H hg
    have hgz : g ∈ H.zeroSet n s := Finset.mem_filter.2 ⟨hg, hz⟩
    obtain ⟨b, hb, hgb, h0 | ⟨h, hh, hne, hpos⟩⟩ :=
      (exists_combination_of_mem_span hM hl hmem H hgz hspan).2 hz
    · exact hhor.1.not_nonpos hhor.2.1 h0.le
    · refine hpos.ne' ?_
      rw [H.eq_of_sum_eq hmem (H.proper_zeroSet hmem hM hl n s)
        (b' := fun h => if h = g then 1 else 0) (hgb.symm.trans ?_) h hh, if_neg hne]
      simp [ite_smul, hgz]
  · by_contra hnot
    have hhor := (isHorizontalRoot_iff hM hl hmem).2 ⟨hα.1, hα.2.1⟩
    obtain ⟨b, hb, h⟩ := H.exists_combination α hhor.1 hhor.2.1 hhor.2.2
    refine hα.2.2 ?_
    rw [hset]
    have : ∑ g ∈ H.simples, b g • g ∈
        Submodule.span NNReal ({β | IsHorizontalRoot M l β} \ {α}) :=
      Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ (⟨b g, hb g⟩ : NNReal)
        (Submodule.subset_span ⟨⟨H.isRoot g hg, H.nonneg g hg, H.defect g hg⟩, fun he =>
          hnot (he ▸ hg)⟩)
    rwa [← h] at this

end

end Published3.Links.HorizontalRoots
