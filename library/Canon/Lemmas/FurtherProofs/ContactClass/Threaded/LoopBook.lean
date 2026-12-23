/-
Open books with loops that are threaded through them or stay in the page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Bouquet
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.LoopStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Loops
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.PageUnion
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.ThreadedBook

/-!
# Open books with loops

Loops at one point are threaded through an open book with strips, or they stay in the page of the
strips and cross one strip each.

## Main definitions

* `FurtherProofs.ContactClass.IsLoopBook`: the open book with the loops.

## Main results

* `FurtherProofs.ContactClass.IsThreadedLoops.isLoopBook`: threaded loops off the strips.
* `FurtherProofs.ContactClass.IsLoopBook.exists_sumElim`: more loops in the page.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {κ ι : Type*}

/-- The loops `K k` at `w` are threaded through the open book with the strips `F`, with the phase
`φ` and the chords `c i`.  The root consists of the points of `K k` before the time `a k` and after
the time `b k`.  The loops with `a k = b k` stay in the root, and each of them crosses one strip. -/
structure IsLoopBook (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) (w : M) (K : κ → ℝ → M) (a b : κ → ℝ) (φ : M → ℝ) (S : Finset ι)
    (c : ι → ℝ → M) (τ : ι → ℝ) : Prop extends IsThreadedBook o T ρ δ F w (⋃ k, K k '' Icc 0 1)
      (⋃ k, K k '' (Icc 0 (a k) ∪ Icc (b k) 1)) φ S c τ where
  /-- The loops meet in one point only. -/
  isBouquet : IsBouquet w K
  /-- The times of the root are in order. -/
  le : ∀ k, 0 < a k ∧ a k ≤ b k ∧ b k < 1
  /-- The loops leave the root through the binding. -/
  mem_carrier_iff : ∀ k, ∀ u ∈ Icc 0 (a k) ∪ Icc (b k) 1,
    K k u ∈ L.carrier ↔ a k < b k ∧ (u = a k ∨ u = b k)
  /-- They are transverse to the binding. -/
  transverse : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, K k u ∈ L.carrier → ∃ f, IsAcross ρ f (K k u) ∧
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (K k u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K k) u (1 : ℝ))) ≠ 0
  /-- The loops in the root cross the strips. -/
  crossesStrips : CrossesStrips F K {k | a k < b k}

variable {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ}
  {F : Fin d → ℝ × ℝ → M} {w : M} {K : κ → ℝ → M} {a b : κ → ℝ} {φ : M → ℝ} {S : Finset ι}
  {c : ι → ℝ → M} {τ : ι → ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Threaded loops meet in one point only. -/
theorem IsThreadedLoops.isBouquet {B : Set M} {v : (x : M) → TangentSpace (𝓡 3) x}
    (h : IsThreadedLoops B ρ v w K a b φ S c τ) : IsBouquet w K :=
  ⟨h.contMDiff, h.mfderiv_ne_zero, h.apply_zero, h.apply_one, h.eq_of_eq⟩

/-- **Threaded loops off the strips** of an open book. -/
theorem IsThreadedLoops.isLoopBook {v : (x : M) → TangentSpace (𝓡 3) x}
    (h : IsThreadedLoops L.carrier ρ v w K a b φ S c τ) (hB : IsStripBook o T ρ δ F)
    (hρ : ∀ x ∈ L.carrier, ρ x = 0) (hw : w ∈ openPage L ρ)
    (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1))
    (hKF : ∀ k i, Disjoint (K k '' Icc 0 1) (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hv : IsTurningField L.carrier ρ v) : IsLoopBook o T ρ δ F w K a b φ S c τ := by
  have hlt : ∀ k, ¬k ∉ {k | a k < b k} := fun k h1 => h1 (h.lt k).2.1
  refine ⟨⟨hB, hρ, hw, hwF, fun i => (disjoint_iUnion_left.2 fun k => hKF k i).mono_left
    sdiff_subset, ⟨v, hv, h.isThreaded⟩, h.phase_ne_zero⟩, h.isBouquet,
    fun k => ⟨(h.lt k).1, (h.lt k).2.1.le, (h.lt k).2.2⟩, fun k u hu => ⟨fun hL => ?_, ?_⟩,
    h.transverse, fun k _ => hKF k, fun k hk => absurd hk (hlt k), fun k hk => absurd hk (hlt k),
    fun k hk => absurd hk (hlt k)⟩
  · refine ⟨(h.lt k).2.1, or_iff_not_imp_left.2 fun h1 => by_contra fun h2 =>
      h.apply_notMem k u (hu.imp (fun hu => ⟨hu.1, hu.2.lt_of_ne h1⟩) fun hu => ?_) hL⟩
    exact ⟨hu.1.lt_of_ne' h2, hu.2⟩
  · rintro ⟨-, rfl | rfl⟩
    exacts [h.apply_left_mem k, h.apply_right_mem k]

/-- **More loops in the page** of the strips.  The phase is changed off the old loops. -/
theorem IsLoopBook.exists_sumElim [T2Space M] [CompactSpace M] {κ' : Type*} [Finite κ']
    {K' : κ' → ℝ → M} (h : IsLoopBook o T ρ δ F w K a b φ S c τ) (hK : IsBouquet w (Sum.elim K' K))
    (hp : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, K' k u ∈ openPage L ρ)
    (hF : CrossesStrips F (Sum.elim K' K)
      {k | Sum.elim (fun _ => 1 / 2) a k < Sum.elim (fun _ => 1 / 2) b k}) :
    ∃ φ' : M → ℝ, (∀ x ∈ ⋃ k, K k '' Icc 0 1, φ' =ᶠ[𝓝 x] φ) ∧
      (∀ x ∈ ⋃ k, K' k '' Icc 0 1, φ' =ᶠ[𝓝 x] fun _ => 0) ∧
      IsLoopBook o T ρ δ F w (Sum.elim K' K) (Sum.elim (fun _ => 1 / 2) a)
        (Sum.elim (fun _ => 1 / 2) b) φ' S c τ := by
  obtain ⟨v, hv, ht⟩ := h.exists_isThreaded
  have hE : IsCompact (⋃ k, K' k '' Icc 0 1) := isCompact_iUnion fun k =>
    isCompact_Icc.image (hK.contMDiff (Sum.inl k)).continuous
  have hEp : ∀ x ∈ ⋃ k, K' k '' Icc 0 1, x ∉ L.carrier ∧ ρ x = -1 := fun x hx => by
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(hp k u hu).2, (hp k u hu).1⟩
  obtain ⟨φ', hφ, hφ', ht'⟩ := ht.exists_union h.phase_ne_zero hE.isClosed hEp (by
    rintro x ⟨hx, hx'⟩
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx'
    obtain ⟨l, u', hu', he⟩ := mem_iUnion.1 hx
    have hw : K' k u = w := by
      rcases hu.1.eq_or_lt with rfl | h0
      · exact hK.apply_zero (Sum.inl k)
      rcases hu.2.eq_or_lt with rfl | h1
      · exact hK.apply_one (Sum.inl k)
      · exact absurd (hK.eq_of_eq (Sum.inl k) (Sum.inr l) u ⟨h0, h1⟩ u' hu' he.symm).1 (by simp)
    rw [hw, ← h.isBouquet.apply_zero l]
    exact mem_iUnion.2 ⟨l, 0, Or.inl ⟨le_rfl, (h.le l).1.le⟩, rfl⟩)
  have hΓ : (⋃ k, Sum.elim K' K k '' Icc 0 1) = (⋃ k, K k '' Icc 0 1) ∪ ⋃ k, K' k '' Icc 0 1 := by
    rw [iUnion_sum, union_comm]
    rfl
  have hR : (⋃ k, Sum.elim K' K k '' (Icc 0 (Sum.elim (fun _ => 1 / 2) a k) ∪
      Icc (Sum.elim (fun _ => 1 / 2) b k) 1)) =
        (⋃ k, K k '' (Icc 0 (a k) ∪ Icc (b k) 1)) ∪ ⋃ k, K' k '' Icc 0 1 := by
    rw [iUnion_sum, union_comm]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  refine ⟨φ', hφ, hφ', ⟨h.isStripBook, h.apply_eq_zero, h.mem_openPage, h.notMem_strip, fun i => ?_,
    ?_, h.phase_ne_zero⟩, hK, ?_, ?_, ?_, hF⟩
  · rw [hΓ, hR]
    refine (h.disjoint_strip i).mono_left fun x hx => ?_
    exact ⟨hx.1.resolve_right fun h1 => hx.2 (Or.inr h1), fun h1 => hx.2 (Or.inl h1)⟩
  · rw [hΓ, hR]
    exact ⟨v, hv, ht'⟩
  · rintro (k | k)
    · norm_num
    · exact h.le k
  · rintro (k | k) u hu
    · have hu' : u ∈ Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 := hu
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hu'
      exact iff_of_false (hp k u hu').2 (by simp)
    · exact h.mem_carrier_iff k u hu
  · rintro (k | k) u hu hL
    · exact absurd hL (hp k u hu).2
    · exact h.transverse k u hu hL

end FurtherProofs.ContactClass
