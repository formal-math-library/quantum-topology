/-
Loops that cross the strips of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwists
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualLoops

/-!
# Loops across strips

Loops cross the strips of an open book, one strip each, or miss them.  They do so as well after a
half twist whose new strip is crossed by at most one loop.

## Main definitions

* `FurtherProofs.ContactClass.CrossesStrips F γ J`: the loops `γ k` with `k ∉ J` cross the strips.

## Main results

* `FurtherProofs.ContactClass.CrossesStrips.sumElim`: loops with other loops off the strips.
* `FurtherProofs.ContactClass.CrossesStrips.congr`: loops moved off the strips.
* `FurtherProofs.ContactClass.CrossesStrips.of_addsStrip`: the strips after a half twist.
* `ContactClass.IsDualLoops.crossesStrips`: dual loops.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- Each loop `γ k` with `k ∉ J` crosses one of the strips `F i`, forward and in the middle, and
different loops cross different strips.  The loops with `k ∈ J` miss the strips. -/
structure CrossesStrips {M κ : Type*} {d : ℕ} (F : Fin d → ℝ × ℝ → M) (γ : κ → ℝ → M) (J : Set κ) :
    Prop where
  /-- The loops with `k ∈ J` miss the strips. -/
  disjoint : ∀ k ∈ J, ∀ i, Disjoint (γ k '' Icc 0 1) (F i '' (Icc 0 1 ×ˢ Icc (-1) 1))
  /-- The other loops meet the halves of the strips about their middle lines in the middle only. -/
  eq_half : ∀ k ∉ J, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
    γ k u = F i p → p.1 = 1 / 2
  /-- Different loops meet different strips. -/
  eq_iff : ∀ k ∉ J, ∀ k' ∉ J, ∀ i i', ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
    ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
        γ k u = F i p → γ k' u' = F i' p' → (k = k' ↔ i = i')
  /-- The loops with `k ∉ J` cross a strip forward. -/
  exists_crossing : ∀ k ∉ J, ∃ i, ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ → ℝ,
    (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ θ u) ∧ θ u₀ = 0 ∧ 0 < deriv θ u₀ ∧
      ∀ᶠ u in 𝓝 u₀, γ k u = F i (1 / 2, θ u)

/-- Loops that cross the strips, and other loops that miss them. -/
theorem CrossesStrips.sumElim {M κ κ' : Type*} {d : ℕ} {F : Fin d → ℝ × ℝ → M} {γ : κ → ℝ → M}
    {γ' : κ' → ℝ → M} (h : CrossesStrips F γ ∅)
    (h' : ∀ k i, Disjoint (γ' k '' Icc 0 1) (F i '' (Icc 0 1 ×ˢ Icc (-1) 1))) :
    CrossesStrips F (Sum.elim γ γ') (range Sum.inr) := by
  have hinr : ∀ k : κ', ¬Sum.inr k ∉ range (Sum.inr : κ' → κ ⊕ κ') := fun k h => h ⟨k, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ i
    exact h' k i
  · rintro (k | k) hk
    exacts [h.eq_half k (notMem_empty k), absurd hk (hinr k)]
  · rintro (k | k) hk (k' | k') hk'
    · exact fun i i' u hu u' hu' p hp p' hp' he he' => Sum.inl_injective.eq_iff.trans
        (h.eq_iff k (notMem_empty k) k' (notMem_empty k') i i' u hu u' hu' p hp p' hp' he he')
    exacts [absurd hk' (hinr k'), absurd hk (hinr k), absurd hk (hinr k)]
  · rintro (k | k) hk
    exacts [h.exists_crossing k (notMem_empty k), absurd hk (hinr k)]

/-- Loops that do not cross the strips may be moved off them. -/
theorem CrossesStrips.congr {M κ : Type*} {d : ℕ} {F : Fin d → ℝ × ℝ → M} {γ γ' : κ → ℝ → M}
    {J : Set κ} (h : CrossesStrips F γ J)
    (hJ : ∀ k ∈ J, ∀ i, Disjoint (γ' k '' Icc 0 1) (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hJ' : ∀ k ∉ J, ∀ u ∈ Icc (0 : ℝ) 1, γ' k u = γ k u) : CrossesStrips F γ' J where
  disjoint := hJ
  eq_half k hk i u hu p hp he := h.eq_half k hk i u hu p hp ((hJ' k hk u hu).symm.trans he)
  eq_iff k hk k' hk' i i' u hu u' hu' p hp p' hp' he he' := h.eq_iff k hk k' hk' i i' u hu u' hu' p
    hp p' hp' ((hJ' k hk u hu).symm.trans he) ((hJ' k' hk' u' hu').symm.trans he')
  exists_crossing k hk := by
    obtain ⟨i, u₀, hu₀, θ, hθ, hθ0, hθ', he⟩ := h.exists_crossing k hk
    refine ⟨i, u₀, hu₀, θ, hθ, hθ0, hθ', ?_⟩
    filter_upwards [he, Icc_mem_nhds hu₀.1 hu₀.2] with u h1 h2 using (hJ' k hk u h2).trans h1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : M} {n n' d : ℕ}
  {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {T' : Knot.Tube L'}
  {ρ ρ' : M → ℂ} {F : Fin d → ℝ × ℝ → M} {F' : Fin (d + 1) → ℝ × ℝ → M} {κ : Type*} {γ : κ → ℝ → M}
  {J J' : Set κ}

/-- **The strips after a half twist** whose new strip is crossed by at most one loop. -/
theorem CrossesStrips.of_addsStrip (h : CrossesStrips F γ J) (hadd : AddsStrip o w T ρ F T' ρ' F')
    (hJ : J' ⊆ J) (hJ' : (J \ J').Subsingleton)
    (hlast : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      γ k u = F' (Fin.last d) p → k ∈ J \ J' ∧ p.1 = 1 / 2)
    (hcross : ∀ k ∈ J \ J', ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ → ℝ, (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ θ u) ∧
      θ u₀ = 0 ∧ 0 < deriv θ u₀ ∧ ∀ᶠ u in 𝓝 u₀, γ k u = F' (Fin.last d) (1 / 2, θ u)) :
    CrossesStrips F' γ J' := by
  have hbox : Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))
  have hnew : ∀ k ∉ J', ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      γ k u = F' i p → k ∈ J \ J' ∧ i = Fin.last d ∧ p.1 = 1 / 2 ∨ k ∉ J ∧ p.1 = 1 / 2 ∧
        ∃ i', i = Fin.castSucc i' ∧ ∃ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
          γ k u = F i' p' := fun k hk i => by
    refine Fin.lastCases (fun u hu p hp he => Or.inl ?_) (fun i' u hu p hp he => Or.inr ?_) i
    · exact ⟨(hlast k u hu p (hbox hp) he).1, rfl, (hlast k u hu p (hbox hp) he).2⟩
    · have hkJ : k ∉ J := fun hkJ => Set.disjoint_left.1 (h.disjoint k hkJ i') ⟨u, hu, rfl⟩
        ((hadd.image_castSucc i' _).subset ⟨p, hbox hp, he.symm⟩)
      obtain ⟨q, -, hq, hq0, hq1, hq2, hF'⟩ := hadd.exists_castSucc_eq i'
      rw [hF'] at he
      have hp' : (q p.1, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) :=
        ⟨⟨hq0 ▸ hq.monotone hp.1.1, hq1 ▸ hq.monotone hp.1.2⟩, hp.2⟩
      exact ⟨hkJ, hq.injective ((h.eq_half k hkJ i' u hu _ hp' he).trans hq2.symm), i', rfl, _, hp',
        he⟩
  refine ⟨fun k hk i => ?_, fun k hk i u hu p hp he => ?_,
    fun k hk k' hk' i i' u hu u' hu' p hp p' hp' he he' => ?_, fun k hk => ?_⟩
  · refine Fin.lastCases (Set.disjoint_left.2 ?_) (fun i => ?_) i
    · rintro _ ⟨u, hu, rfl⟩ ⟨p, hp, he⟩
      exact (hlast k u hu p hp he.symm).1.2 hk
    · rw [hadd.image_castSucc]
      exact h.disjoint k (hJ hk) i
  · rcases hnew k hk i u hu p hp he with ⟨-, -, h1⟩ | ⟨-, h1, -⟩ <;> exact h1
  · rcases hnew k hk i u hu p hp he with ⟨h1, rfl, -⟩ | ⟨h1, -, m, rfl, q, hq, he₁⟩ <;>
      rcases hnew k' hk' i' u' hu' p' hp' he' with ⟨h1', rfl, -⟩ | ⟨h1', -, m', rfl, q', hq', he₁'⟩
    · exact iff_of_true (hJ' h1 h1') rfl
    · exact iff_of_false (fun h0 => h1' (h0 ▸ h1.1)) (Fin.castSucc_lt_last m').ne'
    · exact iff_of_false (fun h0 => h1 (h0 ▸ h1'.1)) (Fin.castSucc_lt_last m).ne
    · exact (h.eq_iff k h1 k' h1' m m' u hu u' hu' q hq q' hq' he₁ he₁').trans
        Fin.castSucc_inj.symm
  · by_cases hkJ : k ∈ J
    · exact ⟨Fin.last d, hcross k ⟨hkJ, hk⟩⟩
    · obtain ⟨i, u₀, hu₀, θ, hθ, hθ0, hθ', he⟩ := h.exists_crossing k hkJ
      obtain ⟨q, -, -, -, -, hq, hF'⟩ := hadd.exists_castSucc_eq i
      exact ⟨i.castSucc, u₀, hu₀, θ, hθ, hθ0, hθ', he.mono fun u hu => by rw [hF', hq, hu]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Dual loops** cross their strips. -/
theorem _root_.ContactClass.IsDualLoops.crossesStrips {g : Fin d → ℝ → M} {π : M → ℂ}
    (h : ContactClass.IsDualLoops π L F w g) : CrossesStrips F g ∅ where
  disjoint k hk := absurd hk (notMem_empty k)
  eq_half k _ i u hu p hp he := (h.eq_of_mem_strip k i u hu p hp he).2
  eq_iff k _ k' _ i i' u hu u' hu' p hp p' hp' he he' := by
    rw [(h.eq_of_mem_strip k i u hu p hp he).1, (h.eq_of_mem_strip k' i' u' hu' p' hp' he').1]
  exists_crossing k _ := by
    obtain ⟨c, hc, he⟩ := h.exists_crossing k
    have h1 : Tendsto (fun u : ℝ => u - 1 / 2) (𝓝 (1 / 2)) (𝓝 0) := by
      simpa using (continuous_sub_right (1 / 2 : ℝ)).tendsto (1 / 2)
    refine ⟨k, 1 / 2, by norm_num, fun u => c * (u - 1 / 2), Eventually.of_forall fun u =>
      contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const), by simp, ?_, ?_⟩
    · have h2 : HasDerivAt (fun u : ℝ => c * (u - 1 / 2)) (c * 1) (1 / 2) :=
        ((hasDerivAt_id _).sub_const _).const_mul c
      rwa [h2.deriv, mul_one]
    · filter_upwards [h1.eventually he] with u hu
      rw [← hu, add_sub_cancel]

end FurtherProofs.ContactClass
