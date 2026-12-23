/-
Threaded sets after a change of the open book near a chord.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Across

/-!
# Changes of the open book near a chord

If an open book is changed near a chord of a threaded set, and the set is positive there for the new
book, then it is threaded through the new book with one chord less.

## Main results

* `ContactClass.IsChord.of_agree`: chords survive changes away from them.
* `ContactClass.IsThreaded.exists_nhds`: the change near a chord.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A neighbourhood of the unit interval contains a larger interval. -/
theorem exists_Ioo_subset {U : Set ℝ} (hU : IsOpen U) (h : Icc 0 1 ⊆ U) :
    ∃ η > 0, Ioo (-η) (1 + η) ⊆ U := by
  obtain ⟨a, ha, ha'⟩ := Metric.isOpen_iff.1 hU 0 (h ⟨le_rfl, zero_le_one⟩)
  obtain ⟨b, hb, hb'⟩ := Metric.isOpen_iff.1 hU 1 (h ⟨zero_le_one, le_rfl⟩)
  refine ⟨min a b, lt_min ha hb, fun x hx => ?_⟩
  rcases lt_or_ge x 0 with h0 | h0
  · refine ha' ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h0]
    linarith [hx.1, min_le_left a b]
  rcases le_or_gt x 1 with h1 | h1
  · exact h ⟨h0, h1⟩
  · refine hb' ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h1)]
    linarith [hx.2, min_le_right a b]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {B B' K : Set M} {π π' : M → ℂ} {v v' : (x : M) → TangentSpace (𝓡 3) x} {φ : M → ℝ} {Γ T : Set M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Points off the change stay positive. -/
theorem mem_positivePart_of_agree (hK : ∀ x ∉ K, (x ∈ B' ↔ x ∈ B) ∧ π' x = π x) {x : M}
    (hx : x ∉ K) (h : x ∈ positivePart B π φ Γ) : x ∈ positivePart B' π' φ Γ :=
  ⟨h.1, fun hB => h.2.1 ((hK x hx).1.1 hB), (hK x hx).2.trans h.2.2⟩

/-- Chords survive changes of the open book away from them. -/
theorem IsChord.of_agree {c : ℝ → M} {τ : ℝ} (h : IsChord B π φ Γ c τ) (hKc : IsClosed K)
    (hK : ∀ x ∉ K, (x ∈ B' ↔ x ∈ B) ∧ π' x = π x) (hd : Disjoint (c '' Icc 0 1) K) :
    IsChord B' π' φ Γ c τ := by
  have hoff : ∀ s ∈ Icc (0 : ℝ) 1, c s ∉ K := fun s hs hsK =>
    Set.disjoint_left.1 hd (mem_image_of_mem c hs) hsK
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨h.mfderiv_ne_zero, h.injOn, (hK _ (hoff 0 h0)).1.2 h.apply_zero_mem,
    (hK _ (hoff 1 h1)).1.2 h.apply_one_mem, fun s hs => ?_, fun s hs => ?_, h.phase_eq, h.subset,
    ?_⟩
  · have h2 := hK _ (hoff s (Ioo_subset_Icc_self hs))
    exact ⟨fun hB => (h.page s hs).1 (h2.1.1 hB), h2.2.trans (h.page s hs).2⟩
  · obtain ⟨f, hf, hf'⟩ := h.transverse s hs
    have h2 : c s ∉ K := hoff s (by rcases hs with rfl | rfl <;> assumption)
    exact ⟨f, hf.congr (eventually_of_mem (hKc.isOpen_compl.mem_nhds h2) fun x hx => (hK x hx).2),
      hf'⟩
  · obtain ⟨η, hη, hsm, hpos, hε⟩ := h.exists_nhds
    obtain ⟨ζ, hζ, hζK⟩ := exists_Ioo_subset
      (hsm.continuousOn.isOpen_inter_preimage isOpen_Ioo hKc.isOpen_compl)
      fun s hs => ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hoff s hs⟩
    have hζη : Ioo (-ζ) (1 + ζ) ⊆ Ioo (-η) (1 + η) := fun s hs => (hζK hs).1
    refine ⟨ζ, hζ, hsm.mono hζη, fun s hs => ?_, hε⟩
    have hs' : s ∈ Ioo (-ζ) (1 + ζ) := by
      rcases hs with hs | hs
      · exact ⟨hs.1, by linarith [hs.2]⟩
      · exact ⟨by linarith [hs.1], hs.2⟩
    refine mem_positivePart_of_agree hK (hζK hs').2 (hpos s ?_)
    rcases hs with hs | hs
    · exact Or.inl ⟨(hζη hs').1, hs.2⟩
    · exact Or.inr ⟨hs.1, (hζη hs').2⟩

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {ι : Type*} {S : Finset ι}
  {c : ι → ℝ → M} {τ : ι → ℝ}

open Classical in
/-- **Changes of the open book near a chord.**  If the open book is changed only near the chord
`c k`, and after the change the set is positive there, then the chord `c k` may be left out. -/
theorem IsThreaded.exists_nhds (hv : IsTurningField B π v) (h : IsThreaded B π v Γ T φ S c τ)
    {k : ι} (hk : k ∈ S) :
    ∃ W : Set M, IsOpen W ∧ c k '' Icc 0 1 ⊆ W ∧ ∀ (K B' : Set M) (π' : M → ℂ)
      (v₁ : (x : M) → TangentSpace (𝓡 3) x), IsClosed K → K ⊆ W → IsTurningField B' π' v₁ →
      (∀ x ∉ K, (x ∈ B' ↔ x ∈ B) ∧ π' x = π x) →
      (∀ x ∈ Γ, x ∈ K ∪ c k '' Icc 0 1 → x ∉ B' ∧ π' x = Complex.exp (τ k * Complex.I)) →
      ∃ v', IsTurningField B' π' v' ∧ IsThreaded B' π' v' Γ T φ (S.erase k) c τ := by
  have hck := h.isChord k hk
  obtain ⟨W₁, hW₁, hcW₁, hun⟩ := IsUnfolded.exists_nhds hv h.isCompact
    (fun x hx => (h.contMDiffAt_phase.self_of_nhdsSet x hx).continuousAt.continuousWithinAt)
    h.abs_phase_lt h.isUnfolded hck.subset (hck.phase_eq.mono fun x hx _ => hx) (by
      rintro _ ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with rfl | hs0
      · exact Or.inl hck.apply_zero_mem
      rcases hs.2.eq_or_lt with rfl | hs1
      · exact Or.inl hck.apply_one_mem
      · exact Or.inr (hck.page s ⟨hs0, hs1⟩).2)
  obtain ⟨U, hU, hcU, hUτ⟩ := eventually_nhdsSet_iff_exists.1 hck.phase_eq
  have hcc : ∀ l ∈ S, IsClosed (c l '' Icc 0 1) := fun l hl => by
    obtain ⟨η, hη, hsm, -⟩ := (h.isChord l hl).exists_nhds
    exact (isCompact_Icc.image_of_continuousOn (hsm.continuousOn.mono fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)).isClosed
  let R : Set M := T ∪ ⋃ l ∈ S.erase k, c l '' Icc 0 1
  have hR : IsClosed R := h.isClosed_root.union
    ((S.erase k).finite_toSet.isClosed_biUnion fun l hl => hcc l (Finset.mem_of_mem_erase hl))
  have hcR : c k '' Icc 0 1 ⊆ Rᶜ := by
    rintro x hx (hxT | hxR)
    · exact Set.disjoint_left.1 (h.disjoint_root k hk) hx hxT
    · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxR
      exact Set.disjoint_left.1 (h.disjoint hk (Finset.mem_of_mem_erase hl)
        (Finset.ne_of_mem_erase hl).symm) hx hxl
  refine ⟨W₁ ∩ U ∩ Rᶜ, (hW₁.inter hU).inter hR.isOpen_compl,
    subset_inter (subset_inter hcW₁ hcU) hcR, fun K B' π' v₁ hK hKW hv₁ hagree hpos => ?_⟩
  obtain ⟨v', hv', hv'v⟩ := hv.exists_glue hv₁ hK ((hW₁.inter hU).inter hR.isOpen_compl) hKW
    (fun x hx => (hagree x hx).1) fun x hx => (hagree x hx).2
  have hoffR : ∀ x ∈ R, x ∉ K := fun x hx hxK => (hKW hxK).2 hx
  have hlR : ∀ l ∈ S.erase k, c l '' Icc 0 1 ⊆ R := fun l hl x hx =>
    Or.inr (mem_iUnion₂.2 ⟨l, hl, hx⟩)
  refine ⟨v', hv', h.isCompact, h.contMDiffAt_phase, h.abs_phase_lt, fun x hx => ?_, ?_,
    fun l hl => ?_, h.disjoint.subset fun l hl => Finset.mem_of_mem_erase hl, h.isClosed_root,
    h.root_subset, h.phase_root, fun x hx => ?_,
    fun l hl => h.disjoint_root l (Finset.mem_of_mem_erase hl), fun x hx => ?_⟩
  · by_cases hxU : x ∈ U
    · rw [EventuallyEq.mfderiv_eq (f₁ := φ) (f := fun _ => τ k)
        (eventually_of_mem (hU.mem_nhds hxU) hUτ), mfderiv_const]
      rfl
    · rw [hv'v x fun hxW => hxU hxW.1.2]
      exact h.mfderiv_phase x hx
  · refine hun B' π' v' hv' fun x hx => ?_
    have hxK : x ∉ K := fun hxK => hx (hKW hxK).1.1
    exact ⟨(hagree x hxK).1, (hagree x hxK).2, hv'v x fun hxW => hx hxW.1.1⟩
  · exact (h.isChord l (Finset.mem_of_mem_erase hl)).of_agree hK hagree
      (Set.disjoint_left.2 fun x hx => hoffR x (hlR l hl hx))
  · have hxK := hoffR x (Or.inl hx)
    rw [(hagree x hxK).1, (hagree x hxK).2]
    exact h.root_page x hx
  · by_cases hxk : x ∈ K ∪ c k '' Icc 0 1
    · have hxU : φ x = τ k := by
        rcases hxk with hxK | hxc
        · exact hUτ x (hKW hxK).1.2
        · exact hUτ x (hcU hxc)
      obtain ⟨h1, h2⟩ := hpos x hx hxk
      exact Or.inr (Or.inl ⟨hx, h1, by rw [h2, hxU]⟩)
    · rcases h.cover x hx with h1 | h1 | ⟨l, hl, hxl⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (mem_positivePart_of_agree hagree (fun hK => hxk (Or.inl hK)) h1))
      · refine Or.inr (Or.inr ⟨l, Finset.mem_erase.2 ⟨?_, hl⟩, hxl⟩)
        rintro rfl
        exact hxk (Or.inr hxl)

end FurtherProofs.ContactClass
