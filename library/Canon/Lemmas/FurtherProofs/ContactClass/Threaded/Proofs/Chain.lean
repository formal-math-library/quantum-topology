/-
Half twists along the chords of a threaded knot.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.NullClass
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.KnotBook
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.LastChord
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.NullField
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.ChordTwist

/-!
# From a threaded knot to a knot on a page

Half twists along the chords of a threaded knot lead to an open book with the knot on one page,
where it crosses the last strip once.  If the push of the knot is null-homotopic off the knot, the
classes of the distinguished generators of this open book vanish, and so do those of the first one.

## Main results

* `ContactClass.IsKnotBook.exists_erase`: one half twist.
* `ContactClass.IsKnotBook.exists_halfTwists`: the open book with the knot on a page.
* `ContactClass.IsKnotBook.hasNullClass`: the classes vanish.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M} {w : M}
  {K : Knot.Link (𝓡 3) M 1} {a b : ℝ} {φ : M → ℝ} {ι : Type*} {S : Finset ι} {c : ι → ℝ → M}
  {τ : ι → ℝ}

/-- A threaded knot is a threaded set. -/
theorem IsKnotBook.isThreadedBook (h : IsKnotBook o T ρ δ F w K a b φ S c τ) :
    IsThreadedBook o T ρ δ F w (range (K 0)) (K 0 '' Icc a b) φ S c τ :=
  ⟨h.isStripBook, h.apply_eq_zero, h.mem_openPage, h.notMem_strip,
    fun i => (h.disjoint_strip i).mono_left sdiff_subset,
    h.exists_isThreadedKnot.imp fun _ => And.imp_right IsThreadedKnot.isThreaded, h.phase_ne_zero⟩

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

open Classical in
/-- **One half twist.** -/
theorem IsKnotBook.exists_erase (h : IsKnotBook o T ρ δ F w K a b φ S c τ) {k : ι} (hk : k ∈ S) :
    ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (ρ' : M → ℂ) (δ' : ℝ)
      (F' : Fin (d + 1) → ℝ × ℝ → M), IsKnotBook o T' ρ' δ' F' w K a b φ (S.erase k) c τ ∧
        AddsStrip o w T ρ F T' ρ' F' := by
  obtain ⟨v, hv, hKt⟩ := h.exists_isThreadedKnot
  obtain ⟨N, hN, hNK⟩ := h.exists_isNullField
  obtain ⟨n', L', T', ρ', δ', F', C, h', hadd, hlast, hC, hRC, hΓC, hoff, hfwd⟩ :=
    h.isThreadedBook.exists_erase hk
  obtain ⟨N', hN'₁, hN'₂, -⟩ := hfwd N hN
  obtain ⟨v', hv', ht'⟩ := h'.exists_isThreaded
  have hR : ∀ u ∈ Icc a b, K 0 u ∉ C := fun u hu => Set.disjoint_left.1 hRC ⟨u, hu, rfl⟩
  refine ⟨n', L', T', ρ', δ', F', ⟨h'.isStripBook, h'.apply_eq_zero, h'.mem_openPage,
    h'.notMem_strip, h.notMem_knot, Fin.lastCases hlast fun i =>
      hadd.image_castSucc i (Icc (-1) 1) ▸ h.disjoint_strip i, ⟨v', hv', ht', hKt.lt, hKt.lt_add,
    (hoff _ (hR a ⟨le_rfl, hKt.lt.le⟩)).1.2 hKt.apply_left_mem,
    (hoff _ (hR b ⟨hKt.lt.le, le_rfl⟩)).1.2 hKt.apply_right_mem, fun u hu hu' =>
    hKt.apply_notMem u hu ((hoff _ (hR u (Ioo_subset_Icc_self hu))).1.1 hu'), fun u hu => ?_⟩,
    h'.phase_ne_zero, N', hN'₂, hNK.of_isForward L.isClosed_carrier hv.contMDiffAt
      hKt.isThreaded.contMDiffAt_phase (fun x => hKt.isThreaded.eq_or_eq_neg) hKt.transverse hN
      hN'₁⟩, hadd⟩
  have hu' := hΓC _ ⟨u, rfl⟩ hu
  obtain ⟨f, hf, hfd⟩ := hKt.transverse u ((hoff _ hu').1.1 hu)
  exact ⟨f, hf.congr (eventually_of_mem (hC.isOpen_compl.mem_nhds hu') fun x hx => (hoff x hx).2),
    hfd⟩

/-- **The last half twist** puts the knot on a page. -/
theorem IsKnotBook.exists_hasNullKnot (h : IsKnotBook o T ρ δ F w K a b φ (∅ : Finset ι) c τ) :
    ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (ρ' : M → ℂ) (δ' : ℝ)
      (F' : Fin (d + 1) → ℝ × ℝ → M), AddsStrip o w T ρ F T' ρ' F' ∧
        HasNullKnot o T' ρ' δ' F' w := by
  obtain ⟨v, hv, hKt⟩ := h.exists_isThreadedKnot
  obtain ⟨N, hN, hNK⟩ := h.exists_isNullField
  obtain ⟨K', N₁, hN₁, hNK₁, hchord, hroot, hrest, htr⟩ :=
    hKt.exists_lastChord L.isClosed_carrier hv hN hNK
  have hpage : ∀ u ∈ Ioo a b, K' 0 u ∉ L.carrier ∧ ρ (K' 0 u) = -1 := fun u hu => by
    rw [hroot u (Ioo_subset_Icc_self hu)]
    exact ⟨hKt.apply_notMem u hu, (hKt.isThreaded.root_page _
      ⟨u, Ioo_subset_Icc_self hu, rfl⟩).resolve_left (hKt.apply_notMem u hu)⟩
  have hcases : ∀ x ∈ range (K' 0), (∃ u ∈ Icc a b, K 0 u = x) ∨ x ∉ L.carrier ∧ ρ x = 1 := by
    rintro _ ⟨u', rfl⟩
    obtain ⟨u, hu, huu'⟩ := (isEmbeddedOff_knot K').exists_mem_Ico a u'
    rw [← huu']
    rcases le_or_gt u b with hub | hub
    · exact Or.inl ⟨u, ⟨hu.1, hub⟩, (hroot u ⟨hu.1, hub⟩).symm⟩
    · exact Or.inr (hrest u ⟨hub, hu.2⟩)
  have hone : (1 : ℂ) ≠ -1 := by norm_num
  -- the knot misses the strips
  have hK'F : ∀ i, Disjoint (range (K' 0)) (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) := fun i => by
    refine Set.disjoint_left.2 ?_
    rintro _ hx ⟨p, hp, rfl⟩
    rcases hcases _ hx with ⟨u, -, hu⟩ | ⟨h1, h2⟩
    · exact Set.disjoint_left.1 (h.disjoint_strip i) ⟨u, hu⟩ ⟨p, hp, rfl⟩
    · exact hone (h2.symm.trans ((h.isStripBook.eq_neg_one_or_mem i hp).resolve_right h1))
  obtain ⟨n', L', T', ρ', δ', F', C, hB', -, hw', hwF', hadd, -, hlast, -, -, -, hC, hoff, hfwd⟩ :=
    h.isStripBook.exists_lastTwist h.apply_eq_zero h.mem_openPage h.notMem_strip hchord
      (fun i => (hK'F i).mono_left hchord.subset) isOpen_univ (subset_univ _)
  obtain ⟨N₂, hN₂, hN₂', -⟩ := hfwd N₁ hN₁
  -- the knot lies in the new page
  have hK' : range (K' 0) ⊆ openPage L' ρ' := by
    rintro _ ⟨u', rfl⟩
    obtain ⟨u, hu, huu'⟩ := (isEmbeddedOff_knot K').exists_mem_Ico a u'
    rw [← huu']
    by_cases hC' : K' 0 u ∈ C ∪ (fun s => K' 0 (b + s * (a + 2 * Real.pi - b))) '' Icc 0 1
    · exact hC _ ⟨u, rfl⟩ hC'
    rw [mem_union, not_or] at hC'
    have h1 : a ≠ u := by
      rintro rfl
      refine hC'.2 ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      dsimp only
      rw [one_mul, add_sub_cancel]
      exact K'.periodic 0 a
    have h2 : u < b := lt_of_not_ge fun hub => hC'.2 <| by
      have hl : 0 < a + 2 * Real.pi - b := by linarith [hKt.lt_add]
      refine ⟨(u - b) / (a + 2 * Real.pi - b), ⟨div_nonneg (by linarith) hl.le,
        (div_le_one hl).2 (by linarith [hu.2])⟩, ?_⟩
      dsimp only
      rw [div_mul_cancel₀ _ hl.ne', add_sub_cancel]
    obtain ⟨h3, h4⟩ := hpage u ⟨lt_of_le_of_ne hu.1 h1, h2⟩
    exact ⟨(hoff _ hC'.1).2.trans h4, fun h5 => h3 ((hoff _ hC'.1).1.1 h5)⟩
  refine ⟨n', L', T', ρ', δ', F', hadd, hB', hw', hwF', K', Fin.last d, N₂, hK', ?_, hlast,
    fun x hx => ?_, hNK₁.of_isForward L.isClosed_carrier hv.contMDiffAt
      (Eventually.of_forall fun _ => contMDiffAt_const) (fun x hx hxL => ?_) htr hN₁ hN₂⟩
  · exact Fin.lastCases (fun hj => absurd rfl hj) fun i _ =>
      hadd.image_castSucc i (Icc (-1) 1) ▸ hK'F i
  · have h1 := hN₂'.phase_lt x hx (hK' hx).2
    rwa [mfderiv_const] at h1
  · rw [Complex.exp_pi_mul_I, neg_neg]
    rcases hcases x hx with ⟨u, hu, rfl⟩ | ⟨-, h1⟩
    · exact Or.inl ((hKt.isThreaded.root_page _ ⟨u, hu, rfl⟩).resolve_left hxL)
    · exact Or.inr h1

/-- **Half twists** lead from an open book with a threaded knot and a null field to one with a null
knot in its page. -/
theorem IsKnotBook.exists_halfTwists (h : IsKnotBook o T ρ δ F w K a b φ S c τ) :
    ∃ (n' d' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (ρ' : M → ℂ) (δ' : ℝ)
      (F' : Fin d' → ℝ × ℝ → M), HalfTwists o w T ρ δ F T' ρ' δ' F' ∧
        HasNullKnot o T' ρ' δ' F' w := by
  classical
  induction hm : S.card generalizing n d ρ δ S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hm
    obtain ⟨n', L', T', ρ', δ', F', hadd, hN⟩ := h.exists_hasNullKnot
    exact ⟨n', _, L', T', ρ', δ', F', .head hadd hN.isStripBook hN.mem_openPage hN.notMem_strip
      (.refl T' ρ' δ' F'), hN⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    obtain ⟨n₁, L₁, T₁, ρ₁, δ₁, F₁, h₁, hadd⟩ := h.exists_erase hk
    obtain ⟨n', d', L', T', ρ', δ', F', hT, hN⟩ :=
      ih h₁ (by rw [Finset.card_erase_of_mem hk, hm, Nat.add_sub_cancel])
    exact ⟨n', d', L', T', ρ', δ', F', .head hadd h₁.isStripBook h₁.mem_openPage h₁.notMem_strip hT,
      hN⟩

/-- **A threaded null-homotopic knot kills the classes.**  If an open book has a threaded knot with
a null field, then the classes of its distinguished generators vanish. -/
theorem IsKnotBook.hasNullClass (h : IsKnotBook o T ρ δ F w K a b φ S c τ) :
    HasNullClass o T ρ δ F w := by
  obtain ⟨n', d', L', T', ρ', δ', F', hT, hN⟩ := h.exists_halfTwists
  exact hN.hasNullClass.of_shareClasses (hT.shareClasses h.isStripBook h.mem_openPage)
    hN.isStripBook hN.mem_openPage hN.notMem_strip

end FurtherProofs.ContactClass
