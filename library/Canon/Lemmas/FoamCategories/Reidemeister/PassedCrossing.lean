/-
The crossing that the moving strand of a third move passes.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Numbering

/-!
# The crossing passed in a third move

Among three arcs that cross pairwise one crossing at most is passed by the strand of the two others:
two such crossings would put one strand at all three.

* `FoamCat.internalCrossing_unique`: **the crossing passed is determined.**
-/

open GlFoam FloerLinks.MovePlacement

namespace FoamCat

/-- **The crossing that the moving strand passes is determined**, among three arcs that cross
pairwise. -/
theorem internalCrossing_unique {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}
    (hD : FitsDisc D U m) (hs : IsMoveShape D U m 3 3) {c c' : Fin D.numCrossings}
    (hm : m ≤ (c : ℕ)) (hm' : m ≤ (c' : ℕ)) (hc : IsInternalCrossing D U c)
    (hc' : IsInternalCrossing D U c') : c = c' := by
  by_contra hne
  obtain ⟨hn, hcard, hreach, hself, hpair⟩ := hs
  obtain ⟨b, hb, hbc, hbc'⟩ : ∃ b : Fin D.numCrossings, m ≤ (b : ℕ) ∧ b ≠ c ∧ b ≠ c' := by
    by_contra h
    push Not at h
    have h₀ := h ⟨m, by omega⟩ le_rfl
    have h₁ := h ⟨m + 1, by omega⟩ (by simp)
    have h₂ := h ⟨m + 2, by omega⟩ (by simp)
    simp only [ne_eq, Fin.ext_iff] at h₀ h₁ h₂
    omega
  have inside : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) →
      InDisc D U (D.leftStrand x) ∧ InDisc D U (D.rightStrand x) := fun x hx => by
    obtain ⟨h, h'⟩ := hD.2.2.2 x hx
    rcases D.strands x with ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ <;> rw [h₁, h₂]
    exacts [⟨h, h'⟩, ⟨h', h⟩]
  have joined : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) →
      SameArc D U (D.leftStrand b) (D.leftStrand x) := fun x hx => by
    have hx' := (hD.2.2.2 x hx).1
    have hb' := (hD.2.2.2 b hb).1
    by_cases h : x = c
    · exact (hc'.2 b x hb' hx' hbc' (h ▸ hne)).1
    · exact (hc.2 b x hb' hx' hbc h).1
  have apart : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) →
      ¬SameArc D U (D.leftStrand x) (D.rightStrand x) := fun x hx h => by
    rcases D.strands x with ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ <;> rw [h₁, h₂] at h
    exacts [hself (by norm_num) x hx h, hself (by norm_num) x hx (sameArc_symm h)]
  have same : ∀ x y : Fin D.numCrossings, m ≤ (x : ℕ) → m ≤ (y : ℕ) →
      SameArc D U (D.rightStrand x) (D.rightStrand y) → x = y := fun x y hx hy h => by
    have h' := (sameArc_symm (joined x hx)).trans (joined y hy)
    refine hpair rfl x y hx hy ?_
    rcases D.strands x with ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ <;>
      rcases D.strands y with ⟨-, h₃, h₄⟩ | ⟨-, h₃, h₄⟩ <;> rw [h₁, h₃] at h' <;> rw [h₂, h₄] at h
    exacts [.inl ⟨h', h⟩, .inr ⟨h', h⟩, .inr ⟨h, h'⟩, .inl ⟨h, h'⟩]
  obtain ⟨a, ha, hab⟩ := hreach _ (inside b hb).1
  have : Nonempty (Fin D.numEdges) := ⟨a⟩
  choose! y hy hyo using fun (x : Fin D.numCrossings) (hx : m ≤ (x : ℕ)) => hreach _ (inside x hx).2
  have hay : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) → a ≠ y x := fun x hx h =>
    apart x hx ((sameArc_symm (hab.trans (joined x hx))).trans (h ▸ hyo x hx))
  have hyy : ∀ x z : Fin D.numCrossings, m ≤ (x : ℕ) → m ≤ (z : ℕ) → x ≠ z → y x ≠ y z :=
    fun x z hx hz hxz h => hxz (same x z hx hz ((sameArc_symm (hyo x hx)).trans (h ▸ hyo z hz)))
  have hsub : (({a, y b, y c, y c'} : Finset (Fin D.numEdges)) : Set (Fin D.numEdges)) ⊆
      {e | InDisc D U e ∧ ∀ e', D.head e' = D.tail e → ¬InDisc D U e'} := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [ha, hy b hb, hy c hm, hy c' hm']
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hcard, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] at hle
  · omega
  · simpa using hyy c c' hm hm' hne
  · simpa using ⟨hyy b c hb hm hbc, hyy b c' hb hm' hbc'⟩
  · simpa using ⟨hay b hb, hay c hm, hay c' hm'⟩

end FoamCat
