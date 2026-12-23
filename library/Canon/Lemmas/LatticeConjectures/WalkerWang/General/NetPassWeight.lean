/-
The weights of the passes along the curves.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSlots

/-!
# The weights of the passes

Every point where a curve leaves a hexagon faces one where it enters the next, so each middle and
each corner is passed once. The product of the weights of the passes is the product of the
couplings at the points of the corners in the bottom sheet when the junctions are flipped across
all middles, and zero otherwise.

## Main results

* `LatticeConjectures.Modular.prod_passWeight`: the product of the weights.
-/

namespace LatticeConjectures.Modular

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {M : Type u} [Fintype M] [DecidableEq M]
  {T : FusionTheory M} {lab : P → M} {m : Quot L.AreAdjacent → M}

/-- Of the two sides of a point one is an entry: the other side of an exit. -/
theorem sideFace_joinPoint_not (y : Γ.SidePoint L.mid L.corner) :
    (sideFace L (joinPoint y)).2 = !(sideFace L y).2 := by
  have h : ∀ z, (sideFace L z).2 = false → (sideFace L (joinPoint z)).2 = true := by
    intro z hz
    have hx := sideFace_chord_of_not_entry L (x := z) (by simp [hz])
    have := sideFace_next L (L.chord z)
    rw [L.chord_chord] at this
    rw [this, hx]
  cases hy : (sideFace L y).2
  · exact h y hy
  · -- the entry comes after an exit
    obtain ⟨x, hx⟩ := (nextEntryPerm L).surjective ⟨y, hy⟩
    have e : joinPoint (L.chord x.1) = y := congrArg Subtype.val hx
    rw [← e, joinPoint_joinPoint, sideFace_chord_entry]
    rfl

open Classical in
/-- **The product of the weights of the passes.** -/
theorem prod_passWeight (u : Junction T → Junction T → ℂ) (K : entryJunctions L T lab m) :
    ∏ x, passWeight u K x =
      if MidsFlip L (junctionOf K) then
        ∏ y ∈ Finset.univ.filter
            (fun y : Γ.SidePoint L.mid L.corner => y.2.1 = true ∧ y.2.2.1 = false),
          u (junctionOf K y) (junctionOf K (joinPoint y))
      else 0 := by
  have hmids : MidsFlip L (junctionOf K) ↔ ∀ x : EntryPoint L, (L.chord x.1).2.1 = false →
      junctionOf K (joinPoint (L.chord x.1)) = Junction.flip (junctionOf K (L.chord x.1)) := by
    refine ⟨fun h x hx => h _ hx, fun h y hy => ?_⟩
    have hexit : ∀ z, (sideFace L z).2 = false → z.2.1 = false →
        junctionOf K (joinPoint z) = Junction.flip (junctionOf K z) := fun z hz hc => by
      have := h ⟨L.chord z, sideFace_chord_of_not_entry L (by simp [hz])⟩
        (by rw [L.chord_chord]; exact hc)
      rwa [L.chord_chord] at this
    cases hs : (sideFace L y).2
    · exact hexit y hs hy
    · have hc : (joinPoint y).2.1 = false := by
        obtain ⟨d, _ | _, t, i⟩ := y
        · rfl
        · exact absurd hy (by simp)
      have := hexit (joinPoint y) (by rw [sideFace_joinPoint_not, hs]; rfl) hc
      rw [joinPoint_joinPoint] at this
      rw [this, Junction.flip_flip]
  by_cases hM : MidsFlip L (junctionOf K)
  · rw [if_pos hM, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun x : EntryPoint L => (L.chord x.1).2.1 = true)]
    have h2 : ∀ x ∈ Finset.univ.filter (fun x : EntryPoint L => ¬(L.chord x.1).2.1 = true),
        passWeight u K x = 1 := fun x hx => by
      have hc : (L.chord x.1).2.1 = false := by simpa using (Finset.mem_filter.1 hx).2
      simp [passWeight, hc, hmids.1 hM x hc]
    rw [Finset.prod_congr rfl h2, Finset.prod_const_one, mul_one]
    refine Finset.prod_bij
      (fun x _ => if x.1.2.2.1 then joinPoint (L.chord x.1) else L.chord x.1)
      (fun x hx => ?_) (fun x _ x' _ e => ?_) (fun y hy => ?_) fun x hx => ?_
    · obtain ⟨-, hc⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, j1, j2⟩ := joinPoint_corner hc
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      cases ht : x.1.2.2.1 <;> simp [ht, hc, j1, j2, L.chord_sheet]
    · have hne : ∀ a a' : EntryPoint L, joinPoint (L.chord a.1) ≠ L.chord a'.1 := fun a a' h => by
        have := congrArg (fun z => (sideFace L z).2) h
        simp [sideFace_next, sideFace_chord_entry, a.2] at this
      replace e : (if x.1.2.2.1 then joinPoint (L.chord x.1) else L.chord x.1) =
          if x'.1.2.2.1 then joinPoint (L.chord x'.1) else L.chord x'.1 := e
      split_ifs at e
      · exact Subtype.ext (L.chord.injective
          (Function.Involutive.injective joinPoint_joinPoint e))
      · exact absurd e (hne _ _)
      · exact absurd e.symm (hne _ _)
      · exact Subtype.ext (L.chord.injective e)
    · obtain ⟨-, hc, ht⟩ := Finset.mem_filter.1 hy
      obtain ⟨-, j1, j2⟩ := joinPoint_corner hc
      cases hs : (sideFace L y).2
      · refine ⟨⟨L.chord y, sideFace_chord_of_not_entry L (by simp [hs])⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [L.chord_chord]; exact hc⟩, ?_⟩
        simp [L.chord_sheet, ht, L.chord_chord]
      · refine ⟨⟨L.chord (joinPoint y), sideFace_chord_of_not_entry L
          (by simp [sideFace_joinPoint_not, hs])⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [L.chord_chord]; exact j1⟩, ?_⟩
        simp [L.chord_sheet, j2, ht, L.chord_chord, joinPoint_joinPoint]
    · obtain ⟨-, hc⟩ := Finset.mem_filter.1 hx
      cases ht : x.1.2.2.1 <;> simp [passWeight, hc, ht, joinPoint_joinPoint]
  · rw [if_neg hM]
    obtain ⟨x, hx⟩ := not_forall.1 (mt hmids.2 hM)
    obtain ⟨hc, hx⟩ := Classical.not_imp.1 hx
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [passWeight, hc, hx])

end LatticeConjectures.Modular
