/-
The words of discs with a chord from the centre to a thin knot on top.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatBoundary

/-!
# The words of discs with a chord from the centre on top

The boundary of a disc with a chord from the centre to a thin knot on top stays within one step.  So
its strand changes only at short chords from the outer strand of a letter to the inner one, of which
there is at most one.

## Main results

* `KnotContact.Thin.Blocks.mixedWord_of_hasEnds`
-/

open Set Braid

noncomputable section

namespace KnotContact.Thin.Blocks

variable {n m l : ℕ} {β : Blocks n} {q : ℕ} {D g η τ ψ ε z₀ : ℝ} {r z : Fin n → ℝ → ℝ}
  {i₀ a : Fin n} {s : ZMod (2 * m)} {K : SpaceKnot} {N : SlicedChord n m → ReebChord K}

/-- **The words of discs with a chord from the origin on top.**  Its strand is that of the last
letter, and there are no others, or these strands are the outer and the inner one of a letter, and
there is one short chord between them. -/
theorem mixedWord_of_hasEnds (hm : β.length * q = m) (hm0 : 0 < m)
    (h : IsConfLoop (β.slot β.length) r z) (hε : 0 < ε) (hP : β.HasPlaces q m r z z₀ D g η)
    (hs : IsSmall n D g τ η) {S E θ θ' : Fin (l + 1) → ℝ} {y : Fin l → SlicedChord n m}
    (hy : ∀ i, β.HasEnds q i₀ r z ε (τ / 8) N (y i) (S i.succ) (E i.castSucc) (θ i.succ)
      (θ' i.castSucc)) (hshort : ∀ i, ¬ (y i).IsLong)
    (hE : ∀ j, |∑ i ∈ Finset.Iic j, (E i - S i)| ≤ Real.pi / (2 * m))
    (hθ : ∀ j, |∑ i ∈ Finset.Iic j, (θ' i - θ i)| ≤ τ / 8) (h0 : β.HasNumber q i₀ (S 0) s 0 a)
    (hψ : |ψ| ≤ τ / 8) (hθ0 : (θ 0 : Real.Angle) = ψ) :
    l = 0 ∧ β.HasNumber q i₀ (E (Fin.last l)) s (∑ i, (E i - S i)) a ∨
      ∃ f, β.letter q s = some f ∧ a = outer f ∧ l = 1 ∧ (∀ i, y i ∈ β.beside q s (outward f)) ∧
        β.HasNumber q i₀ (E (Fin.last l)) s (∑ i, (E i - S i)) (inner f) := by
  obtain ⟨c, hc0, hc, hc'⟩ := exists_numbers (side := fun _ => s) hm hm0 (fun i => (hy i).joins)
    (fun i => ⟨fun h => absurd h (hshort i), fun _ => rfl⟩) h0 hE
  have hlast := hc (Fin.last l)
  rw [show Finset.Iic (Fin.last l) = Finset.univ from Finset.Iic_top] at hlast
  have hstep (i : Fin l) : ∃ f, β.letter q s = some f ∧ c i.castSucc = outer f ∧
      c i.succ = inner f ∧ y i ∈ β.beside q s (outward f) := by
    obtain ⟨b, hb, h1, h2⟩ :=
      (hy i).joins.exists_mem_beside hm hm0 (hshort i) (hc i.castSucc) (hE _)
    obtain rfl := h1.unique (hc' i)
    have h3 := coe_eq_add_sum (S := θ) (E := θ') (w := fun _ => θ 0) rfl
      (fun i => by rw [((hy i).short (hshort i)).2, sub_self, sub_self]) i.castSucc
    rw [hθ0, ← Real.Angle.coe_add, ← zero_add (ψ + _), Real.Angle.coe_add] at h3
    obtain ⟨f, hf, h4, h5⟩ := (hP.isPlaced s).exists_letter hs hb
      ((hy i).isAlong (φ := 0) h hε hP hs (hc _) (hc' i) h3
        ((abs_add_le _ _).trans (by linarith [hθ i.castSucc, hs.pos])) (hE _) hb)
    refine ⟨f, hf, h4, h5, ?_⟩
    convert h2 using 2
    exact Subtype.ext (Prod.ext h4.symm h5.symm)
  obtain rfl | rfl | hl : l = 0 ∨ l = 1 ∨ 2 ≤ l := by omega
  · exact .inl ⟨rfl, hc0 ▸ hlast⟩
  · obtain ⟨f, hf, h1, h2, -⟩ := hstep 0
    refine .inr ⟨f, hf, hc0.symm.trans h1, rfl, fun i => ?_, h2 ▸ hlast⟩
    obtain ⟨f', hf', -, -, h3⟩ := hstep i
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    exact h3
  · obtain ⟨f, hf, -, h1, -⟩ := hstep ⟨0, by omega⟩
    obtain ⟨f', hf', h2, -⟩ := hstep ⟨1, by omega⟩
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    exact absurd (h2.symm.trans h1) (outer_ne_inner f)

end KnotContact.Thin.Blocks

end
