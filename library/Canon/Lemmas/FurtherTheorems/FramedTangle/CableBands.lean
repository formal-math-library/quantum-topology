/-
The cable of a diagram with boxes on its arcs.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BoxChains

/-!
# Boxes on arcs and on bands

Some arcs of a diagram are cut by boxes of one strand.  In the cable with `m` strands these boxes
have `m` strands each, and this is the cable of the diagram with boxes on the bands of the cut arcs.

## Main definitions

* `FurtherTheorems.FramedTangle.bandCuts`: the ends at which the bands are cut.

## Main results

* `FurtherTheorems.FramedTangle.boxedCable_cutBands`: the two diagrams are equal.
-/

open BarNatan BarNatan.ArcDiagram

namespace FurtherTheorems.FramedTangle

variable {ι κ : Type} {ks ksm : ι → ℕ} {k m : ℕ} (hk : ∀ i, ksm i = ks i * m)
  {A : ArcDiagram ι ks k} {b : κ → Option (Fin 1 → ArcEnd ι ks k)}

/-- The ends at which the bands of the cable are cut, given those of the arcs. -/
def bandCuts (b : κ → Option (Fin 1 → ArcEnd ι ks k)) (j : κ) :
    Option (Fin m → ArcEnd ι ksm (k * m)) :=
  (b j).map fun f t => cableEnd m hk (f 0, t)

/-- An end of a strand is given in a band exactly when that of the arc is given. -/
theorem cutPoint_bandCuts {z : Σ _ : κ, Fin m} {u : ArcEnd ι ks k} {t : Fin m} :
    cutPoint (n := fun _ => m) (bandCuts hk b) z = some (cableEnd m hk (u, t)) ↔
      cutPoint (n := fun _ => 1) b ⟨z.1, 0⟩ = some u ∧ z.2 = t := by
  obtain ⟨j, s⟩ := z
  rcases h : b j with - | f <;> simp [cutPoint, bandCuts, h]

/-- The ends given in the bands belong to different strands. -/
theorem isCut_bandCuts (hb : IsCut (n := fun _ : κ => 1) A b) :
    IsCut (n := fun _ => m) (A.cable m hk) (bandCuts hk b) := by
  refine ⟨fun z z' x h h' => ?_, fun z z' x h h' => ?_⟩ <;>
    obtain ⟨⟨u, t⟩, rfl⟩ := (cableEnd m hk).surjective x
  · rw [cutPoint_bandCuts] at h h'
    obtain ⟨j, s⟩ := z
    obtain ⟨j', s'⟩ := z'
    obtain rfl : j = j' := congrArg Sigma.fst (hb.inj h.1 h'.1)
    rw [show s = s' from h.2.trans h'.2.symm]
  · rw [cable_pair_cableEnd, cutPoint_bandCuts] at h'
    exact hb.ne_pair ((cutPoint_bandCuts hk).1 h).1 h'.1

/-- **The cable of a diagram with boxes on its arcs** is the cable of the diagram with boxes on its
bands. -/
theorem boxedCable_cutBands [DecidableEq ι] [Fintype κ] (hb : IsCut (n := fun _ : κ => 1) A b) :
    boxedCable hk (cutBands A b hb) =
      cutBands (A.cable m hk) (bandCuts hk b) (isCut_bandCuts hk hb) := by
  have hb' := isCut_bandCuts hk hb
  have hold : ∀ (u : ArcEnd ι ks k) (t : Fin m), cableEnd m (boxedCable_sizes hk)
      (oldEnd (κ := κ) u, t) = cutOld (fun _ => m) (cableEnd m hk (u, t)) := by
    rintro (q | ⟨i, p⟩) t <;> rfl
  have hgiven : ∀ {j f}, b j = some f → bandCuts hk b j = some fun t => cableEnd m hk (f 0, t) :=
    fun h => congrArg (Option.map _) h
  refine ArcDiagram.ext (fun y => ?_) (Nat.mul_zero m)
  obtain ⟨⟨x, t⟩, rfl⟩ := (cableEnd m (boxedCable_sizes hk)).surjective y
  rw [cable_pair_cableEnd]
  change cableEnd m _ (cutPair hb x, t.rev) = cutPair hb' _
  induction x using cut_cases with
  | old u =>
    rw [hold]
    rcases given_or_pair_given_or_not_cut (A := A) b u with
      ⟨j, f, hf, p, rfl⟩ | ⟨j, f, hf, p, rfl⟩ | ⟨h₁, h₂⟩
    · obtain rfl : p = 0 := Subsingleton.elim _ _
      rw [cutPair_of_given hb hf]
      exact (cableEnd_botEnd hk j t.rev).trans (cutPair_of_given hb' (hgiven hf) t).symm
    · obtain rfl : p = 0 := Subsingleton.elim _ _
      rw [cutPair_of_pair_given hb hf]
      refine (cableEnd_topEnd hk j t.rev).trans
        ((cutPair_of_pair_given hb' (hgiven hf) _).symm.trans ?_)
      rw [cable_pair_cableEnd, Fin.rev_rev]
    · rw [cutPair_of_not_cut hb h₁ h₂, hold, cutPair_of_not_cut hb', cable_pair_cableEnd]
      · exact fun z h => h₁ _ ((cutPoint_bandCuts hk).1 h).1
      · exact fun z h => h₂ _ ((cutPoint_bandCuts hk).1 (cable_pair_cableEnd m hk A u t ▸ h)).1
  | box j q =>
    rcases hj : b j with - | f
    · have hj' : bandCuts hk b j = none := congrArg (Option.map _) hj
      rw [cutPair_cutBox_none hb hj]
      obtain rfl | rfl := (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) q
      · refine (cableEnd_topEnd hk j t.rev).trans (Eq.trans ?_
          (congrArg (cutPair hb') (cableEnd_botEnd hk j t).symm))
        rw [cutPair_cutBox_none hb' hj']
        exact congrArg _ (Fin.ext (by simp; omega))
      · refine (cableEnd_botEnd hk j t.rev).trans (Eq.trans ?_
          (congrArg (cutPair hb') (cableEnd_topEnd hk j t).symm))
        rw [cutPair_cutBox_none hb' hj']
        exact congrArg _ (Fin.ext (by simp; omega))
    · obtain rfl | rfl := (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) q
      · refine Eq.trans ?_ (congrArg (cutPair hb') (cableEnd_botEnd hk j t).symm)
        refine (congrArg (fun x => cableEnd m (boxedCable_sizes hk) (x, t.rev))
          (cutPair_boxBottom hb hj 0)).trans ((hold _ _).trans ?_)
        have h := cutPair_boxBottom hb' (hgiven hj) t.rev
        rw [boxBottom, Fin.rev_rev] at h
        exact h.symm
      · refine Eq.trans ?_ (congrArg (cutPair hb') (cableEnd_topEnd hk j t).symm)
        refine (congrArg (fun x => cableEnd m (boxedCable_sizes hk) (x, t.rev))
          (cutPair_boxTop hb hj 0)).trans ((hold _ _).trans ?_)
        refine Eq.trans ?_ (cutPair_boxTop hb' (hgiven hj) t).symm
        rw [cable_pair_cableEnd]

end FurtherTheorems.FramedTangle
