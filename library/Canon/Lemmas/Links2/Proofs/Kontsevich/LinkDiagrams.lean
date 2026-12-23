/-
The parenthesised diagrams of the unknot and of the Hopf link in the proofs and the official ones.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Value
import Canon.Published2.KontsevichIntegral.LinkDiagrams

/-!
# Parenthesised diagrams of the unknot and of the Hopf link

The proofs use the official diagram of the unknot.  Their diagram of the Hopf link is a diagram that
arises from it by putting a ring round its left side.  There is only one such diagram, because a
parenthesised diagram is determined by the pictures and the brackets of its levels, the directions
on its cuts and the walks along its components; so it is the official diagram of the Hopf link with
positive crossings.

## Main statements

* `Published2.Links.ParenthesizedLinks.flatUnknot_eq`: the diagram of the unknot.
* `Published2.Links.ParenthesizedLinks.diagram_ext`: what determines a parenthesised diagram.
* `Published2.Links.ParenthesizedLinks.hopfRing_eq`: the diagram of the Hopf link.
-/

open Kontsevich Kontsevich.Level

namespace Published2.Links.ParenthesizedLinks

/-- The planar diagram of the unknot is the official one. -/
theorem flatUnknot_eq :
    ParenthesizedDiagram.flatUnknot = Published2.KontsevichIntegral.unknotDiagram :=
  rfl

/-- A word of signs has as many signs as points. -/
theorem length_signList_coe (t : FreeMagma Bool) :
    (signList (t : WithOne (FreeMagma Bool))).length = (FreeMagma.map (fun _ => ()) t).length := by
  induction t with
  | ih1 a => rfl
  | ih2 s t hs ht =>
    rw [WithOne.coe_mul]
    refine (congrArg List.length (signList_mul _ _)).trans ?_
    rw [List.length_append, hs, ht]
    rfl

/-- A bracketed word of signs is determined by its brackets and the list of its signs. -/
theorem tree_ext : ∀ s t : FreeMagma Bool,
    FreeMagma.map (fun _ => ()) s = FreeMagma.map (fun _ => ()) t →
    signList (s : WithOne (FreeMagma Bool)) = signList (t : WithOne (FreeMagma Bool)) → s = t
  | .of _, .of _, _, h => congrArg FreeMagma.of (List.singleton_injective h)
  | .mul s s', .mul t t', h, h' => by
    injection h with h₁ h₂
    have h₃ : signList (s : WithOne (FreeMagma Bool)) ++ signList (s' : WithOne (FreeMagma Bool)) =
        signList (t : WithOne (FreeMagma Bool)) ++ signList (t' : WithOne (FreeMagma Bool)) :=
      (signList_mul s s').symm.trans (h'.trans (signList_mul t t'))
    obtain ⟨h₄, h₅⟩ := List.append_inj h₃ <| by
      rw [length_signList_coe, length_signList_coe]
      exact congrArg FreeMagma.length h₁
    rw [tree_ext s t h₁ h₄, tree_ext s' t' h₂ h₅]

/-- A word of signs is determined by its brackets and the list of its signs. -/
theorem signed_ext {u v : NonAssocWord Bool} (h : unsigned u = unsigned v)
    (h' : signList u = signList v) : u = v := by
  revert h h'
  refine WithOne.cases_on u ?_ fun s => ?_ <;> refine WithOne.cases_on v ?_ fun t => ?_
  · exact fun _ _ => rfl
  · exact fun h => absurd h.symm WithOne.coe_ne_one
  · exact fun h => absurd h WithOne.coe_ne_one
  · exact fun h h' => congrArg _ (tree_ext s t (WithOne.coe_injective h) h')

variable {k : ℕ}

/-- **A parenthesised diagram is determined** by its levels, by the directions on its cuts and by
the walks along its components. -/
theorem diagram_ext {D D' : ParenthesizedDiagram k} (hl : D.levels = D'.levels)
    (hd : D.dirs = D'.dirs) (hw : D.walk = D'.walk) : D = D' := by
  have hs : D.slices.map shape = D'.slices.map shape := hl
  have hn : D.slices.length = D'.slices.length := by simpa using congrArg List.length hs
  have he : ∀ {α : Type} {f : Level → α}, D.slices.map f = D'.slices.map f →
      ∀ i (h : i < D.slices.length) (h' : i < D'.slices.length), f D.slices[i] = f D'.slices[i] :=
    fun h i hi hi' => by simpa [hi, hi'] using congrArg (·[i]?) h
  have ht : D.slices.map top = D'.slices.map top := by
    refine List.ext_getElem (by simpa using hn) fun i h h' => ?_
    rw [List.getElem_map, List.getElem_map]
    rw [List.length_map] at h h'
    have hd' : D.slices.map (signList ∘ top) = D'.slices.map (signList ∘ top) :=
      List.append_cancel_right hd
    refine signed_ext ?_ (he hd' i h h')
    rw [Level.unsigned_top, Level.unsigned_top]
    exact congrArg _ (he hs i h h')
  have hb : D.slices.map bottom = D'.slices.map bottom := by
    have h := D.joins.symm.trans ((congrArg (· ++ [1]) ht).trans D'.joins)
    exact (List.cons.inj h).2
  have h : D.slices = D'.slices := List.ext_getElem hn fun i h h' => by
    have h₁ := he hs i h h'
    have h₂ := he ht i h h'
    have h₃ := he hb i h h'
    generalize D.slices[i] = l at *
    generalize D'.slices[i] = l' at *
    cases l; cases l'
    subst h₁ h₂ h₃
    rfl
  obtain ⟨S, W, _, _, _, _, _⟩ := D
  obtain ⟨S', W', _, _, _, _, _⟩ := D'
  subst h hw
  rfl

/-- The planar unknot with a ring round its left side is the official diagram of the Hopf link with
positive crossings. -/
theorem hopfRing_eq :
    ParenthesizedDiagram.hopfRing = Published2.KontsevichIntegral.hopfDiagram true :=
  have h := ParenthesizedDiagram.isRingInsertion_hopfRing
  diagram_ext h.levels_eq h.dirs_eq (h.walk_eq.trans (by decide))

end Published2.Links.ParenthesizedLinks
