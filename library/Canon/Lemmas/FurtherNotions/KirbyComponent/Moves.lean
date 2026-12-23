/-
Cancelling pairs and slides of arbitrary closed components are 2-deformations.
-/
import Canon.Lemmas.FurtherNotions.KirbyComponent.Cut
import Canon.Lemmas.FurtherNotions.KirbyComponent.Transport

/-!
# Cancelling pairs and slides of arbitrary closed components

Let a coloured diagram have one marked component.  A dotted unknot around one of its strands cancels
with it, and a plain strand beside one of its strands slides over it.  `Kirby.KirbyDiagram` has
these moves for closures of monotone strands alone.  The component is cut at the strand in question:
the parallels of the arc obtained are those of a monotone strand.

## Main results

* `FurtherNotions.KirbyComponent.twoDeformation_cancel`: cancelling pairs.
* `FurtherNotions.KirbyComponent.twoDeformation_slide_left`,
  `FurtherNotions.KirbyComponent.twoDeformation_slide_right`: slides.
-/

namespace FurtherNotions.KirbyComponent

open CategoryTheory MonoidalCategory
open Kirby Kirby.KirbyTangleCat

namespace Coloured

/-- Two neighbours change places, the left one passing over, between further ends. -/
def swap (p x y q : Ends) :
    Coloured ((p.append (x.append y)).append q) ((p.append (y.append x)).append q) :=
  ((strands (u := p) rfl).tensor (crossing x y)).tensor (strands rfl)

/-- The two neighbours change back. -/
def swapInv (p x y q : Ends) :
    Coloured ((p.append (y.append x)).append q) ((p.append (x.append y)).append q) :=
  ((strands (u := p) rfl).tensor (crossingInv x y)).tensor (strands rfl)

/-- An exchange of neighbours with fewer marked strands is such an exchange. -/
theorem exists_swap_of_le {p x y q u v : Ends} {C : Coloured u v} (h : C.Le (swap p x y q)) :
    ∃ (p' x' y' q' : Ends) (_ : u = (p'.append (x'.append y')).append q')
      (_ : v = (p'.append (y'.append x')).append q'), HEq C (swap p' x' y' q') := by
  obtain ⟨_, _, q', C, rfl, rfl, h', hC⟩ := exists_tensor_of_le h
  cases hC
  cases h' with
  | tensor hp hx =>
  cases hp with
  | strands e _ hp hp' =>
    obtain rfl := hp.eq_of_colours hp' e
    cases hx
    exact ⟨_, _, _, _, rfl, rfl, HEq.rfl⟩

/-- The inverse exchange of neighbours with fewer marked strands is such an exchange. -/
theorem exists_swapInv_of_le {p x y q u v : Ends} {C : Coloured u v}
    (h : C.Le (swapInv p x y q)) :
    ∃ (p' x' y' q' : Ends) (_ : u = (p'.append (y'.append x')).append q')
      (_ : v = (p'.append (x'.append y')).append q'), HEq C (swapInv p' x' y' q') := by
  obtain ⟨_, _, q', C, rfl, rfl, h', hC⟩ := exists_tensor_of_le h
  cases hC
  cases h' with
  | tensor hp hx =>
  cases hp with
  | strands e _ hp hp' =>
    obtain rfl := hp.eq_of_colours hp' e
    cases hx
    exact ⟨_, _, _, _, rfl, rfl, HEq.rfl⟩

/-- A connected diagram stays connected if two neighbouring groups of ends are exchanged and back.
-/
theorem IsConnected.swap {u v p x y q : Ends}
    {D : Coloured u ((p.append (x.append y)).append q)}
    {E : Coloured ((p.append (x.append y)).append q) v} (h : (D.comp E).IsConnected) :
    ((D.comp (swap p x y q)).comp ((swapInv p x y q).comp E)).IsConnected := by
  intro u v C hC
  cases hC with
  | comp h₁ h₂ =>
  cases h₁ with
  | comp hD h₁ =>
  cases h₂ with
  | comp h₂ hE =>
    obtain ⟨p', x', y', q', rfl, rfl, hC⟩ := exists_swap_of_le h₁
    cases hC
    obtain ⟨_, _, _, _, e, rfl, hC⟩ := exists_swapInv_of_le h₂
    cases e
    cases hC
    have h₃ := hD.marks_le
    have h₄ := hE.marks_le
    obtain h | h := h _ (hD.comp hE)
    · left
      have := marks_top_le _ |>.trans (Nat.eq_zero_of_add_eq_zero_right h).le
      simp only [marks, Coloured.swap, swapInv, Ends.marks] at h this ⊢
      omega
    · right
      simp only [marks] at h
      obtain ⟨rfl, e, hD⟩ := hD.eq_of_marks (by omega)
      cases e
      cases hD
      obtain ⟨-, rfl, hE⟩ := hE.eq_of_marks (by omega)
      cases hE
      rfl

end Coloured

open Ends KirbyDiagram

/-- The arc family of a component cut together with a plain strand on the left. -/
theorem isArcFamily_cut {a b : ℕ} {p q : Ends}
    {D : Coloured (plain a) ((p.append ((single false).append (single true))).append q)}
    {E : Coloured ((p.append ((single false).append (single true))).append q) (plain b)}
    (h : (D.comp E).IsConnected) :
    IsArcFamily fun A => (α_ (mk a) strand A).hom ≫
      (homMk ((D.cut E).realize A.ends) : mk a ⊗ (strand ⊗ A) ⟶ mk b ⊗ (strand ⊗ A)) ≫
        (α_ (mk b) strand A).inv := by
  have hc (a : ℕ) : ((plain (a + 1)).append (single true)).colours =
      ((plain a).append ((single false).append (single true))).colours := by
    simp [colours, List.replicate_succ']
  refine ((h.cut rfl).regroup (hc a) (hc b).symm).isArcFamily.congr fun A => ?_
  simp only [associator_eq, eqToIso.hom, eqToIso.inv]
  exact homMk_strands_comp_comp _ _ _

/-- A closed component and a dotted unknot which it alone pierces, once, cancel. -/
theorem twoDeformation_cancel {a b : ℕ} {p q : Ends}
    {D : Coloured (plain a) ((p.append (single true)).append q)}
    {E : Coloured ((p.append (single true)).append q) (plain b)} (h : (D.comp E).IsConnected) :
    TwoDeformation
      ((D.realize 1).comp
        ((((KirbyDiagram.id (p.width 1)).tensor (ring 1)).tensor
          (KirbyDiagram.id (q.width 1))).comp (E.realize 1)))
      ((D.realize 0).comp (E.realize 0)) :=
  Quotient.exact (ringAt_cancel (P := fun A => mk (p.width A.ends))
    (Q := fun A => mk (q.width A.ends)) (fun A => homMk (D.realize A.ends))
    (fun A => homMk (E.realize A.ends))
    ((h.cut rfl).isArcFamily.congr fun A => Coloured.homMk_cut A.ends D E))

attribute [local instance] strandPairing

/-- The band of one strand is a maximum and a minimum on the left of a strand. -/
theorem band_strand : band strand = homMk ((cap.comp cup).tensor (KirbyDiagram.id 1)) := by
  simp only [band, associator_eq]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The dual band of one strand is a maximum and a minimum on the right of a strand. -/
theorem bandDual_strand : bandDual strand = homMk ((KirbyDiagram.id 1).tensor (cap.comp cup)) := by
  simp only [bandDual, associator_eq]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- A strand slides over a closed component on its right. -/
theorem twoDeformation_slide_left {a b : ℕ} {p q : Ends}
    {D : Coloured (plain a) ((p.append ((single false).append (single true))).append q)}
    {E : Coloured ((p.append ((single false).append (single true))).append q) (plain b)}
    (h : (D.comp E).IsConnected) :
    TwoDeformation ((D.realize 1).comp (E.realize 1))
      ((D.realize 2).comp
        ((((KirbyDiagram.id (p.width 2)).tensor
          ((cap.comp cup).tensor (KirbyDiagram.id 1))).tensor
            (KirbyDiagram.id (q.width 2))).comp (E.realize 2))) := by
  have hs := slide_band (P := fun A => mk (p.width A.ends)) (Q := fun A => mk (q.width A.ends))
    (fun A => homMk (D.realize A.ends)) (fun A => homMk (E.realize A.ends))
    ((isArcFamily_cut h).congr fun A =>
      congrArg (fun X => (α_ (mk a) strand A).hom ≫ X ≫ (α_ (mk b) strand A).inv)
        (Coloured.homMk_cut A.ends D E))
  rw [band_strand] at hs
  exact Quotient.exact hs

/-- A strand slides over a closed component on its left. -/
theorem twoDeformation_slide_right {a b : ℕ} {p q : Ends}
    {D : Coloured (plain a) ((p.append ((single true).append (single false))).append q)}
    {E : Coloured ((p.append ((single true).append (single false))).append q) (plain b)}
    (h : (D.comp E).IsConnected) :
    TwoDeformation ((D.realize 1).comp (E.realize 1))
      ((D.realize 2).comp
        ((((KirbyDiagram.id (p.width 2)).tensor
          ((KirbyDiagram.id 1).tensor (cap.comp cup))).tensor
            (KirbyDiagram.id (q.width 2))).comp (E.realize 2))) := by
  have hs := slide_bandDual (P := fun A => mk (p.width A.ends))
    (Q := fun A => mk (q.width A.ends)) (fun A => homMk (D.realize A.ends))
    (fun A => homMk (E.realize A.ends))
    ((isArcFamily_cut h.swap).congr fun A =>
      congrArg (fun X => (α_ (mk a) strand A).hom ≫ X ≫ (α_ (mk b) strand A).inv)
        (Coloured.homMk_cut A.ends _ _))
  rw [bandDual_strand] at hs
  exact Quotient.exact hs

end FurtherNotions.KirbyComponent
