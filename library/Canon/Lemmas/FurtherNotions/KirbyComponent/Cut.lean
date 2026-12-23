/-
A closed component cut at one place.
-/
import Canon.Lemmas.FurtherNotions.KirbyComponent.PullPair
import Canon.Lemmas.FurtherNotions.KirbyComponent.Recolour

/-!
# A closed component cut at one place

A coloured diagram is cut at a row of its ends, and the strands `x` cut there are pulled to the
right edge.  When the diagram has one marked component and `x` contains one of its strands, the
diagram obtained has one marked arc: an end that is marked below the cut is marked above it, since
marked ends come in pairs.

## Main definitions

* `FurtherNotions.KirbyComponent.Coloured.cut`: the diagram with the strands cut.

## Main results

* `FurtherNotions.KirbyComponent.Coloured.IsConnected.cut`: one marked arc.
* `FurtherNotions.KirbyComponent.Coloured.homMk_cut`: its class.
-/

namespace FurtherNotions.KirbyComponent

open CategoryTheory MonoidalCategory
open Kirby Kirby.KirbyTangleCat

/-- The class of a diagram between parallel strands. -/
theorem homMk_strands_comp_comp {a b c d : ℕ} (h : a = b) (f : KirbyDiagram b c) (h' : c = d) :
    homMk ((KirbyDiagram.strands h).comp (f.comp (KirbyDiagram.strands h'))) =
      eqToHom (congrArg mk h) ≫ homMk f ≫ eqToHom (congrArg mk h') := by
  rw [homMk_comp, homMk_comp, homMk_strands, homMk_strands]

namespace Coloured

open Ends

/-- The ends `x` before `q` and the last ends `y` change places. -/
def exchange (p x q y : Ends) :
    Coloured (((p.append x).append q).append y) (((p.append y).append q).append x) :=
  (strands (by simp [colours])).comp (((strands (u := p) rfl).tensor
    ((crossing x (q.append y)).comp ((crossingInv y q).tensor (strands (u := x) rfl)))).comp
      (strands (by simp [colours])))

/-- A diagram cut at the ends `x`: below the cut they run to the right edge, and they come back from
there above it. -/
def cut {a b : ℕ} {p x q : Ends} (D : Coloured (plain a) ((p.append x).append q))
    (E : Coloured ((p.append x).append q) (plain b)) :
    Coloured ((plain a).append x) ((plain b).append x) :=
  (D.tensor (strands rfl)).comp ((exchange p x q x).comp (E.tensor (strands rfl)))

/-- With marked ends replaced by parallels the exchange of two groups of ends is that of bundles. -/
theorem homMk_exchange (k : ℕ) (p x q : Ends) : homMk ((exchange p x q x).realize k) =
    KirbyComponent.exchange (mk (p.width k)) (mk (x.width k)) (mk (q.width k)) := by
  have h (P X Q : KirbyTangleCat) : KirbyComponent.exchange P X Q =
      ((α_ (P ⊗ X) Q X).hom ≫ (α_ P X (Q ⊗ X)).hom) ≫
        P ◁ ((β_ X (Q ⊗ X)).hom ≫ (β_ X Q).inv ▷ X) ≫
          (α_ P (X ⊗ Q) X).inv ≫ (α_ P X Q).inv ▷ X := by
    simp only [KirbyComponent.exchange]
    monoidal
  rw [h]
  simp only [associator_eq, eqToIso.hom, eqToIso.inv, eqToHom_trans, ← tensorHom_id,
    eqToHom_tensorHom_id]
  exact homMk_strands_comp_comp _ _ _

/-- The tangle of a cut diagram: the lower part, the exchange of bundles and the upper part. -/
theorem homMk_cut (k : ℕ) {a b : ℕ} {p x q : Ends}
    (D : Coloured (plain a) ((p.append x).append q))
    (E : Coloured ((p.append x).append q) (plain b)) : homMk ((D.cut E).realize k) =
      (homMk (D.realize k) : mk a ⟶ (mk (p.width k) ⊗ mk (x.width k)) ⊗ mk (q.width k)) ▷ _ ≫
        KirbyComponent.exchange (mk (p.width k)) (mk (x.width k)) (mk (q.width k)) ≫
          (homMk (E.realize k) : (mk (p.width k) ⊗ mk (x.width k)) ⊗ mk (q.width k) ⟶ mk b) ▷ _ :=
  congrArg (fun X => (homMk (D.realize k) : mk a ⟶ (mk (p.width k) ⊗ mk (x.width k)) ⊗
    mk (q.width k)) ▷ mk (x.width k) ≫ X ≫ (homMk (E.realize k) :
      (mk (p.width k) ⊗ mk (x.width k)) ⊗ mk (q.width k) ⟶ mk b) ▷ mk (x.width k))
    (homMk_exchange k p x q)

/-- An exchange with fewer marked strands is an exchange of rows with fewer marked ends. -/
theorem exists_exchange_of_le {p x q y u v : Ends} {C : Coloured u v}
    (h : C.Le (exchange p x q y)) :
    ∃ (p' x' q' y' : Ends) (_ : u = ((p'.append x').append q').append y')
      (_ : v = ((p'.append y').append q').append x'), x'.Le x ∧ y'.Le y ∧
        HEq C (exchange p' x' q' y') := by
  cases h with
  | comp h₁ h₂ =>
  cases h₁ with
  | strands e _ hu =>
  cases h₂ with
  | comp h₂ h₃ =>
  cases h₂ with
  | tensor hp h₂ =>
  cases hp with
  | strands ep _ hp hp' =>
  cases h₂ with
  | comp h₂ h₄ =>
  cases h₂ with
  | crossing hx =>
  cases h₄ with
  | tensor h₄ h₅ =>
  cases h₄ with
  | crossingInv hy hq =>
  cases h₅ with
  | strands ex _ _ hx' =>
  cases h₃ with
  | strands e' _ _ hv =>
    obtain rfl := hp.eq_of_colours hp' ep
    obtain rfl := hx.eq_of_colours hx' ex
    obtain rfl := hu.eq_of_colours (((hp.append hx).append hq).append hy)
      (e.trans (by simp [colours]))
    obtain rfl := hv.eq_of_colours (((hp.append hy).append hq).append hx)
      (e'.symm.trans (by simp [colours]))
    exact ⟨_, _, _, _, rfl, rfl, hx, hy, HEq.rfl⟩

/-- A diagram beside strands, with fewer marked strands, is such a diagram beside strands. -/
theorem exists_tensor_of_le {u v x p q : Ends} {D : Coloured u v} {C : Coloured p q}
    (h : C.Le (D.tensor (strands (u := x) (v := x) rfl))) :
    ∃ (u' v' x' : Ends) (D' : Coloured u' v') (_ : p = u'.append x') (_ : q = v'.append x'),
      D'.Le D ∧ HEq C (D'.tensor (strands (u := x') (v := x') rfl)) := by
  cases h with
  | tensor hD hs =>
  cases hs with
  | strands e _ hx hx' =>
    obtain rfl := hx.eq_of_colours hx' e
    exact ⟨_, _, _, _, rfl, rfl, hD, HEq.rfl⟩

/-- A connected component, cut at one of its strands, is an arc. -/
theorem IsConnected.cut {a b : ℕ} {p x q : Ends} {D : Coloured (plain a) ((p.append x).append q)}
    {E : Coloured ((p.append x).append q) (plain b)} (h : (D.comp E).IsConnected)
    (hx : x.marks = 1) : (D.cut E).IsConnected := by
  intro u v C hC
  cases hC with
  | comp h₁ h₂ =>
  cases h₂ with
  | comp hX h₂ =>
    obtain ⟨p', x', q', y', rfl, rfl, hx', hy, hX⟩ := exists_exchange_of_le hX
    cases hX
    obtain ⟨u, _, _, D', rfl, e, hD, hC⟩ := exists_tensor_of_le h₁
    cases e
    cases hC
    obtain ⟨_, v, _, E', e, rfl, hE, hC⟩ := exists_tensor_of_le h₂
    cases e
    cases hC
    have h₁ := D'.marks_mod_two
    have h₂ := E'.marks_mod_two
    have h₃ := hD.bottom.marks_le
    have h₄ := hE.top.marks_le
    have h₅ := hx'.marks_le
    have h₆ := hy.marks_le
    simp only [Ends.marks] at h₁ h₂ h₃ h₄
    obtain rfl := hx'.eq_of_marks_eq hy hx.le (by omega)
    have h₇ := hD.marks_le
    have h₈ := hE.marks_le
    obtain h | h := h (D'.comp E') (hD.comp hE)
    · left
      have h₉ := D'.marks_top_le
      simp only [marks, exchange, Ends.marks] at h h₉ ⊢
      omega
    · right
      simp only [marks] at h
      obtain ⟨rfl, h₉, hD⟩ := hD.eq_of_marks (by omega)
      cases h₉
      cases hD
      obtain ⟨-, rfl, hE⟩ := hE.eq_of_marks (by omega)
      cases hE
      rfl

/-- Counting the ends in another way keeps a diagram connected. -/
theorem IsConnected.regroup {u v u' v' : Ends} {C : Coloured u v} (hC : C.IsConnected)
    (h : u'.colours = u.colours) (h' : v.colours = v'.colours) :
    ((strands h).comp (C.comp (strands h'))).IsConnected := by
  intro p q E hE
  cases hE with
  | comp h₁ h₂ =>
  cases h₂ with
  | comp h₂ h₃ =>
  cases h₁ with
  | @strands _ v₁ _ _ e =>
  cases h₃ with
  | @strands u₂ _ _ _ e' =>
    have := marks_eq_of_colours e
    have := marks_eq_of_colours e'
    have := marks_eq_of_colours h
    have := marks_eq_of_colours h'
    obtain g | g := hC _ h₂
    · left
      have := marks_bottom_le _ |>.trans g.le
      have := marks_top_le _ |>.trans g.le
      simp only [marks]
      omega
    · right
      obtain ⟨rfl, rfl, h₂⟩ := h₂.eq_of_marks g.ge
      cases h₂
      simp only [marks]
      omega

end Coloured

end FurtherNotions.KirbyComponent
