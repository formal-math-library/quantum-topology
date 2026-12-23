/-
Slab foams whose arcs pair the points of the planes alike.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamArcs

/-!
# Slab foams with the same pairing of the points of the planes

When all paths of arcs reach the planes and at most one arc ends at a point there, the arcs enter
the weights only through which points of the planes they join.  So two slab foams whose arcs pair
these points alike, with the same surfaces, have the same colour matrix, however many steps either
is stacked from.

* `GlFoam.SlabFoam.IsArcPairing`: the condition on two relations of arcs.
* `GlFoam.SlabFoam.colourMatrix_eq_of_pairing`: the comparison.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

/-- A point outside the open slab. -/
def IsOutside (v : (ℝ × ℝ) × ℝ) : Prop :=
  v.2 ≤ 0 ∨ 1 ≤ v.2

/-- Two relations of arcs that end singly at the planes, whose paths reach the planes and which
join the same points there. -/
structure IsArcPairing (R R' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop) : Prop where
  /-- One arc of the first ends at a point of the planes. -/
  unique : ∀ a b a' b' v, R a b → R a' b' → IsOutside v → (v = a ∨ v = b) →
    (v = a' ∨ v = b') → a = a' ∧ b = b'
  /-- One arc of the second ends at a point of the planes. -/
  unique' : ∀ a b a' b' v, R' a b → R' a' b' → IsOutside v → (v = a ∨ v = b) →
    (v = a' ∨ v = b') → a = a' ∧ b = b'
  /-- The paths of the first reach the planes. -/
  exit : ∀ a b, R a b → ∃ w, IsOutside w ∧ Relation.EqvGen R a w
  /-- The paths of the second reach the planes. -/
  exit' : ∀ a b, R' a b → ∃ w, IsOutside w ∧ Relation.EqvGen R' a w
  /-- They join the same points of the planes. -/
  same : ∀ v w, IsOutside v → IsOutside w → (Relation.EqvGen R v w ↔ Relation.EqvGen R' v w)

open Classical in
/-- A point of the planes on the path of a point, and the point itself if there is none. -/
noncomputable def endOfPath (R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop) (v : (ℝ × ℝ) × ℝ) :
    (ℝ × ℝ) × ℝ :=
  if IsOutside v then v
  else if h : ∃ w, IsOutside w ∧ Relation.EqvGen R v w then h.choose else v

/-- A point of the planes is its own end. -/
theorem endOfPath_of_outside {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop} {v : (ℝ × ℝ) × ℝ}
    (hv : IsOutside v) : endOfPath R v = v :=
  if_pos hv

/-- The end is on the path and in the planes, if some point of them is. -/
theorem endOfPath_spec {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop} {v w : (ℝ × ℝ) × ℝ}
    (hw : IsOutside w) (h : Relation.EqvGen R v w) :
    IsOutside (endOfPath R v) ∧ Relation.EqvGen R v (endOfPath R v) := by
  classical
  unfold endOfPath
  split_ifs with hv h'
  · exact ⟨hv, .refl v⟩
  · exact h'.choose_spec
  · exact absurd ⟨w, hw, h⟩ h'

/-- The ends carry arcs to paths of a relation that joins the same points of the planes. -/
theorem eqvGen_endOfPath {R R' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}
    (exit : ∀ a b, R a b → ∃ w, IsOutside w ∧ Relation.EqvGen R a w)
    (same : ∀ v w, IsOutside v → IsOutside w → Relation.EqvGen R v w → Relation.EqvGen R' v w)
    {a b : (ℝ × ℝ) × ℝ} (h : R a b) :
    Relation.EqvGen R' (endOfPath R a) (endOfPath R b) := by
  obtain ⟨w, hw, hr⟩ := exit a b h
  obtain ⟨ha, ka⟩ := endOfPath_spec hw hr
  obtain ⟨hb, kb⟩ := endOfPath_spec hw ((Relation.EqvGen.symm _ _ (.rel a b h)).trans _ _ _ hr)
  exact same _ _ ha hb ((ka.symm _ _).trans _ _ _ ((Relation.EqvGen.rel a b h).trans _ _ _ kb))

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- **Comparison by pairings.**  Slab foams whose colourings correspond with the same ends,
numerators and Euler characteristics, and whose arcs join the same points of the planes, have the
same colour matrix. -/
theorem colourMatrix_eq_of_pairing {S S' : SlabFoam Γ Γ'}
    (σ : Colouring N S.toFoam ≃ Colouring N S'.toFoam)
    (hb : ∀ c, S'.bottomPigments (σ c) = S.bottomPigments c)
    (ht : ∀ c, S'.topPigments (σ c) = S.topPigments c)
    (hnum : ∀ c, S'.numerator (σ c) = S.numerator c)
    (hmono : ∀ c i, eulerChar S'.vertex ((σ c).monochrome i) =
      eulerChar S.vertex (c.monochrome i))
    (hbi : ∀ c i j, eulerChar S'.vertex ((σ c).bichrome i j) =
      eulerChar S.vertex (c.bichrome i j))
    (R : Colouring N S.toFoam → Fin N → Fin N → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop)
    (R' : Colouring N S.toFoam → Fin N → Fin N → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop)
    (hR : ∀ c i j, HasArcs c i j (R c i j)) (hR' : ∀ c i j, HasArcs (σ c) i j (R' c i j))
    (hp : ∀ c i j, IsArcPairing (R c i j) (R' c i j)) :
    colourMatrix N S = colourMatrix N S' := by
  have side : ∀ {T : SlabFoam Γ Γ'} {c : Colouring N T.toFoam} {i j : Fin N}
      {Q : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}, HasArcs c i j Q → ∀ u, c.IsCircleSide i j u →
      ∃ a b, Q a b ∧ ((tail T.vertex u = a ∧ head T.vertex u = b) ∨
        (tail T.vertex u = b ∧ head T.vertex u = a)) := by
    intro T c i j Q hQ u hu
    obtain ⟨a, b, hab, he⟩ := hQ.1 u hu
    exact ⟨a, b, hab, Sym2.eq_iff.1 he⟩
  have uniq : ∀ {T : SlabFoam Γ Γ'} {c : Colouring N T.toFoam} {i j : Fin N}
      {Q : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}, HasArcs c i j Q →
      (∀ a b a' b' v, Q a b → Q a' b' → IsOutside v → (v = a ∨ v = b) →
        (v = a' ∨ v = b') → a = a' ∧ b = b') →
      ∀ v : (ℝ × ℝ) × ℝ, IsOutside v → ∀ u u', c.IsCircleSide i j u → c.IsCircleSide i j u' →
        v ∈ edge T.vertex u → v ∈ edge T.vertex u' → edge T.vertex u = edge T.vertex u' := by
    intro T c i j Q hQ hQu v hv u u' hu hu' hm hm'
    obtain ⟨a, b, hab, he⟩ := hQ.1 u hu
    obtain ⟨a', b', hab', he'⟩ := hQ.1 u' hu'
    rw [he] at hm ⊢
    rw [he'] at hm' ⊢
    obtain ⟨rfl, rfl⟩ :=
      hQu a b a' b' v hab hab' hv (Sym2.mem_iff.1 hm) (Sym2.mem_iff.1 hm')
    rfl
  have reach : ∀ {T : SlabFoam Γ Γ'} {c : Colouring N T.toFoam} {i j : Fin N}
      {Q : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}, HasArcs c i j Q →
      (∀ a b, Q a b → ∃ w, IsOutside w ∧ Relation.EqvGen Q a w) →
      ∀ u, c.IsCircleSide i j u → ∃ w : (ℝ × ℝ) × ℝ, IsOutside w ∧
        (c.circleGraph i j).Reachable (tail T.vertex u) w := by
    intro T c i j Q hQ hexit u hu
    obtain ⟨a, b, hab, hends⟩ := side hQ u hu
    obtain ⟨w, hw, hr⟩ := hexit a b hab
    refine ⟨w, hw, ?_⟩
    rcases hends with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    exacts [hQ.reachable hr, ((hQ.reachable (.rel a b hab)).symm).trans (hQ.reachable hr)]
  have carry : ∀ {T T' : SlabFoam Γ Γ'} {c : Colouring N T.toFoam} {c' : Colouring N T'.toFoam}
      {i j : Fin N} {Q Q' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}, HasArcs c i j Q →
      HasArcs c' i j Q' → (∀ a b, Q a b → ∃ w, IsOutside w ∧ Relation.EqvGen Q a w) →
      (∀ v w, IsOutside v → IsOutside w → Relation.EqvGen Q v w → Relation.EqvGen Q' v w) →
      ∀ u, c.IsCircleSide i j u → (c'.circleGraph i j).Reachable
        (endOfPath Q (tail T.vertex u)) (endOfPath Q (head T.vertex u)) := by
    intro T T' c c' i j Q Q' hQ hQ' hexit hsame u hu
    obtain ⟨a, b, hab, hends⟩ := side hQ u hu
    have k := hQ'.reachable (eqvGen_endOfPath hexit hsame hab)
    rcases hends with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
    exacts [k, k.symm]
  exact colourMatrix_eq_of_maps σ hb ht hnum hmono hbi (fun c i j => endOfPath (R c i j))
    (fun c i j => endOfPath (R' c i j)) (fun _ _ _ _ hv => endOfPath_of_outside hv)
    (fun _ _ _ _ hv => endOfPath_of_outside hv) (fun c i j => uniq (hR c i j) (hp c i j).unique)
    (fun c i j => uniq (hR' c i j) (hp c i j).unique')
    (fun c i j => reach (hR c i j) (hp c i j).exit)
    (fun c i j => reach (hR' c i j) (hp c i j).exit')
    (fun c i j => carry (hR c i j) (hR' c i j) (hp c i j).exit
      fun v w hv hw => ((hp c i j).same v w hv hw).1)
    (fun c i j => carry (hR' c i j) (hR c i j) (hp c i j).exit'
      fun v w hv hw => ((hp c i j).same v w hv hw).2)

end SlabFoam

end GlFoam
