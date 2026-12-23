/-
Pairings of labelled faces as gluings of tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Patch

/-!
# Pairings of labelled faces and gluings of tetrahedra

`TetrahedralGluing.Pairing X lab` is a pairing of a set `X` of faces, the face `x` being opposite
the vertex `lab x`, with bijections of the vertex labels.  It is a gluing of the tetrahedra
indexed by `τ` (`TetrahedralGluing τ`) as soon as the faces are those of these tetrahedra, that
is, as soon as a bijection from `X` to `τ × Fin 4` carries `lab` to the second coordinate.

## Main results

* `Published3.Links.pairingEquivGluing`: the bijection between the pairings of `X` and the gluings
  of `τ` that a labelled bijection `X ≃ τ × Fin 4` induces.
* `Published3.Links.existsUnique_pairing_eq_gluing`,
  `Published3.Links.existsUnique_gluing_eq_pairing`: on the faces of the tetrahedra of `τ`, the
  gluings and the pairings are the same data.
-/

universe u v

namespace Published3.Links

open TetrahedralGluing

variable {X : Type u} {τ : Type v} {lab : X → Fin 4}

/-- A bijection from the set `X` of labelled faces to the faces of the tetrahedra of `τ` that
respects the labels turns the pairings of `X` into the gluings of these tetrahedra. -/
@[simps]
def pairingEquivGluing (e : X ≃ τ × Fin 4) (he : ∀ x, (e x).2 = lab x) :
    Pairing X lab ≃ TetrahedralGluing τ where
  toFun P :=
    { partner := fun f => e (P.partner (e.symm f))
      vertexMap := fun f => P.map (e.symm f)
      partner_partner := fun f => by simp [P.partner_partner]
      partner_ne := fun f h => P.partner_ne (e.symm f) (e.injective (by simpa using h))
      vertexMap_self := fun f => by
        have h := P.map_self (e.symm f)
        rw [← he, ← he, Equiv.apply_symm_apply] at h
        exact h
      vertexMap_partner := fun f => by simp [P.map_partner] }
  invFun g :=
    { partner := fun x => e.symm (g.partner (e x))
      map := fun x => g.vertexMap (e x)
      partner_partner := fun x => by simp [g.partner_partner]
      partner_ne := fun x h => g.partner_ne (e x) (e.symm.injective (by simpa using h))
      map_self := fun x => by simp [← he, g.vertexMap_self]
      map_partner := fun x => by simp [g.vertexMap_partner] }
  left_inv P := by simp
  right_inv g := by simp

/-- Every gluing of the tetrahedra of `τ` is exactly one pairing of their faces, with the same
partners and the same bijections of the vertex labels. -/
theorem existsUnique_pairing_eq_gluing (g : TetrahedralGluing τ) :
    ∃! P : Pairing (τ × Fin 4) Prod.snd, P.partner = g.partner ∧ P.map = g.vertexMap :=
  ⟨(pairingEquivGluing (.refl _) fun _ => rfl).symm g, ⟨rfl, rfl⟩, fun P hP => by
    cases P
    obtain ⟨rfl, rfl⟩ := hP
    rfl⟩

/-- Every pairing of the faces of the tetrahedra of `τ` is exactly one gluing of these tetrahedra,
with the same partners and the same bijections of the vertex labels. -/
theorem existsUnique_gluing_eq_pairing (P : Pairing (τ × Fin 4) Prod.snd) :
    ∃! g : TetrahedralGluing τ, g.partner = P.partner ∧ g.vertexMap = P.map :=
  ⟨pairingEquivGluing (.refl _) (fun _ => rfl) P, ⟨rfl, rfl⟩, fun g hg => by
    cases g
    obtain ⟨rfl, rfl⟩ := hg
    rfl⟩

end Published3.Links
