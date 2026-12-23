import Canon.Lemmas.Topology.TetrahedralGluing.Transport
import Canon.Published2.GluingIso.Relabel

/-!
# Pairings carried along a bijection and relabelled gluings

The proofs about moves of triangulations carry pairings of labelled faces along arbitrary bijections
of the faces.  For the faces of tetrahedra, and a bijection that comes from a bijection of the
tetrahedra with a renumbering of their vertices, this is the official relabelling of a gluing.

## Main results

* `Published2.Links.GluingIso.pairingEquiv`: gluings of tetrahedra are pairings of their faces.
* `Published2.Links.GluingIso.transport_eq_relabel`: relabelled gluings.
-/

universe u

open TetrahedralGluing

namespace Published2.Links.GluingIso

/-- A gluing of tetrahedra is a pairing of their faces in the sense of the proofs. -/
def pairingEquiv {τ : Type u} : TetrahedralGluing τ ≃ Pairing (τ × Fin 4) Prod.snd where
  toFun g := ⟨g.partner, g.vertexMap, g.partner_partner, g.partner_ne, g.vertexMap_self,
    g.vertexMap_partner⟩
  invFun C := ⟨C.partner, C.map, C.partner_partner, C.partner_ne, C.map_self, C.map_partner⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Relabelled gluings.**  Let `ε` be a bijection of the faces of the tetrahedra, with
relabellings `r` of the vertices.  If `ε` is given by a bijection `e` of the tetrahedra and
renumberings `π` of the vertices of each, then the pairing carried along `ε` is the gluing
relabelled by `e` and `π`. -/
theorem transport_eq_relabel {τ τ' : Type} (g : TetrahedralGluing τ) (e : τ ≃ τ')
    (π : τ → Equiv.Perm (Fin 4)) (ε : τ × Fin 4 ≃ τ' × Fin 4) (r : τ × Fin 4 → Equiv.Perm (Fin 4))
    (hε : ∀ t a, ε (t, a) = (e t, π t a)) (hr : ∀ t a, r (t, a) = π t) :
    (pairingEquiv g).transport ε r (fun f => by rw [hr, hε]) =
      pairingEquiv (Published2.GluingIso.relabel g e π) := by
  obtain rfl : ε = e.prodShear π := Equiv.ext fun f => hε f.1 f.2
  obtain rfl : r = fun f => π f.1 := funext fun f => hr f.1 f.2
  rfl

end Published2.Links.GluingIso
