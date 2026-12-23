import Canon.Lemmas.Topology.TetrahedralGluing.Joined
import Canon.Published2.GluingComponents

/-!
# Adjacent tetrahedra and connected gluings

Tetrahedra are adjacent when faces of them are glued, and a gluing is in one piece when chains of
adjacent tetrahedra link any two. These are the adjacency and the connectedness of the face pairing
graph.

## Main results

* `Published2.Links.TetrahedralGluing.adjacent_iff`
* `Published2.Links.TetrahedralGluing.isJoined_iff`
-/

namespace Published2.Links.TetrahedralGluing

open GluingComponents

variable {τ : Type} (K : _root_.TetrahedralGluing τ)

/-- **Two tetrahedra are adjacent exactly when they are adjacent vertices of the face pairing
graph**, for every gluing. -/
theorem adjacent_iff (s t : τ) : K.Adjacent s t ↔ (facePairingGraph K).Adj s t := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨(s, a), rfl⟩, rfl⟩
  · rintro ⟨-, ⟨f, rfl⟩, h⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
    · exact ⟨f.2, rfl⟩
    · exact ⟨(K.partner f).2, congrArg Prod.fst (K.partner_partner f)⟩

/-- **A gluing is in one piece exactly when its face pairing graph is connected**, for every gluing,
the one without tetrahedra included. -/
theorem isJoined_iff : K.IsJoined ↔ IsConnected K := by
  refine forall₂_congr fun s t => ?_
  rw [show K.Adjacent = (facePairingGraph K).Adj from
    funext fun s => funext fun t => propext (adjacent_iff K s t)]
  refine ⟨fun h => ⟨trivial, ?_⟩, ?_⟩
  · have : Std.Symm (facePairingGraph K).Adj := ⟨fun _ _ h => h.symm⟩
    induction h with
    | rel _ _ h => exact .single h
    | refl _ => exact .refl
    | symm _ _ _ ih => exact symm ih
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · rintro ⟨-, h⟩
    induction h with
    | refl => exact .refl _
    | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)

end Published2.Links.TetrahedralGluing
