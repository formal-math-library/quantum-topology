/-
Layers of tetrahedra whose sides are glued in pairs along equal triangles.
-/
import Canon.Lemmas.Links2.ComplexGluing.Matching
import Canon.Lemmas.SpineCalculus.PolygonFlips.Fronts
import Canon.Published2.VertexColouring

/-!
# Tetrahedra glued along equal triangles

The proofs on the flips of polygons glue the sides of tetrahedra with labelled vertices in pairs, so
that glued sides have the same labels.  This is an official gluing of tetrahedra whose labels are a
proper colouring of the vertices; the sides are glued by the labels.

## Main statement

* `Published2.Links.VertexColouring.isPairing_iff`
-/

open Published2.VertexColouring SpineCalculus.PolygonFlips

namespace Published2.Links.VertexColouring

variable {Λ ι : Type*} [DecidableEq ι] {vert : Λ → Fin 4 → ι} {nb : Λ × Fin 4 → Λ × Fin 4}

/-- **The gluings agree**: the sides of labelled tetrahedra are glued by `nb` along equal triangles
if and only if `nb` is the pairing of the faces of an official gluing of these tetrahedra in which
the labels are a proper colouring. -/
theorem isPairing_iff : IsPairing vert nb ↔
    ∃ g : TetrahedralGluing Λ, g.partner = nb ∧ IsProperColouring g vert := by
  have hs (s : Λ × Fin 4) : sideVerts vert s = ({s.2}ᶜ : Finset (Fin 4)).image (vert s.1) := by
    rw [sideVerts, Finset.compl_singleton]
  constructor
  · intro h
    let v (L : Λ) : Fin 4 ↪ ι := ⟨vert L, h.injective L⟩
    have hv (s : Λ × Fin 4) : ({(nb s).2}ᶜ : Finset (Fin 4)).map (v (nb s).1) =
        ({s.2}ᶜ : Finset (Fin 4)).map (v s.1) := by
      rw [Finset.map_eq_image, Finset.map_eq_image]
      exact (hs _).symm.trans ((h.verts_nb s).trans (hs s))
    refine ⟨⟨nb, fun s => .ofBijective _ (ComplexGluing.bijective_matching (hv s)), h.nb_nb,
      h.nb_ne, fun s => if_pos rfl, fun s => eq_inv_of_mul_eq_one_left (Equiv.ext fun a => ?_)⟩,
      rfl, fun s a ha => ?_, fun L _ _ => (h.injective L).ne⟩
    · simp only [Equiv.Perm.mul_apply, Equiv.ofBijective_apply, h.nb_nb]
      exact ComplexGluing.matching_matching (hv s) a
    · refine (congrArg (v (nb s).1) (if_neg ha)).trans ?_
      exact (ComplexGluing.apply_invFun (hv s) ha).2
  · rintro ⟨g, rfl, h⟩
    refine ⟨fun L a b => not_imp_not.1 (h.ne L a b), g.partner_partner, g.partner_ne, fun s => ?_⟩
    have he : ({(g.partner s).2}ᶜ : Finset (Fin 4)) =
        ({s.2}ᶜ : Finset (Fin 4)).image (g.vertexMap s) := by
      ext a
      obtain ⟨a, rfl⟩ := (g.vertexMap s).surjective a
      simp [← g.vertexMap_self]
    rw [hs, hs, he, Finset.image_image]
    exact Finset.image_congr fun a ha => h.map_eq s a (by simpa using ha)

end Published2.Links.VertexColouring
