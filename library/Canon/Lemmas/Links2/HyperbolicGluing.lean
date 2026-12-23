/-
The existence and the uniqueness of the isometries that glue ideal tetrahedra.
-/
import Canon.Lemmas.Links2.IdealTetrahedron
import Canon.Published2.HyperbolicGluing

/-!
# The isometries that glue ideal tetrahedra

## Main statements

* `Published2.exists_hyperbolicGluing`: ideal tetrahedra can be glued by isometries as the
  combinatorics of an oriented gluing says.
* `Published2.HyperbolicGluing.moebius_pairing_partner`: the isometries of a face and of its partner
  are inverse to each other. -/

namespace Published2

open Hyperbolic IdealTetrahedron
open scoped MatrixGroups OnePoint

universe u

variable {τ : Type u}

/-- **Existence of face pairings.** Let the tetrahedra of a combinatorial gluing have places in
hyperbolic space, such that the bijections of the vertices of their faces, together with the
orientations, reverse the sign. Then there are isometries that glue them. -/
theorem exists_hyperbolicGluing (T : TetrahedralGluing τ) {v : τ → Fin 4 → OnePoint ℂ}
    (hv : ∀ t, Function.Injective (v t)) (h : ∀ t, (Hyperbolic.shapeParameter (v t)).im ≠ 0)
    (hT : ∀ f, (Equiv.Perm.sign (T.vertexMap f) : ℤ) * ((Hyperbolic.shapeParameter (v f.1)).im *
      (Hyperbolic.shapeParameter (v (T.partner f).1)).im) < 0) :
    ∃ G : HyperbolicGluing τ, G.toTetrahedralGluing = T ∧ G.idealVertex = v := by
  choose g hg using fun f : τ × Fin 4 =>
    exists_moebiusAtInfinity_eq_of_ne (hv f.1) (hv (T.partner f).1) (T.vertexMap f) f.2
  refine ⟨⟨T, v, fun t => (isIdealTetrahedron_iff_im_ne_zero _).2 ⟨hv t, h t⟩, g, hg,
    fun f => ?_⟩, rfl, rfl⟩
  have := (image_inter_iff (hv f.1) (hv (T.partner f).1) (h f.1) (h (T.partner f).1)
    (T.vertexMap f) f.2 (hg f)).2 (hT f)
  rwa [T.vertexMap_self] at this

namespace HyperbolicGluing

variable (G : HyperbolicGluing τ)

/-- The ideal vertices of a tetrahedron are different. -/
theorem idealVertex_injective (t : τ) : Function.Injective (G.idealVertex t) :=
  ((isIdealTetrahedron_iff_im_ne_zero _).1 (G.isIdealTetrahedron t)).1

/-- The tetrahedra are not flat. -/
theorem im_shapeParameter_ne_zero (t : τ) :
    (Hyperbolic.shapeParameter (G.idealVertex t)).im ≠ 0 :=
  ((isIdealTetrahedron_iff_im_ne_zero _).1 (G.isIdealTetrahedron t)).2

/-- The isometry of a face carries it onto its partner. -/
theorem image_face (f : τ × Fin 4) :
    moebius (G.pairing f) '' face (G.idealVertex f.1) f.2 =
      face (G.idealVertex (G.partner f).1) (G.partner f).2 := by
  rw [moebius_image_face, ← G.vertexMap_self, ← face_comp_equiv]
  exact face_congr fun i hi => G.pairing_idealVertex f i hi

/-- The isometries of a face and of its partner are inverse to each other. -/
theorem moebius_pairing_partner (f : τ × Fin 4) :
    moebius (G.pairing (G.partner f)) = (moebius (G.pairing f))⁻¹ := by
  rw [← map_inv]
  refine moebius_eq_of_eq (G.idealVertex_injective (G.partner f).1) (G.partner f).2 fun i hi => ?_
  obtain ⟨j, rfl⟩ := (G.vertexMap f).surjective i
  have hj : j ≠ f.2 := fun h => hi (by rw [h, G.vertexMap_self])
  rw [G.pairing_idealVertex _ _ hi, ← G.pairing_idealVertex f j hj, G.vertexMap_partner,
    G.partner_partner]
  simp only [moebiusAtInfinity, map_inv, inv_smul_smul]
  exact congrArg _ ((G.vertexMap f).symm_apply_apply j)

/-- The bijection of the vertices of a face, together with the orientations of the tetrahedra,
reverses the sign. -/
theorem sign_vertexMap_mul (f : τ × Fin 4) :
    (Equiv.Perm.sign (G.vertexMap f) : ℤ) * ((Hyperbolic.shapeParameter (G.idealVertex f.1)).im *
      (Hyperbolic.shapeParameter (G.idealVertex (G.partner f).1)).im) < 0 :=
  (image_inter_iff (G.idealVertex_injective _) (G.idealVertex_injective _)
    (G.im_shapeParameter_ne_zero _) (G.im_shapeParameter_ne_zero _) (G.vertexMap f) f.2
    (G.pairing_idealVertex f)).1 (by rw [G.vertexMap_self f]; exact G.image_inter f)

end HyperbolicGluing

end Published2
