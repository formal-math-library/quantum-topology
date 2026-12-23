import Canon.Published2.Coxeter.MirrorSystem

/-!
# The reflection representation of a Coxeter polyhedron

The generators of the Coxeter group of a Coxeter polyhedron act as the reflections in its walls, and
the whole group acts by isometries of the bilinear form.
-/

namespace Published2.Coxeter.IsMirrorSystem

open LinearMap (BilinForm)
open Module

variable {V S W : Type*} [AddCommGroup V] [Module ℝ V] [Group W] {B : BilinForm ℝ V}
  {M : CoxeterMatrix S} {e : S → V} (h : IsMirrorSystem B M e) (cs : CoxeterSystem M W)

include h

/-- The normals are unit vectors. -/
theorem apply_self (s : S) : B (e s) (e s) = 1 := by
  simp [h.apply_of_finite s s]

/-- A generator acts as the reflection in its mirror. -/
theorem reflectionRepresentation_simple (s : S) (v : V) :
    h.reflectionRepresentation cs (cs.simple s) v = v - (2 * B (e s) v) • e s := by
  rw [reflectionRepresentation, cs.lift_apply_simple]
  simp [preReflection_apply]

/-- The Coxeter group acts by isometries of the form. -/
theorem apply_reflectionRepresentation (w : W) (u v : V) :
    B (h.reflectionRepresentation cs w u) (h.reflectionRepresentation cs w v) = B u v := by
  have key (s : S) (u v : V) : B (h.reflectionRepresentation cs (cs.simple s) u)
      (h.reflectionRepresentation cs (cs.simple s) v) = B u v := by
    have hu : B u (e s) = B (e s) u := h.isSymm.eq u (e s)
    simp only [h.reflectionRepresentation_simple, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, h.apply_self, hu]
    ring
  induction w using cs.simple_induction_left with
  | one => simp
  | mul_simple_left w s ih => rw [map_mul, End.mul_apply, End.mul_apply, key, ih]

end Published2.Coxeter.IsMirrorSystem
