/-
Chambers and reflection representations of mirror systems.
-/
import Canon.Lemmas.Montesinos.Polygon.Chamber
import Canon.Published2.Coxeter.MirrorSystem

/-!
# Mirror systems

The proofs on Montesinos knots and the official library both describe the mirrors of a Coxeter
polyhedron by unit normals with prescribed products.  The two conditions on the normals, the
chambers and the reflection representations of the Coxeter group are the same.

## Main results

* `Published2.Links.MirrorSystem.isMirrorSystem_iff`: the conditions on the normals.
* `Published2.Links.MirrorSystem.chamber_eq`: the chambers.
* `Published2.Links.MirrorSystem.rep_eq`: the reflection representations.
-/

namespace Published2.Links.MirrorSystem

variable {V B : Type*} [AddCommGroup V] [Module ℝ V] {β : LinearMap.BilinForm ℝ V}
  {M : CoxeterMatrix B} {n : B → V}

/-- **Mirror systems.**  For every real vector space with a bilinear form, every Coxeter matrix and
every family of vectors: the vectors are the normals of a mirror system in the sense of the proofs
exactly when they are so officially. -/
theorem isMirrorSystem_iff :
    MirrorChamber.IsMirrorSystem β M n ↔ Coxeter.IsMirrorSystem β M n :=
  ⟨fun h => ⟨⟨h.symm⟩, h.finite, h.infinite⟩, fun h => ⟨h.isSymm.eq, fun i => by
    simp [h.apply_of_finite i i], h.apply_of_finite, h.apply_of_infinite⟩⟩

/-- **Chambers.**  For every family of vectors, the chamber of the proofs is the official open
chamber. -/
theorem chamber_eq (β : LinearMap.BilinForm ℝ V) (n : B → V) :
    MirrorChamber.chamber β n = Coxeter.openChamber β n :=
  rfl

/-- **Reflection representations.**  For every mirror system, the representation of the Coxeter
group in the proofs is the official reflection representation. -/
theorem rep_eq (h : MirrorChamber.IsMirrorSystem β M n) :
    h.rep = (isMirrorSystem_iff.1 h).reflectionRepresentation M.toCoxeterSystem :=
  M.toCoxeterSystem.ext_simple fun i => by
    rw [MirrorChamber.IsMirrorSystem.rep, Coxeter.IsMirrorSystem.reflectionRepresentation,
      M.toCoxeterSystem.lift_apply_simple, M.toCoxeterSystem.lift_apply_simple]
    refine LinearMap.ext fun x => ?_
    simp [MirrorChamber.reflect_apply, Module.preReflection_apply]

end Published2.Links.MirrorSystem
