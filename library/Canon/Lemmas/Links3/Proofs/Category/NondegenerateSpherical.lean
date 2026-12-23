import Canon.Lemmas.SharedLemmasB.Proofs.NondegenerateSpherical
import Canon.Lemmas.Links3.Proofs.Category.Spherical

/-!
# Non-degenerate spherical categories over left and over right duals

Some proofs use the condition `Canon.IsNondegenerateSpherical` on a pivotal category with right
duals: only the zero morphism pairs to zero, under the trace, with every morphism back.  The
official non-degenerate spherical categories have traces over left duals and are also additive
spherical categories over a field.  For the corresponding pivotal structures, the official notion is
the condition of the proofs for additive spherical categories.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.Spherical

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C] {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **Additive spherical categories.**  A pivotal category with right duals is an additive spherical
category in the sense of the proofs exactly when it is one officially, for the corresponding pivotal
structure on the left duals. -/
theorem isAdditiveSpherical_iff (P : Canon.PivotalCategory C) :
    Canon.IsAdditiveSpherical k C ↔
      letI := pivotalEquiv C P
      PivotalCategory.IsAdditiveSpherical C k := by
  let _ := pivotalEquiv C P
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact { (isSpherical_iff P).1 h.toIsSpherical with
      bijective_smul_id := h.unit_bijective
      finiteDimensional_hom := h.finiteDimensional }
  · exact { (isSpherical_iff P).2 h.toIsSpherical with
      unit_bijective := h.bijective_smul_id
      finiteDimensional := h.finiteDimensional_hom }

/-- **Non-degenerate spherical categories.**  An additive spherical category is non-degenerate in
the sense of the proofs exactly when it is non-degenerate officially. -/
theorem isNondegenerateSpherical_iff (P : Canon.PivotalCategory C)
    [Canon.IsAdditiveSpherical k C] :
    Canon.IsNondegenerateSpherical C ↔
      letI := pivotalEquiv C P
      PivotalCategory.IsNondegenerateSpherical C k := by
  let _ : RigidCategory C := {}
  let _ := (SharedLemmasB.Spherical.pivotalEquiv C).symm P
  let _ := pivotalEquiv C P
  have h := SharedLemmasB.NondegenerateSpherical.iff_leftDuals (C := C) (k := k)
    SharedLemmasB.PivotalLoops.leftTrace_eq SharedLemmasB.PivotalLoops.rightTrace_eq fun _ => rfl
  exact ⟨fun hn => h.2 ⟨inferInstance, hn⟩, fun hn => (h.1 hn).2⟩

end Published3.Links.Spherical
