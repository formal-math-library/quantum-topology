import Canon.Published2.SuperLine.Groupoid

/-!
# Graded lines and their isomorphisms

Two graded lines are isomorphic when they have the same degree and the modules are isomorphic. The
automorphisms of a line are the multiplications by the units of the ring.

## Main definitions and results

* `Published2.SuperLine.ofDegree R d`: the ring, as a line of degree `d`.
* `Published2.SuperLine.nonempty_iso_iff`: isomorphic lines.
* `Published2.SuperLine.nonempty_iso_ofDegree`: all lines, if the Picard group is trivial.
* `Published2.SuperLine.existsUnique_unit`: the automorphisms of a line.
-/

universe u

open CategoryTheory

namespace Published2.SuperLine

variable {R : Type u} [CommRing R]

instance (L : SuperLine R) : Module.Invertible R L.line := L.invertible

variable (R) in
/-- The ring, as a graded line of degree `d`. -/
def ofDegree (d : ZMod 2) : SuperLine R :=
  ⟨.of R R, inferInstanceAs (Module.Invertible R R), d⟩

/-- Two graded lines are isomorphic exactly when they have the same degree and the modules are
isomorphic. -/
theorem nonempty_iso_iff (L M : SuperLine R) :
    Nonempty (L ≅ M) ↔ L.degree = M.degree ∧ Nonempty (L.line ≃ₗ[R] M.line) :=
  ⟨fun ⟨e⟩ => ⟨e.hom.degree_eq, ⟨e.hom.iso.toLinearEquiv⟩⟩,
    fun ⟨h, ⟨e⟩⟩ => ⟨(Groupoid.isoEquivHom L M).symm ⟨h, e.toModuleIso⟩⟩⟩

/-- If the Picard group of the ring is trivial, as for a field or for the integers, every graded
line is isomorphic to the ring in its degree. -/
theorem nonempty_iso_ofDegree [Subsingleton (CommRing.Pic R)] (L : SuperLine R) :
    Nonempty (L ≅ ofDegree R L.degree) :=
  (nonempty_iso_iff _ _).2 ⟨rfl, Module.Invertible.free_iff_linearEquiv.1 inferInstance⟩

/-- Every morphism from a line to itself is the multiplication by exactly one unit of the ring. -/
theorem existsUnique_unit (L : SuperLine R) (f : L ⟶ L) :
    ∃! a : Rˣ, ∀ x : L.line, f.iso.hom.hom x = (a : R) • x := by
  let e : R ≃+* Module.End R L.line :=
    .ofBijective (Module.toModuleEnd R (S := R) L.line)
      (Module.Invertible.toModuleEnd_bijective R L.line)
  let g : (Module.End R L.line)ˣ := LinearMap.GeneralLinearGroup.ofLinearEquiv f.iso.toLinearEquiv
  have h (b : Rˣ) : (∀ x : L.line, f.iso.hom.hom x = (b : R) • x) ↔
      b = Units.mapEquiv e.symm.toMulEquiv g := by
    rw [Units.ext_iff, eq_comm (a := (b : R))]
    exact (LinearMap.ext_iff (f := f.iso.hom.hom) (g := e b)).symm.trans
      (e.symm_apply_eq (x := f.iso.hom.hom)).symm
  exact ⟨_, (h _).2 rfl, fun b => (h b).1⟩

end Published2.SuperLine
