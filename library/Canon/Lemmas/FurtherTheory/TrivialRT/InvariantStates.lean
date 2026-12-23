import Canon.DefectTQFT.TrivialRT.PointStates
import Canon.Lemmas.FurtherTheory.PointDefects.MappingCylinder
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Unique

/-!
# States of point defects as vectors

A point defect of the trivial theory is an invariant vector in the space of the sphere around it.

## Main results

* `DefectTQFT.isShell_iff`: shells represent the isomorphisms of spheres.
* `DefectTQFT.PointDefect.exists_state_eq`: the states of a point defect are vectors.
* `DefectTQFT.PointDefect.exists_of_invariant`: invariant vectors are states of point defects.
-/

universe u

open CategoryTheory FurtherTheory.EulerRT FurtherTheory.PointDefects FurtherTheory.RTDefect

noncomputable section

namespace DefectTQFT

open StratifiedComplex Ribbonisation

section Shells

variable {n : ℕ} {D : DefectData.{u} n} {S S' : DefectObj D}

/-- Shells are the bordisms that represent isomorphisms of spheres. -/
theorem isShell_iff {W : DefectBordism S' S} :
    IsShell W ↔ ∃ e : Iso S'.complex S.complex, W.toHom = isoHom e := by
  refine exists_congr fun e => ⟨toHom_eq_isoHom, fun h => ?_⟩
  exact (IsoAlong.of_isoRelEnds (DefectBordism.equivalent_iff_isoRelEnds.1
    (Quotient.exact h))).trans (exists_mapCylinder e).choose_spec

theorem isShell_cylinder (S : DefectObj D) : IsShell (DefectBordism.cylinder S) :=
  isShell_iff.2 ⟨.refl _, (DefectBordism.toHom_cylinder S).trans isoHom_refl.symm⟩

/-- Isomorphic spheres are the ends of a shell. -/
theorem exists_isShell (e : Iso S'.complex S.complex) :
    ∃ W : DefectBordism S' S, IsShell W ∧ W.toHom = isoHom e :=
  let ⟨W, hW⟩ := exists_mapCylinder e
  ⟨W, ⟨e, hW⟩, toHom_eq_isoHom hW⟩

end Shells

variable {k : Type u} [Field k] {Z : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
  {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
    Z.obj X →ₗ[k] (EndColouring X.complex → k)}

/-- The states of a point defect are vectors in the spaces of the spheres, and the shells take them
to each other. -/
theorem PointDefect.exists_state_eq (x : PointDefect k) (hZ : IsEulerRTTheory Z ι) :
    ∃ ψ : ∀ S : DefectObj (eulerRTData k), .mk S.complex = x.sphere → Z.obj S,
      (∀ S hS μ, x.state S hS μ = ι S μ (ψ S hS)) ∧
      ∀ S' S hS' hS (W : DefectBordism S' S), IsShell W →
        (Z.map W.toHom).hom (ψ S' hS') = ψ S hS := by
  obtain ⟨hι, hrange, hmap, -⟩ := hZ
  have key (S : DefectObj (eulerRTData k)) (hS : .mk S.complex = x.sphere) :
      ∃ ψ, ∀ μ, x.state S hS μ = ι S μ ψ := by
    obtain ⟨μ⟩ := nonempty_endFraming S
    obtain ⟨d⟩ := nonempty_eulerFraming (DefectBordism.cylinder S) μ μ
    obtain ⟨ψ, hψ⟩ := (hrange S μ _ d (DefectBordism.toHom_cylinder S)).ge ⟨_, rfl⟩
    have hψ := hψ.trans (x.value_state hS hS _ d (isShell_cylinder S))
    refine ⟨ψ, fun ν => ?_⟩
    obtain ⟨d⟩ := nonempty_eulerFraming (DefectBordism.cylinder S) μ ν
    rw [← x.value_state hS hS _ d (isShell_cylinder S), ← hψ, ← hmap, DefectBordism.toHom_cylinder,
      Z.map_id]
    rfl
  choose ψ hψ using key
  refine ⟨ψ, hψ, fun S' S hS' hS W hW => ?_⟩
  obtain ⟨μ⟩ := nonempty_endFraming S'
  obtain ⟨ν⟩ := nonempty_endFraming S
  obtain ⟨d⟩ := nonempty_eulerFraming W μ ν
  exact hι S ν ((hmap S' S μ ν W d _).trans (by rw [← hψ, ← hψ, x.value_state hS' hS W d hW]))

/-- A vector in the space of a sphere that no shell changes is the state of a point defect. -/
theorem PointDefect.exists_of_invariant (hZ : IsEulerRTTheory Z ι) {S : DefectObj (eulerRTData k)}
    (hS : IsDefectSphere (eulerRTData k).adjacency (i := 0) S.complex) {ψ : Z.obj S}
    (hψ : ∀ W : DefectBordism S S, IsShell W → (Z.map W.toHom).hom ψ = ψ) :
    ∃ (x : PointDefect k) (hx : Class.mk S.complex = x.sphere), ∀ μ, x.state S hx μ = ι S μ ψ := by
  have hiso {T : DefectObj (eulerRTData k)} (h : Class.mk T.complex = Class.mk S.complex) :
      Nonempty (Iso S.complex T.complex) := class_mk_eq_mk_iff.1 h.symm
  have hcomp {A B C : DefectObj (eulerRTData k)} (f : A ⟶ B) (g : B ⟶ C) (v : Z.obj A) :
      (Z.map (f ≫ g)).hom v = (Z.map g).hom ((Z.map f).hom v) := by
    rw [Z.map_comp]
    rfl
  have key {T : DefectObj (eulerRTData k)} (e e' : Iso S.complex T.complex) :
      (Z.map (isoHom e)).hom ψ = (Z.map (isoHom e')).hom ψ := by
    have h : isoHom e = isoHom (e.trans e'.symm) ≫ isoHom e' := by
      rw [← isoHom_trans]
      exact isoHom_congr (funext fun x => (e'.toHomeomorph.apply_symm_apply _).symm)
    obtain ⟨W, hW, hW'⟩ := exists_isShell (e.trans e'.symm)
    rw [h, hcomp, ← hW', hψ W hW]
  refine ⟨⟨.mk S.complex, ⟨_, rfl, hS⟩, fun T hT μ => ι T μ ((Z.map (isoHom (hiso hT).some)).hom ψ),
    fun {T' T} hT' hT {μ ν} W d hW => ?_⟩, rfl, fun μ => ?_⟩
  · obtain ⟨e, he⟩ := isShell_iff.1 hW
    rw [← hZ.2.2.1 T' T μ ν W d, he, ← hcomp, ← isoHom_trans]
    exact congrArg (ι T ν) (key _ _)
  · exact congrArg (ι S μ) ((key _ (.refl _)).trans (by rw [isoHom_refl, Z.map_id]; rfl))

end DefectTQFT
