/-
Generators with positions for a finite-dimensional cube complex.
-/
import Canon.Lemmas.Links2.Proofs.KhovanovCube.FiniteModel
import Canon.Lemmas.Links2.Proofs.KhovanovCube.Positions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Generators with positions for a cube complex

The elements of bases of the modules at the vertices generate a finite-dimensional cubically
filtered complex, and each of them has its vertex as a position.  So such a complex comes from a
differential on generators with positions, at the vertices of the cube or of any convex copy of it
in an ordered set.

## Main statement

* `Published2.Links.KhovanovCube.exists_positions`: generators with positions for a complex that has
  the reduced Khovanov complex as its first page.
-/

open FloerAnalysis FloerAnalysis.CubeComplex HeegaardFloer Module

noncomputable section

namespace Published2.Links.KhovanovCube

variable {n : ℕ} (C : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) n)
  [∀ I, Module.Finite (ZMod 2) (C.X I)]

/-- The elements of bases of all vertices. -/
abbrev Generators : Type := Σ I : Fin n → Bool, Fin (finrank (ZMod 2) (C.X I))

/-- The combinations of the generators are the families of elements of the vertices. -/
def generatorsEquiv : (Generators C →₀ ZMod 2) ≃ₗ[ZMod 2] ∀ I, C.X I :=
  ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Generators C)).trans
    (LinearEquiv.piCurry (ZMod 2) fun _ _ => ZMod 2)).trans
      (LinearEquiv.piCongrRight fun I => (finBasis (ZMod 2) (C.X I)).equivFun.symm)

/-- The part at a vertex of a combination of the generators. -/
theorem generatorsEquiv_apply (v : Generators C →₀ ZMod 2) (I : Fin n → Bool) :
    generatorsEquiv C v I = (finBasis (ZMod 2) (C.X I)).equivFun.symm fun i => v ⟨I, i⟩ := rfl

/-- The coefficients of a family of elements of the vertices. -/
theorem generatorsEquiv_symm_apply (w : ∀ I, C.X I) (y : Generators C) :
    (generatorsEquiv C).symm w y = (finBasis (ZMod 2) (C.X y.1)).equivFun (w y.1) y.2 := rfl

/-- The differential on the combinations of the generators. -/
def generatorsDifferential : (Generators C →₀ ZMod 2) →ₗ[ZMod 2] (Generators C →₀ ZMod 2) :=
  (generatorsEquiv C).symm.toLinearMap ∘ₗ C.differential ∘ₗ (generatorsEquiv C).toLinearMap

/-- The differential corresponds to that of the cube complex. -/
theorem generatorsEquiv_differential (v : Generators C →₀ ZMod 2) :
    generatorsEquiv C (generatorsDifferential C v) = C.differential (generatorsEquiv C v) :=
  (generatorsEquiv C).apply_symm_apply _

/-- The differential on the combinations of the generators squares to zero. -/
theorem generatorsDifferential_comp_self :
    generatorsDifferential C ∘ₗ generatorsDifferential C = 0 := by
  refine LinearMap.ext fun v => (generatorsEquiv C).injective ?_
  rw [LinearMap.comp_apply, generatorsEquiv_differential, generatorsEquiv_differential,
    LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun (differential_comp_differential C) _

/-- The differential of a combination of the generators of one vertex. -/
theorem differential_generatorsEquiv {v : Generators C →₀ ZMod 2} {I : Fin n → Bool}
    (hv : ∀ x, x.1 ≠ I → v x = 0) (J : Fin n → Bool) :
    C.differential (generatorsEquiv C v) J = C.d I J (generatorsEquiv C v I) := by
  rw [differential_apply]
  refine Finset.sum_eq_single I (fun K _ hK => ?_) fun h => absurd (Finset.mem_univ I) h
  rw [generatorsEquiv_apply, show (fun i => v ⟨K, i⟩) = 0 from funext fun i => hv ⟨K, i⟩ hK,
    map_zero, map_zero]

variable {P : Type} [PartialOrder P] (e : (Fin n → Bool) ↪o P)

/-- The differential does not lower the positions of the generators. -/
theorem le_of_generatorsDifferential_ne_zero {x y : Generators C}
    (h : generatorsDifferential C (Finsupp.single x 1) y ≠ 0) : e x.1 ≤ e y.1 := by
  rw [e.le_iff_le]
  by_contra hxy
  refine h ?_
  have h1 : C.differential (generatorsEquiv C (Finsupp.single x 1)) y.1 = 0 := by
    rw [differential_generatorsEquiv C (I := x.1) fun z hz =>
      Finsupp.single_eq_of_ne fun h => hz (congrArg Sigma.fst h), C.d_eq_zero _ _ hxy,
      LinearMap.zero_apply]
  refine (generatorsEquiv_symm_apply C _ y).trans ?_
  rw [LinearMap.comp_apply]
  exact (congrArg (fun t => (finBasis (ZMod 2) (C.X y.1)).equivFun t y.2) h1).trans
    (congrFun (map_zero _) y.2)

/-- The map from the generators at a vertex of the cube to the module of the vertex. -/
def vertexHom (I : Fin n → Bool) :
    ({x : Generators C // e x.1 ∈ ({e I} : Set P)} →₀ ZMod 2) →ₗ[ZMod 2] C.X I :=
  LinearMap.proj I ∘ₗ (generatorsEquiv C).toLinearMap ∘ₗ
    extend (fun x : Generators C => e x.1) {e I}

/-- The map from the generators to the modules is a chain map. -/
theorem vertexHom_comm (I J : Fin n → Bool) :
    C.d I J ∘ₗ vertexHom C e I =
      vertexHom C e J ∘ₗ component (fun x => e x.1) (generatorsDifferential C) {e I} {e J} := by
  refine LinearMap.ext fun u => ?_
  have h1 : ∀ x : Generators C, x.1 ≠ I → extend (fun x => e x.1) {e I} u x = 0 := fun x hx =>
    extend_apply_of_notMem u fun h => hx (e.injective h)
  refine (differential_generatorsEquiv C h1 J).symm.trans ?_
  rw [← generatorsEquiv_differential]
  refine congrArg (finBasis (ZMod 2) (C.X J)).equivFun.symm (funext fun j => ?_)
  exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
    (component (fun x => e x.1) (generatorsDifferential C) {e I} {e J} u) ⟨⟨J, j⟩, rfl⟩).symm

/-- The generators at a vertex of the cube are a basis of the module of the vertex. -/
theorem vertexHom_bijective (I : Fin n → Bool) : Function.Bijective (vertexHom C e I) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => Finsupp.ext fun x => ?_, fun z => ?_⟩
  · obtain ⟨⟨J, j⟩, hJ⟩ := x
    obtain rfl : J = I := e.injective hJ
    have h1 := (finBasis (ZMod 2) (C.X J)).equivFun.symm.map_eq_zero_iff.1 hu
    exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective u
      ⟨⟨J, j⟩, hJ⟩).symm.trans (congrFun h1 j)
  · classical
    refine ⟨restrict (fun x => e x.1) {e I} ((generatorsEquiv C).symm (Pi.single I z)), ?_⟩
    have h1 : extend (fun x : Generators C => e x.1) {e I}
        (restrict (fun x => e x.1) {e I} ((generatorsEquiv C).symm (Pi.single I z))) =
          (generatorsEquiv C).symm (Pi.single I z) := by
      refine extend_restrict fun x hx => ?_
      rw [generatorsEquiv_symm_apply, Pi.single_eq_of_ne fun h => hx (congrArg e h), map_zero,
        Pi.zero_apply]
    change generatorsEquiv C _ I = z
    rw [h1, LinearEquiv.apply_symm_apply, Pi.single_eq_same]

omit [∀ I, Module.Finite (ZMod 2) (C.X I)] in
/-- **Generators with positions.**  Up to a complex with the same first page and the same homology,
a cube complex with the reduced Khovanov complex as its first page comes from finitely many
generators at the positions of any convex copy of the cube. -/
theorem exists_positions {D : Diagram.PD} {p : D.Edge}
    {C : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) D.numCrossings}
    (h : KhovanovCube.HasKhovanovPage D p C) (e : (Fin D.numCrossings → Bool) ↪o P)
    (hconv : (Set.range e).OrdConnected) :
    ∃ (X : Type) (_ : Finite X) (pos : X → P) (d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2))
      (hd : d ∘ₗ d = 0) (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y),
      KhovanovCube.HasKhovanovPage D p (ofPositions hmono hd e hconv) ∧
        Nonempty ((ofPositions hmono hd e hconv).Homology ≃ₗ[ZMod 2] C.Homology) := by
  obtain ⟨C', _, h', ⟨φ⟩⟩ := exists_finite_model h
  have hrel : ∀ I x, C'.d I I x ∈ LinearMap.range (vertexHom C' e I) →
      ∃ y, x - C'.d I I y ∈ LinearMap.range (vertexHom C' e I) := fun I x _ =>
    ⟨0, (vertexHom_bijective C' e I).2 _⟩
  have hmono : ∀ x y : Generators C', generatorsDifferential C' (Finsupp.single x 1) y ≠ 0 →
      e x.1 ≤ e y.1 := fun _ _ => le_of_generatorsDifferential_ne_zero C' e
  have hg : ∀ I J, C'.d I J ∘ₗ vertexHom C' e I = vertexHom C' e J ∘ₗ
      (ofPositions hmono (generatorsDifferential_comp_self C') e hconv).d I J := vertexHom_comm C' e
  exact ⟨Generators C', inferInstance, fun x => e x.1, generatorsDifferential C',
    generatorsDifferential_comp_self C', hmono,
    hasKhovanovPage_of_hom hg (fun I => (vertexHom_bijective C' e I).1) hrel h',
    ⟨(homologyEquivOfHom hg (fun I => (vertexHom_bijective C' e I).1) hrel).trans φ⟩⟩

end Published2.Links.KhovanovCube
