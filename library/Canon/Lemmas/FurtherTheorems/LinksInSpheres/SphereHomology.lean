/-
Khovanov–Rozansky homology of links in 3-spheres as a functor.
-/
import Canon.Lemmas.FloerLinks.Ball.Functor
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CobordismLaws
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CylinderMap
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.FramingShift
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ShiftDegree
import Canon.FurtherTheorems.LinksInSpheres.Category

/-!
# The homology of links in 3-spheres

A link in a 3-sphere has the homology of the link of space of any of its markings, with the quantum
degree lowered by `N - 1` times the framing number.  Every oriented link cobordism has a map, framed
or not.  The maps of the framed ones make the homology a functor.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.cobordismMap H P Q C`: the map of a cobordism between marked links.
* `FurtherTheorems.LinksInSpheres.orientedMap H C`: its map on the homology of links in 3-spheres.
* `FurtherTheorems.LinksInSpheres.sphereHomology H`: the functor.
* `FurtherTheorems.LinksInSpheres.valueEquiv_orientedMap`: the maps in any markings.
-/

open BordismB FoamCat Set Manifold Function Metric FloerLinks FloerLinks.Ball CategoryTheory
open Lasagna.GlTwo (R3)
open scoped ContDiff Topology DirectSum

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {N : ℕ} {k : Type} [CommRing k] {X Y Z : LinkInSphere} (H : HasSphereInputs N k)
  {P : Marking X} {Q : Marking Y} {R : Marking Z}

section Marked

variable (P Q) in
/-- The map of an oriented link cobordism between marked links. -/
def cobordismMap (C : OrientedCobordism X Y) :
    LinkKhR N k P.chart.link →ₗ[k] LinkKhR N k Q.chart.link :=
  (existsUnique_isCobordismMap H P Q C).choose

/-- It is the map of each reading. -/
theorem isCobordismMap_cobordismMap (C : OrientedCobordism X Y) :
    IsCobordismMap P Q C (cobordismMap H P Q C) :=
  (existsUnique_isCobordismMap H P Q C).choose_spec.1

/-- A map of each reading is the map of the cobordism. -/
theorem IsCobordismMap.eq_cobordismMap {C : OrientedCobordism X Y}
    {φ : LinkKhR N k P.chart.link →ₗ[k] LinkKhR N k Q.chart.link} (hφ : IsCobordismMap P Q C φ) :
    φ = cobordismMap H P Q C :=
  (existsUnique_isCobordismMap H P Q C).unique hφ (isCobordismMap_cobordismMap H C)

/-- Diffeomorphic cobordisms have the same map. -/
theorem cobordismMap_eq_of_isDiffeomorphism {C C' : OrientedCobordism X Y}
    {ψ : C.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ C'.space.carrier}
    (h : C.IsDiffeomorphism C' ψ) : cobordismMap H P Q C = cobordismMap H P Q C' :=
  ((isCobordismMap_cobordismMap H C).of_isDiffeomorphism H h).eq_cobordismMap H

/-- A gluing has the composite map. -/
theorem cobordismMap_eq_comp {C₁ : OrientedCobordism X Y} {C₂ : OrientedCobordism Y Z}
    {C : OrientedCobordism X Z} {j₁ : C₁.space.carrier → C.space.carrier}
    {j₂ : C₂.space.carrier → C.space.carrier} (h : C₁.IsGluingBy C₂ C j₁ j₂) :
    cobordismMap H P R C = (cobordismMap H Q R C₂).comp (cobordismMap H P Q C₁) :=
  (((isCobordismMap_cobordismMap H C₁).comp H h
    (isCobordismMap_cobordismMap H C₂)).eq_cobordismMap H).symm

/-- The cylinder has the identity as its map between one marking and itself. -/
theorem cobordismMap_cylinder :
    cobordismMap H P P (Cobordism.cylinder X).toOrientedCobordism = LinearMap.id :=
  ((isCobordismMap_cylinder H P).eq_cobordismMap H).symm

/-- The cylinder compares two markings. -/
def markingEquiv (P P' : Marking X) : LinkKhR N k P.chart.link ≃ₗ[k] LinkKhR N k P'.chart.link :=
  LinearEquiv.ofLinearMap (cobordismMap H P P' (Cobordism.cylinder X).toOrientedCobordism)
    (cobordismMap H P' P (Cobordism.cylinder X).toOrientedCobordism)
    (by
      obtain ⟨j₁, j₂, h⟩ := (Cobordism.cylinder X).isGluingBy_cylinder_left
      rw [← cobordismMap_eq_comp H h, cobordismMap_cylinder])
    (by
      obtain ⟨j₁, j₂, h⟩ := (Cobordism.cylinder X).isGluingBy_cylinder_left
      rw [← cobordismMap_eq_comp H h, cobordismMap_cylinder])

/-- The maps of one cobordism in two markings of its incoming link. -/
theorem cobordismMap_markingEquiv (P' : Marking X) (C : OrientedCobordism X Y)
    (x : LinkKhR N k P.chart.link) :
    cobordismMap H P' Q C (markingEquiv H P P' x) = cobordismMap H P Q C x := by
  obtain ⟨j₁, j₂, h⟩ := C.isGluingBy_cylinder_left
  exact (LinearMap.congr_fun (cobordismMap_eq_comp H h) x).symm

/-- The maps of one cobordism in two markings of its outgoing link. -/
theorem markingEquiv_cobordismMap (Q' : Marking Y) (C : OrientedCobordism X Y)
    (x : LinkKhR N k P.chart.link) :
    markingEquiv H Q Q' (cobordismMap H P Q C x) = cobordismMap H P Q' C x := by
  obtain ⟨j₁, j₂, h⟩ := C.isGluingBy_cylinder_right
  exact (LinearMap.congr_fun (cobordismMap_eq_comp H h) x).symm

end Marked

/-- The marking with which the homology of a link in a 3-sphere is computed. -/
def mark (X : LinkInSphere) : Marking X :=
  Classical.arbitrary _

variable (N k) in
/-- The homology of a link in a 3-sphere. -/
abbrev sphereModule (X : LinkInSphere) : BigradedModule k :=
  moveDegree (homologyModule N k (mark X).chart.link) (0, ((N : ℤ) - 1) * framingShift X.link)

/-- The map of an oriented link cobordism, framed or not, on the homology of links in 3-spheres. -/
def orientedMap (C : OrientedCobordism X Y) : sphereModule N k X ⟶ sphereModule N k Y :=
  moveHom (homologyHom (cobordismMap H (mark X) (mark Y) C)
    ((isCobordismMap_cobordismMap H C).exists_mem_part H)) _ _

/-- Diffeomorphic cobordisms have the same map. -/
theorem orientedMap_eq_of_isDiffeomorphism {C C' : OrientedCobordism X Y}
    {ψ : C.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ C'.space.carrier}
    (h : C.IsDiffeomorphism C' ψ) : orientedMap H C = orientedMap H C' := by
  simp only [orientedMap, cobordismMap_eq_of_isDiffeomorphism H h]

/-- A gluing has the composite map. -/
theorem orientedMap_eq_comp {C₁ : OrientedCobordism X Y} {C₂ : OrientedCobordism Y Z}
    {C : OrientedCobordism X Z} {j₁ : C₁.space.carrier → C.space.carrier}
    {j₂ : C₂.space.carrier → C.space.carrier} (h : C₁.IsGluingBy C₂ C j₁ j₂) :
    orientedMap H C = orientedMap H C₁ ≫ orientedMap H C₂ := by
  rw [orientedMap, orientedMap, orientedMap, ← moveHom_comp]
  congr 1
  exact BigradedModule.Hom.ext (LinearMap.ext fun x => LinearMap.congr_fun
    (cobordismMap_eq_comp H h) x)

/-- The cylinder has the identity as its map. -/
theorem orientedMap_cylinder (X : LinkInSphere) :
    orientedMap H (Cobordism.cylinder X).toOrientedCobordism = 𝟙 (sphereModule N k X) := by
  rw [orientedMap, ← moveHom_id]
  congr 1
  exact BigradedModule.Hom.ext (LinearMap.ext fun x => LinearMap.congr_fun
    (cobordismMap_cylinder H) x)

/-- The map of a class of framed link cobordisms. -/
def classMap (f : X ⟶ Y) : sphereModule N k X ⟶ sphereModule N k Y :=
  orientedMap H (Hom.exists_rep f).choose.toOrientedCobordism

/-- It is the map of each cobordism of the class. -/
theorem classMap_mk (C : Cobordism X Y) :
    classMap H (Hom.mk C) = orientedMap H C.toOrientedCobordism := by
  obtain ⟨ψ, h, -⟩ := Cobordism.eqvGen_iff.1
    (Quotient.exact (Hom.exists_rep (Hom.mk C)).choose_spec)
  exact orientedMap_eq_of_isDiffeomorphism H h

/-- **Khovanov–Rozansky homology of links in 3-spheres.** -/
def sphereHomology : LinkInSphere ⥤ BigradedModule k where
  obj := sphereModule N k
  map := classMap H
  map_id X := by rw [← Hom.mk_cylinder, classMap_mk, orientedMap_cylinder]
  map_comp f g := by
    obtain ⟨C₁, rfl⟩ := Hom.exists_rep f
    obtain ⟨C₂, rfl⟩ := Hom.exists_rep g
    obtain ⟨C, hC⟩ := Cobordism.exists_isGluing C₁ C₂
    obtain ⟨j₁, j₂, h, -⟩ := id hC
    rw [classMap_mk, classMap_mk, ← orientedMap_eq_comp H h, ← classMap_mk]
    exact congrArg (classMap H) (Hom.comp_eq hC)

/-- The homology of a link in a 3-sphere is that of the link of space of any marking. -/
def valueEquiv (P : Marking X) :
    (⨁ p, (sphereModule N k X).part p) ≃ₗ[k] LinkKhR N k P.chart.link :=
  (movedSum (homologySum (mark X).chart.link) _).trans (markingEquiv H (mark X) P)

/-- The quantum degree is raised by `N - 1` times the framing number. -/
theorem valueEquiv_lof_mem_part (P : Marking X) (p : ℤ × ℤ) (x : (sphereModule N k X).part p) :
    valueEquiv H P (DirectSum.lof k _ (fun p => (sphereModule N k X).part p) p x) ∈
      LinkKhR.part P.chart.link (p + (0, ((N : ℤ) - 1) * framingShift X.link)) := by
  have h := homologySum_lof_mem_part (N := N) (k := k) (mark X).chart.link
    (p + (0, ((N : ℤ) - 1) * framingShift X.link)) x
  have h' := mem_of_eq_of_mem (movedSum_lof (homologySum (mark X).chart.link) _ p x) h
  exact mem_part_of_isCobordismMap_cylinder H (isCobordismMap_cobordismMap H _) _ h'

/-- **The maps on the homology of links in 3-spheres are those between marked links.** -/
theorem valueEquiv_orientedMap (P : Marking X) (Q : Marking Y) (C : OrientedCobordism X Y)
    (x : ⨁ p, (sphereModule N k X).part p) :
    valueEquiv H Q ((orientedMap H C).toLinearMap x) = cobordismMap H P Q C (valueEquiv H P x) := by
  have h := movedSum_moveHom (homologySum (mark X).chart.link) (homologySum (mark Y).chart.link)
    (0, ((N : ℤ) - 1) * framingShift X.link) (0, ((N : ℤ) - 1) * framingShift Y.link)
    (homologyHom (cobordismMap H (mark X) (mark Y) C)
      ((isCobordismMap_cobordismMap H C).exists_mem_part H)) x
  have h₁ := (homologySum (mark Y).chart.link).apply_symm_apply (cobordismMap H (mark X) (mark Y) C
    (movedSum (homologySum (mark X).chart.link) (0, ((N : ℤ) - 1) * framingShift X.link) x))
  exact (congrArg (markingEquiv H (mark Y) Q) (h.trans h₁)).trans
    ((markingEquiv_cobordismMap H Q C _).trans (cobordismMap_markingEquiv H P C _).symm)

end FurtherTheorems.LinksInSpheres

end
