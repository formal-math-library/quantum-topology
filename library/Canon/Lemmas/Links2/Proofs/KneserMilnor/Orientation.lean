import Canon.Bridge.Proofs.KneserMilnor.TopSigns
import Canon.Lemmas.TopManifold.DomainImage
import Canon.TopManifold.ROrientation

/-!
# Families of generators and positive coordinates, as orientations

`KneserMilnor.IsFamilyOn` speaks of classes in the local homology of a space at the points of an
open set, and `KneserMilnor.IsPositive` of coordinates `ℝ³ → M` of an oriented manifold.  The first
are the integral orientations of the open set, and the second preserve orientation.

## Main results

* `Published2.Links.KneserMilnor.isFamilyOn_iff`: a family of generators on an open set of charted
  points is a `TopManifold.ROrientation` of the set.
* `Published2.Links.KneserMilnor.exists_preservesOn_iff_isPositive`: for one orientation of space,
  the coordinates that preserve orientations are the injective positive ones.
-/

open AlgebraicTopology Function Set Topology TopManifold

universe u

namespace Published2.Links.KneserMilnor

/-- On an open set whose points have charts, classes in the local homology of the whole space form a
family of generators exactly when they are the values of an integral orientation of the open set,
carried to the whole space by the inclusion. -/
theorem isFamilyOn_iff {n : ℕ} {X : Type u} [TopologicalSpace X]
    {μ : ∀ x : X, homologyAlong ℤ ({x} : Set X) n} {U : Set X} (hU : IsOpen U)
    (hX : ∀ x ∈ U, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source) :
    KneserMilnor.IsFamilyOn μ U ↔ ∃ o : ROrientation ℤ n U, ∀ x : U,
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x n).hom
        (o.toFun x).val = μ x := by
  constructor
  · rintro ⟨-, -, ω, hc, hgen, hω⟩
    refine ⟨⟨fun x => ⟨ω x, hgen x⟩, fun x => ?_⟩, hω⟩
    obtain ⟨V, hV, hx, z, hz⟩ := hc x
    exact ⟨V, hV, hx, z, fun y hy => (congrArg (fun a => Submodule.span ℤ {a}) (hz y hy)).trans
      (hgen y), hz⟩
  · rintro ⟨o, ho⟩
    refine ⟨hU, fun x hx => ?_, fun x => (o.toFun x).val, fun x => ?_,
      fun x => (o.toFun x).span_eq_top, ho⟩
    · obtain ⟨e, he⟩ := hX x hx
      exact ⟨e.trans Homeomorph.ulift.symm.toOpenPartialHomeomorph, by simpa using he⟩
    · obtain ⟨V, hV, hx, z, -, hz⟩ := o.locally_consistent x
      exact ⟨V, hV, hx, z, hz⟩

/-- **Positive coordinates preserve orientation.** Space has an orientation for which the following
holds for every oriented three-manifold `M`, possibly with boundary, and every map `κ : ℝ³ → M`: the
map preserves orientation exactly when it is injective and positive. -/
theorem exists_preservesOn_iff_isPositive :
    ∃ o₀ : Orientation 3 (ULift.{u} (EuclideanSpace ℝ (Fin 3))),
      ∀ (M : Type u) [TopologicalSpace M] (o : Orientation 3 M), IsTopologicalManifold 3 M →
        ∀ κ : EuclideanSpace ℝ (Fin 3) → M,
          o₀.PreservesOn o (κ ∘ ULift.down) univ ↔ Injective κ ∧ KneserMilnor.IsPositive o κ := by
  have hE : IsTopologicalManifold 3 (ULift.{u} (EuclideanSpace ℝ (Fin 3))) :=
    IsTopologicalManifold.of_homeomorph
      (IsTopologicalManifold.of_chartedSpace_euclideanSpace (X := EuclideanSpace ℝ (Fin 3)))
      Homeomorph.ulift.symm
  obtain ⟨o₀, ho₀⟩ := KneserMilnor.exists_orientation hE
    (KneserMilnor.isFamilyOn_stdClass_of_isOpen (KneserMilnor.isOpen_manifoldInterior hE))
  have hI : ∀ x, x ∈ manifoldInterior 3 (ULift.{u} (EuclideanSpace ℝ (Fin 3))) := fun x =>
    KneserMilnor.mem_manifoldInterior_of_chart Homeomorph.ulift.symm.isOpenEmbedding x.down
  refine ⟨o₀, fun M _ o hM κ => ?_⟩
  have key : Continuous κ → Injective κ →
      (o₀.PreservesOn o (κ ∘ ULift.down) univ ↔ KneserMilnor.IsPositive o κ) := fun hc hi => by
    have hκ : IsOpenEmbedding κ := .of_continuous_injective_isOpenMap hc hi fun U hU =>
      (isOpen_image_and_exists_chart_of_injOn hM hU hc.continuousOn hi.injOn).1
    have hd : IsOpenEmbedding
        (univ.domRestrict (κ ∘ ULift.down : ULift.{u} (EuclideanSpace ℝ (Fin 3)) → M)) :=
      (hκ.comp Homeomorph.ulift.isOpenEmbedding).comp isOpen_univ.isOpenEmbedding_subtypeVal
    rw [KneserMilnor.preservesOn_iff hE hM isOpen_univ hd,
      show KneserMilnor.localClass o₀ = KneserMilnor.stdClass from funext fun x => ho₀ x (hI x)]
    exact ⟨fun h x => h x (mem_univ x) (hI x), fun h x _ _ => h x⟩
  constructor
  · intro h
    obtain ⟨hm, hc, hi, -⟩ := id h
    let e (v : EuclideanSpace ℝ (Fin 3)) :
        {x : ↥(manifoldInterior 3 (ULift.{u} (EuclideanSpace ℝ (Fin 3)))) // x.1 ∈ interior univ} :=
      ⟨⟨⟨v⟩, hI _⟩, by simp⟩
    have he : Continuous e := (continuous_uliftUp.subtype_mk _).subtype_mk _
    have hκi : Injective κ := fun v w hvw => by
      have := hi (a₁ := e v) (a₂ := e w) (Subtype.ext hvw)
      exact congrArg (fun x => x.1.1.down) this
    exact ⟨hκi, (key (continuous_subtype_val.comp (hc.comp he)) hκi).1 h⟩
  · rintro ⟨hi, hp⟩
    refine (key (continuous_iff_continuousAt.2 fun v => ?_) hi).2 hp
    obtain ⟨U, hU, x, hx, hc, -⟩ := hp ⟨v⟩
    have hxU : (⟨v⟩ : ULift.{u} (EuclideanSpace ℝ (Fin 3))) ∈ U := hx ▸ x.2
    exact ((hc.continuousAt (hU.mem_nhds hxU)).comp continuous_uliftUp.continuousAt :)

end Published2.Links.KneserMilnor
