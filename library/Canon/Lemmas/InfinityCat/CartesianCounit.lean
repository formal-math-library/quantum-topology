import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.SegalConservative
import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Counit arrows of an adjoint of a transport are cartesian

If transport along an arrow `φ` of the base has a right adjoint, the composite of a coCartesian
arrow at a value of the right adjoint with the counit is cartesian over `φ` (Lurie, *Higher topos
theory*, 5.2.2.2).  In the infinity-categorical form the conclusion is read in homotopy
categories.

## Main results

* `CategoryTheory.Adjunction.isCartesian_counit`: the statement for categories over a base.
* `InfinityCat.exists_isCartesian_counit`: the statement for quasicategories over a nerve.
-/

universe w₁ w₂ v₁ v₂ v u₁ u₂ u

namespace CategoryTheory

open CategoryTheory.Functor

variable {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒮 : Type u₂} [Category.{v₂} 𝒮] {P : 𝒳 ⥤ 𝒮}
  {R T : 𝒮} {φ : R ⟶ T} {C : Type w₁} [Category.{v} C] {C' : Type w₂} [Category.{v} C']

/-- A counit arrow of a right adjoint of transport along `φ` is cartesian over `φ`. -/
theorem Adjunction.isCartesian_counit (A : C ⥤ P.Fiber R) [A.IsEquivalence]
    (B : C' ⥤ P.Fiber T) [B.Full] [B.Faithful] {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
    (η : A ⋙ Fiber.fiberInclusion ⟶ F ⋙ B ⋙ Fiber.fiberInclusion)
    (hη : ∀ c, P.IsStronglyCocartesian φ (η.app c)) (z : C') :
    P.IsCartesian φ (η.app (G.obj z) ≫ Fiber.fiberInclusion.map (B.map (adj.counit.app z))) := by
  have hlift : ∀ {a : C} {b : C'} (ψ : F.obj a ⟶ b),
      P.IsHomLift φ (η.app a ≫ Fiber.fiberInclusion.map (B.map ψ)) := fun {a b} ψ => by
    have := (hη a).toIsHomLift
    have h₂ : P.IsHomLift (𝟙 T) (Fiber.fiberInclusion.map (B.map ψ)) := (B.map ψ).2
    infer_instance
  have := hlift (adj.counit.app z)
  refine { universal_property := fun {w} φ' hφ' => ?_ }
  let wf : P.Fiber R := Fiber.mk (IsHomLift.domain_eq P φ φ')
  let c := A.objPreimage wf
  let i : A.obj c ≅ wf := A.objObjPreimageIso wf
  let i' : Fiber.fiberInclusion.obj (A.obj c) ⟶ w := Fiber.fiberInclusion.map i.hom
  have hi : P.IsHomLift (𝟙 R) i' := i.hom.2
  have : P.IsHomLift φ (i' ≫ φ') := inferInstance
  have := hη c
  let ψ := IsCocartesian.map P φ (η.app c) (i' ≫ φ')
  have hψ : P.IsHomLift (𝟙 T) ψ := inferInstance
  let ψf : B.obj (F.obj c) ⟶ B.obj z := ⟨ψ, hψ⟩
  obtain ⟨ψ₀, hψ₀⟩ := B.map_surjective ψf
  have hfac : η.app c ≫ Fiber.fiberInclusion.map (B.map ψ₀) = i' ≫ φ' :=
    (congrArg (fun g => η.app c ≫ Fiber.fiberInclusion.map g) hψ₀).trans
      (IsCocartesian.fac P φ (η.app c) _)
  -- the arrows over the identity into `G z` are those out of the transport into `z`
  have key : ∀ x : c ⟶ G.obj z,
      Fiber.fiberInclusion.map (A.map x) ≫ η.app (G.obj z) ≫
          Fiber.fiberInclusion.map (B.map (adj.counit.app z)) =
        η.app c ≫ Fiber.fiberInclusion.map (B.map ((adj.homEquiv c z).symm x)) := fun x => by
    rw [adj.homEquiv_counit, B.map_comp, Functor.map_comp]
    have h := η.naturality x
    simp only [Functor.comp_map] at h
    rw [reassoc_of% h]
  let χf : wf ⟶ A.obj (G.obj z) := i.inv ≫ A.map (adj.homEquiv c z ψ₀)
  refine ⟨Fiber.fiberInclusion.map χf, ⟨χf.2, ?_⟩, fun χ ⟨hχ, hχe⟩ => ?_⟩
  · refine (congrArg (· ≫ _) (Functor.map_comp Fiber.fiberInclusion i.inv _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((key _).trans
        ((congrArg (fun g => η.app c ≫ Fiber.fiberInclusion.map (B.map g))
          ((adj.homEquiv c z).symm_apply_apply ψ₀)).trans hfac))).trans ?_))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ')
      ((Functor.map_comp Fiber.fiberInclusion i.inv i.hom).symm.trans
        ((congrArg _ i.inv_hom_id).trans (Fiber.fiberInclusion.map_id wf)))).trans
      (Category.id_comp φ'))
  · let χ₁ : wf ⟶ A.obj (G.obj z) := ⟨χ, hχ⟩
    obtain ⟨x, hx⟩ := A.map_surjective (i.hom ≫ χ₁)
    suffices x = adj.homEquiv c z ψ₀ by
      have h₁ : χ₁ = χf := by
        simp only [χf]
        rw [← this, hx, Iso.inv_hom_id_assoc]
      exact congrArg Fiber.fiberInclusion.map h₁
    apply (adj.homEquiv c z).symm.injective
    rw [Equiv.symm_apply_apply]
    refine B.map_injective (Fiber.hom_ext ?_)
    have h₂ : P.IsHomLift (𝟙 T)
        (Fiber.fiberInclusion.map (B.map ((adj.homEquiv c z).symm x))) :=
      (B.map ((adj.homEquiv c z).symm x)).2
    have h₃ : P.IsHomLift (𝟙 T) (Fiber.fiberInclusion.map (B.map ψ₀)) := (B.map ψ₀).2
    refine IsCocartesian.ext P φ (η.app c) _ _ ?_
    rw [hfac, ← key, hx, Functor.map_comp, Category.assoc]
    exact congrArg (Fiber.fiberInclusion.map i.hom ≫ ·) hχe

end CategoryTheory

namespace InfinityCat

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

variable {D : Type u} [Category.{v} D] {X : SSet.{max u v}} {p : X ⟶ nerve D} [Quasicategory X]
  [InnerFibration p] {s t : (nerve D) _⦋0⦌}

/-- **Counit arrows are cartesian.**  If `h` is a transformation with cocartesian components over
`φ` from an identification of `C` with the fibre over its source to `F` and an identification of
`C'` with the fibre over its target, and `F` has a right adjoint `G`, then the component at `G z`
followed by the counit at `z` is cartesian over `φ`. -/
theorem exists_isCartesian_counit (φ : nerveEquiv s ⟶ nerveEquiv t) {C C' : SSet.QCat.{max u v}}
    {F : C ⟶ C'} {G : C' ⟶ C} (adj : InfinityCat.Adjunction F G)
    (a : C.obj ⟶ fibre p s) (b : C'.obj ⟶ fibre p t)
    (ha : (mapHomotopyCategory ((truncation 2).map a)).IsEquivalence)
    (hb : (mapHomotopyCategory ((truncation 2).map b)).IsEquivalence)
    (h : C.obj ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = a ≫ (fibre p s).ι)
    (h₁ : ι₁ ≫ h = (F.hom ≫ b) ≫ (fibre p t).ι)
    (hφ : ∀ k, (indexFunctor p).IsStronglyCocartesian φ
      (HomotopyCategory.homMk (component h h₀ h₁ k).toTruncated))
    (z : C'.obj _⦋0⦌) (ε : Edge (F.hom.app _ (G.hom.app _ z)) z)
    (hε : ε.edge = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ adj.counit)) :
    (indexFunctor p).IsCartesian φ
      (HomotopyCategory.homMk (component h h₀ h₁ (G.hom.app _ z)).toTruncated ≫
        HomotopyCategory.homMk (ε.map (b ≫ (fibre p t).ι)).toTruncated) := by
  have := C.property
  have := C'.property
  have := isEquivalence_fibreToFiber p s
  have := isEquivalence_fibreToFiber p t
  let A := mapHomotopyCategory ((truncation 2).map a) ⋙ fibreToFiber p s
  let B := mapHomotopyCategory ((truncation 2).map b) ⋙ fibreToFiber p t
  let η : A ⋙ Functor.Fiber.fiberInclusion ⟶
      HoCat.functor F ⋙ B ⋙ Functor.Fiber.fiberInclusion :=
    HomotopyCategory.mkNatTrans (fun k => HomotopyCategory.homMk (component h h₀ h₁ k).toTruncated)
      (fun {x y} e => (homMk_component_square h h₀ h₁ (Edge.ofTruncated e)).symm)
  have key := (adj.homotopyCategoryAdjunction).isCartesian_counit (φ := φ) A B η
    (fun c => by
      obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective c
      exact hφ k) (HomotopyCategory.mk z)
  have hc : (adj.homotopyCategoryAdjunction).counit.app (HomotopyCategory.mk z) =
      HomotopyCategory.homMk ε.toTruncated :=
    congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated) (Edge.ext hε.symm)
  rw [hc] at key
  exact key

end InfinityCat
