import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Transport between the fibres of a localized opfibration

Let `L : nerve D ⟶ E` be a map over the nerve of a functor `p : D ⥤ I` that sends strongly
cocartesian morphisms to coCartesian edges of `q : E ⟶ S`, such as the localization of an
opfibration at vertical morphisms.  A family in a fibre of `p` with natural cocartesian morphisms
over `φ` to a family in another computes, after `L`, every functor associated to the edge of `φ`.

## Main results

* `InfinityCat.IsAssociatedFunctor.areNaturallyEquivalent_comp_of_transformation`: a coCartesian
  transformation out of a family in a fibre computes the associated functors on that family.
* `InfinityCat.IsAssociatedFunctor.areNaturallyEquivalent_nerveMap_comp`: the same for a natural
  cocartesian morphism between fibres of a functor.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

variable {D I : Type u} [Category.{v} D] [Category.{v} I] {p : D ⥤ I}

/-- A coCartesian transformation out of a family in a fibre ends at the value of an associated
functor on that family. -/
theorem IsAssociatedFunctor.areNaturallyEquivalent_comp_of_transformation {X S K : SSet.{u}}
    {q : X ⟶ S} (hq : IsCoCartesianFibration q) {s t : S _⦋0⦌} {f : Edge s t}
    {F : (fibre q s : SSet.{u}) ⟶ fibre q t} (hF : IsAssociatedFunctor q f F)
    {a : K ⟶ (fibre q s : SSet.{u})} {b : K ⟶ (fibre q t : SSet.{u})} {h : K ⊗ Δ[1] ⟶ X}
    (hh : IsCoCartesianTransformation q f.edge h) (h₀ : ι₀ ≫ h = a ≫ (fibre q s).ι)
    (h₁ : ι₁ ≫ h = b ≫ (fibre q t).ι) : AreNaturallyEquivalent (a ≫ F) b := by
  obtain ⟨g, ⟨hgp, hgc⟩, g₀, g₁⟩ := hF
  refine Straightening.areNaturallyEquivalent_of_transformations hq f.tgt_eq
    (G := a ▷ Δ[1] ≫ g) ⟨?_, fun k => ?_⟩ hh ?_ ?_ h₁
  · rw [Category.assoc, hgp, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hgc _
  · rw [ι₀_comp_assoc, g₀, h₀]
  · rw [ι₁_comp_assoc, g₁, Category.assoc]

variable {C : Type u} [Category.{v} C] {i j : I} {φ : i ⟶ j} {a : C ⥤ p.Fiber i}
  {b : C ⥤ p.Fiber j}

/-- A natural morphism over `φ` between objects of two fibres lies over the constant natural
transformation at `φ`. -/
theorem transformationFunctor_comp_of_isHomLift
    (η : a ⋙ Functor.Fiber.fiberInclusion ⟶ b ⋙ Functor.Fiber.fiberInclusion)
    (hη : ∀ c, p.IsHomLift φ (η.app c)) :
    transformationFunctor η ⋙ p =
      CategoryTheory.Prod.fst (Fin 2) C ⋙ ComposableArrows.mk₁ φ := by
  have hobj : ∀ x : Fin 2 × C, (transformationFunctor η ⋙ p).obj x =
      (CategoryTheory.Prod.fst (Fin 2) C ⋙ ComposableArrows.mk₁ φ).obj x := by
    rintro ⟨k, c⟩
    fin_cases k
    · exact (a.obj c).2
    · exact (b.obj c).2
  refine CategoryTheory.Functor.ext hobj ?_
  rintro ⟨k, c⟩ ⟨l, c'⟩ ⟨⟨⟨hkl⟩⟩, f⟩
  have := (a.map f).2
  have := (b.map f).2
  fin_cases k <;> fin_cases l
  · change p.map (𝟙 (a.obj c).1 ≫ (a.map f).1) = eqToHom _ ≫ 𝟙 i ≫ eqToHom _
    rw [Category.id_comp, IsHomLift.fac' p (𝟙 i) (a.map f).1]
  · change p.map (η.app c ≫ (b.map f).1) = eqToHom _ ≫ φ ≫ eqToHom _
    have : p.IsHomLift φ (η.app c ≫ (b.map f).1) :=
      @IsHomLift.comp_lift_id_right _ _ _ _ p (a.obj c).1 (b.obj c).1 (b.obj c').1 i j φ
        (η.app c) (hη c) (b.map f).1 (b.map f).2
    rw [IsHomLift.fac' p φ (η.app c ≫ (b.map f).1)]
  · exact absurd hkl (Nat.not_succ_le_zero 0)
  · change p.map (𝟙 (b.obj c).1 ≫ (b.map f).1) = eqToHom _ ≫ 𝟙 j ≫ eqToHom _
    rw [Category.id_comp, IsHomLift.fac' p (𝟙 j) (b.map f).1]

/-- A strongly cocartesian morphism is one over its image. -/
theorem isStronglyCocartesian_map_self {d d' : D} (φ : i ⟶ j) (θ : d ⟶ d')
    [p.IsStronglyCocartesian φ θ] : p.IsStronglyCocartesian (p.map θ) θ := by
  obtain rfl : p.obj d = i := IsHomLift.domain_eq p φ θ
  obtain rfl : p.obj d' = j := IsHomLift.codomain_eq p φ θ
  rwa [← IsHomLift.eq_of_isHomLift p φ θ]

variable {E S : SSet.{max u v}} {L : nerve D ⟶ E} {q : E ⟶ S}

/-- **Transport in a localized opfibration.**  A natural strongly cocartesian morphism over
`φ : i ⟶ j` from a family in the fibre over `i` to one in the fibre over `j` computes, after the
maps to the fibres of `q`, every functor associated to the edge of `φ` on the first family. -/
theorem IsAssociatedFunctor.areNaturallyEquivalent_nerveMap_comp (hq : IsCoCartesianFibration q)
    (e : nerve I ⟶ S) (hLq : L ≫ q = nerveMap p ≫ e)
    (hcc : ∀ {d d' : D} (θ : d ⟶ d'), p.IsStronglyCocartesian (p.map θ) θ →
      IsCoCartesianEdge q (L.app (op ⦋1⦌) (ComposableArrows.mk₁ θ)))
    {η : a ⋙ Functor.Fiber.fiberInclusion ⟶ b ⋙ Functor.Fiber.fiberInclusion}
    (hη : ∀ c, p.IsStronglyCocartesian φ (η.app c))
    {s s' : S _⦋0⦌} {f : Edge s s'} (hf : f.edge = e.app (op ⦋1⦌) (ComposableArrows.mk₁ φ))
    {l : nerve (p.Fiber i) ⟶ (fibre q s : SSet.{max u v})}
    (hl : l ≫ (fibre q s).ι = nerveMap Functor.Fiber.fiberInclusion ≫ L)
    {l' : nerve (p.Fiber j) ⟶ (fibre q s' : SSet.{max u v})}
    (hl' : l' ≫ (fibre q s').ι = nerveMap Functor.Fiber.fiberInclusion ≫ L)
    {F : (fibre q s : SSet.{max u v}) ⟶ fibre q s'} (hF : IsAssociatedFunctor q f F) :
    AreNaturallyEquivalent ((nerveMap a ≫ l) ≫ F) (nerveMap b ≫ l') := by
  refine hF.areNaturallyEquivalent_comp_of_transformation hq
    (h := nerveHomotopy η ≫ L) ⟨?_, fun k => ?_⟩ ?_ ?_
  · rw [Category.assoc, hLq, ← Category.assoc,
      nerveHomotopy_comp_nerveMap η p φ (transformationFunctor_comp_of_isHomLift η fun c =>
        (hη c).toIsHomLift),
      Category.assoc, hf]
    exact congrArg (snd _ _ ≫ ·) ((Equiv.eq_symm_apply _).2
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg (e.app _) (Equiv.apply_symm_apply _ _))))
  · obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective k
    rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
    have := hη c
    exact hcc _ (isStronglyCocartesian_map_self φ (η.app c))
  · rw [ι₀_nerveHomotopy_assoc, Category.assoc, hl]
    rfl
  · rw [ι₁_nerveHomotopy_assoc, Category.assoc, hl']
    rfl

end InfinityCat
