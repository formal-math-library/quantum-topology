import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionFunctor
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionOfEquivalence
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.SegalConservative
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

/-!
# Segal's condition on homotopy categories, over the nerve of a category

Let `r : M ⟶ A` be a map over the nerve of a category `D` between coCartesian fibrations, which
preserves coCartesian edges, and let `o` be an object of `D`.  If along some arrows `t : d ⟶ o` an
associated functor and `r` make the fibre over `d` the product of the fibre of `A` over `d` and
the fibre over `o`, the homotopy categories satisfy the hypotheses of `SegalAction.IsTensored`.

## Main definitions and results

* `InfinityCat.SegalFibration.mapHo`, `InfinityCat.SegalFibration.fibreHoAt`.
* `InfinityCat.SegalFibration.isTensored`: the hypotheses of the action hold.
* `InfinityCat.SegalFibration.linearHom`: a map of such fibrations acts compatibly.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)
open CategoryTheory.SegalAction

namespace InfinityCat.SegalFibration

variable {D : Type u} [Category.{v} D] {A M N : SSet.{max u v}}

/-- The functor of homotopy categories of a map to `A`. -/
noncomputable abbrev mapHo {X Y : SSet.{w}} (f : X ⟶ Y) :
    ((truncation 2).obj X).HomotopyCategory ⥤ ((truncation 2).obj Y).HomotopyCategory :=
  mapHomotopyCategory ((truncation 2).map f)

/-- The functor of a composite is the composite of the functors. -/
theorem mapHo_comp {X Y Z : SSet.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapHo (f ≫ g) = mapHo f ⋙ mapHo g := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) (fun x y e => ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The transformation of functors of homotopy categories of a homotopy. -/
noncomputable def homotopyHo {K X : SSet.{w}} [Quasicategory X] {f g : K ⟶ X}
    (H : K ⊗ Δ[1] ⟶ X) (H₀ : ι₀ ≫ H = f) (H₁ : ι₁ ≫ H = g) : mapHo f ⟶ mapHo g :=
  HomotopyCategory.mkNatTrans
    (fun x => HomotopyCategory.homMk (component H H₀ H₁ x).toTruncated)
    (fun _ _ e => (homMk_component_square H H₀ H₁ (Edge.ofTruncated e)).symm)

variable (p : A ⟶ nerve D) (r : M ⟶ A)

/-- The functor to `A` followed by that to `D` is that to `D`. -/
theorem mapHo_comp_indexFunctor : mapHo r ⋙ indexFunctor p = indexFunctor (r ≫ p) :=
  mapHomotopyCategory_comp_indexFunctor p r

/-- The homotopy category of a fibre, in the fibre. -/
noncomputable def fibreHoAt (s : (nerve D) _⦋0⦌) :
    ((truncation 2).obj (fibre (r ≫ p) s : SSet.{max u v})).HomotopyCategory ⥤
      (mapHo r ⋙ indexFunctor p).Fiber (nerveEquiv s) :=
  Functor.Fiber.inducedFunctor (F := mapHo (fibre (r ≫ p) s).ι) (by
    rw [mapHo_comp_indexFunctor]
    exact indexFunctor_fibre (r ≫ p) _)

/-- The homotopy category of a fibre is the fibre of the homotopy category. -/
theorem isEquivalence_fibreHoAt [Quasicategory M] (h : InnerFibration (r ≫ p))
    (s : (nerve D) _⦋0⦌) : (fibreHoAt p r s).IsEquivalence := by
  have key : ∀ (P : ((truncation 2).obj M).HomotopyCategory ⥤ D)
      (e : indexFunctor (r ≫ p) = P) (hF : mapHo (fibre (r ≫ p) s).ι ⋙ P =
        (Functor.const _).obj (nerveEquiv s)),
      (Functor.Fiber.inducedFunctor hF).IsEquivalence := by
    rintro P rfl hF
    exact isEquivalence_fibreToFiber (r ≫ p) _
  exact key _ (mapHo_comp_indexFunctor p r).symm _

/-- The comparisons of the fibres commute with the map to `A`. -/
theorem fibreHoAt_comp_fiberMap (s : (nerve D) _⦋0⦌) :
    fibreHoAt p r s ⋙ SegalAction.fiberMap (mapHo r) (indexFunctor p) (nerveEquiv s) =
      mapHo (fibreMap r rfl s) ⋙ fibreToFiber p s := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) (fun x y e => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Functor.Fiber.hom_ext rfl

variable {p r} (hr : IsCoCartesianFibration (r ≫ p)) (hp : IsCoCartesianFibration p)
  (hmap : ∀ e : M _⦋1⦌, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
include hr

/-- Strongly cocartesian lifts exist in the homotopy category. -/
theorem exists_cocartesian (x : ((truncation 2).obj M).HomotopyCategory) {S : D}
    (f : (mapHo r ⋙ indexFunctor p).obj x ⟶ S) :
    ∃ (y : ((truncation 2).obj M).HomotopyCategory) (φ : x ⟶ y),
      (mapHo r ⋙ indexFunctor p).IsStronglyCocartesian f φ := by
  have := hr.1
  have := quasicategory_of_innerFibration (r ≫ p)
  revert f
  rw [mapHo_comp_indexFunctor]
  exact fun f => IsCoCartesianFibration.exists_isStronglyCocartesian hr x f

include hp hmap

/-- The functor to the homotopy category of `A` preserves strongly cocartesian arrows. -/
theorem map_cocartesian {R S : D} (f : R ⟶ S)
    {x y : ((truncation 2).obj M).HomotopyCategory} (φ : x ⟶ y)
    (hφ : (mapHo r ⋙ indexFunctor p).IsStronglyCocartesian f φ) :
    (indexFunctor p).IsStronglyCocartesian f ((mapHo r).map φ) := by
  have := hr.1
  have := hp.1
  have := quasicategory_of_innerFibration (r ≫ p)
  have := quasicategory_of_innerFibration p
  rw [mapHo_comp_indexFunctor] at hφ
  exact isStronglyCocartesian_map hr r rfl hmap f φ hφ

omit hmap in
/-- Segal's condition along an arrow, on homotopy categories. -/
theorem exists_segal {d o : (nerve D) _⦋0⦌} (t : Edge d o)
    {F : (fibre (r ≫ p) d : SSet.{max u v}) ⟶ fibre (r ≫ p) o}
    (hF : IsAssociatedFunctor (r ≫ p) t F) (heq : IsEquivalence (lift (fibreMap r rfl d) F))
    (t' : nerveEquiv d ⟶ nerveEquiv o) (ht : ComposableArrows.mk₁ t' = t.edge) :
    ∃ (G : ((truncation 2).obj (fibre (r ≫ p) d : SSet.{max u v})).HomotopyCategory ⥤
          (mapHo r ⋙ indexFunctor p).Fiber (nerveEquiv o))
      (τ : fibreHoAt p r d ⋙ Functor.Fiber.fiberInclusion ⟶ G ⋙ Functor.Fiber.fiberInclusion),
      (∀ y, (mapHo r ⋙ indexFunctor p).IsStronglyCocartesian
        (a := Functor.Fiber.fiberInclusion.obj ((fibreHoAt p r d).obj y))
        (b := Functor.Fiber.fiberInclusion.obj (G.obj y)) t' (τ.app y)) ∧
      ((fibreHoAt p r d ⋙ fiberMap (mapHo r) (indexFunctor p) (nerveEquiv d)).prod'
        G).IsEquivalence := by
  have := hr.1
  have := hp.1
  have := quasicategory_of_innerFibration (r ≫ p)
  have := quasicategory_of_innerFibration p
  obtain ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩ := hF
  let G := mapHo F ⋙ fibreHoAt p r o
  let τ : fibreHoAt p r d ⋙ Functor.Fiber.fiberInclusion ⟶ G ⋙ Functor.Fiber.fiberInclusion :=
    homotopyHo H H₀ H₁ ≫ eqToHom (mapHo_comp F (fibre (r ≫ p) o).ι)
  have hτ : ∀ k, τ.app (HomotopyCategory.mk k) =
      HomotopyCategory.homMk (component H H₀ H₁ k).toTruncated := fun k =>
    (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Category.comp_id _)
  have hov : ∀ k : (fibre (r ≫ p) d : SSet.{max u v}) _⦋0⦌,
      (r ≫ p).app _ (component H H₀ H₁ k).edge = t.edge := fun k =>
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (by rw [Category.assoc, hH]; exact component_snd_yonedaEquiv_symm _ k)
  have hcc : ∀ k : (fibre (r ≫ p) d : SSet.{max u v}) _⦋0⦌,
      (mapHo r ⋙ indexFunctor p).IsStronglyCocartesian t'
        (HomotopyCategory.homMk (component H H₀ H₁ k).toTruncated) := fun k => by
    rw [mapHo_comp_indexFunctor]
    exact IsCoCartesianEdge.isStronglyCocartesian_homMk (e := component H H₀ H₁ k) (hHc k)
      t' ((hov k).trans ht.symm)
  refine ⟨G, τ, fun y => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective y
    rw [hτ]
    exact hcc k
  · let ρ : (fibre (r ≫ p) d : SSet.{max u v}) ⟶
        (fibre p d : SSet.{max u v}) ⊗ (fibre (r ≫ p) o : SSet.{max u v}) :=
      lift (fibreMap r rfl d) F
    have hρ : (mapHo ρ).IsEquivalence := isEquivalence_hoFunctor_map heq
    let P := (mapHo (fst (fibre p d : SSet.{max u v}) (fibre (r ≫ p) o : SSet.{max u v}))).prod'
      (mapHo (snd (fibre p d : SSet.{max u v}) (fibre (r ≫ p) o : SSet.{max u v})))
    have : P.IsEquivalence :=
      (HomotopyCategory.BinaryProduct.equivalence
        ((truncation 2).obj (fibre p d : SSet.{max u v}))
        ((truncation 2).obj (fibre (r ≫ p) o : SSet.{max u v}))).isEquivalence_functor
    have := isEquivalence_fibreHoAt p r hr.1 o
    have : (fibreToFiber p d).IsEquivalence := isEquivalence_fibreToFiber p _
    have : ((fibreToFiber p d).prod (fibreHoAt p r o)).IsEquivalence :=
      ((fibreToFiber p d).asEquivalence.prod (fibreHoAt p r o).asEquivalence).isEquivalence_functor
    have e : (fibreHoAt p r d ⋙ fiberMap (mapHo r) (indexFunctor p) (nerveEquiv d)).prod' G =
        mapHo ρ ⋙ P ⋙ (fibreToFiber p d).prod (fibreHoAt p r o) := by
      have e₁ : mapHo (fibreMap r rfl d) = mapHo ρ ⋙ mapHo (fst _ _) := by
        rw [← mapHo_comp, lift_fst]
      have e₂ : mapHo F = mapHo ρ ⋙ mapHo (snd _ _) := by
        rw [← mapHo_comp, lift_snd]
      rw [fibreHoAt_comp_fiberMap]
      change (mapHo (fibreMap r rfl d) ⋙ fibreToFiber p d).prod'
        (mapHo F ⋙ fibreHoAt p r o) = _
      rw [e₁, e₂]
      rfl
    rw [e]
    infer_instance

/-- **The action on homotopy categories**: the hypotheses of `SegalAction.IsTensored` hold for
arrows along which Segal's condition holds. -/
theorem isTensored {o : (nerve D) _⦋0⦌} {T : ∀ ⦃d : D⦄, (d ⟶ nerveEquiv o) → Prop}
    (hT : ∀ ⦃d : D⦄ (t : d ⟶ nerveEquiv o), T t → ∃ (d' : (nerve D) _⦋0⦌) (e : Edge d' o)
      (t' : nerveEquiv d' ⟶ nerveEquiv o) (F : (fibre (r ≫ p) d' : SSet.{max u v}) ⟶ fibre (r ≫ p) o),
      (⟨d, t⟩ : Σ d, d ⟶ nerveEquiv o) = ⟨nerveEquiv d', t'⟩ ∧
        ComposableArrows.mk₁ t' = e.edge ∧ IsAssociatedFunctor (r ≫ p) e F ∧
          IsEquivalence (lift (fibreMap r rfl d') F)) :
    IsTensored (indexFunctor p) (mapHo r) (nerveEquiv o) T where
  exists_cocartesian := fun x _ f => exists_cocartesian hr x f
  map_cocartesian := fun f _ _ φ hφ => map_cocartesian hr hp hmap f φ hφ
  exists_pair := fun {d} t ht a ha m => by
    obtain ⟨d', e, t', F, hd, he, hF, heq⟩ := hT t ht
    cases hd
    obtain ⟨G, τ, hτ, _⟩ := exists_segal hr hp e hF heq _ he
    exact exists_pair_of_equivalence _ (fibreHoAt p r d') G τ hτ a ha m
  existsUnique_lift := fun {d} t ht {X Y m} η hη {R} f gA gm hA hm => by
    obtain ⟨d', e, t', F, hd, he, hF, heq⟩ := hT t ht
    cases hd
    obtain ⟨G, τ, hτ, _⟩ := exists_segal hr hp e hF heq _ he
    have := hr.1
    have := quasicategory_of_innerFibration (r ≫ p)
    have := isEquivalence_fibreHoAt p r hr.1 d'
    exact existsUnique_lift_of_equivalence _ (fibreHoAt p r d') G τ hτ
      (fun x _ f => exists_cocartesian hr x f)
      (fun f _ _ φ hφ => map_cocartesian hr hp hmap f φ hφ) η hη f gA gm hA hm

omit hp hmap

/-- A map over `A` that preserves coCartesian edges, as a functor of homotopy categories over
that of `A` that preserves strongly cocartesian arrows. -/
noncomputable def linearHom {r' : N ⟶ A} (hr' : IsCoCartesianFibration (r' ≫ p)) (F : M ⟶ N)
    (hF : F ≫ r' = r)
    (hFc : ∀ e : M _⦋1⦌, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge (r' ≫ p) (F.app _ e)) :
    LinearHom (indexFunctor p) (mapHo r) (mapHo r') where
  toFunctor := mapHo F
  overIso := eqToIso ((mapHo_comp F r').symm.trans (congrArg mapHo hF))
  isHomLift_overIso x := by
    rw [eqToIso.hom, eqToHom_app]
    exact IsHomLift.eqToHom_codomain_lift_id _ rfl
  map_cocartesian := fun f x y φ hφ => by
    have := hr.1
    have := hr'.1
    have := quasicategory_of_innerFibration (r ≫ p)
    have := quasicategory_of_innerFibration (r' ≫ p)
    rw [mapHo_comp_indexFunctor] at hφ ⊢
    exact isStronglyCocartesian_map hr F
      ((Category.assoc F r' p).symm.trans (congrArg (fun g : M ⟶ A => g ≫ p) hF)) hFc f φ hφ

end InfinityCat.SegalFibration
