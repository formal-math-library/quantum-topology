import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionFunctor
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionOfEquivalence
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.SegalConservative
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

/-!
# The action of a left-tensored infinity-category on homotopy categories

For `r : M ⟶ A` left tensored over the monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)` the homotopy
categories satisfy the hypotheses of `SegalAction.IsTensored`: the fibre over `[n]` is the product
of that of `A` and of the underlying category, so objects of `A` over `[n]` act on the homotopy
category of the underlying infinity-category (Lurie, *Higher algebra*, 4.2.2.2 and 4.2.2.19).  A
linear functor commutes with these actions.

## Main results

* `InfinityCat.IsLeftTensored.isTensored_homotopy`: the hypotheses of the action hold.
* `InfinityCat.IsLinearFunctor.homotopyLinearHom`: linear functors act compatibly.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

namespace HomotopyAction

variable {A M N : SSet.{u}}

/-- The functor from the homotopy category of `A` to `Δᵒᵖ`. -/
noncomputable abbrev baseFunctor (p : A ⟶ NDelta.{u} 1) :
    ((truncation 2).obj A).HomotopyCategory ⥤ (DeltaN.{u} 1)ᵒᵖ :=
  indexFunctor (D := (DeltaN.{u} 1)ᵒᵖ) p

/-- The functor of homotopy categories of a map to `A`. -/
noncomputable abbrev toBaseHo (r : M ⟶ A) :
    ((truncation 2).obj M).HomotopyCategory ⥤ ((truncation 2).obj A).HomotopyCategory :=
  mapHomotopyCategory ((truncation 2).map r)

/-- The object `[n]` of `Δᵒᵖ`. -/
abbrev ordinal (n : ℕ) : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋n⦌)

/-- The arrow from `[n]` to `[0]` given by a vertex of `[n]`. -/
abbrev vertexHom (n : ℕ) (i : Fin (n + 1)) : ordinal.{u} n ⟶ ordinal 0 :=
  Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋n⦌ from
    fun _ => SimplexCategory.const ⦋0⦌ ⦋n⦌ i)

/-- The arrows to `[0]` given by last vertices. -/
def IsLastVertex ⦃d : (DeltaN.{u} 1)ᵒᵖ⦄ (t : d ⟶ ordinal 0) : Prop :=
  ∃ n : ℕ, (⟨d, t⟩ : Σ d : (DeltaN.{u} 1)ᵒᵖ, d ⟶ ordinal 0) =
    ⟨ordinal n, vertexHom.{u} n (Fin.last n)⟩

/-- The last vertex of `[n]` is a last vertex. -/
theorem isLastVertex_vertexHom (n : ℕ) : IsLastVertex.{u} (vertexHom n (Fin.last n)) :=
  ⟨n, rfl⟩

/-- The functor of a composite is the composite of the functors. -/
theorem toBaseHo_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toBaseHo (f ≫ g) = toBaseHo f ⋙ toBaseHo g := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) (fun x y e => ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The homotopy category of a product is the product of the homotopy categories. -/
theorem isEquivalence_toBaseHo_prod (X Y : SSet.{u}) :
    ((toBaseHo (fst X Y)).prod' (toBaseHo (snd X Y))).IsEquivalence :=
  (HomotopyCategory.BinaryProduct.equivalence ((truncation 2).obj X)
    ((truncation 2).obj Y)).isEquivalence_functor

/-- The transformation of functors of homotopy categories of a homotopy. -/
noncomputable def homotopyNatTrans {K X : SSet.{u}} [Quasicategory X] {f g : K ⟶ X}
    (H : K ⊗ Δ[1] ⟶ X) (H₀ : ι₀ ≫ H = f) (H₁ : ι₁ ≫ H = g) : toBaseHo f ⟶ toBaseHo g :=
  HomotopyCategory.mkNatTrans
    (fun x => HomotopyCategory.homMk (component H H₀ H₁ x).toTruncated)
    (fun _ _ e => (homMk_component_square H H₀ H₁ (Edge.ofTruncated e)).symm)

/-- The functor of a map to `A`, followed by that of `p`. -/
theorem toBaseHo_comp_baseFunctor (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) :
    toBaseHo r ⋙ baseFunctor p = baseFunctor (r ≫ p) :=
  mapHomotopyCategory_comp_indexFunctor (D := (DeltaN.{u} 1)ᵒᵖ) p r

variable (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A)

/-- The homotopy category of the fibre over `[n]`, in the fibre over `[n]`. -/
noncomputable def fibreHo (n : ℕ) :
    ((truncation 2).obj
      (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u})).HomotopyCategory ⥤
      (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal n) :=
  Functor.Fiber.inducedFunctor (F := mapHomotopyCategory ((truncation 2).map
    (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).ι)) (by
      rw [toBaseHo_comp_baseFunctor]
      exact indexFunctor_fibre (D := (DeltaN.{u} 1)ᵒᵖ) (r ≫ p) _)

variable {p r}

theorem isEquivalence_fibreHo [Quasicategory M] (h : InnerFibration (r ≫ p)) (n : ℕ) :
    (fibreHo p r n).IsEquivalence := by
  have key : ∀ (P : ((truncation 2).obj M).HomotopyCategory ⥤ (DeltaN.{u} 1)ᵒᵖ)
      (e : baseFunctor (r ≫ p) = P) (hF : mapHomotopyCategory ((truncation 2).map
        (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌)).ι) ⋙ P = (Functor.const _).obj (ordinal n)),
      (Functor.Fiber.inducedFunctor hF).IsEquivalence := by
    rintro P rfl hF
    have : InnerFibration (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p) := h
    exact isEquivalence_fibreToFiber (D := (DeltaN.{u} 1)ᵒᵖ) (r ≫ p) _
  exact key _ (toBaseHo_comp_baseFunctor p r).symm _

variable (p r)

/-- The homotopy category of the fibre of `A` over `[n]`, in the fibre over `[n]`. -/
noncomputable def baseFibreHo (n : ℕ) :
    ((truncation 2).obj (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u})).HomotopyCategory ⥤
      (baseFunctor p).Fiber (ordinal n) :=
  fibreToFiber (D := (DeltaN.{u} 1)ᵒᵖ) p (NDelta.pt fun _ => ⦋n⦌)

/-- The comparisons of the fibres commute with the map to `A`. -/
theorem fibreHo_comp_fiberMap (n : ℕ) :
    fibreHo p r n ⋙ SegalAction.fiberMap (toBaseHo r) (baseFunctor p) (ordinal n) =
      toBaseHo (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) ⋙ baseFibreHo p n := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) (fun x y e => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Functor.Fiber.hom_ext rfl

end HomotopyAction

open HomotopyAction CategoryTheory.SegalAction

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A}

/-- A coCartesian fibration over `N(Δᵒᵖ)` has a quasicategory as total space. -/
theorem IsCoCartesianFibration.quasicategory_nDelta {X : SSet.{u}} {q : X ⟶ NDelta.{u} 1}
    (h : IsCoCartesianFibration q) : Quasicategory X :=
  have : InnerFibration (show X ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from q) := h.1
  quasicategory_of_innerFibration (show X ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from q)

/-- Strongly cocartesian lifts exist in the homotopy category of a left-tensored
infinity-category. -/
theorem IsLeftTensored.exists_cocartesian_homotopy (h : IsLeftTensored p r)
    (x : ((truncation 2).obj M).HomotopyCategory) {S : (DeltaN.{u} 1)ᵒᵖ}
    (f : (toBaseHo r ⋙ baseFunctor p).obj x ⟶ S) :
    ∃ (y : ((truncation 2).obj M).HomotopyCategory) (φ : x ⟶ y),
      (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian f φ := by
  have := h.isCoCartesianFibration.quasicategory_nDelta
  revert f
  rw [toBaseHo_comp_baseFunctor]
  exact fun f => IsCoCartesianFibration.exists_isStronglyCocartesian
    (p := (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p)) h.isCoCartesianFibration x f

/-- The functor to the homotopy category of `A` preserves strongly cocartesian arrows. -/
theorem IsLeftTensored.map_cocartesian_homotopy (h : IsLeftTensored p r)
    {R S : (DeltaN.{u} 1)ᵒᵖ} (f : R ⟶ S) {x y : ((truncation 2).obj M).HomotopyCategory}
    (φ : x ⟶ y) (hφ : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian f φ) :
    (baseFunctor p).IsStronglyCocartesian f ((toBaseHo r).map φ) := by
  have := h.isCoCartesianFibration.quasicategory_nDelta
  have := h.isDeltaMonoidal.isCoCartesianFibration.quasicategory_nDelta
  rw [toBaseHo_comp_baseFunctor] at hφ
  exact isStronglyCocartesian_map (p := (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p))
    (p' := (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p)) h.isCoCartesianFibration r rfl
    h.isCoCartesianEdge_map f φ hφ

/-- Over `[n]` the homotopy category is the product of that of `A` and of the underlying one, by
an arrow that is cocartesian over the last vertex. -/
theorem IsLeftTensored.exists_segal_homotopy (h : IsLeftTensored p r) (n : ℕ) :
    ∃ (G : ((truncation 2).obj
        (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u})).HomotopyCategory ⥤
          (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal 0))
      (τ : fibreHo p r n ⋙ Functor.Fiber.fiberInclusion ⟶ G ⋙ Functor.Fiber.fiberInclusion),
      (∀ y, (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian
        (a := Functor.Fiber.fiberInclusion.obj ((fibreHo p r n).obj y))
        (b := Functor.Fiber.fiberInclusion.obj (G.obj y)) (vertexHom n (Fin.last n)) (τ.app y)) ∧
      ((fibreHo p r n ⋙ fiberMap (toBaseHo r) (baseFunctor p) (ordinal n)).prod'
        G).IsEquivalence := by
  have hMq := h.isCoCartesianFibration.quasicategory_nDelta
  have hAq := h.isDeltaMonoidal.isCoCartesianFibration.quasicategory_nDelta
  have : InnerFibration (r ≫ p) := h.isCoCartesianFibration.1
  have : InnerFibration p := h.isDeltaMonoidal.isCoCartesianFibration.1
  obtain ⟨F, ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩, heq⟩ := h.segal n
  let s := fun k : ℕ => (NDelta.pt.{u} fun _ : Fin 1 => ⦋k⦌)
  let G := mapHomotopyCategory ((truncation 2).map F) ⋙ fibreHo p r 0
  let τ : fibreHo p r n ⋙ Functor.Fiber.fiberInclusion ⟶ G ⋙ Functor.Fiber.fiberInclusion :=
    homotopyNatTrans H H₀ H₁ ≫ eqToHom (toBaseHo_comp F (fibre (r ≫ p) (s 0)).ι)
  have hτ : ∀ k, τ.app (HomotopyCategory.mk k) =
      HomotopyCategory.homMk (component H H₀ H₁ k).toTruncated := fun k =>
    (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Category.comp_id _)
  have hov : ∀ k : (fibre (r ≫ p) (s n) : SSet.{u}) _⦋0⦌,
      (r ≫ p).app _ (component H H₀ H₁ k).edge = (NDelta.lastVertexEdge n).edge := fun k =>
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (by rw [Category.assoc, hH]; exact component_snd_yonedaEquiv_symm _ k)
  have hcc : ∀ k : (fibre (r ≫ p) (s n) : SSet.{u}) _⦋0⦌,
      (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (vertexHom n (Fin.last n))
        (HomotopyCategory.homMk (component H H₀ H₁ k).toTruncated) := fun k => by
    rw [toBaseHo_comp_baseFunctor]
    exact IsCoCartesianEdge.isStronglyCocartesian_homMk
      (p := (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p)) (e := component H H₀ H₁ k) (hHc k)
      (vertexHom n (Fin.last n)) (hov k)
  refine ⟨G, τ, fun y => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective y
    rw [hτ]
    exact hcc k
  · let ρ : (fibre (r ≫ p) (s n) : SSet.{u}) ⟶
        (fibre p (s n) : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) :=
      lift (fibreMap r rfl (s n)) F
    have hρ : (toBaseHo ρ).IsEquivalence := isEquivalence_hoFunctor_map heq
    let P := (toBaseHo (fst (fibre p (s n) : SSet.{u}) (tensoredUnderlying p r : SSet.{u}))).prod'
      (toBaseHo (snd (fibre p (s n) : SSet.{u}) (tensoredUnderlying p r : SSet.{u})))
    have : P.IsEquivalence := isEquivalence_toBaseHo_prod _ _
    have := isEquivalence_fibreHo (p := p) (r := r) h.isCoCartesianFibration.1 0
    have : (baseFibreHo p n).IsEquivalence :=
      have : InnerFibration (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p) :=
        h.isDeltaMonoidal.isCoCartesianFibration.1
      isEquivalence_fibreToFiber (D := (DeltaN.{u} 1)ᵒᵖ) p _
    have : ((baseFibreHo p n).prod (fibreHo p r 0)).IsEquivalence :=
      ((baseFibreHo p n).asEquivalence.prod (fibreHo p r 0).asEquivalence).isEquivalence_functor
    have e : (fibreHo p r n ⋙ fiberMap (toBaseHo r) (baseFunctor p) (ordinal n)).prod' G =
        toBaseHo ρ ⋙ P ⋙ (baseFibreHo p n).prod (fibreHo p r 0) := by
      have e₁ : toBaseHo (fibreMap r rfl (s n)) = toBaseHo ρ ⋙ toBaseHo (fst _ _) := by
        rw [← toBaseHo_comp, lift_fst]
      have e₂ : toBaseHo F = toBaseHo ρ ⋙ toBaseHo (snd _ _) := by
        rw [← toBaseHo_comp, lift_snd]
      rw [fibreHo_comp_fiberMap]
      change (toBaseHo (fibreMap r rfl (s n)) ⋙ baseFibreHo p n).prod'
        (toBaseHo F ⋙ fibreHo p r 0) = _
      rw [e₁, e₂]
      rfl
    rw [e]
    infer_instance

/-- The homotopy categories of a left-tensored infinity-category satisfy the hypotheses of the
action of `SegalAction`. -/
theorem IsLeftTensored.isTensored_homotopy (h : IsLeftTensored p r) :
    IsTensored (baseFunctor p) (toBaseHo r) (ordinal 0) IsLastVertex where
  exists_cocartesian := fun x _ f => h.exists_cocartesian_homotopy x f
  map_cocartesian := fun f _ _ φ hφ => h.map_cocartesian_homotopy f φ hφ
  exists_pair := fun {d} t ht a ha m => by
    obtain ⟨n, hn⟩ := ht
    cases hn
    obtain ⟨G, τ, hτ, _⟩ := h.exists_segal_homotopy n
    exact exists_pair_of_equivalence _ (fibreHo p r n) G τ hτ a ha m
  existsUnique_lift := fun {d} t ht {X Y m} η hη {R} f gA gm hA hm => by
    obtain ⟨n, hn⟩ := ht
    cases hn
    obtain ⟨G, τ, hτ, _⟩ := h.exists_segal_homotopy n
    have := h.isCoCartesianFibration.quasicategory_nDelta
    have := isEquivalence_fibreHo (p := p) (r := r) h.isCoCartesianFibration.1 n
    exact existsUnique_lift_of_equivalence _ (fibreHo p r n) G τ hτ
      (fun x _ f => h.exists_cocartesian_homotopy x f)
      (fun f _ _ φ hφ => h.map_cocartesian_homotopy f φ hφ) η hη f gA gm hA hm

/-- The functor of homotopy categories of a linear functor, as a functor over the homotopy
category of `A` that preserves strongly cocartesian arrows. -/
noncomputable def IsLinearFunctor.homotopyLinearHom {F : M ⟶ N}
    (hF : IsLinearFunctor p r r' F) (hr : IsLeftTensored p r) (hr' : IsLeftTensored p r') :
    LinearHom (baseFunctor p) (toBaseHo r) (toBaseHo r') where
  toFunctor := mapHomotopyCategory ((truncation 2).map F)
  overIso := eqToIso ((toBaseHo_comp F r').symm.trans (congrArg toBaseHo hF.1))
  isHomLift_overIso x := by
    rw [eqToIso.hom, eqToHom_app]
    exact IsHomLift.eqToHom_codomain_lift_id _ rfl
  map_cocartesian := fun f x y φ hφ => by
    have := hr.isCoCartesianFibration.quasicategory_nDelta
    have := hr'.isCoCartesianFibration.quasicategory_nDelta
    rw [toBaseHo_comp_baseFunctor] at hφ ⊢
    exact isStronglyCocartesian_map (p := (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p))
      (p' := (show N ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r' ≫ p)) hr.isCoCartesianFibration F
      ((Category.assoc F r' p).symm.trans (congrArg (fun g : M ⟶ A => g ≫ p) hF.1)) hF.2 f φ hφ

end InfinityCat
