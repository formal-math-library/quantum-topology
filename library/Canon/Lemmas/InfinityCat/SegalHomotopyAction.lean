import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy

/-!
# Actions on homotopy categories from Segal conditions

Let `r ≫ p` be a coCartesian fibration over `N(Δᵒᵖ)` whose coCartesian edges `r` keeps, and let
its fibre over `[n]` be the product of that of `p` and of the fibre over `[0]`, by the last vertex.
Then the homotopy categories satisfy the hypotheses of the action of `SegalAction`.  Here `r` need
not be an isofibration.

## Main result

* `InfinityCat.isTensored_homotopy_of_segal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.HomotopyAction CategoryTheory.SegalAction

namespace InfinityCat

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- Over `[n]` the homotopy category is the product of that of `A` and of the underlying one, by
an arrow that is cocartesian over the last vertex. -/
theorem exists_segal_homotopy_of_isEquivalence (hp : IsCoCartesianFibration p)
    (hr : IsCoCartesianFibration (r ≫ p)) {n : ℕ}
    {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) F)
    (heq : IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F)) :
    ∃ (G : ((truncation 2).obj
        (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u})).HomotopyCategory ⥤
          (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal 0))
      (τ : fibreHo p r n ⋙ Functor.Fiber.fiberInclusion ⟶ G ⋙ Functor.Fiber.fiberInclusion),
      (∀ y, (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian
        (a := Functor.Fiber.fiberInclusion.obj ((fibreHo p r n).obj y))
        (b := Functor.Fiber.fiberInclusion.obj (G.obj y)) (vertexHom n (Fin.last n)) (τ.app y)) ∧
      ((fibreHo p r n ⋙ fiberMap (toBaseHo r) (baseFunctor p) (ordinal n)).prod'
        G).IsEquivalence := by
  have hMq := hr.quasicategory_nDelta
  have hAq := hp.quasicategory_nDelta
  have : InnerFibration (r ≫ p) := hr.1
  have : InnerFibration p := hp.1
  obtain ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩ := hF
  let s := fun k : ℕ => (NDelta.pt.{u} fun _ : Fin 1 => ⦋k⦌)
  let G := mapHomotopyCategory ((truncation 2).map F) ⋙ fibreHo p r 0
  let τ : fibreHo p r n ⋙ Functor.Fiber.fiberInclusion ⟶ G ⋙ Functor.Fiber.fiberInclusion :=
    homotopyNatTrans H H₀ H₁ ≫ eqToHom (toBaseHo_comp F (fibre (r ≫ p) (s 0)).ι)
  have hov (k : (fibre (r ≫ p) (s n) : SSet.{u}) _⦋0⦌) :
      (r ≫ p).app _ (component H H₀ H₁ k).edge = (NDelta.lastVertexEdge n).edge :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (by rw [Category.assoc, hH]; exact component_snd_yonedaEquiv_symm _ k)
  have hcc (k : (fibre (r ≫ p) (s n) : SSet.{u}) _⦋0⦌) :
      (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (vertexHom n (Fin.last n))
        (HomotopyCategory.homMk (component H H₀ H₁ k).toTruncated) := by
    rw [toBaseHo_comp_baseFunctor]
    exact IsCoCartesianEdge.isStronglyCocartesian_homMk
      (p := (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p)) (e := component H H₀ H₁ k) (hHc k)
      (vertexHom n (Fin.last n)) (hov k)
  refine ⟨G, τ, fun y => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective y
    have hτ : τ.app (HomotopyCategory.mk k) =
        HomotopyCategory.homMk (component H H₀ H₁ k).toTruncated :=
      (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Category.comp_id _)
    rw [hτ]
    exact hcc k
  · let ρ : (fibre (r ≫ p) (s n) : SSet.{u}) ⟶
        (fibre p (s n) : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) :=
      lift (fibreMap r rfl (s n)) F
    have hρ : (toBaseHo ρ).IsEquivalence := isEquivalence_hoFunctor_map heq
    let P := (toBaseHo (fst (fibre p (s n) : SSet.{u}) (tensoredUnderlying p r : SSet.{u}))).prod'
      (toBaseHo (snd (fibre p (s n) : SSet.{u}) (tensoredUnderlying p r : SSet.{u})))
    have : P.IsEquivalence := isEquivalence_toBaseHo_prod _ _
    have := isEquivalence_fibreHo (p := p) (r := r) hr.1 0
    have : (baseFibreHo p n).IsEquivalence :=
      have : InnerFibration (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p) := hp.1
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

/-- **Segal conditions give an action on homotopy categories.** -/
theorem isTensored_homotopy_of_segal (hp : IsCoCartesianFibration p)
    (hr : IsCoCartesianFibration (r ≫ p))
    (hc : ∀ e : M _⦋1⦌, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hs : ∀ n : ℕ, ∃ F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      tensoredUnderlying p r, IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) F ∧
        IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F)) :
    IsTensored (baseFunctor p) (toBaseHo r) (ordinal 0) IsLastVertex := by
  have := hr.quasicategory_nDelta
  have := hp.quasicategory_nDelta
  have h₁ (x : ((truncation 2).obj M).HomotopyCategory) {S : (DeltaN.{u} 1)ᵒᵖ}
      (f : (toBaseHo r ⋙ baseFunctor p).obj x ⟶ S) :
      ∃ (y : ((truncation 2).obj M).HomotopyCategory) (φ : x ⟶ y),
        (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian f φ := by
    revert f
    rw [toBaseHo_comp_baseFunctor]
    exact fun f => IsCoCartesianFibration.exists_isStronglyCocartesian
      (p := (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p)) hr x f
  have h₂ {R S : (DeltaN.{u} 1)ᵒᵖ} (f : R ⟶ S) {x y : ((truncation 2).obj M).HomotopyCategory}
      (φ : x ⟶ y) (hφ : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian f φ) :
      (baseFunctor p).IsStronglyCocartesian f ((toBaseHo r).map φ) := by
    rw [toBaseHo_comp_baseFunctor] at hφ
    exact isStronglyCocartesian_map (p := (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p))
      (p' := (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p)) hr r rfl hc f φ hφ
  refine ⟨fun x _ f => h₁ x f, fun f _ _ φ hφ => h₂ f φ hφ, fun {d} t ht a ha m => ?_,
    fun {d} t ht {X Y m} η hη {R} f gA gm hA hm => ?_⟩
  · obtain ⟨n, hn⟩ := ht
    cases hn
    obtain ⟨F, hF, heq⟩ := hs n
    obtain ⟨G, τ, hτ, _⟩ := exists_segal_homotopy_of_isEquivalence hp hr hF heq
    exact exists_pair_of_equivalence _ (fibreHo p r n) G τ hτ a ha m
  · obtain ⟨n, hn⟩ := ht
    cases hn
    obtain ⟨F, hF, heq⟩ := hs n
    obtain ⟨G, τ, hτ, _⟩ := exists_segal_homotopy_of_isEquivalence hp hr hF heq
    have := isEquivalence_fibreHo (p := p) (r := r) hr.1 n
    exact existsUnique_lift_of_equivalence _ (fibreHo p r n) G τ hτ (fun x _ f => h₁ x f)
      (fun f _ _ φ hφ => h₂ f φ hφ) η hη f gA gm hA hm

end InfinityCat
