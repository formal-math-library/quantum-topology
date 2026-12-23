import Canon.Lemmas.InfinityCat.TypeFamiliesDelta
import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.CoCartesianDescent
import Canon.Lemmas.InfinityCat.NerveConnected
import Canon.Lemmas.InfinityCat.TruthValuesDelta

/-!
# Good relative tensor products of the types with disjoint union

A pullback of the symmetric monoidal infinity-category of finite families of types, the types
with the disjoint union as tensor product, along the nerve of a functor from the opposite of
`Δ` to pointed finite sets that behaves as the cut functor on `[1]` and `[2]` has good relative
tensor products: its underlying infinity-category is the nerve of the category of types, which
has the colimits of all simplicial objects, and every tensor product with one variable fixed is
the disjoint union with a type, which preserves the colimits indexed by a connected simplicial
set.  This applies to the types with one tensor product and to the underlying monoidal
infinity-categories of the types with `n` compatible tensor products: a monoidal
infinity-category with good relative tensor products that is not thin.

## Main results

* `InfinityCat.TypeFam.isCoCartesianEdge_app_of_isPullback`: in a pullback of the finite
  families of types, the image of a coCartesian edge is coCartesian.
* `InfinityCat.TypeFam.exists_iso_sumLeft_of_tensorData`: a tensor product with one variable
  fixed is the nerve of a functor naturally isomorphic to the disjoint union with a type.
* `InfinityCat.TypeFam.preservesColimitsOfShape_of_tensorData`: a tensor product with one
  variable fixed preserves the colimits indexed by a connected simplicial set.
* `InfinityCat.TypeFam.exists_equiv_sum_of_isBinaryTensor`: tensoring with an object, on the
  right or on the left, sends a type `X` to a type in bijection with `X ⊕ Y`.
* `InfinityCat.TypeFam.hasGoodRelativeTensorProducts_of_isPullback`,
  `InfinityCat.TypeFam.hasGoodRelativeTensorProducts_of_isPullback_incl`: good relative tensor
  products.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace TypeFam

open MonoidalCategory CartesianMonoidalCategory

/-- In a pullback of the nerve of finite families of types, the image of an edge that is
coCartesian for the projection to the base is coCartesian over the nerve of pointed finite
sets. -/
theorem isCoCartesianEdge_app_of_isPullback {C S : SSet.{1}} {t : C ⟶ nerve TypeFam}
    {p : C ⟶ S} {g : S ⟶ NFin.{1}} (sq : IsPullback t p proj g) {e : C _⦋1⦌}
    (he : IsCoCartesianEdge p e) : IsCoCartesianEdge proj (t.app _ e) :=
  InfinityCat.isCoCartesianEdge_app_of_isPullback index sq isCoCartesianFibration_proj he

/-- The functor of disjoint union with a fixed type depends on the type only up to a
bijection. -/
def sumLeftCongr {W W' : Type} (e : W ≃ W') : sumLeft W ≅ sumLeft W' :=
  NatIso.ofComponents (fun X => (Equiv.sumCongr e (Equiv.refl X)).toIso)
    (fun _ => ConcreteCategory.hom_ext _ _ fun z => by rcases z with w | x <;> rfl)

/-- Let `F 0` and `F 1` be functors associated to the two edges `ρ` out of `⟨2⟩`, in some
order, `T` a functor associated to the edge of the map from `⟨2⟩` to `⟨1⟩` that keeps both
points, and `L` a map from the underlying infinity-category to the fibre over `⟨2⟩` whose
coordinate `L ≫ F i` is naturally equivalent to the identity and whose other coordinate is
naturally equivalent to the constant map at a vertex `y`.  Then `L ≫ T` is the nerve of a
functor from types to types that is naturally isomorphic to the disjoint union with the type
of `y`. -/
theorem exists_iso_sumLeft_comp_of_isAssociatedFunctor_rho (e : Fin 2 ≃ Fin 2)
    (F : Fin 2 → ((fibre proj (NFin.pt 2) : SSet.{1}) ⟶ underlying proj))
    (T : (fibre proj (NFin.pt 2) : SSet.{1}) ⟶ underlying proj)
    (L : (underlying proj : SSet.{1}) ⟶ fibre proj (NFin.pt 2))
    (hF : ∀ i, IsAssociatedFunctor proj (NFin.rho 2 (e i)) (F i))
    (hT : IsAssociatedFunctor proj (NFin.fold 2) T)
    (i : Fin 2) (y : (underlying proj : SSet.{1}) _⦋0⦌)
    (hi : AreNaturallyEquivalent (L ≫ F i) (𝟙 _))
    (hj : ∀ j, j ≠ i → AreNaturallyEquivalent (L ≫ F j) (const y)) :
    ∃ Γ : Type ⥤ Type, Nonempty (Γ ≅ sumLeft (nerveEquiv (underlyingIso.inv.app _ y))) ∧
      L ≫ T = underlyingIso.inv ≫ nerveMap Γ ≫ underlyingIso.hom := by
  have hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor proj (NFin.rho 2) (NFin.fold 2) (e i)
      (fun _ => y) (L ≫ T) := by
    refine ⟨fun j => F (e.symm j), T, L, fun j => ?_, hT, rfl, ?_, fun j => hj _ fun h => ?_⟩
    · exact (congrArg (fun k => IsAssociatedFunctor proj (NFin.rho 2 k) (F (e.symm j)))
        (e.apply_symm_apply j)).mp (hF (e.symm j))
    · exact (congrArg (fun k => AreNaturallyEquivalent (L ≫ F k) (𝟙 _))
        (e.symm_apply_apply i)).mpr hi
    · exact j.2 ((Equiv.symm_apply_eq e).1 h)
  obtain ⟨Γ, ⟨a⟩, h⟩ := exists_iso_sumLeft_of_isTensorFunctor 2 (e i) (fun _ => y) (L ≫ T) hG
  have hrev : ∀ k j : Fin 2, j ≠ k → j = k.rev := by decide
  have hne : ∀ k : Fin 2, k.rev ≠ k := by decide
  let _ : Unique {j : Fin 2 // j ≠ e i} :=
    { default := ⟨(e i).rev, hne _⟩
      uniq := fun j => Subtype.ext (hrev _ _ j.2) }
  exact ⟨Γ, ⟨a ≪≫ sumLeftCongr
    (Equiv.uniqueSigma fun _ : {j : Fin 2 // j ≠ e i} =>
      (nerveEquiv (underlyingIso.inv.app _ y) : Type))⟩, h⟩

/-- Let `ε 0`, `ε 1` and `μ` be edges of the nerve of pointed finite sets from a vertex `a` to
the vertex `⟨1⟩`, such that the maps of `ε 0` and `ε 1` keep one point each, these two points
being the points of `a`, and the map of `μ` keeps all points.  If `F 0`, `F 1` and `T` are
functors associated to these edges and `L` is a map from the underlying infinity-category to
the fibre over `a` whose coordinate `L ≫ F i` is naturally equivalent to the identity and
whose other coordinate is naturally equivalent to the constant map at a vertex `y`, then the
nerve of the category of types is the fibre over `⟨1⟩` in such a way that `L ≫ T` is the nerve
of a functor naturally isomorphic to the disjoint union with the type of `y`. -/
theorem exists_iso_sumLeft_comp_of_isAssociatedFunctor {a b : NFin.{1} _⦋0⦌}
    (hb : b = NFin.pt 1)
    (ε : Fin 2 → Edge a b) (μ : Edge a b) (e : Fin 2 ≃ Fin (nerveEquiv a).card)
    (hε : ∀ i x, (nerve.homEquiv (ε i) x).isSome ↔ x = e i)
    (hμ : ∀ x, (nerve.homEquiv μ x).isSome)
    (F : Fin 2 → ((fibre proj a : SSet.{1}) ⟶ fibre proj b))
    (T : (fibre proj a : SSet.{1}) ⟶ fibre proj b)
    (L : (fibre proj b : SSet.{1}) ⟶ fibre proj a)
    (hF : ∀ i, IsAssociatedFunctor proj (ε i) (F i)) (hT : IsAssociatedFunctor proj μ T)
    (i : Fin 2) (y : (fibre proj b : SSet.{1}) _⦋0⦌)
    (hi : AreNaturallyEquivalent (L ≫ F i) (𝟙 _))
    (hj : ∀ j, j ≠ i → AreNaturallyEquivalent (L ≫ F j) (const y)) :
    ∃ (u : nerve Type ≅ (fibre proj b : SSet.{1})) (Γ : Type ⥤ Type),
      u.hom ≫ (fibre proj b).ι = nerveMap single ∧
        Nonempty (Γ ≅ sumLeft (nerveEquiv (u.inv.app _ y))) ∧
          L ≫ T = u.inv ≫ nerveMap Γ ≫ u.hom := by
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective a
  subst hb
  obtain ⟨m⟩ := A
  obtain rfl : 2 = m := by
    have := Fintype.card_congr e
    rw [Fintype.card_fin] at this
    exact this.trans (Fintype.card_fin m)
  let e' : Fin 2 ≃ Fin 2 := e
  have hε' : ∀ i, ε i = NFin.rho 2 (e' i) := by
    intro i
    apply nerve.homEquiv.injective
    refine (funext fun x => ?_).trans (nerve.homEquiv_edgeMk (FinPtd.rho.{1} 2 (e' i))).symm
    by_cases hx : x = e i
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((hε i x).2 hx)
      rw [hz, Subsingleton.elim (α := Fin 1) z (0 : Fin 1)]
      exact (if_pos hx).symm
    · have h1 : nerve.homEquiv (ε i) x = none := by
        by_contra hne
        exact hx ((hε i x).1 (Option.isSome_iff_ne_none.2 hne))
      rw [h1]
      exact (if_neg hx).symm
  have hμ' : μ = NFin.fold 2 := by
    apply nerve.homEquiv.injective
    refine (funext fun x => ?_).trans (nerve.homEquiv_edgeMk (FinPtd.fold.{1} 2)).symm
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hμ x)
    rw [hz, Subsingleton.elim (α := Fin 1) z (0 : Fin 1)]
    rfl
  obtain ⟨Γ, hΓ, h⟩ := exists_iso_sumLeft_comp_of_isAssociatedFunctor_rho e' F T L
    (fun i => hε' i ▸ hF i) (hμ' ▸ hT) i y hi hj
  exact ⟨underlyingIso, Γ, underlyingIso_hom_ι, hΓ, h⟩

section Good

variable {Φ : (DeltaN.{1} 1)ᵒᵖ ⥤ FinPtd.{1}} {C : SSet.{1}} {t : C ⟶ nerve TypeFam}
  {p : C ⟶ NDelta.{1} 1}

/-- The nerve of a functor `Φ` from the opposite of `Δ` to pointed finite sets that sends `[1]`
to `⟨1⟩` sends the corolla to the vertex `⟨1⟩`. -/
theorem nerveMap_app_corolla (h₀ : (Φ.obj (op (DeltaN.corolla 1))).card = 1) :
    (nerveMap Φ).app _ (NDelta.corolla 1) = NFin.pt 1 := by
  unfold NDelta.corolla NFin.pt
  erw [nerveMap_app_mk₀]
  exact congrArg nerveEquiv.symm (ULift.ext _ _ h₀)

/-- In a pullback of the types with disjoint union along the nerve of a functor `Φ` from the
opposite of `Δ` that sends `[1]` to `⟨1⟩`, the two cells of `[2]` to the maps keeping one
point each and the active morphism `[1] ⟶ [2]` to a map keeping both points, a tensor product
with one variable fixed at a vertex `y` is the disjoint union with the type of `y`: the nerve
of the category of types is the underlying infinity-category, by an isomorphism `u` that the
top map of the square carries to the nerve of the one-member families, in such a way that the
tensor product is the nerve of a functor naturally isomorphic to the disjoint union with the
type of `y`. -/
theorem exists_iso_sumLeft_of_tensorData (sq : IsPullback t p proj (nerveMap Φ))
    (h₀ : (Φ.obj (op (DeltaN.corolla 1))).card = 1)
    (he : ∃ e : DeltaN.Cell DeltaN.two ≃ Fin (Φ.obj (op (DeltaN.of DeltaN.two))).card,
      ∀ c a, (Φ.map (DeltaN.cellHom DeltaN.two c).op a).isSome ↔ a = e c)
    (hm : ∀ a, (Φ.map (@Quiver.Hom.op (DeltaN.{1} 1) _ (DeltaN.corolla 1)
      (DeltaN.of DeltaN.two) fun _ => SimplexCategory.δ 1) a).isSome)
    (F : Fin 2 → ((fibre p (NDelta.pt DeltaN.two) : SSet.{1}) ⟶ deltaUnderlying 1 p))
    (T₀ : (fibre p (NDelta.pt DeltaN.two) : SSet.{1}) ⟶ deltaUnderlying 1 p)
    (L : (deltaUnderlying 1 p : SSet.{1}) ⟶ fibre p (NDelta.pt DeltaN.two))
    (hF : ∀ i, IsAssociatedFunctor p (NDelta.cellEdge DeltaN.two fun _ => i) (F i))
    (hT : IsAssociatedFunctor p NDelta.mulEdge T₀) (i : Fin 2)
    (y : (deltaUnderlying 1 p : SSet.{1}) _⦋0⦌)
    (hi : AreNaturallyEquivalent (L ≫ F i) (𝟙 _))
    (hj : ∀ j, j ≠ i → AreNaturallyEquivalent (L ≫ F j) (const y)) :
    ∃ (u : nerve Type ≅ (deltaUnderlying 1 p : SSet.{1})) (Γ : Type ⥤ Type),
      u.hom ≫ (deltaUnderlying 1 p).ι ≫ t = nerveMap single ∧
        Nonempty (Γ ≅ sumLeft (nerveEquiv (u.inv.app _ y))) ∧
          L ≫ T₀ = u.inv ≫ nerveMap Γ ≫ u.hom := by
  let e₁ := fibreIsoOfIsPullback sq (NDelta.corolla 1)
  let e₂ := fibreIsoOfIsPullback sq (NDelta.pt DeltaN.two)
  have hdesc : ∀ e : C _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge proj (t.app _ e) :=
    fun e he => isCoCartesianEdge_app_of_isPullback sq he
  obtain ⟨e, he⟩ := he
  let e' : Fin 2 ≃ Fin (Φ.obj (op (DeltaN.of DeltaN.two))).card :=
    { toFun := fun i => e fun _ => i
      invFun := fun a => e.symm a 0
      left_inv := fun i => by simp
      right_inv := fun a => by
        have : (fun _ : Fin 1 => e.symm a 0) = e.symm a :=
          funext fun k => by rw [Subsingleton.elim k 0]
        exact (congrArg e this).trans (e.apply_symm_apply a) }
  have h1 : ∀ c, nerve.homEquiv ((NDelta.cellEdge DeltaN.two c).map (nerveMap Φ)) =
      Φ.map (DeltaN.cellHom DeltaN.two c).op := fun c =>
    nerve.homEquiv_edgeMk_map_nerveMap (DeltaN.cellHom.{1} DeltaN.two c).op Φ
  have h2 : nerve.homEquiv (NDelta.mulEdge.map (nerveMap Φ)) =
      Φ.map (@Quiver.Hom.op (DeltaN.{1} 1) _ (DeltaN.corolla 1)
        (DeltaN.of DeltaN.two) fun _ => SimplexCategory.δ 1) :=
    nerve.homEquiv_edgeMk_map_nerveMap _ Φ
  obtain ⟨u, Γ, hu, hΓ, key⟩ := exists_iso_sumLeft_comp_of_isAssociatedFunctor
    (nerveMap_app_corolla h₀)
    (fun i => (NDelta.cellEdge DeltaN.two fun _ => i).map (nerveMap Φ))
    (NDelta.mulEdge.map (nerveMap Φ)) e'
    (fun i x => by rw [h1]; exact he (fun _ => i) x) (fun x => by rw [h2]; exact hm x)
    (fun i => e₂.inv ≫ F i ≫ e₁.hom) (e₂.inv ≫ T₀ ≫ e₁.hom) (e₁.inv ≫ L ≫ e₂.hom)
    (fun i => (hF i).of_isPullback_of_forall sq hdesc _)
    (hT.of_isPullback_of_forall sq hdesc _) i (e₁.hom.app _ y)
    (by
      have h3 := (hi.comp_left e₁.inv).comp_right e₁.hom
      have eq1 : (e₁.inv ≫ L ≫ e₂.hom) ≫ e₂.inv ≫ F i ≫ e₁.hom =
          (e₁.inv ≫ L ≫ F i) ≫ e₁.hom := by simp
      have eq2 : (e₁.inv ≫ 𝟙 _) ≫ e₁.hom = 𝟙 _ := by simp
      rw [eq2] at h3
      rw [eq1]
      exact h3)
    (fun j hne => by
      have h3 := ((hj j hne).comp_left e₁.inv).comp_right e₁.hom
      have eq1 : (e₁.inv ≫ L ≫ e₂.hom) ≫ e₂.inv ≫ F j ≫ e₁.hom =
          (e₁.inv ≫ L ≫ F j) ≫ e₁.hom := by simp
      rw [comp_const, const_comp] at h3
      rw [eq1]
      exact h3)
  refine ⟨u ≪≫ e₁.symm, Γ, ?_, hΓ, ?_⟩
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    exact (congrArg (u.hom ≫ ·) (fibreIsoOfIsPullback_inv_ι sq _)).trans hu
  · have eq3 : e₁.hom ≫ ((e₁.inv ≫ L ≫ e₂.hom) ≫ e₂.inv ≫ T₀ ≫ e₁.hom) ≫ e₁.inv =
        L ≫ T₀ := by simp
    rw [← eq3, key]
    simp

/-- In a pullback of the types with disjoint union along the nerve of a functor `Φ` from the
opposite of `Δ` that sends `[1]` to `⟨1⟩`, the two cells of `[2]` to the maps keeping one
point each and the active morphism `[1] ⟶ [2]` to a map keeping both points, a tensor product
with one variable fixed preserves the colimits indexed by a connected simplicial set: it is
the disjoint union with a fixed type. -/
theorem preservesColimitsOfShape_of_tensorData (sq : IsPullback t p proj (nerveMap Φ))
    (h₀ : (Φ.obj (op (DeltaN.corolla 1))).card = 1)
    (he : ∃ e : DeltaN.Cell DeltaN.two ≃ Fin (Φ.obj (op (DeltaN.of DeltaN.two))).card,
      ∀ c a, (Φ.map (DeltaN.cellHom DeltaN.two c).op a).isSome ↔ a = e c)
    (hm : ∀ a, (Φ.map (@Quiver.Hom.op (DeltaN.{1} 1) _ (DeltaN.corolla 1)
      (DeltaN.of DeltaN.two) fun _ => SimplexCategory.δ 1) a).isSome)
    (K : SSet.{1}) [K.IsConnected]
    (F : Fin 2 → ((fibre p (NDelta.pt DeltaN.two) : SSet.{1}) ⟶ deltaUnderlying 1 p))
    (T₀ : (fibre p (NDelta.pt DeltaN.two) : SSet.{1}) ⟶ deltaUnderlying 1 p)
    (L : (deltaUnderlying 1 p : SSet.{1}) ⟶ fibre p (NDelta.pt DeltaN.two))
    (hF : ∀ i, IsAssociatedFunctor p (NDelta.cellEdge DeltaN.two fun _ => i) (F i))
    (hT : IsAssociatedFunctor p NDelta.mulEdge T₀) (i : Fin 2)
    (y : (deltaUnderlying 1 p : SSet.{1}) _⦋0⦌)
    (hi : AreNaturallyEquivalent (L ≫ F i) (𝟙 _))
    (hj : ∀ j, j ≠ i → AreNaturallyEquivalent (L ≫ F j) (const y)) :
    PreservesColimitsOfShape K (L ≫ T₀) := by
  obtain ⟨u, Γ, -, ⟨a⟩, h⟩ := exists_iso_sumLeft_of_tensorData sq h₀ he hm F T₀ L hF hT i y hi hj
  rw [h]
  exact (preservesColimitsOfShape_nerveMap_of_iso_sumLeft K a).iso_comp_iso u.symm u

/-- A pullback of the types with disjoint union along the nerve of a functor `Φ` from the
opposite of `Δ` to pointed finite sets that is a monoidal infinity-category has good relative
tensor products, as soon as `Φ` sends `[1]` to `⟨1⟩`, the two cells of `[2]` to the maps
keeping one point each and the active morphism `[1] ⟶ [2]` to a map keeping both points: the
underlying infinity-category is the nerve of the category of types, which has the colimits of
all simplicial objects, and tensoring with a type, the disjoint union with it, preserves the
colimits indexed by a connected simplicial set. -/
theorem hasGoodRelativeTensorProducts_of_isPullback (sq : IsPullback t p proj (nerveMap Φ))
    (hp : IsDeltaMonoidal 1 p) (h₀ : (Φ.obj (op (DeltaN.corolla 1))).card = 1)
    (he : ∃ e : DeltaN.Cell DeltaN.two ≃ Fin (Φ.obj (op (DeltaN.of DeltaN.two))).card,
      ∀ c a, (Φ.map (DeltaN.cellHom DeltaN.two c).op a).isSome ↔ a = e c)
    (hm : ∀ a, (Φ.map (@Quiver.Hom.op (DeltaN.{1} 1) _ (DeltaN.corolla 1)
      (DeltaN.of DeltaN.two) fun _ => SimplexCategory.δ 1) a).isSome) :
    HasGoodRelativeTensorProducts p := by
  obtain ⟨ε₁, -⟩ := exists_fibre_iso_of_isPullback sq (nerveMap_app_corolla h₀)
  have hcol : HasColimitsOfShape (NDelta.{1} 1) (deltaUnderlying 1 p : SSet.{1}) :=
    (hasColimitsOfShape_nerve_type (NDelta.{1} 1)).of_iso (underlyingIso ≪≫ ε₁.symm)
  refine ⟨hp, fun A d G _ _ _ _ => ⟨hcol d, fun h x y T _ hc hT => ?_⟩⟩
  suffices PreservesColimitsOfShape (NDelta.{1} 1) T from this h x hc
  have h01 : ∀ j : Fin 2, j ≠ 0 → j = 1 := by decide
  have h10 : ∀ j : Fin 2, j ≠ 1 → j = 0 := by decide
  rcases hT with ⟨F, T₀, L, hF, hT₀, rfl, hA, hB⟩ | ⟨F, T₀, L, hF, hT₀, rfl, hA, hB⟩
  · exact preservesColimitsOfShape_of_tensorData sq h₀ he hm _ F T₀ L hF hT₀ 0 y hA
      fun j hj => h01 j hj ▸ hB
  · exact preservesColimitsOfShape_of_tensorData sq h₀ he hm _ F T₀ L hF hT₀ 1 y hB
      fun j hj => h10 j hj ▸ hA

/-- In a pullback of the types with disjoint union along the nerve of a functor `Φ` from the
opposite of `Δ` that sends `[1]` to `⟨1⟩`, the two cells of `[2]` to the maps keeping one
point each and the active morphism `[1] ⟶ [2]` to a map keeping both points, every functor `T`
of tensoring with an object `y`, on the right or on the left, is the disjoint union with the
type of `y`: if the objects `x` and `y` are the types `X` and `Y`, then `T x` is a type in
bijection with `X ⊕ Y`. -/
theorem exists_equiv_sum_of_isBinaryTensor (sq : IsPullback t p proj (nerveMap Φ))
    (h₀ : (Φ.obj (op (DeltaN.corolla 1))).card = 1)
    (he : ∃ e : DeltaN.Cell DeltaN.two ≃ Fin (Φ.obj (op (DeltaN.of DeltaN.two))).card,
      ∀ c a, (Φ.map (DeltaN.cellHom DeltaN.two c).op a).isSome ↔ a = e c)
    (hm : ∀ a, (Φ.map (@Quiver.Hom.op (DeltaN.{1} 1) _ (DeltaN.corolla 1)
      (DeltaN.of DeltaN.two) fun _ => SimplexCategory.δ 1) a).isSome)
    {y : (deltaUnderlying 1 p : SSet.{1}) _⦋0⦌}
    {T : (deltaUnderlying 1 p : SSet.{1}) ⟶ deltaUnderlying 1 p}
    (hT : IsBinaryTensor p (𝟙 _) (const y) T ∨ IsBinaryTensor p (const y) (𝟙 _) T)
    (x : (deltaUnderlying 1 p : SSet.{1}) _⦋0⦌) :
    ∃ X Y Z : Type, nerveEquiv (t.app _ x.1) = single.obj X ∧
      nerveEquiv (t.app _ y.1) = single.obj Y ∧
        nerveEquiv (t.app _ (T.app _ x).1) = single.obj Z ∧ Nonempty (Z ≃ X ⊕ Y) := by
  have h01 : ∀ j : Fin 2, j ≠ 0 → j = 1 := by decide
  have h10 : ∀ j : Fin 2, j ≠ 1 → j = 0 := by decide
  obtain ⟨u, Γ, hu, ⟨a⟩, rfl⟩ : ∃ (u : nerve Type ≅ (deltaUnderlying 1 p : SSet.{1}))
      (Γ : Type ⥤ Type), u.hom ≫ (deltaUnderlying 1 p).ι ≫ t = nerveMap single ∧
        Nonempty (Γ ≅ sumLeft (nerveEquiv (u.inv.app _ y))) ∧
          T = u.inv ≫ nerveMap Γ ≫ u.hom := by
    rcases hT with ⟨F, T₀, L, hF, hT₀, rfl, hA, hB⟩ | ⟨F, T₀, L, hF, hT₀, rfl, hA, hB⟩
    · exact exists_iso_sumLeft_of_tensorData sq h₀ he hm F T₀ L hF hT₀ 0 y hA
        fun j hj => h01 j hj ▸ hB
    · exact exists_iso_sumLeft_of_tensorData sq h₀ he hm F T₀ L hF hT₀ 1 y hB
        fun j hj => h10 j hj ▸ hA
  have key : ∀ w : (nerve Type) _⦋0⦌,
      nerveEquiv (t.app _ (u.hom.app _ w).1) = single.obj (nerveEquiv w) := fun w =>
    congrArg nerveEquiv (congrFun (congrArg (fun φ : nerve Type ⟶ nerve TypeFam =>
      (φ.app (op ⦋0⦌) : _ → _)) hu) w)
  have hinv : ∀ z : (deltaUnderlying 1 p : SSet.{1}) _⦋0⦌,
      u.hom.app _ (u.inv.app _ z) = z := fun z =>
    congrFun (congrArg (fun φ : (deltaUnderlying 1 p : SSet.{1}) ⟶ deltaUnderlying 1 p =>
      (φ.app (op ⦋0⦌) : _ → _)) u.inv_hom_id) z
  refine ⟨nerveEquiv (u.inv.app _ x), nerveEquiv (u.inv.app _ y),
    Γ.obj (nerveEquiv (u.inv.app _ x)), ?_, ?_, ?_, ⟨?_⟩⟩
  · exact (congrArg (fun z : (deltaUnderlying 1 p : SSet.{1}) _⦋0⦌ => nerveEquiv (t.app _ z.1))
      (hinv x)).symm.trans (key _)
  · exact (congrArg (fun z : (deltaUnderlying 1 p : SSet.{1}) _⦋0⦌ => nerveEquiv (t.app _ z.1))
      (hinv y)).symm.trans (key _)
  · exact key ((nerveMap Γ).app _ (u.inv.app _ x))
  · exact (a.app _).toEquiv.trans (Equiv.sumComm _ _)

end Good

section Underlying

variable {n : ℕ} {C D : SSet.{1}} {t : C ⟶ nerve TypeFam} {p : C ⟶ NDelta.{1} n}
  {t' : D ⟶ C} {r : D ⟶ NDelta.{1} 1} {k : Fin n}

/-- A pullback along the inclusion of an axis of a pullback of the types with disjoint union
along the nerve of the cut functor that is a monoidal infinity-category has good relative
tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isPullback_incl
    (sq : IsPullback t p proj (NDelta.cut.{1} n)) (sq' : IsPullback t' r p (NDelta.incl.{1} k))
    (hr : IsDeltaMonoidal 1 r) : HasGoodRelativeTensorProducts r :=
  hasGoodRelativeTensorProducts_of_isPullback
    (Φ := (DeltaN.incl.{1} k).op ⋙ DeltaN.cut n) (sq'.paste_horiz sq) hr
    (PropFam.card_cut_incl_corolla.{1} k) (PropFam.exists_cellEquiv_cut_incl k DeltaN.two)
    (PropFam.cut_incl_mul_isSome k)

end Underlying

end TypeFam

end InfinityCat
