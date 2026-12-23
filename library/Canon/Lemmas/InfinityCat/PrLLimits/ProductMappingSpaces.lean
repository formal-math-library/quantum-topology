import Canon.InfinityCat.CatInfty
import Canon.Lemmas.InfinityCat.CoherentRelativeLifting
import Canon.Lemmas.InfinityCat.PrLLimits.ProductPresentable

/-!
# Mapping spaces into a product of infinity-categories

Maps of simplicial sets into a product are tuples of maps into the factors, in every simplicial
degree.  A simplex of maps into a product of infinity-categories lies in the core exactly when its
components do, and in the full part on a set of maps tested componentwise likewise.  So such parts
are the products of the corresponding parts for the factors.

## Main results

* `InfinityCat.mem_core_iff_of_isLimit_fan`
* `InfinityCat.homEquiv'_symm_ihom_map`
* `InfinityCat.mem_fullSubcomplex_iff_of_forall`
* `InfinityCat.bijective_components_of_isLimit_fan`

See more: Lurie, *Higher topos theory*, proof of Proposition 5.5.3.5.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet Limits

namespace InfinityCat

variable {ι : Type*} {Z : ι → SSet.{u}} {c : Fan Z}

/-- The maps into a product form the product of the maps into the factors. -/
noncomputable def isLimitMappingFan (hc : IsLimit c) (A : SSet.{u}) :
    IsLimit (Fan.mk ((ihom A).obj c.pt) fun i => (ihom A).map (c.proj i) :
      Fan fun i => (ihom A).obj (Z i)) :=
  isLimitFanMkObjOfIsLimit (ihom A) Z c.proj
    (hc.ofIsoLimit (Cone.ext (Iso.refl _) fun ⟨_⟩ => (Category.id_comp _).symm))

/-- A simplex of maps into a product of infinity-categories is in the core exactly when its
components are. -/
theorem mem_core_iff_of_isLimit_fan (hc : IsLimit c) {A : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (x : (sHom A c.pt).obj d) :
    x ∈ (core (sHom A c.pt)).obj d ↔
      ∀ i, ((ihom A).map (c.proj i)).app d x ∈ (core (sHom A (Z i))).obj d := by
  refine ⟨fun h i e => isInvertibleEdge_of_edge_eq
    (NatTrans.naturality_apply ((ihom A).map (c.proj i)) e.op x)
      ((h e).map ((ihom A).map (c.proj i))), fun h e => ?_⟩
  refine IsInvertibleEdge.of_isLimit_fan (isLimitMappingFan hc A) fun i => ?_
  exact isInvertibleEdge_of_edge_eq
    (NatTrans.naturality_apply ((ihom A).map (c.proj i)) e.op x).symm (h i e)

/-- The map of a vertex of maps composed with `f` is the composite with `f`. -/
theorem homEquiv'_symm_ihom_map {A B B' : SSet.{u}} (f : B ⟶ B') (v : (sHom A B) _⦋0⦌) :
    (homEquiv' A B').symm (((ihom A).map f).app _ v) = (homEquiv' A B).symm v ≫ f := by
  obtain ⟨g, rfl⟩ := (homEquiv' A B).surjective v
  refine (Equiv.symm_apply_eq _).2 ?_
  rw [Equiv.symm_apply_apply]
  rfl

/-- A vertex set tested componentwise gives a full part tested componentwise. -/
theorem mem_fullSubcomplex_iff_of_forall {A : SSet.{u}} {P : Set (A ⟶ c.pt)}
    {Q : ∀ i, Set (A ⟶ Z i)} (hPQ : ∀ g, g ∈ P ↔ ∀ i, g ≫ c.proj i ∈ Q i)
    {d : SimplexCategoryᵒᵖ} (x : (sHom A c.pt).obj d) :
    x ∈ (fullSubcomplex (sHom A c.pt) {v | (homEquiv' A c.pt).symm v ∈ P}).obj d ↔
      ∀ i, ((ihom A).map (c.proj i)).app d x ∈
        (fullSubcomplex (sHom A (Z i)) {v | (homEquiv' A (Z i)).symm v ∈ Q i}).obj d := by
  have key : ∀ i (v : ⦋0⦌ ⟶ d.unop),
      (homEquiv' A (Z i)).symm ((sHom A (Z i)).map v.op (((ihom A).map (c.proj i)).app d x)) =
        (homEquiv' A c.pt).symm ((sHom A c.pt).map v.op x) ≫ c.proj i := fun i v => by
    rw [← homEquiv'_symm_ihom_map]
    exact congrArg (homEquiv' A (Z i)).symm
      (NatTrans.naturality_apply ((ihom A).map (c.proj i)) v.op x).symm
  refine ⟨fun h i v => ?_, fun h v => (hPQ _).2 fun i => ?_⟩
  · have h' := (hPQ _).1 (h v) i
    rw [← key i v] at h'
    exact h'
  · have h' : _ ∈ Q i := h i v
    rw [key i v] at h'
    exact h'

/-- **A part of the maps into a product that is tested componentwise is the product of the parts
for the factors.** -/
theorem bijective_components_of_isLimit_fan [Small.{u} ι] (hc : IsLimit c) {A : SSet.{u}}
    {S : (sHom A c.pt).Subcomplex} {T : ∀ i, (sHom A (Z i)).Subcomplex} {d : SimplexCategoryᵒᵖ}
    (hST : ∀ x, x ∈ S.obj d ↔ ∀ i, ((ihom A).map (c.proj i)).app d x ∈ (T i).obj d)
    (φ : ∀ i, S.obj d → (T i).obj d)
    (hφ : ∀ i x, (φ i x).1 = ((ihom A).map (c.proj i)).app d x.1) :
    Function.Bijective fun x i => φ i x := by
  have hd := isLimitFanMkObjOfIsLimit ((evaluation _ _).obj d) _ _
    (isLimitMappingFan hc A)
  refine ⟨fun x x' h => Subtype.ext ?_, fun z => ?_⟩
  · exact Concrete.isLimit_ext _ hd _ _ fun ⟨i⟩ =>
      (hφ i x).symm.trans ((congrArg Subtype.val (congrFun h i)).trans (hφ i x'))
  let s : (sHom A c.pt).obj d := Fan.IsLimit.lift hd (fun i => ↾fun _ : PUnit => (z i).1) PUnit.unit
  have hs : ∀ i, ((ihom A).map (c.proj i)).app d s = (z i).1 := fun i =>
    ConcreteCategory.congr_hom (Fan.IsLimit.fac hd (fun i => ↾fun _ : PUnit => (z i).1) i)
      PUnit.unit
  exact ⟨⟨s, (hST s).2 fun i => (hs i).symm ▸ (z i).2⟩,
    funext fun i => Subtype.ext ((hφ i _).trans (hs i))⟩

end InfinityCat
