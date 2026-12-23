/-
2-morphisms of a linear Gray category and modifications with the same values at frames.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Images

/-!
# 2-morphisms with the same values at frames

Let a 1-morphism of a linear Gray category with frames and a transformation of free left modules
have the same values at the frames.  Then a 2-morphism of the former and a modification of the
latter are called images of each other if they have the same values.  Images respect all operations
with 2-morphisms.

## Main results

* `IsImageTwo.eq`: a 2-morphism has at most one image.
* `IsImageTwo.comp`, `IsImageTwo.whiskerLeft`, `IsImageTwo.whiskerRight`: composites.
* `IsImageTwo.under`, `IsImageTwo.after`: products with objects.
* `isImageTwo_cross`: interchanges.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid
open Cells (left right tensorLeft tensorRight mapFun)

section

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {a b a' b' : B} {f g : a ⟶ b}
  {f' g' : a' ⟶ b'} (hf : arr f = arr f') (hg : arr g = arr g') {θ κ : f ⟶ g} {θ' κ' : f' ⟶ g'}
  (h : Cells.cell θ = Cells.cell θ')

include hf hg h

/-- The element of a sum does not depend on the names of the ends. -/
theorem cell_add_congr (h' : Cells.cell κ = Cells.cell κ') :
    Cells.cell (θ + κ) = Cells.cell (θ' + κ') := by
  cases hf
  cases hg
  rw [Cells.cell_injective h, Cells.cell_injective h']

/-- The element of a multiple does not depend on the names of the ends. -/
theorem cell_smul_congr (c : k) : Cells.cell (c • θ) = Cells.cell (c • θ') := by
  cases hf
  cases hg
  rw [Cells.cell_injective h]

end

section

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
  {a b : B} {f g : a ⟶ b}

/-- The image of a sum. -/
theorem cell_map_add (η η' : f ⟶ g) : Cells.cell ((Φ.map a b).map η + (Φ.map a b).map η') =
    mapFun Φ (Cells.cell (η + η')) := congrArg Cells.cell (Φ.linear a b).1.map_add.symm

/-- The image of a multiple. -/
theorem cell_map_smul (c : k) (η : f ⟶ g) : Cells.cell (c • (Φ.map a b).map η) =
    mapFun Φ (Cells.cell (c • η)) := congrArg Cells.cell ((Φ.linear a b).2.map_smul η c).symm

end

variable {k : Type w} [Field k] {ι : Type} {W : LinearGrayCat.{w, u} k ι} {o : ι}
  {D : LinearGrayCat.{w, u} k (Fin 1)} {θ : (W.reindex fun _ => o) ⟶ D} {G : ι → Type u}
  {y : ∀ i, G i → Frame W i o} {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {i j : ι}

section

variable {x x' x'' : W.hom i j} {U V V' : (moduleFamily hA).Fun i j} {f f' f'' : x ⟶ x'}
  {T T' T'' : ActedFamily.Trans U V}

/-- The components of a modification at multiples of the elements of an algebroid. -/
theorem cell_component_tensor (κ : T ⟶ T') (l : G j) (s : D.hom 0 0) (g : G i) :
    Cells.cell (ModuleHom.component (ActedFamily.component κ (l, s)) g) = tensorRight D s
      (Cells.cell (ModuleHom.component (ActedFamily.component κ (l, D.unit 0)) g)) := by
  have e : ((l, s) : modules (hA j)) = (moduleFamily hA).act s (l, D.unit 0) :=
    congrArg (Prod.mk l) (D.unit_tensor s).symm
  exact (congrArg (mapFun (valueFun (hA i) g)) ((ActedFamily.cell_component_congr κ e).trans
    (ActedFamily.cell_modification_act κ s _))).trans (ModuleHom.cell_actMap s _ g)

/-- A 2-morphism has at most one image. -/
theorem IsImageTwo.eq {η : f ⟶ f'} {κ κ' : T ⟶ T'} (h : IsImageTwo θ y η κ)
    (h' : IsImageTwo θ y η κ') : κ = κ' :=
  Subtype.ext (funext fun X => ModuleHom.maps_ext fun g =>
    (cell_component_tensor κ X.1 X.2 g).trans ((congrArg (tensorRight D X.2)
      ((h X.1 g).trans (h' X.1 g).symm)).trans (cell_component_tensor κ' X.1 X.2 g).symm))

/-- The image of a sum. -/
theorem IsImageTwo.add {η η' : f ⟶ f'} {κ κ' : T ⟶ T'} (h : IsImageTwo θ y η κ)
    (h' : IsImageTwo θ y η' κ') (hf : IsImage θ y f T) (hf' : IsImage θ y f' T') :
    IsImageTwo θ y (η + η') (κ + κ') := fun l g =>
  (cell_add_congr ((hf.isColumn l).arr_app g) ((hf'.isColumn l).arr_app g) (h l g)
    (h' l g)).trans ((cell_map_add (θ.fn 0 0) _ _).trans (congrArg (mapFun (θ.fn 0 0))
      ((cell_map_add (W.left (y i g).dual) _ _).trans (congrArg (tensorLeft W (y i g).dual)
        (cell_map_add (W.right (y j l).obj) η η')))))

/-- The image of a multiple. -/
theorem IsImageTwo.smul (c : k) {η : f ⟶ f'} {κ : T ⟶ T'} (h : IsImageTwo θ y η κ)
    (hf : IsImage θ y f T) (hf' : IsImage θ y f' T') : IsImageTwo θ y (c • η) (c • κ) :=
  fun l g => (cell_smul_congr ((hf.isColumn l).arr_app g) ((hf'.isColumn l).arr_app g) (h l g)
    c).trans ((cell_map_smul (θ.fn 0 0) c _).trans (congrArg (mapFun (θ.fn 0 0))
      ((cell_map_smul (W.left (y i g).dual) c _).trans (congrArg (tensorLeft W (y i g).dual)
        (cell_map_smul (W.right (y j l).obj) c η)))))

/-- The image of an identity. -/
theorem isImageTwo_id (f : x ⟶ x') (T : ActedFamily.Trans U V) : IsImageTwo θ y (𝟙 f) (𝟙 T) :=
  fun l g => by
    rw [Cells.cell_id, map_one, map_one]
    exact (Cells.cell_id _).trans (map_one _).symm

/-- The image of a composite. -/
theorem IsImageTwo.comp {η : f ⟶ f'} {κ : T ⟶ T'} {η' : f' ⟶ f''} {κ' : T' ⟶ T''}
    (h : IsImageTwo θ y η κ) (h' : IsImageTwo θ y η' κ') : IsImageTwo θ y (η ≫ η') (κ ≫ κ') :=
  fun l g => by
    rw [Cells.cell_comp, map_mul, map_mul]
    exact (Cells.cell_comp _ _).trans ((congrArg₂ (· * ·) (h l g) (h' l g)).trans
      (map_mul _ _ _).symm)

/-- The image of a 2-morphism composed with a 1-morphism on the left. -/
theorem IsImageTwo.whiskerLeft {f : x ⟶ x'} {T : ActedFamily.Trans U V} (hf : IsImage θ y f T)
    {p p' : x' ⟶ x''} {S S' : ActedFamily.Trans V V'} {η : p ⟶ p'} {κ : S ⟶ S'}
    (h : IsImageTwo θ y η κ) : IsImageTwo θ y (f ◁ η) (ActedFamily.whiskerLeft T κ) := fun l g => by
  refine (Cells.left_cell _ _).symm.trans ((congrArg (left _) (h l g)).trans ?_)
  rw [← Cells.left_cell, Cells.mapFun_left, Cells.mapFun_left]
  exact (DFunLike.congr_fun (ModuleHom.left_of_arr ((hf.isColumn l).arr_app g)) _).trans
    (Cells.mapFun_left (θ.fn 0 0) _ _).symm

/-- The image of a 2-morphism composed with a 1-morphism on the right. -/
theorem IsImageTwo.whiskerRight {η : f ⟶ f'} {κ : T ⟶ T'} (h : IsImageTwo θ y η κ)
    {p : x' ⟶ x''} {S : ActedFamily.Trans V V'} (hp : IsImage θ y p S) :
    IsImageTwo θ y (η ▷ p) (ActedFamily.whiskerRight κ S) := fun l g => by
  refine (Cells.right_cell _ _).symm.trans ((congrArg (right _) (h l g)).trans ?_)
  rw [← Cells.right_cell, Cells.mapFun_right, Cells.mapFun_right]
  exact (DFunLike.congr_fun (ModuleHom.right_of_arr ((hp.isColumn l).arr_app g)) _).trans
    (Cells.mapFun_right (θ.fn 0 0) _ _).symm

/-- The image of the product with an object on the left. -/
theorem IsImageTwo.under (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {l : ι} {a : W.hom l i}
    {U₀ : (moduleFamily hA).Fun l i} (ha : IsNamed θ y hA a U₀) {η : f ⟶ f'} {κ : T ⟶ T'}
    (h : IsImageTwo θ y η κ) :
    IsImageTwo θ y (((W.left a).map x x').map η) (ActedFamily.mapUnder U₀ κ) := fun m g => by
  rw [← Cells.mapFun_cell, ← Cells.tensorLeft_tensorRight]
  exact ha.cell_map hy (h m) g

/-- The image of the product with an object on the right. -/
theorem IsImageTwo.after (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {l : ι} {a : W.hom j l}
    {U₀ : (moduleFamily hA).Fun j l} (ha : IsNamed θ y hA a U₀) {η : f ⟶ f'} {κ : T ⟶ T'}
    (h : IsImageTwo θ y η κ) :
    IsImageTwo θ y (((W.right a).map x x').map η) (ActedFamily.mapAfter κ U₀) := fun m g => by
  obtain ⟨g', r, h₁, h₂⟩ := ha.exists_eq_one hy m
  refine (congrArg (mapFun (valueFun (hA i) g)) (ActedFamily.cell_component_congr κ h₂)).trans
    ((cell_component_tensor κ g' _ g).trans ((congrArg _ (h g' g)).trans ?_))
  rw [← Cells.mapFun_cell, ← Cells.tensorRight_tensor, h₁, Cells.tensorRight_tensor]
  exact (Cells.mapFun_tensorRight (i := 0) (j := 0) (l := 0) θ r _).symm.trans
    (congrArg (mapFun (θ.fn 0 0)) (Cells.tensorLeft_tensorRight W _ r _).symm)

end

/-- **The image of an interchange.** -/
theorem isImageTwo_cross (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {l : ι} {x x' : W.hom i j}
    {x₁ x₁' : W.hom j l} {U U' : (moduleFamily hA).Fun i j} {V V' : (moduleFamily hA).Fun j l}
    (hx : IsNamed θ y hA x U) (hx' : IsNamed θ y hA x' U') (hx₁ : IsNamed θ y hA x₁ V)
    (hx₁' : IsNamed θ y hA x₁' V')
    {f : x ⟶ x'} {f' : x₁ ⟶ x₁'} {T : ActedFamily.Trans U U'} {T' : ActedFamily.Trans V V'}
    (h : IsImage θ y f T) (h' : IsImage θ y f' T') :
    IsImageTwo θ y (W.interchange f f').hom (T.cross T').hom := fun m g => by
  obtain ⟨g₁, r₁, h₁, h₁'⟩ := hx₁.exists_eq_one hy m
  obtain ⟨g₂, r₂, h₂, h₂'⟩ := hx₁'.exists_eq_one hy m
  refine (h.cell_nat_of_isColumn hy hx hx' h₁' h₂' h₁ h₂ (h'.isColumn m) g).trans ?_
  exact congrArg (fun t => mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual t))
    (Cells.tensorRight_cross W (y l m).obj f f').symm

end FurtherProofs.MultifusionClassification
