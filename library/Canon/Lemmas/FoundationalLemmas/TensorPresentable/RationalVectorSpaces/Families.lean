import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Finite families of rational vector spaces and multilinear maps

The category of operators of the vector spaces over `ℚ` with the tensor product: its objects are
finite families of vector spaces, and a morphism over a pointed map `α` is, for each point `j` of
the target, a multilinear map out of the members at the points that `α` sends to `j`.

## Main definitions and results

* `RatVect.Fam`, `RatVect.index`, `RatVect.proj`: the category and its map to pointed finite sets.
* `RatVect.isCoCartesianEdge_of_universal`: an edge is coCartesian when its multilinear maps
  exhibit its targets as tensor products.
* `RatVect.isCoCartesianFibration_proj`: the map of nerves is a coCartesian fibration.
-/

open CategoryTheory Simplicial SSet InfinityCat PiTensorProduct
open scoped TensorProduct

noncomputable section

namespace FoundationalLemmas.TensorPresentable.RatVect

/-- The category of vector spaces over `ℚ` of the first universe. -/
abbrev Vect : Type 1 :=
  ModuleCat.{0} ℚ

/-- A finite family of vector spaces over `ℚ`. -/
structure Fam : Type 1 where
  /-- The number of members. -/
  card : ℕ
  /-- The members. -/
  mem : Fin card → Vect

/-- The points that a pointed map sends to `j`. -/
abbrev Over {m k : ℕ} (α : Fin m → Option (Fin k)) (j : Fin k) : Type :=
  {i : Fin m // α i = some j}

/-- A morphism of families: a pointed map with a multilinear map to each member of the target
out of the members over it. -/
structure Hom (X Y : Fam) : Type where
  /-- The map of index sets. -/
  index : Fin X.card → Option (Fin Y.card)
  /-- The multilinear maps. -/
  map : ∀ j, MultilinearMap ℚ (fun i : Over index j => X.mem i.1) (Y.mem j)

/-- Morphisms with one map of index sets and the same values are equal. -/
theorem Hom.ext_of_eq {X Y : Fam} {f g : Hom X Y} (h : f.index = g.index)
    (h' : ∀ j x, f.map j x = g.map j fun i => x ⟨i.1, (congrFun h i.1).trans i.2⟩) : f = g := by
  obtain ⟨α, φ⟩ := f
  obtain ⟨β, ψ⟩ := g
  obtain rfl : α = β := h
  congr 1
  funext j
  exact MultilinearMap.ext (h' j)

/-- Morphisms with one map of index sets and the same values on tuples of basis vectors are
equal. -/
theorem Hom.ext_of_basis {X Y : Fam} {κ : Fin X.card → Type}
    (b : ∀ i, Module.Basis (κ i) ℚ (X.mem i)) {f g : Hom X Y} (h : f.index = g.index)
    (h' : ∀ j (σ : ∀ i : Over f.index j, κ i.1), f.map j (fun i => b i.1 (σ i)) =
      g.map j fun i => b i.1 (σ ⟨i.1, (congrFun h i.1).trans i.2⟩)) : f = g := by
  obtain ⟨α, φ⟩ := f
  obtain ⟨β, ψ⟩ := g
  obtain rfl : α = β := h
  congr 1
  funext j
  exact Module.Basis.ext_multilinear (fun i => b i.1) (h' j)

/-- A linear map as a multilinear map in one variable. -/
def ofUnique {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]
    {N : Type} [AddCommGroup N] [Module ℚ N] (i₀ : ι) (h : ∀ i, i = i₀) (φ : M i₀ →ₗ[ℚ] N) :
    MultilinearMap ℚ M N where
  toFun x := φ (x i₀)
  map_update_add' x i a b := by
    obtain rfl := h i
    simp
  map_update_smul' x i c a := by
    obtain rfl := h i
    simp

/-- The values of a linear map as a multilinear map. -/
@[simp]
theorem ofUnique_apply {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℚ (M i)] {N : Type} [AddCommGroup N] [Module ℚ N] (i₀ : ι) (h : ∀ i, i = i₀)
    (φ : M i₀ →ₗ[ℚ] N) (x : ∀ i, M i) : ofUnique i₀ h φ x = φ (x i₀) :=
  rfl

/-- A bijective linear map exhibits its target as the tensor product of one factor. -/
theorem bijective_lift_ofUnique {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℚ (M i)] {N : Type} [AddCommGroup N] [Module ℚ N] (i₀ : ι) (h : ∀ i, i = i₀)
    {φ : M i₀ →ₗ[ℚ] N} (hφ : Function.Bijective φ) :
    Function.Bijective (lift (ofUnique i₀ h φ)) := by
  classical
  let ψ : M i₀ →ₗ[ℚ] ⨂[ℚ] i, M i := (tprod ℚ).toLinearMap 0 i₀
  have hleft : ψ.comp ((LinearEquiv.ofBijective φ hφ).symm.toLinearMap.comp
      (lift (ofUnique i₀ h φ))) = LinearMap.id := PiTensorProduct.ext
    (MultilinearMap.ext fun x => by
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, lift.tprod,
      ofUnique_apply, LinearMap.id_apply]
    change ψ ((LinearEquiv.ofBijective φ hφ).symm (φ (x i₀))) = _
    rw [LinearEquiv.ofBijective_symm_apply_apply]
    exact congrArg (tprod ℚ) (funext fun i => by obtain rfl := h i; simp))
  refine ⟨Function.LeftInverse.injective
    (g := fun y => ψ ((LinearEquiv.ofBijective φ hφ).symm y))
      fun z => LinearMap.congr_fun hleft z, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := hφ.2 y
  exact ⟨ψ z, (lift.tprod (φ := ofUnique i₀ h φ) (Function.update 0 i₀ z)).trans (by simp)⟩

/-- The arguments of the second of two composable morphisms of families. -/
def innerValues {X Y Z : Fam} (f : Hom X Y) (g : Hom Y Z) (k : Fin Z.card)
    (x : ∀ i : Over (fun i => (f.index i).bind g.index) k, X.mem i.1) (j : Over g.index k) :
    Y.mem j.1 :=
  f.map j.1 fun i => x ⟨i.1, by simp [i.2, j.2]⟩

/-- Changing one argument of a composite changes one argument of its second map. -/
theorem innerValues_update {X Y Z : Fam} (f : Hom X Y) (g : Hom Y Z) (k : Fin Z.card)
    [DecidableEq (Over (fun i => (f.index i).bind g.index) k)] [DecidableEq (Over g.index k)]
    (x : ∀ i : Over (fun i => (f.index i).bind g.index) k, X.mem i.1)
    (i : Over (fun i => (f.index i).bind g.index) k) (j : Over g.index k)
    (hj : f.index i.1 = some j.1) (c : X.mem i.1) :
    innerValues f g k (Function.update x i c) =
      Function.update (innerValues f g k x) j
        (f.map j.1 (Function.update (fun l => x ⟨l.1, by simp [l.2, j.2]⟩) ⟨i.1, hj⟩ c)) := by
  funext l
  rcases eq_or_ne l j with rfl | hne
  · rw [Function.update_self]
    refine congrArg (f.map l.1) (funext fun a => ?_)
    rcases eq_or_ne a ⟨i.1, hj⟩ with rfl | ha
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne ha, Function.update_of_ne fun h => ha (Subtype.ext
        (congrArg (fun t : Over _ k => t.1) h))]
  · rw [Function.update_of_ne hne]
    refine congrArg (f.map l.1) (funext fun a => Function.update_of_ne (fun h => hne ?_) _ _)
    have h1 : a.1 = i.1 := congrArg (fun t : Over _ k => t.1) h
    exact Subtype.ext (Option.some.inj (a.2.symm.trans ((congrArg f.index h1).trans hj)))

/-- The composite of two morphisms of families. -/
def Hom.comp {X Y Z : Fam} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  index i := (f.index i).bind g.index
  map k :=
    { toFun := fun x => g.map k (innerValues f g k x)
      map_update_add' := fun x i a b => by
        obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
        classical
        simp only [innerValues_update f g k x i ⟨j, hk⟩ hj, MultilinearMap.map_update_add]
      map_update_smul' := fun x i c a => by
        obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
        classical
        simp only [innerValues_update f g k x i ⟨j, hk⟩ hj, MultilinearMap.map_update_smul] }

/-- The category of finite families of vector spaces over `ℚ`. -/
instance category : Category.{0} Fam where
  Hom := Hom
  id _ := ⟨some, fun j => ofUnique ⟨j, rfl⟩ (fun i => Subtype.ext (Option.some.inj i.2))
    LinearMap.id⟩
  comp f g := f.comp g
  id_comp _ := rfl
  comp_id _ := Hom.ext_of_eq (funext fun _ => Option.bind_fun_some _) fun _ _ => rfl
  assoc _ _ _ := Hom.ext_of_eq (funext fun _ => Option.bind_assoc _ _ _) fun _ _ => rfl

/-- Morphisms with one map of index sets and the same values are equal. -/
theorem hom_ext {X Y : Fam} {f g : X ⟶ Y} (h : f.index = g.index)
    (h' : ∀ j x, f.map j x = g.map j fun i => x ⟨i.1, (congrFun h i.1).trans i.2⟩) : f = g :=
  Hom.ext_of_eq h h'

/-- The map of index sets of a composite. -/
theorem comp_index {X Y Z : Fam} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.card) :
    (f ≫ g).index i = (f.index i).bind g.index :=
  rfl

/-- The multilinear maps of a composite. -/
theorem comp_map {X Y Z : Fam} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Fin Z.card)
    (x : ∀ i : Over (f ≫ g).index k, X.mem i.1) :
    (f ≫ g).map k x = g.map k fun j => f.map j.1 fun i => x ⟨i.1, by
      rw [comp_index, i.2]; exact j.2⟩ :=
  rfl

/-- The functor to pointed finite sets. -/
def index : Fam ⥤ FinPtd.{1} where
  obj X := FinPtd.of X.card
  map f := f.index

/-- The map of nerves to the nerve of pointed finite sets. -/
def proj : nerve Fam ⟶ NFin.{1} :=
  nerveMap index

/-- A morphism is universal when each of its multilinear maps exhibits its target as a tensor
product. -/
def Hom.IsUniversal {X Y : Fam} (f : Hom X Y) : Prop :=
  ∀ j, Function.Bijective (lift (f.map j))

/-- A universal morphism is coCartesian in the sense of ordinary category theory. -/
theorem existsUnique_of_isUniversal {X Y : Fam} (f : X ⟶ Y) (hf : f.IsUniversal) ⦃Z : Fam⦄
    (g : X ⟶ Z) (u : index.obj Y ⟶ index.obj Z) (hu : index.map f ≫ u = index.map g) :
    ∃! h : Y ⟶ Z, index.map h = u ∧ f ≫ h = g := by
  let b (i : Fin X.card) := Module.Free.chooseBasis ℚ (X.mem i)
  let bY (j : Fin Y.card) := (Basis.piTensorProduct fun i : Over f.index j => b i.1).map
    (LinearEquiv.ofBijective _ (hf j))
  have hbY : ∀ j σ, bY j σ = f.map j fun i => b i.1 (σ i) := fun j σ => by
    simp only [bY, Module.Basis.map_apply, Basis.piTensorProduct_apply,
      LinearEquiv.ofBijective_apply, lift.tprod]
  have key : ∀ i k, g.index i = some k → ∃ j, f.index i = some j ∧ u j = some k :=
    fun i k hi => Option.bind_eq_some_iff.1 ((congrFun hu i).trans hi)
  choose jj hj₁ hj₂ using key
  let flat (k : Fin Z.card) (τ : ∀ j : Over u k, ∀ i : Over f.index j.1,
      Module.Free.ChooseBasisIndex ℚ (X.mem i.1)) (i : Over g.index k) : X.mem i.1 :=
    b i.1 (τ ⟨jj i.1 k i.2, hj₂ i.1 k i.2⟩ ⟨i.1, hj₁ i.1 k i.2⟩)
  let h : Y ⟶ Z := ⟨u, fun k => ((Basis.piTensorProduct fun j : Over u k => bY j.1).constr ℚ
    fun τ => g.map k (flat k τ)).compMultilinearMap (tprod ℚ)⟩
  have hval : ∀ k τ, h.map k (fun j => bY j.1 (τ j)) = g.map k (flat k τ) := fun k τ => by
    change ((Basis.piTensorProduct fun j : Over u k => bY j.1).constr ℚ _) (tprod ℚ _) = _
    exact (congrArg _ (Basis.piTensorProduct_apply (fun j : Over u k => bY j.1) τ).symm).trans
      (Module.Basis.constr_basis _ ℚ _ τ)
  refine ⟨h, ⟨rfl, Hom.ext_of_basis b hu fun k σ => ?_⟩, ?_⟩
  · refine (comp_map f h k _).trans ?_
    refine Eq.trans (congrArg (h.map k) (funext fun j => (hbY j.1 fun i => σ ⟨i.1, ?_⟩).symm))
      (hval k _)
    change (f.index i.1).bind u = some k
    rw [i.2]
    exact j.2
  · rintro h' ⟨rfl, hfh⟩
    refine Hom.ext_of_basis bY rfl fun k τ => ?_
    refine Eq.trans ?_ (hval k τ).symm
    subst hfh
    refine Eq.trans ?_ (comp_map f h' k _).symm
    refine congrArg (h'.map k) (funext fun j => (hbY j.1 (τ j)).trans ?_)
    refine congrArg (f.map j.1) (funext fun i => congrArg (b i.1) ?_)
    have aux : ∀ (l : Over h'.index k) (_ : l = j) (p : f.index i.1 = some l.1),
        τ j i = τ l ⟨i.1, p⟩ := by
      rintro l rfl p
      rfl
    exact aux _ (Subtype.ext (Option.some.inj ((hj₁ i.1 k _).symm.trans i.2))) _

/-- The edge of a universal morphism is coCartesian. -/
theorem isCoCartesianEdge_of_universal {X Y : Fam} (f : X ⟶ Y) (hf : f.IsUniversal) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ f) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff index f).2 (existsUnique_of_isUniversal f hf)

/-- The pushforward of a family along a pointed map: the tensor products over the points sent to
one point. -/
def push {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Vect) : Fam :=
  ⟨k, fun j => ModuleCat.of ℚ (⨂[ℚ] i : Over α j, X i.1)⟩

/-- The morphism to the pushforward. -/
def toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Vect) :
    (⟨m, X⟩ : Fam) ⟶ push α X :=
  ⟨α, fun _ => tprod ℚ⟩

/-- The morphism to the pushforward is universal. -/
theorem isUniversal_toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Vect) :
    (toPush α X).IsUniversal := fun j => by
  change Function.Bijective (lift (tprod ℚ (s := fun i : Over α j => (X i.1 : Type))))
  rw [lift_tprod]
  exact Function.bijective_id

/-- The map to the nerve of pointed finite sets is a coCartesian fibration. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration proj := by
  refine ⟨innerFibration_nerveMap index, fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = index.obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  subst hc
  exact ⟨ComposableArrows.mk₁ (toPush α X.mem), ComposableArrows.ext₀ rfl,
    nerveMap_app_mk₁ index (toPush α X.mem),
    isCoCartesianEdge_of_universal _ (isUniversal_toPush _ _)⟩

end FoundationalLemmas.TensorPresentable.RatVect
