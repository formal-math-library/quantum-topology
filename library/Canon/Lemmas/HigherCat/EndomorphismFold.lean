/-
The monoidal product of endomorphisms of the base objects of a `Γ`-object is their composite.
-/
import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.HigherCat.EckmannHilton
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.LoopingPi
import Canon.Lemmas.HigherCat.PiComponents
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.HigherCat.HomSpace
import Canon.TensorCat.TC.Presentation

/-!
# The monoidal product of endomorphisms is their composite

Let `L` be a symmetric monoidal Segal space, a functor out of Segal's category `Γ`, with a
family of objects `b m` of its values that the maps of `Γ` carry to each other: the units. An
arrow `t` of `L⟨2⟩` from `b 2` to itself has two factors, its images under the Segal
morphisms, and a product, its image under the fold map. The product is a composite of the two
factors. This is the argument of Eckmann and Hilton: `t` is, up to paths, the composite in
`L⟨2⟩` of the insertions of its two factors, because it is so after either Segal morphism, and
the fold map carries this composite to the composite of the factors.

## Main statements

* `HigherCat.IsCompositeArrow.map`: maps carry composites to composites.
* `HigherCat.existsUnique_π₀_mk_isCompositeArrow`: composites in a Segal space exist and are
  unique up to paths.
* `HigherCat.isCompositeArrow_idHom_left`, `HigherCat.isCompositeArrow_idHom_right`: the
  identity arrows are units.
* `HigherCat.IsSymmetricMonoidal.isCompositeArrow_fold`: the product is the composite.
* `HigherCat.IsSymmetricMonoidal.exists_factors_and_π₀_mk_fold_eq`: the same in spaces equal to
  those of the endomorphisms of the units.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace TensorCat

/-- A map of (n+1)-uple simplicial spaces carries a composite of two arrows to a composite of
their images. -/
theorem IsCompositeArrow.map {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y)
    {x y z : X.Obj} {x' y' z' : Y.Obj} (hx : objMap φ x = x') (hy : objMap φ y = y')
    (hz : objMap φ z = z') {f : (X.homSpace x y).Obj} {g : (X.homSpace y z).Obj}
    {h : (X.homSpace x z).Obj} (hc : IsCompositeArrow X f g h) :
    IsCompositeArrow Y (objMap (homSpaceMapOfEq φ hx hy) f) (objMap (homSpaceMapOfEq φ hy hz) g)
      (objMap (homSpaceMapOfEq φ hx hz) h) := by
  subst hx hy hz
  obtain ⟨t, h₁, h₂, h₃⟩ := hc
  refine ⟨objMap (compSpaceMap φ x y z) t, ?_, ?_, ?_⟩
  · have e := congrArg (fun s => objMap s t) (compSpaceMap_comp_compFirst φ x y z)
    rw [homSpaceMapOfEq_rfl]
    exact e ▸ isEquivalentObj_objMap (homSpaceMap φ x y) h₁
  · have e := congrArg (fun s => objMap s t) (compSpaceMap_comp_compSecond φ x y z)
    rw [homSpaceMapOfEq_rfl]
    exact e ▸ isEquivalentObj_objMap (homSpaceMap φ y z) h₂
  · have e := congrArg (fun s => objMap s t) (compSpaceMap_comp_compComposite φ x y z)
    rw [homSpaceMapOfEq_rfl]
    exact e ▸ isEquivalentObj_objMap (homSpaceMap φ x z) h₃

section Segal

variable {X : NUpleSimplicialSpace.{u} 1} (hX : IsNFoldSegal X)

include hX

/-- In a Segal space two composable arrows have a composite, and it is unique up to paths:
exactly one path component of the space of arrows consists of composites of the two. -/
theorem existsUnique_π₀_mk_isCompositeArrow {x y z : X.Obj} (f : (X.homSpace x y).Obj)
    (g : (X.homSpace y z).Obj) :
    ∃! w, ∃ h : (X.homSpace x z).Obj, IsCompositeArrow X f g h ∧ SSet.π₀.mk h = w := by
  have hS := hX.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0)
  have := hS.1 0
  have := hS.1 1
  have := hS.1 2
  have h11 := hS.2 1 1
  rw [subinterval_zero_one_eq_δ_two, subinterval_one_one_eq_δ_zero,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ 0 by decide,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide] at h11
  have hw := h11.isWeakEquivalence_lift
  have key : IsWeakEquivalence
      (lift (compSpace.first X.zeroSlice (X.objZero x) (X.objZero y) (X.objZero z))
        (compSpace.second X.zeroSlice (X.objZero x) (X.objZero y) (X.objZero z))) :=
    isWeakEquivalence_lift_hoPullback_map_δ (X.curry ⋙ (evaluation _ _).obj (op (zeroIndex 0)))
      hw _ _ _ _
  obtain ⟨w, ⟨t, h₁, h₂, h₃⟩, hu⟩ := existsUnique_exists_π₀_mk_app_eq
    ((X.compFirst x y z).app (op (zeroIndex 0))) ((X.compSecond x y z).app (op (zeroIndex 0)))
    ((X.compComposite x y z).app (op (zeroIndex 0))) key.bijective_mapπ₀ (SSet.π₀.mk f)
    (SSet.π₀.mk g)
  refine ⟨w, ⟨objMap (X.compComposite x y z) t, ⟨t, h₁, h₂, rfl⟩, h₃⟩, ?_⟩
  rintro w' ⟨h, ⟨s, hs₁, hs₂, hs₃⟩, rfl⟩
  exact hu _ ⟨s, hs₁, hs₂, hs₃⟩

/-- In a Segal space every two composable arrows have a composite. -/
theorem exists_isCompositeArrow {x y z : X.Obj} (f : (X.homSpace x y).Obj)
    (g : (X.homSpace y z).Obj) : ∃ h : (X.homSpace x z).Obj, IsCompositeArrow X f g h :=
  (existsUnique_π₀_mk_isCompositeArrow hX f g).exists.elim fun _ ⟨h, hh, _⟩ => ⟨h, hh⟩

/-- In a Segal space two composites of the same two arrows lie in one path component. -/
theorem π₀_mk_eq_of_isCompositeArrow {x y z : X.Obj} {f f' : (X.homSpace x y).Obj}
    {g g' : (X.homSpace y z).Obj} {h h' : (X.homSpace x z).Obj} (hc : IsCompositeArrow X f g h)
    (hc' : IsCompositeArrow X f' g' h') (hf : SSet.π₀.mk f = SSet.π₀.mk f')
    (hg : SSet.π₀.mk g = SSet.π₀.mk g') : SSet.π₀.mk h = SSet.π₀.mk h' := by
  obtain ⟨t, h₁, h₂, h₃⟩ := hc'
  refine (existsUnique_π₀_mk_isCompositeArrow hX f g).unique ⟨h, hc, rfl⟩ ⟨h', ?_, rfl⟩
  exact ⟨t, h₁.trans hf.symm, h₂.trans hg.symm, h₃⟩

/-- In a Segal space the identity arrow of the target is a unit on the right. -/
theorem isCompositeArrow_idHom_right {x y : X.Obj} (f : (X.homSpace x y).Obj) :
    IsCompositeArrow X f (X.idHom y) f := by
  have hS := hX.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0)
  have : SSet.KanComplex (X.zeroSlice _⦋0⦌) := hS.1 0
  have key : ∃ t : (compSpace X.zeroSlice (X.objZero x) (X.objZero y) (X.objZero y)) _⦋0⦌,
      (compSpace.first X.zeroSlice _ _ _).app (op ⦋0⦌) t = f ∧
        SSet.π₀.mk ((compSpace.second X.zeroSlice _ _ _).app (op ⦋0⦌) t) =
          SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero y)) ∧
        (compSpace.composite X.zeroSlice _ _ _).app (op ⦋0⦌) t = f :=
    exists_app_hoPullback_map_eq_of_σ_one X.zeroSlice _ _ _ _ _ _
      (mapSpace.idPoint_comm X.zeroSlice (X.objZero y)) f
  rw [X.idHom_eq_idPoint y]
  obtain ⟨t, h₁, h₂, h₃⟩ := key
  exact ⟨t, congrArg SSet.π₀.mk h₁, h₂, congrArg SSet.π₀.mk h₃⟩

/-- In a Segal space the identity arrow of the source is a unit on the left. -/
theorem isCompositeArrow_idHom_left {x y : X.Obj} (f : (X.homSpace x y).Obj) :
    IsCompositeArrow X (X.idHom x) f f := by
  have hS := hX.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0)
  have : SSet.KanComplex (X.zeroSlice _⦋0⦌) := hS.1 0
  have key : ∃ t : (compSpace X.zeroSlice (X.objZero x) (X.objZero x) (X.objZero y)) _⦋0⦌,
      SSet.π₀.mk ((compSpace.first X.zeroSlice _ _ _).app (op ⦋0⦌) t) =
          SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x)) ∧
        (compSpace.second X.zeroSlice _ _ _).app (op ⦋0⦌) t = f ∧
        (compSpace.composite X.zeroSlice _ _ _).app (op ⦋0⦌) t = f :=
    exists_app_hoPullback_map_eq_of_σ_zero X.zeroSlice _ _ _ _ _ _
      (mapSpace.idPoint_comm X.zeroSlice (X.objZero x)) f
  rw [X.idHom_eq_idPoint x]
  obtain ⟨t, h₁, h₂, h₃⟩ := key
  exact ⟨t, h₁, congrArg SSet.π₀.mk h₂, congrArg SSet.π₀.mk h₃⟩

end Segal

/-- The insertion of `⟨1⟩` into `⟨2⟩` at the place `i`. -/
def SegalGamma.insertion (i : Fin 2) : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j => (if j.val = 0 then 0 else i.succ : Fin _)
      map_point := rfl }

/-- An insertion followed by the Segal morphism of its place is the identity. -/
theorem SegalGamma.insertion_comp_segalMorphism_self (i : Fin 2) :
    SegalGamma.insertion i ≫ SegalGamma.segalMorphism 2 i = 𝟙 _ := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases i <;> fin_cases j <;> rfl

/-- An insertion followed by the Segal morphism of the other place factors through `⟨0⟩`. -/
theorem SegalGamma.insertion_comp_segalMorphism_of_ne {i j : Fin 2} (h : i ≠ j) :
    SegalGamma.insertion i ≫ SegalGamma.segalMorphism 2 j =
      SegalGamma.zeroHom (1 : ℕ) ≫ SegalGamma.unitHom (1 : ℕ) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext a
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (fin_cases a <;> rfl)

/-- The endomorphisms of the units: the map that a morphism of `Γ` induces on them. -/
noncomputable abbrev endMap (L : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (b : ∀ m : SegalGamma, (L.obj m).Obj)
    (hb : ∀ {m m' : SegalGamma} (f : m ⟶ m'), objMap (L.map f) (b m) = b m')
    {m m' : SegalGamma} (f : m ⟶ m') :
    (L.obj m).homSpace (b m) (b m) ⟶ (L.obj m').homSpace (b m') (b m') :=
  homSpaceMapOfEq (L.map f) (hb f) (hb f)

section Fold

variable {L : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hL : IsSymmetricMonoidal L)
  (b : ∀ m : SegalGamma, (L.obj m).Obj)
  (hb : ∀ {m m' : SegalGamma} (f : m ⟶ m'), objMap (L.map f) (b m) = b m')

/-- Maps of `Γ` act on the endomorphisms of the units functorially. -/
theorem endMap_endMap {m m' m'' : SegalGamma} (f : m ⟶ m') (g : m' ⟶ m'') {c : m ⟶ m''}
    (h : f ≫ g = c) (a : ((L.obj m).homSpace (b m) (b m)).Obj) :
    objMap (endMap L b hb g) (objMap (endMap L b hb f) a) = objMap (endMap L b hb c) a := by
  subst h
  have h' : objMap (L.map f ≫ L.map g) (b m) = b m'' :=
    (congrArg (objMap (L.map g)) (hb f)).trans (hb g)
  have e : endMap L b hb (f ≫ g) = endMap L b hb f ≫ endMap L b hb g := by
    have : ∀ (φ : L.obj m ⟶ L.obj m'') (hφ : φ = L.map f ≫ L.map g)
        (hφ' : objMap φ (b m) = b m''),
        homSpaceMapOfEq φ hφ' hφ' = endMap L b hb f ≫ endMap L b hb g := by
      rintro _ rfl hφ'
      exact homSpaceMapOfEq_comp _ _ _ _ _ _ _ _
    exact this _ (L.map_comp f g) _
  exact (congrArg (fun s => objMap s a) e).symm

/-- The identity of `Γ` acts as the identity on the endomorphisms of the units. -/
theorem endMap_id {m : SegalGamma} (a : ((L.obj m).homSpace (b m) (b m)).Obj) :
    objMap (endMap L b hb (𝟙 m)) a = a := by
  have e : endMap L b hb (𝟙 m) = 𝟙 _ := by
    have : ∀ (φ : L.obj m ⟶ L.obj m) (_ : φ = 𝟙 _) (hφ' : objMap φ (b m) = b m),
        homSpaceMapOfEq φ hφ' hφ' = 𝟙 _ := by
      rintro _ rfl hφ'
      exact homSpaceMapOfEq_id _ _ _ _
    exact this _ (L.map_id m) _
  exact congrArg (fun s => objMap s a) e

include hL

/-- Endomorphisms of the units of `L⟨m⟩` with images in the same path components under the
Segal morphisms lie in the same path component. -/
theorem π₀_mk_eq_of_forall_endMap_segalMorphism (m : ℕ)
    {t t' : ((L.obj m).homSpace (b m) (b m)).Obj}
    (h : ∀ β, SSet.π₀.mk (objMap (endMap L b hb (SegalGamma.segalMorphism m β)) t) =
      SSet.π₀.mk (objMap (endMap L b hb (SegalGamma.segalMorphism m β)) t')) :
    SSet.π₀.mk t = SSet.π₀.mk t' := by
  have kL : ∀ (l : SegalGamma) M, SSet.KanComplex ((L.obj l).obj M) := fun l M =>
    (hL.1 l).1.kanComplex_obj 0 M.unop
  have := fun β : Fin m => kanComplex_homSpace_obj (kL (1 : ℕ)) (b (1 : ℕ)) (b (1 : ℕ))
    (op (zeroIndex 0))
  have hw := isWeakEquivalence_pi_lift_homSpaceMapOfEq_app
    (fun β : Fin m => L.map (SegalGamma.segalMorphism m β)) (fun β => hb _) (fun β => hb _)
    (kL m) (fun _ => kL _) (hL.2 m) (op (zeroIndex 0))
  refine hw.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine π₀_mk_eq_of_forall_pi_π fun β => ?_
  have e : ∀ r : ((L.obj m).homSpace (b m) (b m)).Obj,
      (Pi.π (fun _ : Fin m => ((L.obj (1 : ℕ)).homSpace (b (1 : ℕ)) (b (1 : ℕ))).obj
          (op (zeroIndex 0))) β).app (op ⦋0⦌) ((Pi.lift fun β : Fin m =>
        (endMap L b hb (SegalGamma.segalMorphism m β)).app (op (zeroIndex 0))).app (op ⦋0⦌) r) =
      objMap (endMap L b hb (SegalGamma.segalMorphism m β)) r := fun r =>
    congrArg (fun φ : ((L.obj m).homSpace (b m) (b m)).obj (op (zeroIndex 0)) ⟶ _ =>
      φ.app (op ⦋0⦌) r) (Pi.lift_π (fun β : Fin m =>
        (endMap L b hb (SegalGamma.segalMorphism m β)).app (op (zeroIndex 0))) β)
  exact (congrArg SSet.π₀.mk (e t)).trans ((h β).trans (congrArg SSet.π₀.mk (e t')).symm)

/-- Every family of endomorphisms of the unit of `L⟨1⟩` is, up to paths, the family of images
of an endomorphism of the unit of `L⟨m⟩` under the Segal morphisms. -/
theorem exists_forall_π₀_mk_endMap_segalMorphism_eq (m : ℕ)
    (a : Fin m → ((L.obj (1 : ℕ)).homSpace (b (1 : ℕ)) (b (1 : ℕ))).Obj) :
    ∃ t : ((L.obj m).homSpace (b m) (b m)).Obj,
      ∀ β, SSet.π₀.mk (objMap (endMap L b hb (SegalGamma.segalMorphism m β)) t) =
        SSet.π₀.mk (a β) := by
  have kL : ∀ (l : SegalGamma) M, SSet.KanComplex ((L.obj l).obj M) := fun l M =>
    (hL.1 l).1.kanComplex_obj 0 M.unop
  have hw := isWeakEquivalence_pi_lift_homSpaceMapOfEq_app
    (fun β : Fin m => L.map (SegalGamma.segalMorphism m β)) (fun β => hb _) (fun β => hb _)
    (kL m) (fun _ => kL _) (hL.2 m) (op (zeroIndex 0))
  let F : Fin m → SSet.{u} := fun _ =>
    ((L.obj (1 : ℕ)).homSpace (b (1 : ℕ)) (b (1 : ℕ))).obj (op (zeroIndex 0))
  let q : (∏ᶜ F) _⦋0⦌ := SSet.yonedaEquiv (Pi.lift fun β => (SSet.const (a β) : Δ[0] ⟶ F β))
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk q)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨t, fun β => ?_⟩
  have h' := congrArg (SSet.mapπ₀ (Pi.π F β)) hc
  rw [← SSet.mapπ₀_comp_apply, Pi.lift_π, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  refine h'.trans (congrArg SSet.π₀.mk ?_)
  refine (SSet.yonedaEquiv_comp _ (Pi.π F β)).symm.trans ?_
  rw [Pi.lift_π, SSet.yonedaEquiv_const]

/-- The endomorphisms of the units of `L⟨1⟩` that come from `L⟨0⟩` are the identity up to
paths. -/
theorem π₀_mk_endMap_unitHom (a : ((L.obj (0 : ℕ)).homSpace (b (0 : ℕ)) (b (0 : ℕ))).Obj) :
    SSet.π₀.mk (objMap (endMap L b hb (SegalGamma.unitHom (1 : ℕ))) a) =
      SSet.π₀.mk ((L.obj (1 : ℕ)).idHom (b (1 : ℕ))) := by
  have h : SSet.π₀.mk a = SSet.π₀.mk ((L.obj (0 : ℕ)).idHom (b (0 : ℕ))) :=
    π₀_mk_eq_of_forall_endMap_segalMorphism hL b hb 0 fun β => β.elim0
  have h' := congrArg
    (SSet.mapπ₀ ((endMap L b hb (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 0)))) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  exact h'.trans (congrArg SSet.π₀.mk (objMap_homSpaceMapOfEq_idHom _ _))

/-- **The product is the composite.** An endomorphism `t` of the unit of `L⟨2⟩` has as image
under the fold map a composite of its images under the two Segal morphisms. -/
theorem IsSymmetricMonoidal.isCompositeArrow_fold
    (t : ((L.obj (2 : ℕ)).homSpace (b (2 : ℕ)) (b (2 : ℕ))).Obj) :
    IsCompositeArrow (L.obj (1 : ℕ))
      (objMap (endMap L b hb (SegalGamma.segalMorphism 2 0)) t)
      (objMap (endMap L b hb (SegalGamma.segalMorphism 2 1)) t)
      (objMap (endMap L b hb SegalGamma.fold) t) := by
  let φ : ∀ {m m' : SegalGamma} (f : m ⟶ m'), ((L.obj m).homSpace (b m) (b m)).Obj →
      ((L.obj m').homSpace (b m') (b m')).Obj := fun f a => objMap (endMap L b hb f) a
  let f₀ := φ (SegalGamma.segalMorphism 2 0) t
  let f₁ := φ (SegalGamma.segalMorphism 2 1) t
  have hne : ∀ {i j : Fin 2}, i ≠ j → ∀ a,
      SSet.π₀.mk (φ (SegalGamma.segalMorphism 2 j) (φ (SegalGamma.insertion i) a)) =
        SSet.π₀.mk ((L.obj (1 : ℕ)).idHom (b (1 : ℕ))) := fun hij a => by
    have e₁ := endMap_endMap b hb _ _ (SegalGamma.insertion_comp_segalMorphism_of_ne hij) a
    have e₂ := endMap_endMap b hb (SegalGamma.zeroHom (1 : ℕ)) (SegalGamma.unitHom (1 : ℕ)) rfl a
    exact (congrArg SSet.π₀.mk (e₁.trans e₂.symm)).trans (π₀_mk_endMap_unitHom hL b hb _)
  have hself : ∀ (i : Fin 2) (a), φ (SegalGamma.segalMorphism 2 i) (φ (SegalGamma.insertion i) a)
      = a := fun i a =>
    (endMap_endMap b hb _ _ (SegalGamma.insertion_comp_segalMorphism_self i) a).trans
      (endMap_id b hb a)
  have hfold : ∀ (i : Fin 2) (a), φ SegalGamma.fold (φ (SegalGamma.insertion i) a) = a :=
    fun i a => (endMap_endMap b hb _ _ (by
      apply InducedCategory.hom_ext
      apply Pointed.Hom.ext
      funext j
      fin_cases i <;> fin_cases j <;> rfl) a).trans (endMap_id b hb a)
  obtain ⟨w, hw⟩ := exists_isCompositeArrow (hL.1 (2 : ℕ)) (φ (SegalGamma.insertion 0) f₀)
    (φ (SegalGamma.insertion 1) f₁)
  have hmap : ∀ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      IsCompositeArrow (L.obj (1 : ℕ)) (φ g (φ (SegalGamma.insertion 0) f₀))
        (φ g (φ (SegalGamma.insertion 1) f₁)) (φ g w) := fun g =>
    IsCompositeArrow.map (L.map g) (hb g) (hb g) (hb g) hw
  have hwt : SSet.π₀.mk w = SSet.π₀.mk t := by
    refine π₀_mk_eq_of_forall_endMap_segalMorphism hL b hb 2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact π₀_mk_eq_of_isCompositeArrow (hL.1 (1 : ℕ)) (hmap _)
        (isCompositeArrow_idHom_right (hL.1 (1 : ℕ)) f₀) (congrArg SSet.π₀.mk (hself 0 f₀))
        (hne Fin.zero_ne_one.symm f₁)
    · exact π₀_mk_eq_of_isCompositeArrow (hL.1 (1 : ℕ)) (hmap _)
        (isCompositeArrow_idHom_left (hL.1 (1 : ℕ)) f₁) (hne Fin.zero_ne_one f₀)
        (congrArg SSet.π₀.mk (hself 1 f₁))
  have hμ : SSet.π₀.mk (φ SegalGamma.fold w) = SSet.π₀.mk (φ SegalGamma.fold t) := by
    have h' := congrArg
      (SSet.mapπ₀ ((endMap L b hb SegalGamma.fold).app (op (zeroIndex 0)))) hwt
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  have hc := hmap SegalGamma.fold
  rw [hfold, hfold] at hc
  obtain ⟨s, h₁, h₂, h₃⟩ := hc
  exact ⟨s, h₁, h₂, h₃.trans hμ⟩

end Fold

section Transport

variable {L : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} {b : ∀ m : SegalGamma, (L.obj m).Obj}
  {hb : ∀ {m m' : SegalGamma} (f : m ⟶ m'), objMap (L.map f) (b m) = b m'}
  {W : SegalGamma → NUpleSimplicialSpace.{u} 0} {φ : ∀ {m m' : SegalGamma}, (m ⟶ m') → (W m ⟶ W m')}

/-- In spaces equal to the endomorphisms of the units, with the maps of `Γ` acting as on these,
every pair of objects over `⟨1⟩` is, up to paths, the pair of factors of one over `⟨2⟩`, and its
product is every composite of the two in a space `X` equal to `L⟨1⟩`. -/
theorem IsSymmetricMonoidal.exists_factors_and_π₀_mk_fold_eq (hL : IsSymmetricMonoidal L)
    (hW : ∀ m, W m = (L.obj m).homSpace (b m) (b m))
    (hφ : ∀ {m m' : SegalGamma} (f : m ⟶ m'), HEq (φ f) (endMap L b hb f))
    {X : NUpleSimplicialSpace.{u} 1} {x : X.Obj}
    (hX : (⟨L.obj (1 : ℕ), b (1 : ℕ)⟩ : Σ X : NUpleSimplicialSpace.{u} 1, X.Obj) = ⟨X, x⟩) :
    (∀ p q : (W (1 : ℕ)).Obj, ∃ t : (W (2 : ℕ)).Obj,
      SSet.π₀.mk (objMap (φ (SegalGamma.segalMorphism 2 0)) t) = SSet.π₀.mk p ∧
        SSet.π₀.mk (objMap (φ (SegalGamma.segalMorphism 2 1)) t) = SSet.π₀.mk q) ∧
      ∀ (t : (W (2 : ℕ)).Obj) (p q r : (W (1 : ℕ)).Obj) (p' q' r' : (X.homSpace x x).Obj),
        HEq p p' → HEq q q' → HEq r r' → IsCompositeArrow X p' q' r' →
        SSet.π₀.mk (objMap (φ (SegalGamma.segalMorphism 2 0)) t) = SSet.π₀.mk p →
        SSet.π₀.mk (objMap (φ (SegalGamma.segalMorphism 2 1)) t) = SSet.π₀.mk q →
        SSet.π₀.mk (objMap (φ SegalGamma.fold) t) = SSet.π₀.mk r := by
  obtain rfl : W = fun m => (L.obj m).homSpace (b m) (b m) := funext hW
  cases hX
  refine ⟨fun p q => ?_, fun t p q r p' q' r' hp hq hr hc h₀ h₁ => ?_⟩
  · obtain ⟨t, ht⟩ := exists_forall_π₀_mk_endMap_segalMorphism_eq hL b hb 2 (Fin.cons p fun _ => q)
    refine ⟨t, ?_, ?_⟩
    · rw [eq_of_heq (hφ (SegalGamma.segalMorphism 2 0))]
      exact ht 0
    · rw [eq_of_heq (hφ (SegalGamma.segalMorphism 2 1))]
      exact ht 1
  · obtain rfl := eq_of_heq hp
    obtain rfl := eq_of_heq hq
    obtain rfl := eq_of_heq hr
    rw [eq_of_heq (hφ _)] at h₀ h₁ ⊢
    exact π₀_mk_eq_of_isCompositeArrow (hL.1 (1 : ℕ)) (hL.isCompositeArrow_fold b hb t) hc h₀ h₁

end Transport

end HigherCat
