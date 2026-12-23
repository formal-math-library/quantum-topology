/-
Completed base changes of linear Gray monoids, and completed products over super vector spaces.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Completion.Central
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Legs

/-!
# Completed base changes

Let `V` be a linear Gray monoid over `sVect` and `t : E ⥤ sVect` a super fibre functor.  The base
change along `t` of a linear Gray monoid `X` over `E` is its relative tensor product with `V` over
`E`, completed by retracts of 1-morphisms and by splittings of monads.  For a linear Gray monoid `Y`
over `sVect` there is the completed product with `V` over `sVect`.  Both are strictly functorial in
all variables, and they are compared when `X` is mapped to `Y`.

## Main definitions

* `FurtherProofs.MultifusionClassification.extension`: completed base changes, with
  `extensionMap` and `extensionLeg`.
* `FurtherProofs.MultifusionClassification.thickening`: completed products over `sVect`, with
  `thickeningMap` and `thickeningLeg`.
* `FurtherProofs.MultifusionClassification.compareLeg`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat
open FurtherProofs.GrayCategories (completed completedInclusion completed_map_twist)

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E]

/-! ### Squares of morphisms over super fibre functors -/

section

variable {t t' : SuperFiberFunctor k E} {X X' : CentralCat.{u, u} k (Fin 1) E}
  {Y Y' Z Z' : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

/-- The identity of a super fibre functor does not change morphisms. -/
theorem comp_restrictAlong_id (c : X ⟶ restricted t.functor Y) :
    c ≫ (restrictAlong.map (𝟙 t)).app Y = c := by
  rw [restrictAlong.map_id]
  exact Category.comp_id c

private theorem comp_square {C : Type*} [Category* C] {a a' b b' b'' d d' d'' : C} {c : a ⟶ b}
    {m : b ⟶ d} {T : d ⟶ d'} {f : b ⟶ b'} {m' : b' ⟶ d'} {v : d' ⟶ d''} {v' : b' ⟶ b''}
    {m'' : b'' ⟶ d''} {s : a ⟶ a'} {c' : a' ⟶ b''} (h : m ≫ T = f ≫ m') (h' : m' ≫ v = v' ≫ m'')
    (h'' : c ≫ f ≫ v' = s ≫ c') : (c ≫ m) ≫ T ≫ v = s ≫ c' ≫ m'' := by
  rw [← Category.assoc s, ← h'']
  simp only [Category.assoc, ← h', reassoc_of% h]

/-- Squares over super fibre functors and squares over `sVect` are composed. -/
theorem square_comp_restrictHom (f : t ⟶ t') {Φ : X ⟶ X'} {c : X ⟶ restricted t.functor Y}
    {c' : X' ⟶ restricted t'.functor Y'} {Ψ : Y ⟶ Y'}
    (h : c ≫ restrictHom t.functor Ψ ≫ (restrictAlong.map f).app Y' = Φ ≫ c') {m : Y ⟶ Z}
    {m' : Y' ⟶ Z'} {Θ : Z ⟶ Z'} (h' : m ≫ Θ = Ψ ≫ m') :
    (c ≫ restrictHom t.functor m) ≫ restrictHom t.functor Θ ≫ (restrictAlong.map f).app Z' =
      Φ ≫ c' ≫ restrictHom t'.functor m' :=
  comp_square (((restrictOver t.functor).map_comp _ _).symm.trans ((congrArg _ h').trans
    ((restrictOver t.functor).map_comp _ _))) ((restrictAlong.map f).naturality m') h

end

variable [IsAlgClosed k]

/-! ### Completed base changes -/

section

variable [IsMultifusion k E]

/-- The completed base change of a linear Gray monoid over `E` along `t : E ⥤ sVect`. -/
noncomputable def extension (X : CentralCat.{u, u} k (Fin 1) E) (t : SuperFiberFunctor k E)
    (V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) : CentralCat.{u, u} k (Fin 1) (SuperVec k).1 :=
  completed.obj (along X t V)

variable {X X' X'' : CentralCat.{u, u} k (Fin 1) E} {t t' t'' : SuperFiberFunctor k E}
  {V V' V'' : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

/-- Completed base changes are functorial. -/
noncomputable def extensionMap (Φ : X ⟶ X') (f : t ⟶ t') (Ψ : V ⟶ V') :
    extension X t V ⟶ extension X' t' V' :=
  completed.map (alongMap Φ f Ψ)

theorem extensionMap_id (X : CentralCat.{u, u} k (Fin 1) E) (t : SuperFiberFunctor k E)
    (V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) : extensionMap (𝟙 X) (𝟙 t) (𝟙 V) = 𝟙 _ :=
  (congrArg completed.map (alongMap_id X t V)).trans (completed.map_id _)

theorem extensionMap_comp (Φ : X ⟶ X') (Φ' : X' ⟶ X'') (f : t ⟶ t') (f' : t' ⟶ t'') (Ψ : V ⟶ V')
    (Ψ' : V' ⟶ V'') :
    extensionMap (Φ ≫ Φ') (f ≫ f') (Ψ ≫ Ψ') = extensionMap Φ f Ψ ≫ extensionMap Φ' f' Ψ' :=
  (congrArg completed.map (alongMap_comp Φ Φ' f f' Ψ Ψ')).trans (completed.map_comp _ _)

/-- The parity of `t` and of `V` gives the parity of the completed base change. -/
theorem extensionMap_parity (X : CentralCat.{u, u} k (Fin 1) E) (t : SuperFiberFunctor k E)
    (V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    extensionMap (𝟙 X) (SuperFiberFunctor.parityAction.app t)
      ((CentralCat.twist (parity k)).app V) =
        (CentralCat.twist (parity k)).app (extension X t V) :=
  (congrArg completed.map (alongMap_parity X t V)).trans (completed_map_twist _ _)

/-- The morphism to the completed base change. -/
noncomputable def extensionLeg (X : CentralCat.{u, u} k (Fin 1) E) (t : SuperFiberFunctor k E)
    (V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    X ⟶ restricted t.functor (extension X t V) :=
  alongLeg X t V ≫ restrictHom t.functor (completedInclusion.app (along X t V))

theorem extensionLeg_naturality (Φ : X ⟶ X') (f : t ⟶ t') (Ψ : V ⟶ V') :
    extensionLeg X t V ≫ restrictHom t.functor (extensionMap Φ f Ψ) ≫
      (restrictAlong.map f).app (extension X' t' V') = Φ ≫ extensionLeg X' t' V' :=
  square_comp_restrictHom f (alongLeg_naturality Φ f Ψ)
    (completedInclusion.naturality (alongMap Φ f Ψ)).symm

end

/-! ### Completed products over super vector spaces -/

section

variable {Y Y' Y'' V V' V'' : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

/-- The completed product of two linear Gray monoids over `sVect`. -/
noncomputable def thickening (Y V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    CentralCat.{u, u} k (Fin 1) (SuperVec k).1 :=
  completed.obj (over Y V)

/-- Completed products are functorial. -/
noncomputable def thickeningMap (Φ : Y ⟶ Y') (Ψ : V ⟶ V') : thickening Y V ⟶ thickening Y' V' :=
  completed.map (overMap Φ Ψ)

theorem thickeningMap_id (Y V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    thickeningMap (𝟙 Y) (𝟙 V) = 𝟙 _ :=
  (congrArg completed.map (overMap_id Y V)).trans (completed.map_id _)

theorem thickeningMap_comp (Φ : Y ⟶ Y') (Φ' : Y' ⟶ Y'') (Ψ : V ⟶ V') (Ψ' : V' ⟶ V'') :
    thickeningMap (Φ ≫ Φ') (Ψ ≫ Ψ') = thickeningMap Φ Ψ ≫ thickeningMap Φ' Ψ' :=
  (congrArg completed.map (overMap_comp Φ Φ' Ψ Ψ')).trans (completed.map_comp _ _)

/-- The parities of the factors give the parity of the completed product. -/
theorem thickeningMap_parity (Y V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    thickeningMap ((CentralCat.twist (parity k)).app Y) ((CentralCat.twist (parity k)).app V) =
      (CentralCat.twist (parity k)).app (thickening Y V) :=
  (congrArg completed.map (overMap_parity Y V)).trans (completed_map_twist _ _)

/-- The morphism to the completed product. -/
noncomputable def thickeningLeg (Y V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    Y ⟶ thickening Y V :=
  overLeg id Y V ≫ completedInclusion.app (over Y V)

theorem thickeningLeg_naturality (Φ : Y ⟶ Y') (Ψ : V ⟶ V') :
    thickeningLeg Y V ≫ thickeningMap Φ Ψ = Φ ≫ thickeningLeg Y' V' := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (overLeg id Y V ≫ ·) (completedInclusion.naturality (overMap Φ Ψ)).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (overLeg_naturality id Φ Ψ)).trans ?_)
  exact Category.assoc _ _ _

end

/-! ### The comparison -/

section

variable [IsMultifusion k E] {t t' : SuperFiberFunctor k E} {X X' : CentralCat.{u, u} k (Fin 1) E}
  {Y Y' V V' : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

/-- The comparison of the completed base change of a linear Gray monoid over `sVect` with its
completed product. -/
noncomputable def compare (t : SuperFiberFunctor k E)
    (Y V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    extension (restricted t.functor Y) t V ⟶ thickening Y V :=
  completed.map (alongToOver t Y V)

theorem compare_naturality (f : t ⟶ t') (Φ : Y ⟶ Y') (Ψ : V ⟶ V') :
    extensionMap (restrictHom t.functor Φ ≫ (restrictAlong.map f).app Y') f Ψ ≫ compare t' Y' V' =
      compare t Y V ≫ thickeningMap Φ Ψ :=
  (completed.map_comp _ _).symm.trans ((congrArg completed.map
    (alongToOver_naturality f Φ Ψ)).trans (completed.map_comp _ _))

theorem extensionLeg_compare (t : SuperFiberFunctor k E)
    (Y V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    extensionLeg (restricted t.functor Y) t V ≫ restrictHom t.functor (compare t Y V) =
      restrictHom t.functor (thickeningLeg Y V) := by
  refine (Category.assoc _ _ _).trans ((congrArg (alongLeg _ t V ≫ ·)
    (((restrictOver t.functor).map_comp _ _).symm.trans ((congrArg _
      (completedInclusion.naturality (alongToOver t Y V)).symm).trans
        ((restrictOver t.functor).map_comp _ _)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (alongLeg_alongToOver t Y V)).trans ?_)
  exact ((restrictOver t.functor).map_comp _ _).symm

/-- The comparison of the completed base change of a linear Gray monoid over `E` with the completed
product of a linear Gray monoid over `sVect` to which it is mapped. -/
noncomputable def compareLeg (c : X ⟶ restricted t.functor Y)
    (V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) : extension X t V ⟶ thickening Y V :=
  extensionMap c (𝟙 t) (𝟙 V) ≫ compare t Y V

theorem extensionLeg_compareLeg (c : X ⟶ restricted t.functor Y)
    (V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    extensionLeg X t V ≫ restrictHom t.functor (compareLeg c V) =
      c ≫ restrictHom t.functor (thickeningLeg Y V) := by
  have h : extensionLeg X t V ≫ restrictHom t.functor (extensionMap c (𝟙 t) (𝟙 V)) =
      c ≫ extensionLeg (restricted t.functor Y) t V :=
    (congrArg (_ ≫ ·) (comp_restrictAlong_id _).symm).trans
      (extensionLeg_naturality c (𝟙 t) (𝟙 V))
  refine (congrArg (extensionLeg X t V ≫ ·) ((restrictOver t.functor).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (extensionLeg_compare t Y V))

theorem compareLeg_naturality (f : t ⟶ t') (Φ : X ⟶ X') (Ψ : Y ⟶ Y') (Θ : V ⟶ V')
    {c : X ⟶ restricted t.functor Y} {c' : X' ⟶ restricted t'.functor Y'}
    (h : c ≫ restrictHom t.functor Ψ ≫ (restrictAlong.map f).app Y' = Φ ≫ c') :
    extensionMap Φ f Θ ≫ compareLeg c' V' = compareLeg c V ≫ thickeningMap Ψ Θ := by
  refine Eq.trans ?_ ((congrArg (extensionMap c (𝟙 t) (𝟙 V) ≫ ·)
    (compare_naturality f Ψ Θ)).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  refine (extensionMap_comp _ _ _ _ _ _).symm.trans (Eq.trans ?_ (extensionMap_comp _ _ _ _ _ _))
  rw [Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp]
  exact congrArg (extensionMap · f Θ) h.symm

end

end FurtherProofs.MultifusionClassification
