/-
The self-braiding of the generator in the double delooping of multiplication of integers.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.BicharacterComparisons
import Canon.Lemmas.FurtherNotions.CircleModels.AdditiveComparisons

/-!
# The self-braiding in the double delooping of multiplication

Two grids with the same rows in the other order compute the braiding of the double loops in the
double delooping of a bicharacter from the comparison with composition.  For multiplication of
integers the grids with a generator at two opposite corners give the generator the self-braiding
`1`, whatever this comparison is: it cancels, up to the arrow that exchanges the corners.

* `HigherFusion.BicharacterLoops.Reading.Section.label_braiding`: the braiding from two grids.
* `HigherFusion.BicharacterLoops.label_braiding_one_one`: the self-braiding of the generator.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace FurtherNotions.CircleModels
open CobordismProgram.HalfDualizableTarget (classHoFunctor classHoFunctor_obj_bijective)
open SimplexCategory (δ σ)

noncomputable section

namespace HigherFusion

/-- Reading a classification diagram back in the category is the identity. -/
theorem classHoFunctor_comp_isoNerveHoInv (C : Type u) [Category.{u} C] :
    classHoFunctor C ⋙ isoNerveHoInv C = 𝟭 C := by
  have key : (classHoFunctor C ⋙ isoNerveHoInv C) ⋙ classHoFunctor C =
      𝟭 C ⋙ classHoFunctor C := by
    rw [Functor.assoc, isoNerveHoInv_comp_classHoFunctor, Functor.comp_id, Functor.id_comp]
  refine CategoryTheory.Functor.ext (fun a => (classHoFunctor_obj_bijective C).1
    (classHoFunctor_obj_isoNerveHoObj C ((classHoFunctor C).obj a))) fun a b f =>
      (classHoFunctor C).map_injective ?_
  simpa [eqToHom_map] using Functor.congr_hom key f

section Lift

variable {C : Type u} [Category.{u} C] {Z : NUpleSimplicialSpace.{u} 1}
  (f : Z ⟶ ofSimplicial.obj (isoNerve C)) [IsIso f]

/-- The section of reading along an isomorphism with a classification diagram. -/
def readSection : C ⥤ hoCat Z :=
  classHoFunctor C ⋙ hoCat.map (inv f)

theorem readSection_comp : readSection f ⋙ hoCat.map f ⋙ isoNerveHoInv C = 𝟭 C := by
  rw [readSection, Functor.assoc, ← Functor.assoc (hoCat.map (inv f)), ← hoCat.map_comp,
    IsIso.inv_hom_id, hoCat.map_id, Functor.id_comp, classHoFunctor_comp_isoNerveHoInv]

theorem readSection_obj (T : hoCat Z) :
    (readSection f).obj ((hoCat.map f ⋙ isoNerveHoInv C).obj T) = T := by
  change (hoCat.map (inv f)).obj
    ((classHoFunctor C).obj (isoNerveHoObj C ((hoCat.map f).obj T))) = T
  rw [classHoFunctor_obj_isoNerveHoObj, ← Functor.comp_obj, ← hoCat.map_comp, IsIso.hom_inv_id,
    hoCat.map_id]
  rfl

end Lift

namespace BicharacterLoops

open HigherCat.Bicharacter

section Rows

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {c b : A →+ A →+ B} {n : ℕ}
  {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}

/-- A reading that determines the chains and the grids. -/
structure Reading.Section (R : Reading X x c b) where
  /-- The chain with a given configuration. -/
  chain : ∀ a, Grid c ⦋1⦌ a ⥤ hoCat (endChainSpace (X.homSpace x x) (X.idHom x) a)
  chain_comp : ∀ a, chain a ⋙ R.chain a = 𝟭 _
  chain_obj : ∀ {a} T, (chain a).obj ((R.chain a).obj T) = T
  grid_bijective : ∀ a a', Function.Bijective (R.grid a a').obj

namespace Reading.Section

variable {R : Reading X x c b} (K : R.Section)

/-- The label of a comparison with composition at the chain with a given configuration. -/
def label (C : EndComparisons (X.homSpace x x) (X.idHom x) (Labelled b)) (s : Grid c ⦋1⦌ ⦋2⦌) : B :=
  Labelled.label (C.tensorIso.hom.app ((K.chain ⦋2⦌).obj s))

variable (C : EndComparisons (X.homSpace x x) (X.idHom x) (Labelled b))

/-- The label of a comparison with composition at a chain. -/
theorem label_chain (S : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋2⦌)) :
    K.label C ((R.chain ⦋2⦌).obj S) = Labelled.label (C.tensorIso.app S).hom :=
  congrArg (fun U => Labelled.label (C.tensorIso.app U).hom) (K.chain_obj S)

/-- The label of a comparison with composition at a column of a grid. -/
theorem label_column (q : ⦋1⦌ ⟶ ⦋2⦌) (S : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)) :
    Labelled.label (C.tensorIso.app ((hoCat.map (gridColumn X x q)).obj S)).hom =
      K.label C ((gridRestrict q (𝟙 ⦋2⦌)).obj ((R.grid ⦋2⦌ ⦋2⦌).obj S)) :=
  (K.label_chain C _).symm.trans (congrArg (K.label C) (Functor.congr_obj (R.column_eq q) S))

/-- A comparison with composition has the same label at all composites with an identity. -/
theorem exists_label_eq : ∃ w, ∀ (i : Fin 2) (s : Grid c ⦋1⦌ ⦋1⦌),
    K.label C ((gridRestrict (𝟙 ⦋1⦌) (σ i)).obj s) = w := by
  have := (subsingleton_grid (c := c) (a := ⦋1⦌) (b := ⦋0⦌) (Or.inr rfl)).1
  have : Subsingleton (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋0⦌)) :=
    ⟨fun S T => by rw [← K.chain_obj S, ← K.chain_obj T, Subsingleton.elim ((R.chain ⦋0⦌).obj S)]⟩
  obtain ⟨w, hw⟩ := exists_label_tensorIso_eq C
  refine ⟨w, fun i s => ?_⟩
  have e : (gridRestrict (𝟙 ⦋1⦌) (σ i)).obj s = (R.chain ⦋2⦌).obj
      ((hoCat.map (endChainsMap (X.idHom x) (σ i))).obj ((K.chain ⦋1⦌).obj s)) := by
    rw [← Functor.comp_obj _ (R.chain ⦋2⦌), R.chain_map]
    exact congrArg (gridRestrict (𝟙 ⦋1⦌) (σ i)).obj (Functor.congr_obj (K.chain_comp ⦋1⦌) s).symm
  rw [e, label_chain]
  exact hw i _

/-- **The braiding from two grids.**  If two grids have the same rows in the other order, the first
one has a row `(1, p)` after a row `(q, 1)` and the comparison with composition has the same labels
at their columns, then the braiding of `p` and `q` is the difference of its labels at their
composite columns. -/
theorem label_braiding [BraidedCategory (Labelled b)] (C : LoopComparisons X x (Labelled b))
    (hr : C.realize = R.realize) {s s' : Grid c ⦋2⦌ ⦋2⦌}
    (hs : ∀ i : Fin 3, (gridRestrict (𝟙 ⦋2⦌) (δ i)).obj s =
      (gridRestrict (𝟙 ⦋2⦌) (δ i.rev)).obj s')
    (hp : (s.obj.g 0 1).x 1 2 = 0) (hq : (s.obj.g 1 2).x 0 1 = 0)
    (h₂ : K.label C.toEndComparisons ((gridRestrict (δ (2 : Fin 3)) (𝟙 ⦋2⦌)).obj s) =
      K.label C.toEndComparisons ((gridRestrict (δ (2 : Fin 3)) (𝟙 ⦋2⦌)).obj s'))
    (h₀ : K.label C.toEndComparisons ((gridRestrict (δ (0 : Fin 3)) (𝟙 ⦋2⦌)).obj s) =
      K.label C.toEndComparisons ((gridRestrict (δ (0 : Fin 3)) (𝟙 ⦋2⦌)).obj s')) :
    ∃ P Q : Labelled b, P.deg = (s.obj.g 0 2).x 1 2 ∧ Q.deg = (s.obj.g 0 2).x 0 1 ∧
      Labelled.label (β_ P Q).hom =
        K.label C.toEndComparisons ((gridRestrict (δ (1 : Fin 3)) (𝟙 ⦋2⦌)).obj s) -
          K.label C.toEndComparisons ((gridRestrict (δ (1 : Fin 3)) (𝟙 ⦋2⦌)).obj s') := by
  obtain ⟨T, rfl⟩ := (K.grid_bijective ⦋2⦌ ⦋2⦌).2 s
  obtain ⟨T', rfl⟩ := (K.grid_bijective ⦋2⦌ ⦋2⦌).2 s'
  have hrow (i : Fin 3) (S : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)) :
      (R.grid ⦋2⦌ ⦋1⦌).obj ((gridRow i).obj S) =
        (gridRestrict (𝟙 ⦋2⦌) (δ i)).obj ((R.grid ⦋2⦌ ⦋2⦌).obj S) :=
    Functor.congr_obj (R.grid_map (𝟙 ⦋2⦌) (δ i)) S
  have e (i : Fin 3) : (gridRow i).obj T = (gridRow i.rev).obj T' :=
    (K.grid_bijective _ _).1 (by rw [hrow, hrow, hs])
  have hdeg (q : ⦋1⦌ ⟶ ⦋2⦌) (i : Fin 3) : ((C.rowValue q).obj ((gridRow i).obj T)).deg =
      (((R.grid ⦋2⦌ ⦋2⦌).obj T).obj.g (q.toOrderHom 0) (q.toOrderHom 1)).x
        ((δ i).toOrderHom 0) ((δ i).toOrderHom 1) := by
    rw [EndComparisons.rowValue, hr, R.deg_cell, hrow]
    rfl
  have hlabel (q : ⦋1⦌ ⟶ ⦋2⦌) :
      Labelled.label (C.exchange q (eqToIso (e 0)) (eqToIso (e 2)) (eqToIso (e 1))).hom =
        K.label C.toEndComparisons
            ((gridRestrict q (𝟙 ⦋2⦌)).obj ((R.grid ⦋2⦌ ⦋2⦌).obj T)) -
          K.label C.toEndComparisons
            ((gridRestrict q (𝟙 ⦋2⦌)).obj ((R.grid ⦋2⦌ ⦋2⦌).obj T')) := by
    rw [label_exchange, K.label_column, K.label_column]
    simp [eqToHom_map]
  have h := exchange_eq_braiding C _ _ _ ((hdeg _ _).trans hp) ((hdeg _ _).trans hq)
    ((hlabel _).trans (sub_eq_zero.2 h₂)) ((hlabel _).trans (sub_eq_zero.2 h₀))
  exact ⟨_, _, hdeg (δ 1) 0, hdeg (δ 1) 2,
    (congrArg (fun t => Labelled.label t.hom) h).symm.trans (hlabel _)⟩

end Reading.Section

/-- The configurations of the double delooping determine its chains and grids. -/
def readingSection (c b : A →+ A →+ B) : (reading c b).Section where
  chain a := have := isIso_chainFst (c := c) a; readSection (chainFst a)
  chain_comp a := have := isIso_chainFst (c := c) a; readSection_comp (chainFst a)
  chain_obj {a} T := have := isIso_chainFst (c := c) a; readSection_obj (chainFst a) T
  grid_bijective a a' := have := isIso_gridFst (c := c) a a'
    ⟨Function.LeftInverse.injective (readSection_obj (gridFst a a')), exists_gridConfig_eq a a'⟩

end Rows

/-- The grid with a generator at the places `(0, i)` and `(1, i')`. -/
def cornerGrid (i i' : Fin 2) : Grid intMul ⦋2⦌ ⦋2⦌ :=
  ⟨stepGrid i i', Config.φ_self _⟩

/-- The grids with a generator at opposite corners have the same rows in the other order. -/
theorem row_cornerGrid (i : Fin 3) :
    (gridRestrict (𝟙 ⦋2⦌) (δ i)).obj (cornerGrid 0 1) =
      (gridRestrict (𝟙 ⦋2⦌) (δ i.rev)).obj (cornerGrid 1 0) := by
  refine ObjectProperty.FullSubcategory.ext (restrict_eq_of_root (0 : Fin 3) ?_ ?_) <;>
    revert i <;> decide +kernel

/-- Their columns compose a generator with an identity. -/
theorem column_cornerGrid (i : Fin 2) :
    (gridRestrict (δ (2 : Fin 3)) (𝟙 ⦋2⦌)).obj (cornerGrid i (1 - i)) =
        (gridRestrict (𝟙 ⦋1⦌) (σ (1 - i))).obj (cellGrid 1) ∧
      (gridRestrict (δ (0 : Fin 3)) (𝟙 ⦋2⦌)).obj (cornerGrid i (1 - i)) =
        (gridRestrict (𝟙 ⦋1⦌) (σ i)).obj (cellGrid 1) := by
  refine ⟨?_, ?_⟩ <;>
    refine ObjectProperty.FullSubcategory.ext (restrict_eq_of_root (0 : Fin 2) ?_ ?_) <;>
    revert i <;> decide +kernel

/-- The arrow that exchanges the corners after composition along the identity. -/
def exchangeArrow :
    (gridRestrict (δ (1 : Fin 3)) (𝟙 ⦋2⦌)).obj (cornerGrid 0 1) ⟶
      (gridRestrict (δ (1 : Fin 3)) (𝟙 ⦋2⦌)).obj (cornerGrid 1 0) :=
  ObjectProperty.homMk exchangeHom

section

variable {b : ℤ →+ ℤ →+ ℤ} {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} {x : X.Obj}
  {R : Reading X x intMul b} (K : R.Section)

/-- A comparison with composition differs by one at the two orders of the corners. -/
theorem Reading.Section.label_exchange
    (C : EndComparisons (X.homSpace x x) (X.idHom x) (Labelled b)) (hr : C.realize = R.realize) :
    K.label C ((gridRestrict (δ (1 : Fin 3)) (𝟙 ⦋2⦌)).obj (cornerGrid 1 0)) =
      K.label C ((gridRestrict (δ (1 : Fin 3)) (𝟙 ⦋2⦌)).obj (cornerGrid 0 1)) - 1 := by
  have e (f : ⦋1⦌ ⟶ ⦋2⦌) : Labelled.label ((edgeFunctor (X.homSpace x x) (X.idHom x) C.realize
      f).map ((K.chain ⦋2⦌).map exchangeArrow)) =
        exchangeHom.1 0 1 (f.toOrderHom 0) (f.toOrderHom 1) := by
    have h : K.chain ⦋2⦌ ⋙ edgeFunctor (X.homSpace x x) (X.idHom x) C.realize f =
        gridRestrict (𝟙 ⦋1⦌) f ⋙ toLabelled intMul b := by
      rw [hr, R.edge_eq, ← Functor.assoc, K.chain_comp, Functor.id_comp]
    exact (label_map_congr h exchangeArrow).trans rfl
  have n := congrArg Labelled.label (C.tensorIso.hom.naturality ((K.chain ⦋2⦌).map exchangeArrow))
  simp only [Labelled.label_comp, Functor.comp_map, Functor.prod'_map, tensor_map,
    Labelled.label_tensorHom, e] at n
  have h₁ : exchangeHom.1 0 1 ((δ (0 : Fin 3)).toOrderHom 0) ((δ (0 : Fin 3)).toOrderHom 1) = 0 :=
    exchangeHom_step 1 0 1 0 1
  have h₂ : exchangeHom.1 0 1 ((δ (2 : Fin 3)).toOrderHom 0) ((δ (2 : Fin 3)).toOrderHom 1) = 0 :=
    exchangeHom_step 0 0 1 0 1
  have h₃ : exchangeHom.1 0 1 ((δ (1 : Fin 3)).toOrderHom 0) ((δ (1 : Fin 3)).toOrderHom 1) = -1 :=
    exchangeHom_long
  unfold label
  omega

include K in
/-- Where double loops are read in the configurations of multiplication, the generator has
self-braiding `1`. -/
theorem Reading.Section.label_braiding_one_one [BraidedCategory (Labelled b)]
    (C : LoopComparisons X x (Labelled b)) (hr : C.realize = R.realize) :
    ∃ P Q : Labelled b, P.deg = 1 ∧ Q.deg = 1 ∧ Labelled.label (β_ P Q).hom = 1 := by
  obtain ⟨w, hw⟩ := K.exists_label_eq C.toEndComparisons
  have h₀ := column_cornerGrid 0
  have h₁ := column_cornerGrid 1
  obtain ⟨P, Q, hP, hQ, h⟩ := K.label_braiding C hr row_cornerGrid (by decide +kernel)
    (by decide +kernel)
    ((congrArg _ h₀.1).trans ((hw _ _).trans ((congrArg _ h₁.1).trans (hw _ _)).symm))
    ((congrArg _ h₀.2).trans ((hw _ _).trans ((congrArg _ h₁.2).trans (hw _ _)).symm))
  refine ⟨P, Q, hP.trans (by decide +kernel), hQ.trans (by decide +kernel), h.trans ?_⟩
  rw [K.label_exchange _ hr]
  omega

end

/-- **The self-braiding of the generator.**  In every braided category of labelled objects that is
the category of double loops in the double delooping of multiplication, read by degree, the
generator has self-braiding `1`. -/
theorem label_braiding_one_one {b : ℤ →+ ℤ →+ ℤ} [BraidedCategory (Labelled b)]
    (C : LoopComparisons (space intMul) (point intMul) (Labelled b))
    (hr : C.realize = realizeLoops b) :
    ∃ P Q : Labelled b, P.deg = 1 ∧ Q.deg = 1 ∧ Labelled.label (β_ P Q).hom = 1 :=
  (readingSection intMul b).label_braiding_one_one C hr

end BicharacterLoops

end HigherFusion
