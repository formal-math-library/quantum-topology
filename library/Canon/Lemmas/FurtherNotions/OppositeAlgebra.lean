import Canon.InfinityCat.AssociativeFunctor
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.ReversedMonoidal
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion
import Canon.Lemmas.LanglandsTheory.Tori.EquivalentPullbacks
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits

/-!
# The opposite of a commutative algebra

Reversing a linear order permutes its gaps.  So if the factors of a symmetric monoidal
infinity-category are taken in the opposite order, then the permutation of the factors is an
equivalence to the monoidal infinity-category that it was before, and symmetric monoidal functors
are compatible with it.

## Main results

* `FurtherNotions.exists_isEquivalenceOver_reversedMonoidal`
* `FurtherNotions.exists_isEquivalenceOver_reversedMonoidal_iff`: the symmetric monoidal functors that
  underlie an equivalence to the opposite of their target.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat FurtherTheory

namespace FurtherNotions

/-- The reversal of an order-preserving map sends the gap `d` around the gap `c` if the map itself
does so for the reversed gaps. -/
theorem rev_map_le_iff {a b : SimplexCategory} (g : a ⟶ b) (c : Fin b.len) (d : Fin a.len) :
    ((SimplexCategory.rev.map g).toOrderHom d.castSucc ≤ c.castSucc ∧
      c.succ ≤ (SimplexCategory.rev.map g).toOrderHom d.succ) ↔
    (g.toOrderHom d.rev.castSucc ≤ c.rev.castSucc ∧ c.rev.succ ≤ g.toOrderHom d.rev.succ) := by
  change ((g.toOrderHom d.castSucc.rev).rev ≤ c.castSucc ∧
    c.succ ≤ (g.toOrderHom d.succ.rev).rev) ↔ _
  rw [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_le_iff, Fin.le_rev_iff, Fin.rev_castSucc,
    Fin.rev_succ, and_comm]

/-- The permutation of the cells of a grid that reverses every direction. -/
def reverseCells {n : ℕ} (I : Fin n → SimplexCategory) :
    Fin (DeltaN.numCells I) ≃ Fin (DeltaN.numCells I) :=
  (DeltaN.cellEquiv I).permCongr (Equiv.piCongrRight fun _ => Fin.revPerm)

/-- The reversal of the cells reverses the number of a cell in every direction. -/
theorem reverseCells_apply {n : ℕ} (I : Fin n → SimplexCategory) (c : DeltaN.Cell I) :
    reverseCells I (DeltaN.cellEquiv I c) = DeltaN.cellEquiv I fun k => (c k).rev := by
  rw [reverseCells, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- The reversal of linear orders permutes the cells, naturally in the grid. -/
def cutReverse (n : ℕ) : (DeltaN.reverse.{u} n).op ⋙ DeltaN.cut n ≅ DeltaN.cut n :=
  NatIso.ofComponents (fun X =>
    { hom := fun i => some (reverseCells X.unop.shape i)
      inv := fun i => some ((reverseCells X.unop.shape).symm i)
      hom_inv_id := funext fun i => congrArg some ((reverseCells X.unop.shape).symm_apply_apply i)
      inv_hom_id := funext fun i =>
        congrArg some ((reverseCells X.unop.shape).apply_symm_apply i) })
    fun {X Y} f => funext fun i => Option.ext fun j => by
      obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv X.unop.shape).surjective i
      obtain ⟨d, rfl⟩ := (reverseCells Y.unop.shape).surjective j
      obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv Y.unop.shape).surjective d
      have key : ∀ o : Option (Fin (DeltaN.numCells Y.unop.shape)),
          (o.bind fun i => some (reverseCells Y.unop.shape i)) =
            some (reverseCells Y.unop.shape (DeltaN.cellEquiv _ d)) ↔
          o = some (DeltaN.cellEquiv _ d) := by
        rintro (_ | o) <;> simp
      refine (key ((DeltaN.cut n).map ((DeltaN.reverse n).map f.unop).op
        (DeltaN.cellEquiv X.unop.shape c))).trans ?_
      change _ ↔ (DeltaN.cut n).map f (reverseCells X.unop.shape (DeltaN.cellEquiv _ c)) = _
      rw [reverseCells_apply, reverseCells_apply]
      exact (DeltaN.cut_map_eq_some_iff ((DeltaN.reverse n).map f.unop) c d).trans
        ((forall_congr' fun k => rev_map_le_iff (f.unop k) (c k) (d k)).trans
          (DeltaN.cut_map_eq_some_iff f.unop _ _).symm)

/-- The transformation of maps to `N(Fin_*)` that permutes the cells. -/
noncomputable def cutReversal : NDelta.{u} 1 ⊗ Δ[1] ⟶ NFin.{u} :=
  InfinityCat.nerveHomotopy (cutReverse 1).hom

/-- Over a linear order with one gap the permutation is the identity. -/
theorem const_whiskerRight_cutReversal (K : SSet.{u}) :
    (SSet.const (NDelta.pt fun _ => ⦋1⦌) : K ⟶ NDelta.{u} 1) ▷ Δ[1] ≫ cutReversal =
      SSet.const ((NDelta.cut 1).app _ (NDelta.pt fun _ => ⦋1⦌)) := by
  have h₁ : (SSet.const (NDelta.pt fun _ => ⦋1⦌) : K ⟶ NDelta.{u} 1) ▷ Δ[1] =
      snd K Δ[1] ≫ lift (SSet.const (NDelta.pt fun _ => ⦋1⦌)) (𝟙 Δ[1]) :=
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  have h₂ : lift (SSet.const (NDelta.pt fun _ => ⦋1⦌)) (𝟙 Δ[1]) ≫ cutReversal.{u} =
      SSet.const ((NDelta.cut 1).app _ (NDelta.pt fun _ => ⦋1⦌)) := by
    refine SSet.yonedaEquiv.injective ?_
    refine (component_nerveHomotopy (cutReverse.{u} 1).hom _).trans ?_
    have key : (cutReverse.{u} 1).hom.app (Opposite.op (DeltaN.of fun _ => ⦋1⦌)) =
        𝟙 ((DeltaN.cut.{u} 1).obj (Opposite.op (DeltaN.of fun _ => ⦋1⦌))) :=
      funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ _)
    refine (congrArg ComposableArrows.mk₁ key).trans ?_
    exact (mk₁_id_eq (D := FinPtd.{u}) ((NDelta.cut 1).app _ (NDelta.pt fun _ => ⦋1⦌))).trans
      (SSet.yonedaEquiv_const_one _).symm
  rw [h₁, Category.assoc, h₂]
  rfl

variable {A C : SSet.{u}} {qA : A ⟶ NFin.{u}} {qC : C ⟶ NFin.{u}}

/-- The permutation of the factors is an equivalence from the opposite of a symmetric monoidal
infinity-category to itself. -/
theorem exists_reversal (hC : IsCoCartesianFibration qC) :
    ∃ (e : associativeMonoidalTotal qC ⟶ associativeMonoidalTotal qC)
      (H : associativeMonoidalTotal qC ⊗ Δ[1] ⟶ C),
      IsEquivalenceOver (reversedMonoidal (associativeMonoidal qC)) (associativeMonoidal qC) e ∧
        ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = e ≫ pullback.fst _ _ ∧
          H ≫ qC = reversedMonoidal (associativeMonoidal qC) ▷ Δ[1] ≫ cutReversal ∧
            IsInvertibleTransformation H := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨e, he, H, h₀, h₁, hH, hi⟩ := LanglandsTheory.exists_isEquivalenceOver_pullback
    (g₀ := NDelta.reverse 1 ≫ NDelta.cut 1) (g₁ := NDelta.cut 1)
    (isIsofibration_of_isCoCartesianFibration hC) cutReversal (ι₀_nerveHomotopy _)
    (ι₁_nerveHomotopy _) ((isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ => inferInstance)
  have sq := (isPullback_reversedMonoidal (associativeMonoidal qC)).paste_horiz
    (IsPullback.of_hasPullback qC (NDelta.cut 1))
  let t : associativeMonoidalTotal qC ⟶ pullback qC (NDelta.reverse 1 ≫ NDelta.cut 1) :=
    sq.isoPullback.hom
  have ht : t ≫ pullback.fst _ _ = pullback.fst _ _ := by
    rw [sq.isoPullback_hom_fst, Category.id_comp]
  have ht' : t ≫ pullback.snd _ _ = reversedMonoidal (associativeMonoidal qC) :=
    sq.isoPullback_hom_snd
  have := (hC.of_isPullback sq).1
  have := quasicategory_of_innerFibration (reversedMonoidal (associativeMonoidal qC))
  have := (hC.of_isPullback (IsPullback.of_hasPullback qC (NDelta.reverse 1 ≫ NDelta.cut 1))).1
  have := quasicategory_of_innerFibration (pullback.snd qC (NDelta.reverse 1 ≫ NDelta.cut 1))
  refine ⟨t ≫ e, t ▷ Δ[1] ≫ H, ((isEquivalence_of_isIso t).comp he.isEquivalence).isEquivalenceOver
    (hC.of_isPullback sq) (hC.of_isPullback (IsPullback.of_hasPullback _ _)) ?_, ?_, ?_, ?_,
    hi.restrict t⟩
  · rw [Category.assoc]
    exact (congrArg (t ≫ ·) he.1).trans ht'
  · rw [ι₀_comp_assoc, h₀]
    exact ht
  · rw [ι₁_comp_assoc, h₁, Category.assoc]
  · rw [Category.assoc, hH, ← comp_whiskerRight_assoc, ht']

/-- The permutation of a single factor is the identity. -/
theorem areNaturallyEquivalentOver_reversal (hC : IsCoCartesianFibration qC)
    {e : associativeMonoidalTotal qC ⟶ associativeMonoidalTotal qC}
    {H : associativeMonoidalTotal qC ⊗ Δ[1] ⟶ C}
    (he : e ≫ associativeMonoidal qC = reversedMonoidal (associativeMonoidal qC))
    (h₀ : ι₀ ≫ H = pullback.fst _ _) (h₁ : ι₁ ≫ H = e ≫ pullback.fst _ _)
    (hH : H ≫ qC = reversedMonoidal (associativeMonoidal qC) ▷ Δ[1] ≫ cutReversal)
    (hi : IsInvertibleTransformation H) :
    AreNaturallyEquivalentOver (associativeMonoidal qC)
      (fibre (associativeMonoidal qC) (NDelta.pt fun _ => ⦋1⦌)).ι
      ((fibre (associativeMonoidal qC) (NDelta.pt fun _ => ⦋1⦌)).ι ≫ e) := by
  have := hC.1
  have hrev : (NDelta.reverse.{u} 1).app _ (NDelta.pt fun _ => ⦋1⦌) = NDelta.pt fun _ => ⦋1⦌ :=
    ComposableArrows.ext₀ rfl
  have hι := fibre_ι_comp (associativeMonoidal qC) (NDelta.pt fun _ => ⦋1⦌)
  refine areNaturallyEquivalentOver_of_isPullback (IsPullback.of_hasPullback qC (NDelta.cut 1)) hC
    ?_ (areNaturallyEquivalentOver_of_transformation
      ((fibre (associativeMonoidal qC) (NDelta.pt fun _ => ⦋1⦌)).ι ▷ Δ[1] ≫ H) ?_ ?_ ?_
      (hi.restrict _))
  · change _ ≫ associativeMonoidal qC = (_ ≫ e) ≫ associativeMonoidal qC
    rw [Category.assoc, he, reversedMonoidal, reassoc_of% hι, hι, SSet.const_comp, hrev]
  · rw [ι₀_comp_assoc, h₀]
  · rw [ι₁_comp_assoc, h₁, Category.assoc]
  · rw [Category.assoc, hH, ← comp_whiskerRight_assoc, reversedMonoidal, reassoc_of% hι,
      SSet.const_comp, hrev, const_whiskerRight_cutReversal, Category.assoc, pullback.condition]
    change _ = _ ≫ _ ≫ associativeMonoidal qC ≫ _
    rw [reassoc_of% hι, SSet.const_comp, SSet.comp_const]

/-- **The opposite of a commutative algebra is the algebra itself.**  If `f : A ⟶ C` is a symmetric
monoidal functor, then `A` and `C` with the factors in the opposite order are equivalent to `A` and
`C` by functors that are the identity on the underlying infinity-categories, and `f` corresponds to
itself. -/
theorem exists_isEquivalenceOver_reversedMonoidal (hA : IsCoCartesianFibration qA)
    (hC : IsCoCartesianFibration qC) {f : A ⟶ C} (hf : f ≫ qC = qA) :
    ∃ (eA : associativeMonoidalTotal qA ⟶ associativeMonoidalTotal qA)
      (eC : associativeMonoidalTotal qC ⟶ associativeMonoidalTotal qC),
      IsEquivalenceOver (reversedMonoidal (associativeMonoidal qA)) (associativeMonoidal qA) eA ∧
        IsEquivalenceOver (reversedMonoidal (associativeMonoidal qC)) (associativeMonoidal qC) eC ∧
          AreNaturallyEquivalentOver (associativeMonoidal qA)
              (fibre (associativeMonoidal qA) (NDelta.pt fun _ => ⦋1⦌)).ι
              ((fibre (associativeMonoidal qA) (NDelta.pt fun _ => ⦋1⦌)).ι ≫ eA) ∧
            AreNaturallyEquivalentOver (associativeMonoidal qC)
                (fibre (associativeMonoidal qC) (NDelta.pt fun _ => ⦋1⦌)).ι
                ((fibre (associativeMonoidal qC) (NDelta.pt fun _ => ⦋1⦌)).ι ≫ eC) ∧
              AreNaturallyEquivalentOver (associativeMonoidal qC) (eA ≫ associativeFunctor f hf)
                (associativeFunctor f hf ≫ eC) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := hA.1
  have := hC.1
  have := quasicategory_of_innerFibration qA
  have := quasicategory_of_innerFibration qC
  obtain ⟨eA, H, he, h₀, h₁, hH, hi⟩ := exists_reversal hA
  obtain ⟨eC, H', he', h₀', h₁', hH', hi'⟩ := exists_reversal hC
  have hfst : associativeFunctor f hf ≫ pullback.fst qC (NDelta.cut 1) =
      pullback.fst qA (NDelta.cut 1) ≫ f := pullback.lift_fst _ _ _
  have hsnd : associativeFunctor f hf ≫ associativeMonoidal qC = associativeMonoidal qA :=
    pullback.lift_snd _ _ _
  have hco {G : associativeMonoidalTotal qA ⊗ Δ[1] ⟶ C} (hG : IsInvertibleTransformation G) (k) :
      IsCoCartesianEdge qC (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)) :=
    isCoCartesianEdge_of_isInvertibleEdge hC.1 _ ((isInvertibleEdge_iff_edge _).1 (hG k))
  refine ⟨eA, eC, he, he', areNaturallyEquivalentOver_reversal hA he.1 h₀ h₁ hH hi,
    areNaturallyEquivalentOver_reversal hC he'.1 h₀' h₁' hH' hi',
    areNaturallyEquivalentOver_of_isPullback (IsPullback.of_hasPullback qC (NDelta.cut 1)) hC
      ?_ ?_⟩
  · change (eA ≫ _) ≫ associativeMonoidal qC = (_ ≫ eC) ≫ associativeMonoidal qC
    rw [Category.assoc, hsnd, he.1, Category.assoc, he'.1, reversedMonoidal, reversedMonoidal,
      reassoc_of% hsnd]
  · have key := hC.areNaturallyEquivalentOver_ends (H ≫ f) (associativeFunctor f hf ▷ Δ[1] ≫ H')
      (by rw [Category.assoc, hf, hH, Category.assoc, hH', ← comp_whiskerRight_assoc,
        reversedMonoidal, reversedMonoidal, reassoc_of% hsnd])
      (hco (hi.image f)) (hco (hi'.restrict _)) (by
        rw [reassoc_of% h₀, ι₀_comp_assoc, h₀', hfst]
        exact CatTransfer.areNaturallyEquivalentOver_rfl _)
    rw [reassoc_of% h₁, ι₁_comp_assoc, h₁'] at key
    rwa [Category.assoc, hfst, Category.assoc]

/-- **The equivalences to the opposite of a commutative algebra.**  A symmetric monoidal functor
`e : D ⟶ C` is an equivalence if and only if there is an equivalence of monoidal infinity-categories
from `D` to `C` with the factors in the opposite order that is `e` on objects. -/
theorem exists_isEquivalenceOver_reversedMonoidal_iff {D : SSet.{u}} {qD : D ⟶ NFin.{u}}
    (hC : IsSymmetricMonoidal qC) (hD : IsSymmetricMonoidal qD) {e : D ⟶ C}
    (he : IsSymMonFunctor qD qC e) :
    (∃ r : associativeMonoidalTotal qD ⟶ associativeMonoidalTotal qC,
      IsEquivalenceOver (associativeMonoidal qD) (reversedMonoidal (associativeMonoidal qC)) r ∧
        AreNaturallyEquivalentOver (associativeMonoidal qC)
          ((deltaUnderlying 1 (associativeMonoidal qD)).ι ≫ r)
          ((deltaUnderlying 1 (associativeMonoidal qD)).ι ≫ associativeFunctor e he.1)) ↔
      InfinityCat.IsEquivalence e := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hC' : IsCoCartesianFibration (associativeMonoidal qC) :=
    hC.isCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
  have hD' : IsCoCartesianFibration (associativeMonoidal qD) :=
    hD.isCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
  have := hC.isCoCartesianFibration.1
  have := hD.isCoCartesianFibration.1
  have := hC'.1
  have := hD'.1
  have := quasicategory_of_innerFibration (associativeMonoidal qC)
  have := quasicategory_of_innerFibration (associativeMonoidal qD)
  have hfst : associativeFunctor e he.1 ≫ pullback.fst qC (NDelta.cut 1) =
      pullback.fst qD (NDelta.cut 1) ≫ e := pullback.lift_fst _ _ _
  have hsnd : associativeFunctor e he.1 ≫ associativeMonoidal qC = associativeMonoidal qD :=
    pullback.lift_snd _ _ _
  obtain ⟨s, H, hs, h₀, h₁, hH, hi⟩ := exists_reversal hC.isCoCartesianFibration
  have hs' := areNaturallyEquivalentOver_reversal hC.isCoCartesianFibration hs.1 h₀ h₁ hH hi
  constructor
  · rintro ⟨r, hr, h⟩
    have hrs : (r ≫ s) ≫ associativeMonoidal qC = associativeMonoidal qD := by
      rw [Category.assoc, hs.1, hr.1]
    have hrC : ((deltaUnderlying 1 (associativeMonoidal qD)).ι ≫ r) ≫ associativeMonoidal qC =
        SSet.const (NDelta.corolla 1) := by
      have h' : r ≫ associativeMonoidal qC = associativeMonoidal qD ≫ NDelta.reverse 1 := by
        rw [← hr.1, reversedMonoidal, Category.assoc, Category.assoc, NDelta.reverse_reverse,
          Category.comp_id]
      have hι := fibre_ι_comp (associativeMonoidal qD) (NDelta.corolla 1)
      rw [Category.assoc, h', reassoc_of% hι, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    let R : (deltaUnderlying 1 (associativeMonoidal qD) : SSet.{u}) ⟶
      deltaUnderlying 1 (associativeMonoidal qC) := Subcomplex.lift _ (range_le_fibre _ _ _ hrC)
    have hR : R ≫ (deltaUnderlying 1 (associativeMonoidal qC)).ι = _ := Subcomplex.lift_ι _ _
    have key : AreNaturallyEquivalent (fibreMap (r ≫ s) hrs (NDelta.corolla 1))
        (fibreMap (associativeFunctor e he.1) hsnd (NDelta.corolla 1)) := by
      refine SatakeTheory.areNaturallyEquivalent_of_fibre ?_
      rw [Straightening.fibreMap_ι, Straightening.fibreMap_ι, ← Category.assoc, ← hR,
        Category.assoc]
      exact CatTransfer.areNaturallyEquivalentOver_trans hC'
        (CatTransfer.areNaturallyEquivalentOver_symm hC'
          (CatTransfer.areNaturallyEquivalentOver_comp_left R hs')) (hR.symm ▸ h)
    have hE := ((((hr.isEquivalence).comp hs.isEquivalence).isEquivalenceOver hD' hC'
      hrs).isEquivalence_fibreMap (NDelta.corolla 1)).of_areNaturallyEquivalent key
    have := isIso_associativeUnderlying qC
    have := isIso_associativeUnderlying qD
    have hu : fibreMap (associativeFunctor e he.1) hsnd (NDelta.corolla 1) ≫
        associativeUnderlying qC = associativeUnderlying qD ≫ fibreMap e he.1 (NFin.pt 1) := by
      refine (cancel_mono (underlying qC).ι).1 ?_
      simp only [associativeUnderlying, fibreMap, Category.assoc, Subcomplex.lift_ι,
        Subcomplex.lift_ι_assoc, hfst]
    refine he.isEquivalence_of_underlying hD hC ?_
    rw [← IsIso.inv_hom_id_assoc (associativeUnderlying qD) (fibreMap e _ _), ← hu]
    exact (isEquivalence_of_isIso _).comp (hE.comp (isEquivalence_of_isIso _))
  · intro h
    refine ⟨associativeFunctor e he.1 ≫ s, IsEquivalence.isEquivalenceOver (IsEquivalence.comp
      ((h.isEquivalenceOver hD.isCoCartesianFibration hC.isCoCartesianFibration
        he.1).isEquivalence_baseChange (IsPullback.of_hasPullback _ _)
          (IsPullback.of_hasPullback _ _) hfst hsnd) hs.isEquivalence) hD'
            (hC'.of_isPullback (isPullback_reversedMonoidal _)) ?_, ?_⟩
    · rw [reversedMonoidal, Category.assoc, reassoc_of% hs.1, reversedMonoidal, Category.assoc,
        NDelta.reverse_reverse, Category.comp_id, hsnd]
    · have hι := Straightening.fibreMap_ι (associativeFunctor e he.1) hsnd (NDelta.corolla 1)
      rw [← reassoc_of% hι, ← hι]
      exact CatTransfer.areNaturallyEquivalentOver_symm hC'
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ hs')

end FurtherNotions
