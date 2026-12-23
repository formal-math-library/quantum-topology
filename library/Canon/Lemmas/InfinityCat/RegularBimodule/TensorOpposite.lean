import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Invariance
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap
import Canon.Lemmas.InfinityCat.RegularBimodule.Halves
import Canon.Lemmas.SatakeTheory.Existence.PointwiseTensor.TwoCopies

/-!
# An algebra as a left module over its tensor product with the opposite algebra

Let `A` be an algebra over the associative ∞-operad in a symmetric monoidal infinity-category.  The
opposite algebra `A^op` is its pullback along the reversal of the operad.  Two algebras `A` and `B`
over an ∞-operad `O` give the algebra `(x, y) ↦ A x ⊗ B y` over `O × O`, and its restriction along
the diagonal is the algebra `A ⊗ B` over `O`.  The regular bimodule of `A` is a left module over
`A ⊗ A^op`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 5.1.

## Main definitions and results

* `InfinityCat.PointwiseTensor.exterior`: the algebra over `O × O`.
* `InfinityCat.IsRegularBimodule.exists_over_tensor_opposite`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory

noncomputable section

namespace InfinityCat

section Point

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- A symmetric monoidal infinity-category as a family over the point. -/
abbrev overPoint : V ⟶ Δ[0] ⊗ NFin.{u} :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) q

/-- The family over the point is the base change along the projection. -/
theorem isPullback_overPoint : IsPullback (𝟙 V) (overPoint q) q (snd Δ[0] NFin.{u}) :=
  have : IsIso (snd (Δ[0] : SSet.{u}) NFin.{u}) :=
    ⟨overPoint (𝟙 _), CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp), lift_snd _ _⟩
  IsPullback.of_horiz_isIso ⟨by simp⟩

/-- The family over the point has the infinity-category as its base change. -/
theorem isPullback_of_overPoint : IsPullback (𝟙 V) q (overPoint q) (overPoint (𝟙 NFin.{u})) :=
  have : IsIso (overPoint (𝟙 NFin.{u})) :=
    ⟨snd _ _, lift_snd _ _, CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)⟩
  IsPullback.of_horiz_isIso ⟨CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)⟩

/-- The family over the point has the same coCartesian edges. -/
theorem isCoCartesianEdge_overPoint_iff {e : V _⦋1⦌} :
    IsCoCartesianEdge (overPoint q) e ↔ IsCoCartesianEdge q e :=
  ⟨fun h => IsCoCartesianEdge.of_isPullback (isPullback_of_overPoint q) h,
    fun h => IsCoCartesianEdge.of_isPullback (isPullback_overPoint q) h⟩

/-- A symmetric monoidal infinity-category is a family over the point. -/
theorem isCoCartesianFamily_overPoint [hq : IsSymmetricMonoidal q] :
    IsCoCartesianFamily (overPoint q) := by
  refine ⟨hq.isCoCartesianFibration.of_isPullback (isPullback_overPoint q), fun s => ?_⟩
  obtain rfl : s = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  exact (isSymmetricMonoidal_of_isPullback_iff (isPullback_fibre_slice _ _)
    (isPullback_of_overPoint q)).2 hq

variable {q}

/-- Natural equivalence over the point. -/
theorem areNaturallyEquivalentOver_of_overPoint [hq : IsSymmetricMonoidal q] {K : SSet.{u}}
    {f g : K ⟶ V} (h : AreNaturallyEquivalentOver (overPoint q) f g) :
    AreNaturallyEquivalentOver q f g := by
  have := h.innerFibration
  have := hq.isCoCartesianFibration.1
  obtain ⟨H, h₀, h₁, hH, hi⟩ := h.exists_invertibleTransformation
  exact areNaturallyEquivalentOver_of_transformation H h₀ h₁
    (by simpa using congrArg (· ≫ snd _ _) hH) hi

end Point

variable {V O : SSet.{u}} {q : V ⟶ NFin.{u}} {p : O ⟶ NFin.{u}} {A B : O ⟶ V}

namespace PointwiseTensor

variable (T : PointwiseTensor (overPoint q))

/-- The algebra `(x, y) ↦ A x ⊗ B y` over `O × O`, for algebras `A` and `B` over `O`. -/
def exterior (hA : IsOperadMap p q A) (hB : IsOperadMap p q B) : Limits.pullback p p ⟶ V :=
  pullback.lift (pullback.fst p p ≫ A) (pullback.snd p p ≫ B)
    (by simp [hA.1, hB.1, pullback.condition]) ≫ T.map

/-- Its values on the diagonal. -/
theorem diagonal_exterior (hA : IsOperadMap p q A) (hB : IsOperadMap p q B)
    (h : A ≫ overPoint q = B ≫ overPoint q) :
    pullback.diagonal p ≫ T.exterior hA hB = pullback.lift A B h ≫ T.map := by
  rw [exterior, ← Category.assoc]
  refine congrArg (· ≫ T.map) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.diagonal_fst_assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.diagonal_snd_assoc]

/-- Tensor products restrict along maps. -/
theorem lift_comp_map {K : SSet.{u}} (c : K ⟶ O) (h : A ≫ overPoint q = B ≫ overPoint q)
    (h' : (c ≫ A) ≫ overPoint q = (c ≫ B) ≫ overPoint q) :
    pullback.lift (c ≫ A) (c ≫ B) h' ≫ T.map = c ≫ pullback.lift A B h ≫ T.map := by
  rw [← Category.assoc c]
  refine congrArg (· ≫ T.map) (pullback.hom_ext ?_ ?_)
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]

/-- **The tensor product of two algebras is an algebra.** -/
theorem isOperadMap_exterior [IsSymmetricMonoidal q] (hA : IsOperadMap p q A)
    (hB : IsOperadMap p q B) : IsOperadMap p q (pullback.diagonal p ≫ T.exterior hA hB) := by
  have h : A ≫ overPoint q = B ≫ overPoint q := by simp [hA.1, hB.1]
  rw [T.diagonal_exterior hA hB h]
  have e : (pullback.lift A B h ≫ T.map) ≫ q = p := by
    have := congrArg (pullback.lift A B h ≫ · ≫ snd _ _) T.map_comp
    rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, lift_snd, hA.1] at this
    rw [Category.assoc, ← this]
  refine ⟨e, fun x hx => ⟨?_, ?_⟩⟩
  · rw [← NatTrans.comp_app_apply, e]
    exact hx.1
  · have := HomInitial.quasicategory_point.{u}
    have hc := T.isCoCartesianEdge_map (isCoCartesianFamily_overPoint q).1
      ((pullback.lift A B h).app _ x)
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      pullback.lift_fst, pullback.lift_snd, isCoCartesianEdge_overPoint_iff,
      isCoCartesianEdge_overPoint_iff, isCoCartesianEdge_overPoint_iff] at hc
    exact hc (hA.2 _ hx).2 (hB.2 _ hx).2

/-- A transport of values at the cells of intervals is one over the point. -/
theorem isTupleTransport_overPoint {F G : FinPtd.{u} ⥤ FinPtd.{u}} {α : F ⟶ G}
    {a b : NDelta.{u} 1 ⟶ V}
    (h : MirroredPair.IsTransport q (Functor.whiskerLeft (DeltaN.cut.{u} 1) α) a b) :
    IsTupleTransport (overPoint q) (overPoint (NDelta.cut.{u} 1)) α a b := by
  obtain ⟨d, hd, h₀, h₁, hc⟩ := h
  refine ⟨d, CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_,
    h₀, h₁, fun x => (isCoCartesianEdge_overPoint_iff q).2 (hc x)⟩
  refine ((Category.assoc _ _ _).trans ((congrArg (d ≫ ·) (lift_snd _ _)).trans hd)).trans ?_
  rw [tupleHomotopy, lift_snd, lift_snd]
  exact (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm

/-- **Folding a family over two copies** gives the tensor product of its members. -/
theorem areNaturallyEquivalentOver_of_fold [IsSymmetricMonoidal q] {E a b t : NDelta.{u} 1 ⟶ V}
    (h₀ : IsTupleTransport (overPoint q) (overPoint (NDelta.cut.{u} 1)) (copy 0) E a)
    (h₁ : IsTupleTransport (overPoint q) (overPoint (NDelta.cut.{u} 1)) (copy 1) E b)
    (h₂ : IsTupleTransport (overPoint q) (overPoint (NDelta.cut.{u} 1)) fold E t)
    (h : a ≫ overPoint q = b ≫ overPoint q) :
    AreNaturallyEquivalentOver q t (pullback.lift a b h ≫ T.map) := by
  have := HomInitial.quasicategory_point.{u}
  have hq := isCoCartesianFamily_overPoint q
  have := hq.1.1
  have hf : pullback.lift a b h ≫ pairsProj (overPoint q) = overPoint (NDelta.cut.{u} 1) :=
    (pullback.lift_fst_assoc _ _ _ _).trans h₀.finish_comp
  have k₀ := (T.isOperation_first.precomp (pullback.lift a b h)).isTupleTransport
  have k₁ := (T.isOperation_second.precomp (pullback.lift a b h)).isTupleTransport
  have k₂ := (T.isOperation_product.precomp (pullback.lift a b h)).isTupleTransport
  rw [hf] at k₀ k₁ k₂
  rw [pullback.lift_fst] at k₀
  rw [pullback.lift_snd] at k₁
  exact areNaturallyEquivalentOver_of_overPoint (h₂.equivalent hq.1 k₂
    (areNaturallyEquivalentOver_of_copies hq (m := ![a, b]) (m' := ![a, b])
      (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) (Fin.forall_fin_two.2 ⟨k₀, k₁⟩)
        fun j => CatTransfer.areNaturallyEquivalentOver_rfl _))

end PointwiseTensor

/-- **The opposite algebra** is an algebra: the reversal of the associative ∞-operad keeps the inert
maps. -/
theorem IsOperadMap.oppositeAlgebra {A : assNerve.{u} ⟶ V}
    (hA : IsOperadMap (assProj ≫ nfinInv) q A) :
    IsOperadMap (assProj ≫ nfinInv) q (SSet.oppositeAlgebra A) :=
  ⟨congrArg (assReverse ≫ ·) hA.1, fun _ he => hA.2 _ (isInertEdgeOver_forgetMap he.1)⟩

namespace IsRegularBimodule

open FoundationalLemmas.RegularBimodule in
/-- **A regular bimodule over a given algebra**: every algebra equivalent to those over which the
regular bimodules of `A` are modules has one of them. -/
theorem exists_toOperad_eq [hq : IsSymmetricMonoidal q]
    {A : {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A}} {B : NDelta.{u} 1 ⟶ V}
    (hB : ∀ N, IsRegularBimodule q A N → AreNaturallyEquivalentOver q
      (N.1 ≫ selfTensored.toOperad _ ≫ pullback.fst q (NDelta.cut.{u} 1)) B) :
    ∃ M, IsRegularBimodule q A M ∧
      M.1 ≫ selfTensored.toOperad _ ≫ pullback.fst q (NDelta.cut.{u} 1) = B := by
  have hend {M : NDelta.{u} 1 ⟶ (selfTensored (pullback.snd q (NDelta.cut.{u} 1)) : SSet.{u})}
      {G : NDelta.{u} 1 ⊗ Δ[1] ⟶ V}
      (h : MonoidalClosed.uncurry (M ≫ Subcomplex.ι _) ≫ pullback.fst q (NDelta.cut.{u} 1) =
        lift (snd _ _) (fst _ _) ≫ G) :
      M ≫ selfTensored.toOperad _ ≫ pullback.fst q (NDelta.cut.{u} 1) = ι₁ ≫ G := by
    have h' := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ ·) h
    rw [← Category.assoc, lift_const_uncurry, ← Category.assoc, comp_lift, lift_snd, lift_fst,
      Category.assoc, Category.assoc] at h'
    rw [selfTensored.toOperad, Category.assoc]
    exact h'
  let θ : DeltaN.addMarked.{u}.op ⟶ 𝟭 _ := NatTrans.op DeltaN.skipMarked
  obtain ⟨G₁, hG₁q, hG₁, hc₁⟩ := hq.isCoCartesianFibration.exists_coCartesian_homotopy
    (nerveMap DeltaN.double.op ≫ A.1 ≫ pullback.fst q (NDelta.cut.{u} 1))
    (nerveHomotopy DeltaN.pairing.{u})
    ((ι₀_nerveHomotopy _).trans ((congrArg (nerveMap DeltaN.double.{u}.op ≫ ·)
      (fst_comp_eq_cut q A.1 A.2.1)).symm.trans (Category.assoc _ _ _).symm))
  have hS : (ι₁ ≫ G₁) ≫ q = NDelta.addMarked.{u} ≫ NDelta.cut.{u} 1 := by
    rw [Category.assoc, hG₁q]
    exact ι₁_nerveHomotopy DeltaN.pairing.{u}
  obtain ⟨G₂, hG₂q, hG₂, hc₂⟩ := hq.isCoCartesianFibration.exists_coCartesian_homotopy
    (ι₁ ≫ G₁) (nerveHomotopy θ ≫ NDelta.cut.{u} 1)
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ NDelta.cut.{u} 1) (ι₀_nerveHomotopy θ))).trans hS.symm)
  obtain ⟨N, hN, hNG⟩ :=
    exists_regularBimodule_of_homotopies q A G₁ G₂ hG₁q hG₁ hG₂q hG₂ hc₁ hc₂
  have hNB := hB N hN
  rw [hend hNG] at hNB
  obtain ⟨H, hH, hH₀, hH₁⟩ := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy
    hq.isCoCartesianFibration).1 hNB
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨G, hG₀, hG₁', hGq, hGc⟩ := exists_coCartesian_composite hq.isCoCartesianFibration.1 G₂ H
    hH₀.symm (hH.comp_eq.trans (congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _))) hc₂ hH.component
  obtain ⟨M, hM, hMG⟩ := exists_regularBimodule_of_homotopies q A G₁ G hG₁q hG₁ (hGq.trans hG₂q)
    (hG₀.trans hG₂) hc₁ hGc
  exact ⟨M, hM, (hend hMG).trans (hG₁'.trans hH₁)⟩

/-- **An algebra `A` is a left module over `A ⊗ A^op`.**  Let `A` be an algebra over the associative
∞-operad `E₁` in a symmetric monoidal infinity-category `q` with the tensor product `T`.  The
opposite algebra `A^op` is the pullback of `A` along the reversal of `E₁`.  The algebra
`(x, y) ↦ A x ⊗ A^op y` over `E₁ × E₁` restricts along the diagonal to the algebra `A ⊗ A^op`, and a
left module over it is `A` as a bimodule over itself. -/
theorem exists_over_tensor_opposite [hq : IsSymmetricMonoidal q] {A : assNerve.{u} ⟶ V}
    (hA : IsOperadMap (assProj ≫ nfinInv) q A) (T : PointwiseTensor (overPoint q)) :
    ∃ (hB : IsOperadMap _ q (pullback.diagonal _ ≫ T.exterior hA hA.oppositeAlgebra)) (M : _),
      IsRegularBimodule q (onIntervals hA) M ∧
        M.1 ≫ selfTensored.toOperad _ = (onIntervals hB).1 := by
  have hB := T.isOperadMap_exterior hA hA.oppositeAlgebra
  refine ⟨hB, ?_⟩
  obtain ⟨M, hM, hMB⟩ := exists_toOperad_eq (A := onIntervals hA)
    (B := (onIntervals hB).1 ≫ pullback.fst _ _) fun N hN => by
      obtain ⟨E, h₀, h₁, h₂⟩ := MirroredPair.exists_halves hA (onIntervals_comp_fst hA) hN
      have h₀ := PointwiseTensor.isTupleTransport_overPoint h₀
      have h₁ := PointwiseTensor.isTupleTransport_overPoint h₁
      refine Eq.mp (congrArg (AreNaturallyEquivalentOver q _) ?_)
        (T.areNaturallyEquivalentOver_of_fold h₀ h₁ (PointwiseTensor.isTupleTransport_overPoint h₂)
          (h₀.finish_comp.trans h₁.finish_comp.symm))
      have h : A ≫ overPoint q = SSet.oppositeAlgebra A ≫ overPoint q := by
        simp [hA.1, hA.oppositeAlgebra.1]
      refine Eq.trans ?_ (onIntervals_comp_fst hB).symm
      rw [T.diagonal_exterior hA hA.oppositeAlgebra h]
      exact T.lift_comp_map (AssociativeCut.simplexMap ≫ cutNerve) h _
  have := isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) hq
  exact ⟨M, hM, pullback.hom_ext ((Category.assoc _ _ _).trans hMB)
    (M.2.isAlgebra.1.trans (onIntervals hB).2.1.symm)⟩

end IsRegularBimodule

end InfinityCat

end
