import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic

/-!
# Sections with values in a full subcategory with unital lifts

For a section of `q : C ⟶ N(Fin_*)` with values in a set `P` with unital lifts, being a
commutative algebra whose unit is coCartesian relative to `P` and carrying every map to an edge
coCartesian relative to `P` are the same condition: coCartesian edges out of `⟨0⟩` are detected
by the projections, and every map is cancelled against the maps out of `⟨0⟩`.

## Main results

* `InfinityCat.HasUnitalLifts.isCoCartesianEdge_app`: every map goes to a coCartesian edge.
* `InfinityCat.HasUnitalLifts.isOperadMap`: such a section is an algebra.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- The pointed map out of `{*}`. -/
def FinPtd.fromZero (n : FinPtd.{u}) : FinPtd.of.{u} 0 ⟶ n :=
  fun i => i.elim0

/-- The object `{*}` is initial among pointed finite sets. -/
def FinPtd.isInitialZero : IsInitial (FinPtd.of.{u} 0) :=
  IsInitial.ofUniqueHom FinPtd.fromZero fun _ _ => funext fun i => i.elim0

/-- Every map out of `{*}` is semi-inert. -/
theorem FinPtd.isSemiInert_of_card_eq_zero {m n : FinPtd.{u}} (f : m ⟶ n) (h : m.card = 0) :
    FinPtd.IsSemiInert f :=
  fun i _ _ _ => absurd i.2 (by omega)

namespace HasUnitalLifts

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)}
  {F : NFin.{u} ⟶ (fullSubcomplex C P : SSet.{u})}

/-- If the unit of a section is coCartesian relative to `P` and the projections go to inert edges,
then all maps out of `{*}` go to coCartesian edges. -/
theorem isCoCartesianEdge_app_fromZero [Quasicategory C] (h : HasUnitalLifts q P)
    (hF : F ≫ restrictTo q P = 𝟙 _)
    (hunit : IsCoCartesianEdge (restrictTo q P) (F.app _ (NFin.fold.{u} 0).edge))
    (hrho : ∀ n i, IsCoCartesianEdge q (F.app _ (NFin.rho.{u} n i).edge).1) (n : FinPtd.{u}) :
    IsCoCartesianEdge (restrictTo q P) (F.app _ (ComposableArrows.mk₁ (FinPtd.fromZero n))) := by
  obtain ⟨n⟩ := n
  have hFa : ∀ {d : SimplexCategoryᵒᵖ} (z : NFin.{u}.obj d), q.app d (F.app d z).1 = z :=
    fun {d} z => ConcreteCategory.congr_hom (NatTrans.congr_app hF d) z
  refine h.isCoCartesianEdge_of_projections
    ((nerve.edgeMk (FinPtd.fromZero (FinPtd.of.{u} n))).map F) zero_le_one (hFa _) (hFa _) ?_
    fun i => ?_
  · exact FinPtd.isSemiInert_of_card_eq_zero _
      ((congrArg (fun z : ComposableArrows FinPtd.{u} 1 => z.left.card)
      (hFa (nerve.edgeMk (FinPtd.fromZero (FinPtd.of.{u} n))).edge)).trans rfl)
  · refine ⟨_, (NFin.rho n i).map F, (NFin.fold 0).map F, hFa _, hrho n i, hunit, ?_⟩
    exact ⟨(Classical.choice ((nerve.nonempty_compStruct_iff (C := FinPtd.{u})
      (FinPtd.fromZero _) (FinPtd.rho n i) (FinPtd.fold 0)).2 (funext fun j => j.elim0))).map F⟩

/-- If all maps out of `{*}` go to coCartesian edges, so do all maps. -/
theorem isCoCartesianEdge_app [Quasicategory C]
    (h0 : ∀ n, IsCoCartesianEdge (restrictTo q P)
      (F.app _ (ComposableArrows.mk₁ (FinPtd.fromZero.{u} n))))
    (f : NFin.{u} _⦋1⦌) : IsCoCartesianEdge (restrictTo q P) (F.app _ f) := by
  obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective (C := FinPtd.{u}) f
  let s := (Classical.choice ((nerve.nonempty_compStruct_iff (C := FinPtd.{u})
    (FinPtd.fromZero a) g (FinPtd.fromZero b)).2 (funext fun j => j.elim0))).map F
  refine (congrArg (IsCoCartesianEdge _) s.d₀).mp (IsCoCartesianEdge.of_triangle
    (innerFibration_of_quasicategory_nerve _) s.simplex
    ((congrArg (IsCoCartesianEdge _) s.d₂).mpr (h0 a))
    ((congrArg (IsCoCartesianEdge _) s.d₁).mpr (h0 b)))

/-- A section all whose edges out of `{*}` are coCartesian relative to `P` is an algebra. -/
theorem isOperadMap [Quasicategory C] (h : HasUnitalLifts q P)
    (hF : F ≫ restrictTo q P = 𝟙 _)
    (h0 : ∀ n, IsCoCartesianEdge (restrictTo q P)
      (F.app _ (ComposableArrows.mk₁ (FinPtd.fromZero.{u} n)))) :
    IsOperadMap (𝟙 NFin.{u}) q (F ≫ (fullSubcomplex C P).ι) := by
  have hFa : ∀ (d : SimplexCategoryᵒᵖ) (z : NFin.{u}.obj d), q.app d (F.app d z).1 = z :=
    fun d z => ConcreteCategory.congr_hom (NatTrans.congr_app hF d) z
  refine ⟨(Category.assoc _ _ _).trans hF, fun e he => ⟨?_, ?_⟩⟩
  · exact (congrArg NFin.IsInertEdge (hFa _ e)).mpr he.1
  · exact h.isCoCartesianEdge_app_ι (isCoCartesianEdge_app h0 e)
      ((congrArg NFin.IsInertEdge (hFa _ e)).mpr he.1)

end HasUnitalLifts

end InfinityCat
