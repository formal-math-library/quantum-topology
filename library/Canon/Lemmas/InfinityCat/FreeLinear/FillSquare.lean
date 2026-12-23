import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Families of squares with three given sides

For an inner fibration `r : N ⟶ A`, a family of squares in `A` indexed by `K` lifts to `N` with
three prescribed sides, relative to a simplicial subset of `K`, when one of the two parallel
sides that leave the first corner consists of coCartesian edges.

## Main results

* `InfinityCat.exists_fill_square`: the lifting.
* `InfinityCat.isCoCartesianEdge_fourth_side`: the fourth side is coCartesian when the others
  are.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open HomInitial (endMap exists_glue_ends)

variable {N A K : SSet.{u}} {r : N ⟶ A}

/-- The endpoints of the interval, crossed with a simplicial set, are natural. -/
theorem endMap_comp {Y Y' : SSet.{u}} (i : Fin 2) (g : Y ⟶ Y') :
    endMap i Y ≫ Δ[1] ◁ g = g ≫ endMap i Y' := by
  simp [endMap, comp_lift]

/-- The embedding of an end into the union of the two ends with a cylinder. -/
theorem endMap_mem_unionProd (C : K.Subcomplex) (i : Fin 2) :
    Subcomplex.range (endMap i K) ≤
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd C := by
  rintro ⟨⟨d⟩⟩ _ ⟨k, rfl⟩
  refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
  refine mem_boundary_iff_notMem_range _ |>.2 ⟨i.rev, fun ⟨j, hj⟩ => ?_⟩
  have h : i = i.rev := hj
  revert h
  fin_cases i <;> decide

open Subcomplex in
/-- Maps out of the union of two ends with a cylinder agree when they agree on each. -/
theorem hom_ext_of_ends {X : SSet.{u}} (C : K.Subcomplex)
    {φ ψ : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd C : SSet.{u}) ⟶ X}
    (hC : unionProd.ι₁ _ C ≫ φ = unionProd.ι₁ _ C ≫ ψ)
    (he : ∀ i, Subcomplex.lift (endMap i K) (endMap_mem_unionProd C i) ≫ φ =
      Subcomplex.lift (endMap i K) (endMap_mem_unionProd C i) ≫ ψ) : φ = ψ := by
  ext d ⟨⟨t, k⟩, h⟩
  rcases (mem_unionProd_iff _ _ _).1 h with hk | ht
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hC d)
      ((t, ⟨k, hk⟩) : (Δ[1] ⊗ (C : SSet.{u}) : SSet.{u}).obj d)
  · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (he i) d) k

/-- A family of squares in the base lifts with three given sides, relative to a simplicial
subset, when the side `g₀` out of the first corner is coCartesian. -/
theorem exists_fill_square [InnerFibration r] (C : K.Subcomplex)
    (v : Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ A) (w : Δ[1] ⊗ K ⟶ N) (g : Fin 2 → (Δ[1] ⊗ K ⟶ N))
    (a : Δ[1] ⊗ (Δ[1] ⊗ (C : SSet.{u})) ⟶ N)
    (hwv : w ≫ r = endMap 0 _ ≫ v) (hgv : ∀ i, g i ≫ r = Δ[1] ◁ endMap i K ≫ v)
    (hgw : ∀ i, endMap 0 K ≫ g i = endMap i K ≫ w)
    (hav : a ≫ r = Δ[1] ◁ (Δ[1] ◁ C.ι) ≫ v) (haw : endMap 0 _ ≫ a = Δ[1] ◁ C.ι ≫ w)
    (hag : ∀ i, Δ[1] ◁ endMap i (C : SSet.{u}) ≫ a = Δ[1] ◁ C.ι ≫ g i)
    (hedge : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge r (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ g 0))) :
    ∃ l : Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ N, l ≫ r = v ∧ endMap 0 _ ≫ l = w ∧
      (∀ i, Δ[1] ◁ endMap i K ≫ l = g i) ∧ Δ[1] ◁ (Δ[1] ◁ C.ι) ≫ l = a := by
  let U : (Δ[1] ⊗ K : SSet.{u}).Subcomplex :=
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd C
  let e : ∀ i, K ⟶ (U : SSet.{u}) := fun i =>
    Subcomplex.lift (endMap i K) (endMap_mem_unionProd C i)
  have he : ∀ i, e i ≫ U.ι = endMap i K := fun i => Subcomplex.lift_ι _ _
  obtain ⟨f, hf₀, hf₁, hfC⟩ := exists_glue_ends C (curry a) (curry (g 0)) (curry (g 1))
    (by rw [← curry_natural_left, hag, curry_natural_left])
    (by rw [← curry_natural_left, hag, curry_natural_left])
  have hfe : ∀ i, e i ≫ f = curry (g i) := fun i => by
    ext d k
    fin_cases i
    · exact hf₀ d _ rfl
    · exact hf₁ d _ rfl
  have hfι : Subcomplex.unionProd.ι₁ _ C ≫ f = curry a := by
    ext d ⟨t, k⟩
    exact hfC d _ k.2
  have he' : ∀ i, Δ[1] ◁ e i ≫ uncurry f = g i := fun i => by
    rw [← uncurry_natural_left, hfe, uncurry_curry]
  have hι : Δ[1] ◁ Subcomplex.unionProd.ι₁ _ C ≫ uncurry f = a := by
    rw [← uncurry_natural_left, hfι, uncurry_curry]
  have hU : ∀ b : (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌, b ∈ U.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (by simp [boundary_obj_eq_univ]))
  obtain ⟨l, hlU, hl₀, hlr⟩ := exists_lift_homotopy_zero (p := r) U hU (uncurry f) w v
    (by
      change endMap 0 _ ≫ uncurry f = _
      refine hom_ext_of_ends C ?_ fun i => ?_
      · rw [← Category.assoc, ← endMap_comp, Category.assoc, hι, haw,
          Subcomplex.unionProd.ι₁_ι_assoc]
      · rw [← Category.assoc, ← endMap_comp, Category.assoc]
        exact (congrArg (_ ≫ ·) (he' i)).trans ((hgw i).trans
          ((congrArg (· ≫ w) (he i)).symm.trans (Category.assoc _ _ _))))
    (by
      apply curry_injective
      rw [curry_natural_right, curry_uncurry, curry_natural_left]
      refine hom_ext_of_ends C ?_ fun i => ?_
      · rw [← Category.assoc, hfι, ← curry_natural_right, hav, Subcomplex.unionProd.ι₁_ι_assoc,
          curry_natural_left]
      · rw [← Category.assoc]
        refine (congrArg (· ≫ _) (hfe i)).trans ?_
        rw [← curry_natural_right, hgv, curry_natural_left]
        exact (congrArg (· ≫ curry v) (he i)).symm.trans (Category.assoc _ _ _))
    hwv
    (fun m b _ hb => by
      have hb1 : b.1 0 = 0 := by
        by_contra h
        refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_))
        rw [mem_boundary_iff_notMem_range]
        refine ⟨0, fun ⟨j, hj⟩ => h (le_antisymm ?_ (Fin.zero_le _))⟩
        exact (stdSimplex.monotone_apply b.1 (Fin.zero_le j)).trans hj.le
      let k : K _⦋0⦌ := K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.2
      have hk : (⟨(Δ[1] ⊗ K : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hU _⟩ :
          U.obj (op ⦋0⦌)) = (e 0).app _ k := by
        refine Subtype.ext (Prod.ext (stdSimplex.ext _ _ fun j => ?_) rfl)
        fin_cases j
        exact hb1
      refine (congrArg (IsCoCartesianEdge r) ?_).mpr (hedge k)
      rw [← he' 0, lift_whiskerLeft_assoc, const_comp]
      exact congrArg (fun z => SSet.yonedaEquiv
        (lift (𝟙 Δ[1]) (SSet.const (Y := (U : SSet.{u})) z) ≫ uncurry f)) hk)
  refine ⟨l, hlr, hl₀, fun i => ?_, ?_⟩
  · rw [← he' i, ← hlU, ← MonoidalCategory.whiskerLeft_comp_assoc, he]
  · rw [← hι, ← hlU, ← MonoidalCategory.whiskerLeft_comp_assoc, Subcomplex.unionProd.ι₁_ι]

/-- In a family of squares whose first side and two parallel sides are coCartesian, so is the
fourth side. -/
theorem isCoCartesianEdge_fourth_side [Quasicategory A] (hr : InnerFibration r)
    (l : Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ N) (k : K _⦋0⦌)
    (hw : IsCoCartesianEdge r
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ endMap 0 _ ≫ l)))
    (hg : ∀ i, IsCoCartesianEdge r
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ Δ[1] ◁ endMap i K ≫ l))) :
    IsCoCartesianEdge r
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ endMap 1 _ ≫ l)) := by
  have h := isCoCartesianEdge_of_square hr (Δ[1] ◁ lift (𝟙 Δ[1]) (SSet.const k) ≫ l)
    (by
      rw [lift_whiskerLeft_assoc, Category.id_comp]
      simpa [endMap, comp_lift_assoc] using hw)
    (fun i => by
      refine (congrArg (IsCoCartesianEdge r) ?_).mpr (hg i)
      simp [endMap, lift_whiskerLeft_assoc, comp_lift])
  rw [lift_whiskerLeft_assoc, Category.id_comp] at h
  simpa [endMap, comp_lift_assoc] using h

end InfinityCat
