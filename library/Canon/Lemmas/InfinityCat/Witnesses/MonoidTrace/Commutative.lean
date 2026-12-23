import Canon.Lemmas.InfinityCat.CommutativeModules.Insertion
import Canon.Lemmas.InfinityCat.Witnesses.CommutativeMonoidAlgebras
import Canon.Lemmas.InfinityCat.Witnesses.MonoidTrace.Algebra

/-!
# Commutative monoids as associative algebras

A monoid in sets underlies a commutative algebra exactly if it is commutative.
-/

open CategoryTheory SSet Simplicial Opposite FurtherTheory

noncomputable section

namespace InfinityCat.MonoidTrace

/-- In a commutative monoid the product over a fibre does not depend on the order. -/
theorem prod_fibre (M : Type) [CommMonoid M] {m n : ℕ} (f : Ass.Hom m n) (j : Fin n)
    (x : ∀ i : Fin m, f.toFinPointed.hom.toFun (some i) = some j → M) :
    ((f.fibre j).map (fill M x)).prod =
      TypeProd.fibreProd M (fun i ↦ f.toFinPointed.hom.toFun (some i)) j x := by
  refine (List.prod_toFinset (fill M x) (f.nodup j)).symm.trans ?_
  refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ dif_neg fun h ↦
    hi (List.mem_toFinset.2 ((f.mem_fibre i j).2 h))).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  unfold fill
  congr 1

/-- The tuples in a commutative monoid do not depend on the orders. -/
theorem tuples_eq (M : Type) [CommMonoid M] :
    tuples M = AssociativeCut.forgetOrders ⋙ TypeProd.commMonoidFunctor M :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦
    heq_of_eq (TypeProd.hom_ext rfl (prod_fibre M f))

/-- **A monoid underlies a commutative algebra exactly if it is commutative.** -/
theorem exists_forgetMap_comp_iff (M : Type) [Monoid M] :
    (∃ H : (operadAlgebras (𝟙 NFin.{1}) TypeProd.proj) _⦋0⦌,
      AssociativeCut.forgetMap ≫ algebraSection TypeProd.proj H = monoidAlgebra M) ↔
        ∀ x y : M, x * y = y * x := by
  constructor
  · rintro ⟨H, h⟩ x y
    let f : Ass.Hom 2 1 := Ass.ofOrdering [0, 1] (by decide)
    let g : Ass.Hom 2 1 := Ass.ofOrdering [1, 0] (by decide)
    have hfg : AssociativeCut.forgetOrders.{1}.map (X := (2 : ℕ)) (Y := (1 : ℕ)) f =
        AssociativeCut.forgetOrders.{1}.map (X := (2 : ℕ)) (Y := (1 : ℕ)) g := by
      funext (i : Fin 2)
      fin_cases i <;> rfl
    have key (f : Ass.Hom 2 1) :
        ComposableArrows.mk₁ ((tuples M).map (X := (2 : ℕ)) (Y := (1 : ℕ)) f) =
          (algebraSection TypeProd.proj H).app (op ⦋1⦌) (ComposableArrows.mk₁
            (AssociativeCut.forgetOrders.{1}.map (X := (2 : ℕ)) (Y := (1 : ℕ)) f)) :=
      (mk₁_comp (tuples M) f).symm.trans
        ((congrArg (fun φ ↦ φ.app (op ⦋1⦌) (assEdge.{1} f)) h).symm.trans
          (congrArg ((algebraSection TypeProd.proj H).app (op ⦋1⦌))
            (mk₁_comp AssociativeCut.forgetOrders f)))
    have h₁ : (tuples M).map (X := (2 : ℕ)) (Y := (1 : ℕ)) f =
        (tuples M).map (X := (2 : ℕ)) (Y := (1 : ℕ)) g :=
      eq_of_heq (Functor.hcongr_hom ((key f).trans ((congrArg (fun a ↦
        (algebraSection TypeProd.proj H).app (op ⦋1⦌) (ComposableArrows.mk₁ a)) hfg).trans
          (key g).symm)) (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1))
    let value (t : TypeProd.Hom ⟨2, fun _ ↦ M⟩ ⟨1, fun _ ↦ M⟩) : M := t.map 0 fun i _ ↦ ![x, y] i
    have hx (i j : Fin 2) {P : Fin 2 → Prop} (hi : P i) (hj : P j) :
        (([i, j].map (fill (P := P) M fun i _ ↦ ![x, y] i))).prod = ![x, y] i * ![x, y] j := by
      rw [List.map_cons, List.map_singleton, List.prod_pair, fill_of _ hi, fill_of _ hj]
    have h₂ : value ((tuples M).map (X := (2 : ℕ)) (Y := (1 : ℕ)) f) = x * y := hx 0 1 rfl rfl
    have h₃ : value ((tuples M).map (X := (2 : ℕ)) (Y := (1 : ℕ)) g) = y * x := hx 1 0 rfl rfl
    exact h₂.symm.trans ((congrArg value h₁).trans h₃)
  · intro h
    let _ : CommMonoid M := { (inferInstance : Monoid M) with mul_comm := h }
    refine ⟨algebraOfOperadMap (TypeProd.isOperadMap_commMonoidFunctor M), ?_⟩
    refine (congrArg (AssociativeCut.forgetMap ≫ ·) (algebraSection_algebraOfOperadMap
      (TypeProd.isOperadMap_commMonoidFunctor M))).trans ?_
    ext Δ x
    exact congrArg (fun F ↦ x.down ⋙ F) (tuples_eq M).symm

end InfinityCat.MonoidTrace
