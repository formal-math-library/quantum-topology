import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.InfinityCat.Proofs.TowerPointwiseCriterion

/-!
# Sections over the tower index as families of coefficients in varying spaces

The coefficients of sections over a tower may take values in a Kan complex that depends on the
index, as the duals of the graded pieces of the principal parts do.  If they identify the sections
over each stage with a finite product, they identify those over the whole index with the countable
product, and the pointwise criterion holds as soon as the composites do so for the arrows out of
the point.

## Main results

* `InfinityCat.TowerSections.isWeakEquivalence_familyCoefficients`: sections as families of
  coefficients.
* `InfinityCat.isWeakEquivalence_pairsPush_structuredArrow_family`: the criterion.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

namespace TowerSections

variable (A : ℕ → SSet.{u})

/-- The finite products of a family with their projections. -/
def products : ℕᵒᵖ ⥤ SSet.{u} where
  obj m := ∏ᶜ fun i : Fin m.unop => A i
  map {m n} f := Pi.lift fun i : Fin n.unop =>
    Pi.π (fun i : Fin m.unop => A i) (Fin.castLE (leOfHom f.unop) i)
  map_id m := Pi.hom_ext _ _ fun i => by simp
  map_comp f g := Pi.hom_ext _ _ fun i => by
    simp only [Category.assoc, Pi.lift_π]
    rfl

/-- The countable product over the finite ones. -/
def productsCone : Cone (products A) where
  pt := ∏ᶜ A
  π :=
    { app := fun m => Pi.lift fun i : Fin m.unop => Pi.π A i
      naturality := fun m n f => Pi.hom_ext _ _ fun i => by simp [products] }

/-- The countable product is the limit of the finite ones. -/
def isLimitProductsCone : IsLimit (productsCone A) where
  lift s := Pi.lift fun i : ℕ => s.π.app (op (i + 1)) ≫
    Pi.π (fun j : Fin (i + 1) => A j) (Fin.last i)
  fac s := fun ⟨m⟩ => Pi.hom_ext _ _ fun i => by
    have e := s.w (homOfLE (Nat.succ_le_of_lt i.2) : i.1 + 1 ⟶ m).op
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ i)).trans
      (Pi.lift_π _ i.1))).trans ?_
    exact (congrArg (· ≫ Pi.π (fun j : Fin (i.1 + 1) => A j) (Fin.last i.1)) e.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ (Fin.last i.1))))
  uniq s f hf := Pi.hom_ext _ _ fun i => by
    have h₁ := congrArg (· ≫ Pi.π (fun j : Fin (i + 1) => A j) (Fin.last i)) (hf (op (i + 1)))
    have h₂ : (f ≫ (productsCone A).π.app (op (i + 1))) ≫
        Pi.π (fun j : Fin (i + 1) => A j) (Fin.last i) = f ≫ Pi.π A i :=
      (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (Pi.lift_π _ _))
    exact h₂.symm.trans (h₁.trans (Pi.lift_π
      (fun i : ℕ => s.π.app (op (i + 1)) ≫ Pi.π (fun j : Fin (i + 1) => A j) (Fin.last i))
        i).symm)

variable {A}

/-- Forgetting the last factor of a product of Kan complexes is a Kan fibration. -/
theorem fibration_products [∀ i, KanComplex (A i)] (m : ℕ) :
    Fibration ((products A).map (homOfLE (Nat.le_succ m)).op) := by
  refine (modelCategoryQuillen.fibration_iff _).2 fun Z W j hj => ⟨fun {t b} sq => ?_⟩
  have := (modelCategoryQuillen.fibration_iff (terminal.from (A m))).1
    ((isFibrant_iff (A m)).1 inferInstance) j hj
  have sqA : CommSq (t ≫ Pi.π (fun i : Fin (m + 1) => A i) (Fin.last m)) j (terminal.from (A m))
    (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine ⟨⟨⟨Pi.lift fun i : Fin (m + 1) => Fin.lastCases (motive := fun i => W ⟶ A i) sqA.lift
    (fun i => b ≫ Pi.π (fun i : Fin m => A i) i) i, Pi.hom_ext _ _ fun i => ?_, ?_⟩⟩⟩
  · refine ((Category.assoc _ _ _).trans (congrArg (j ≫ ·) (Pi.lift_π _ i))).trans ?_
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact sqA.fac_left
    | cast i =>
      rw [Fin.lastCases_castSucc]
      have e := congrArg (· ≫ Pi.π (fun i : Fin m => A i) i) sq.w
      exact ((Category.assoc _ _ _).symm.trans (e.symm.trans ((Category.assoc _ _ _).trans
        (congrArg (t ≫ ·) (Pi.lift_π _ i))))).trans rfl
  · refine Pi.hom_ext _ _ fun i => ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ i))).trans
      ((Pi.lift_π _ (Fin.castSucc i)).trans ?_)
    exact Fin.lastCases_castSucc i

/-- A map to a product of Kan complexes that is, factor by factor, homotopic to a weak equivalence
is a weak equivalence. -/
theorem isWeakEquivalence_family_lift {X : SSet.{u}} {J : Type} {B : J → SSet.{u}}
    [∀ i, KanComplex (B i)] (f g : ∀ i, X ⟶ B i)
    (h : ∀ i, HigherCat.HomotopyClass.mk (f i) = HigherCat.HomotopyClass.mk (g i))
    (hg : HigherCat.IsWeakEquivalence (Pi.lift g)) : HigherCat.IsWeakEquivalence (Pi.lift f) := by
  have H := fun i ↦ (HigherCat.nonempty_homotopy_of_mk_eq (h i).symm).some
  refine hg.of_homotopyClass_eq (HigherCat.HomotopyClass.mk_eq_of_homotopy
    { h := Pi.lift fun i ↦ (H i).h
      h₀ := Pi.hom_ext _ _ fun i ↦ by
        rw [Category.assoc, Pi.lift_π]
        exact (H i).h₀.trans (Pi.lift_π g i).symm
      h₁ := Pi.hom_ext _ _ fun i ↦ by
        rw [Category.assoc, Pi.lift_π]
        exact (H i).h₁.trans (Pi.lift_π f i).symm
      rel := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.1.2 : False).elim })

variable {X T : SSet.{u}} (h : index ⟶ T) {q : X ⟶ T}

/-- Coefficient maps that identify the maps from every positive stage with a finite product identify
the maps from the whole index with the countable product. -/
theorem isWeakEquivalence_familyCoefficients (hq : leftFibrations q) [∀ i, KanComplex (A i)]
    (c : ∀ i : ℕ, stageSections h q (i + 1) ⟶ A i)
    (hc : ∀ m, HigherCat.IsWeakEquivalence
      (Pi.lift fun i : Fin (m + 1) => restrict h q (m := i + 1) (n := m + 1) i.2 ≫ c i)) :
    HigherCat.IsWeakEquivalence
      (Pi.lift fun i : ℕ => mapOver.precomp (stage (i + 1)).ι rfl q ≫ c i :
        mapOver h q ⟶ ∏ᶜ A) := by
  let g : tower h q ⟶ products A :=
    { app := fun m => Pi.lift fun i : Fin m.unop => restrict h q i.2 ≫ c i
      naturality := fun m n f => Pi.hom_ext _ _ fun i => by
        simp only [products, Category.assoc, Pi.lift_π]
        rfl }
  let S : ℕ ⥤ ℕ := Monotone.functor (f := Nat.succ) fun _ _ => Nat.succ_le_succ
  have : S.Final := Functor.final_of_exists_of_isFiltered S
    (fun d => ⟨d, ⟨homOfLE (Nat.le_succ d)⟩⟩) fun {d c} _ _ => ⟨c, 𝟙 c, Subsingleton.elim _ _⟩
  exact isWeakEquivalence_limit_of_levelwise (Y := S.op ⋙ tower h q) (Y' := S.op ⋙ products A)
    (fun m => kanComplex_tower hq _) (fun m => fibration_tower hq (m + 1))
    (fun m => HigherCat.kanComplex_pi _) (fun m => fibration_products (m + 1))
    (Functor.whiskerLeft S.op g) (fun m => hc m.unop)
    ((Functor.Initial.isLimitWhiskerEquiv S.op (cone h q)).symm (isLimitCone h q))
    ((Functor.Initial.isLimitWhiskerEquiv S.op (productsCone A)).symm (isLimitProductsCone A)) _
    fun m => Pi.hom_ext _ _ fun i => by
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ i)).trans
        (Pi.lift_π _ i.1))).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg ((cone h q).π.app (op (m.unop + 1)) ≫ ·)
        (Pi.lift_π (fun i : Fin (m.unop + 1) => restrict h q i.2 ≫ c i) i).symm)
      exact (congrArg (· ≫ c i) ((cone h q).w (homOfLE (Nat.succ_le_of_lt i.2) :
        i.1 + 1 ⟶ m.unop + 1).op).symm).trans (Category.assoc _ _ _)

end TowerSections

variable {C U : Type max u v} [Category.{v} C] [Category.{v} U] {j : U ⥤ C}
variable {M W : SSet.{max u v}} {m : M ⟶ nerve C} {p : W ⟶ nerve U}

/-- **The criterion over a tower, with varying coefficients.**  Let a tower `t` in the structured
arrows from `y` compute sections, and let the maps `θ` on the values at its vertices identify the
sections over each positive stage with a finite product.  If the coefficients of the composites out of the
arrows from `y` identify these with the countable product, the pointwise criterion holds at `y`. -/
theorem isWeakEquivalence_pairsPush_structuredArrow_family (hp : SSet.leftFibrations p)
    (c₀ : pullback m (nerveMap j) ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m (nerveMap j)) (y : C)
    (t : TowerSections.index.{max u v} ⟶ nerve (StructuredArrow y j))
    (ht : HigherCat.IsWeakEquivalence (mapOver.precomp t
      (p := t ≫ nerveMap (StructuredArrow.proj y j)) rfl p))
    {A : ℕ → SSet.{max u v}} [∀ i, KanComplex (A i)]
    (θ : ∀ i : ℕ,
      mapOver (TowerSections.point (i + 1) ≫ t ≫ nerveMap (StructuredArrow.proj y j)) p ⟶ A i)
    (hc : ∀ n, HigherCat.IsWeakEquivalence (Pi.lift fun i : Fin (n + 1) ↦
      TowerSections.restrict (t ≫ nerveMap (StructuredArrow.proj y j)) p
          (m := i + 1) (n := n + 1) i.2 ≫
        mapOver.precomp (SSet.yonedaEquiv.symm (TowerSections.top (i.1 + 1)))
          (Category.assoc _ _ _).symm p ≫ θ i))
    (hcomp : HigherCat.IsWeakEquivalence (Pi.lift fun i : ℕ ↦
      pairsPush c₀ hc₀ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)) ≫
        mapOver.precomp (TowerSections.point (i + 1) ≫ t ≫ structuredArrowToPairs y j)
          (p := TowerSections.point (i + 1) ≫ t ≫ nerveMap (StructuredArrow.proj y j))
          ((Category.assoc _ _ _).trans (congrArg (TowerSections.point (i + 1) ≫ ·)
            ((Category.assoc _ _ _).trans
              (congrArg (t ≫ ·) (structuredArrowToPairs_snd y j))))) p ≫ θ i)) :
    HigherCat.IsWeakEquivalence
      (pairsPush c₀ hc₀ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)) ≫
        mapOver.precomp (structuredArrowToPairs y j) (structuredArrowToPairs_snd y j) p) := by
  refine ht.of_comp_right ((TowerSections.isWeakEquivalence_familyCoefficients (A := A)
    (t ≫ nerveMap (StructuredArrow.proj y j)) hp
    (fun i ↦ mapOver.precomp (SSet.yonedaEquiv.symm (TowerSections.top (i + 1)))
      (Category.assoc _ _ _).symm p ≫ θ i) hc).of_comp_right ?_)
  refine Eq.mp (congrArg HigherCat.IsWeakEquivalence (Pi.hom_ext _ _ fun i ↦ ?_)) hcomp
  simp only [Category.assoc, Pi.lift_π]
  simp only [← Category.assoc, mapOver.precomp_comp]

end InfinityCat
