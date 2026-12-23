import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures

/-!
# Different crystals on tuples over a colour of base kind

Over the colour of base kind with one label there are two different crystals on tuples of the point:
the free modules of two degrees.  Over a space without points there is one family of sheaves for
each tuple of colours.  So a family of sheaves that does not see the tuples can be told apart from
one that does.

## Main results

* `LanglandsTheory.exists_ne_tupleSheaves`: two crystals on tuples.
* `LanglandsTheory.not_exists_tupleSheaves`: a family on a space without points does not see them.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite DerivedGeometry InfinityCat
  LanglandsStatement MonoidalCategory CartesianMonoidalCategory
  LanglandsStatement.CentralTwistFixtures LanglandsStatement.RepresentationFamilyFixtures

noncomputable section

namespace LanglandsTheory

/-- Over a space without points a family of sheaves is determined by its colours. -/
theorem sheafFamily_eq_of_isEmpty {k : Type u} [Field k] [CharZero k] {S : SSet.{u + 1}}
    {ω : S ⟶ nerve FactorisationOperation.{u + 1}} {a : S ⟶ animatedAlgebras k}
    (hS : IsEmpty (S _⦋0⦌)) {d : SimplexCategoryᵒᵖ} {F G : (sheafFamily ω a).obj d}
    (h : F.1 = G.1) : F = G := by
  refine CorrespondenceSimplex.ext _ _ (moduleFamilyProj k) h ?_
  ext e x
  exact hS.elim (S.map (SimplexCategory.const ⦋0⦌ e.unop 0).op
    ((pullback.snd _ _ ≫ pullback.fst a (toAnimated k)).app e x))

variable (k : Type u) [Field k] [CharZero k]

/-- The tuple with one colour, of base kind with one label. -/
abbrev baseLabel : ComposableArrows FactorisationOperad.{u + 1} 0 :=
  ComposableArrows.mk₀ ⟨FinPtd.of 1, fun _ => FactorisationColour.whole 0 false⟩

/-- A point of `Spec k` over the part of the colour. -/
theorem exists_baseLabel_point : Nonempty ((partPoints
    (pullback.fst (operationTuples.toAlgebras (spectrum k)) (toAnimated k) ≫
      operationTuples.toOperation (spectrum k)) baseLabel.{u}) _⦋0⦌) := by
  let p : SubOperation FactorisationOperad.toFinPtd.{u + 1} baseLabel.{u} :=
    ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩
  let ρ := (SubOperation.toOperation baseLabel.{u}).obj p
  let x : OperationTuple (spectrum k) (ρ, groundReduced k) :=
    ⟨fun _ => Over.homMk (testScheme (groundReduced k)).hom (Category.comp_id _),
      fun _ _ h => absurd trivial h⟩
  let t : Δ[0] ⟶ (operationTuples (spectrum k)).left :=
    pullback.lift (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ρ, groundAnimated k))
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₀
        (⟨(ρ, groundReduced k), ⟨x⟩⟩ : (operationTupleFunctor (spectrum k)).Elements)))
      (by
        refine (SSet.yonedaEquiv_symm_comp _ _).trans
          (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
        exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))
  have ht : t ≫ (operationTuples (spectrum k)).hom =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ρ, groundAnimated k) := pullback.lift_fst _ _ _
  have ha : t ≫ operationTuples.toAlgebras (spectrum k) =
      SSet.yonedaEquiv.symm (groundPoint k) ≫ toAnimated k := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) ht).trans ?_)
    exact (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv_symm_comp _ _).symm
  have h₁ : pullback.lift t (SSet.yonedaEquiv.symm (groundPoint k)) ha ≫ pullback.fst _ _ = t :=
    pullback.lift_fst _ _ _
  have h₂ : t ≫ operationTuples.toOperation (spectrum k) =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ρ) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) ht).trans
      (SSet.yonedaEquiv_symm_comp _ _))
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ p))
    (pullback.lift t (SSet.yonedaEquiv.symm (groundPoint k)) ha) ?_)⟩
  refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ operationTuples.toOperation (spectrum k)) h₁).trans h₂)).symm)
  exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl)

variable {k}

/-- Where there is a point the free modules of the two degrees are different sheaves. -/
theorem casesObject_injective {S : SSet.{u + 1}} {ω : S ⟶ nerve FactorisationOperation.{u + 1}}
    {β : S ⟶ DGAlgebra k} {σ : ComposableArrows FactorisationOperad.{u + 1} 0}
    (p : (partPoints ω σ) _⦋0⦌) {b b' : Bool}
    (e : casesObject ω β σ (SSet.const ⟨b⟩) = casesObject ω β σ (SSet.const ⟨b'⟩)) : b = b' :=
  congrArg ULift.down (casesSection_separates (k := k) (congrArg (fun f => f.app (op ⦋0⦌) p)
    (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e).2))))

/-- The free modules of two degrees are different crystals if the colours have a point. -/
theorem exists_ne_of_point {X : Over (Spec (CommRingCat.of k))}
    {σ : ComposableArrows FactorisationOperad.{u + 1} 0}
    (hσ : ∀ a, ((σ.obj 0).colour a).isHecke = false)
    (p : (partPoints (pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫
      operationTuples.toOperation X) σ) _⦋0⦌) :
    ∃ F G : (tupleSheaves X : SSet.{u + 1}) _⦋0⦌, F.1.1 = σ ∧ G.1.1 = σ ∧ F ≠ G := by
  let F (b : Bool) : (sheafFamily (operationTuples.toOperation X)
      (operationTuples.toAlgebras X)) _⦋0⦌ := casesObject _ _ σ (SSet.const ⟨b⟩)
  have hF (b : Bool) : F b ∈ (tupleSheaves X).obj _ := fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, Functor.map_id_apply]
    exact hσ
  exact ⟨⟨F true, hF true⟩, ⟨F false, hF false⟩, rfl, rfl, fun e =>
    Bool.false_ne_true (casesObject_injective p (congrArg Subtype.val e)).symm⟩

variable (k) in
/-- **Over the base colour with one label there are two crystals on the tuples of the point.** -/
theorem exists_ne_tupleSheaves : ∃ F G : (tupleSheaves (spectrum k) : SSet.{u + 1}) _⦋0⦌,
    F.1.1 = baseLabel.{u} ∧ G.1.1 = baseLabel.{u} ∧ F ≠ G :=
  (exists_baseLabel_point k).elim fun p => exists_ne_of_point (fun _ => rfl) p

/-- **A family of sheaves on a space without points is not that of the crystals on tuples** over the
colours of base kind. -/
theorem not_exists_tupleSheaves {S : SSet.{u + 1}} {ω : S ⟶ nerve FactorisationOperation.{u + 1}}
    {a : S ⟶ animatedAlgebras k} (hS : IsEmpty (S _⦋0⦌)) :
    ¬ ∃ φ : (tupleSheaves (spectrum k) : SSet.{u + 1}) ⟶ sheafFamily ω a,
      φ ≫ sheafFamily.proj ω a = (tupleSheaves (spectrum k)).ι ≫ sheafFamily.proj _ _ ∧
      ∀ (d : SimplexCategoryᵒᵖ) (F : (sheafFamily ω a).obj d),
        (∀ i c, ((((sheafFamily.proj ω a).app d F).obj i).colour c).isHecke = false) →
          ∃! G, φ.app d G = F := by
  rintro ⟨φ, hφ, hu⟩
  obtain ⟨F, G, hF, hG, hne⟩ := exists_ne_tupleSheaves k
  have hc (F : (tupleSheaves (spectrum k) : SSet.{u + 1}) _⦋0⦌) : (φ.app (op ⦋0⦌) F).1 = F.1.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋0⦌)) F :)
  have e : φ.app (op ⦋0⦌) F = φ.app (op ⦋0⦌) G :=
    sheafFamily_eq_of_isEmpty hS ((hc F).trans (hF.trans (hG.symm.trans (hc G).symm)))
  have hb : ∀ i c, ((((φ.app (op ⦋0⦌) G).1.obj i).colour c).isHecke) = false := by
    rw [(hc G).trans hG]
    exact fun _ _ => rfl
  exact hne ((hu _ (φ.app _ G) hb).unique e rfl)

end LanglandsTheory

end
