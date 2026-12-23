import Canon.InfinityCat.BicocontinuousExtension
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.BicocontinuousRestriction
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.RowExtension
import Canon.Lemmas.InfinityCat.Proofs.TensorInvariance

/-!
# Extending functors of two variables to Ind-completions

Let `j : X ⟶ A` and `j' : X' ⟶ A'` be Ind-completions along which restriction identifies the
functors to a cocomplete `E` that preserve small colimits with those that are right exact.  Then a
functor `X' × X ⟶ E` that is right exact in each variable has an extension to `A' × A` that
preserves small colimits in each variable, and two such are naturally equivalent: extend one
variable at a time; in the other one the property passes to all objects, as it is closed under
colimits of functors and holds at the generators.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 7.3.1.

## Main results

* `InfinityCat.mem_of_indCompletion`: properties of columns spread from the generators.
* `InfinityCat.exists_isBicocontinuousExtension`: existence.
* `InfinityCat.IsBicocontinuousExtension.areNaturallyEquivalent`: uniqueness.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry pre)

namespace InfinityCat

variable {X X' A A' E Y : SSet.{u}}

/-- A cocomplete quasicategory has finite colimits. -/
theorem hasFiniteColimits_of_isCocomplete [Quasicategory E] (hE : IsCocomplete.{w} E) :
    SSet.HasFiniteColimits E :=
  fun K _ p => hE K (fun _ => inferInstance) p

/-- Right exactness is invariant under natural equivalence. -/
theorem isRightExact_of_areNaturallyEquivalent [Quasicategory X] [Quasicategory E]
    (hE : SSet.HasFiniteColimits E) {f g : X ⟶ E} (hf : SSet.IsRightExact f)
    (e : AreNaturallyEquivalent f g) : SSet.IsRightExact g := by
  rw [isRightExact_iff_isColimitCocone] at hf ⊢
  obtain ⟨W, W₀, W₁, hW⟩ := e
  intro K hK c x hc
  obtain ⟨h, z, hp, hh⟩ := hasColimitsOfShape_of_hasFiniteColimits hE K (ι₀ ≫ c ≫ ι₁ ≫ W)
  rw [← W₁]
  exact IsColimitCocone.of_invertibleTransformation hc.1 W hW
    (by rw [W₀]; exact hf K c x hc) hh hp

/-- If the rows of `F : Y × A ⟶ E` preserve small colimits and the class `Q` of functors on `Y`
is closed under small colimits, then all columns of `F` lie in `Q` as soon as those at the
generators of an Ind-completion do. -/
theorem mem_of_indCompletion [Quasicategory A] [Quasicategory E] {j : X ⟶ A}
    (hj : IsIndCompletion.{w} j)
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    {F : Y ⊗ A ⟶ E}
    (hF : ∀ y : Y _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (SSet.const y) (𝟙 A) ≫ F))
    {Q : Set (((ihom Y).obj E) _⦋0⦌)}
    (hQ : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → ∀ (h : K ⊗ Δ[1] ⟶ (ihom Y).obj E)
      (x : ((ihom Y).obj E) _⦋0⦌), IsColimitCocone h x →
        (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ Q) → x ∈ Q)
    (hbase : ∀ x : X _⦋0⦌, SSet.diagramVertex (lift (𝟙 Y) (SSet.const (j.app _ x)) ≫ F) ∈ Q)
    (a : A _⦋0⦌) : SSet.diagramVertex (lift (𝟙 Y) (SSet.const a) ≫ F) ∈ Q := by
  have key : ∀ a, SSet.diagramVertex (lift (𝟙 Y) (SSet.const a) ≫ F) = (curry F).app _ a :=
    fun a => by
      refine Eq.trans ?_ (SSet.diagramVertex_homOfVertex_eq _)
      rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry]
  have hg : SSet.PreservesSmallColimits.{w} (curry F) :=
    (preservesSmallColimits_into_functors_iff hE _).2 fun y => by
      rw [comp_evalAt, MonoidalClosed.uncurry_curry]
      exact hF y
  rw [preservesSmallColimits_iff] at hg
  obtain ⟨_, _, -, -, -, hgen⟩ := hj
  refine hgen (fun a => SSet.diagramVertex (lift (𝟙 Y) (SSet.const a) ≫ F) ∈ Q) hbase
    (fun K hK p c _ hc hk => ?_) a
  rw [key]
  refine hQ K hK _ _ (hg K hK _ _ (isColimitCocone_of_sset hc)) fun k => ?_
  rw [← Category.assoc, ι₀_coconeCylinder, NatTrans.comp_app_apply, ← key]
  exact hk k

variable [Quasicategory X] [Quasicategory X'] [Quasicategory A] [Quasicategory A']
  [Quasicategory E]

omit [Quasicategory X] in
/-- **Existence.**  A functor of two variables that is right exact in each of them extends to
Ind-completions by one that preserves small colimits in each variable. -/
theorem exists_isBicocontinuousExtension {j : X ⟶ A} {j' : X' ⟶ A'}
    (hj : IsIndCompletion.{w} j) (hj' : IsIndCompletion.{w} j') (hEc : IsCocomplete.{w} E)
    (hR : ∃ R : (fullSubcomplex _ (cocontinuousMaps.{w} A E) : SSet.{u}) ⟶
        rightExactFunctors X E,
      R ≫ (rightExactFunctors X E).ι = (fullSubcomplex _ _).ι ≫ (pre j).app E ∧ IsEquivalence R)
    (hR' : ∃ R : (fullSubcomplex _ (cocontinuousMaps.{w} A' E) : SSet.{u}) ⟶
        rightExactFunctors X' E,
      R ≫ (rightExactFunctors X' E).ι = (fullSubcomplex _ _).ι ≫ (pre j').app E ∧
        IsEquivalence R)
    (m : X' ⊗ X ⟶ E) (h₁ : ∀ y : X _⦋0⦌, SSet.IsRightExact (lift (𝟙 X') (SSet.const y) ≫ m))
    (h₂ : ∀ x : X' _⦋0⦌, SSet.IsRightExact (lift (SSet.const x) (𝟙 X) ≫ m)) :
    ∃ e : A' ⊗ A ⟶ E, IsBicocontinuousExtension.{w} j' j m e := by
  have hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hEc hK
  have hEf := hasFiniteColimits_of_isCocomplete hEc
  obtain ⟨R, hRi, hRe⟩ := hR
  obtain ⟨R', hRi', hRe'⟩ := hR'
  -- the second variable
  obtain ⟨F, hF, eF⟩ := exists_rowExtension hRi hRe m fun x => by
    change SSet.IsRightExact _
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact h₂ x
  simp only [diagramVertex_mem_cocontinuousMaps_iff] at hF
  have hFcol : ∀ a : A _⦋0⦌, SSet.IsRightExact (lift (𝟙 X') (SSet.const a) ≫ F) := fun a => by
    have h := mem_of_indCompletion hj hE hF (Q := {G | SSet.IsRightExact (homOfVertex G)})
      (fun K hK h x hh hk => isRightExact_of_isColimitCocone_pointwise hEf (hE K hK) hh hk)
      (fun y => by
        rw [Set.mem_ofPred_eq, SSet.homOfVertex_diagramVertex_eq]
        refine isRightExact_of_areNaturallyEquivalent hEf (h₁ y) ?_
        have e := (eF.comp_left (lift (𝟙 X') (SSet.const y))).symm
        rwa [lift_whiskerLeft_assoc, SSet.const_comp] at e) a
    rwa [Set.mem_ofPred_eq, SSet.homOfVertex_diagramVertex_eq] at h
  -- the first variable
  obtain ⟨G, hG, eG⟩ := exists_rowExtension hRi' hRe' ((β_ A X').hom ≫ F) fun a => by
    change SSet.IsRightExact _
    rw [SSet.homOfVertex_diagramVertex_eq, ← Category.assoc, lift_braiding_hom]
    exact hFcol a
  simp only [diagramVertex_mem_cocontinuousMaps_iff] at hG
  have hGcol : ∀ a' : A' _⦋0⦌, SSet.PreservesSmallColimits.{w}
      (lift (𝟙 A) (SSet.const a') ≫ G) := fun a' => by
    have h := mem_of_indCompletion hj' hE hG (Q := cocontinuousMaps.{w} A E)
      (fun K hK h x hh hk => cocontinuousMaps_closed hE K hK h x hh hk)
      (fun x => by
        rw [diagramVertex_mem_cocontinuousMaps_iff]
        refine preservesSmallColimits_of_areNaturallyEquivalent hE (hF x) ?_
        have e := (eG.comp_left (lift (𝟙 A) (SSet.const x))).symm
        rwa [lift_whiskerLeft_assoc, SSet.const_comp, ← Category.assoc, lift_braiding_hom] at e)
      a'
    rwa [diagramVertex_mem_cocontinuousMaps_iff] at h
  refine ⟨(β_ A' A).hom ≫ G, ⟨fun a => ?_, fun a' => ?_⟩,
    areNaturallyEquivalent_iff_natEquiv.1 (AreNaturallyEquivalent.trans ?_ eF)⟩
  · rw [← Category.assoc, lift_braiding_hom]
    exact hG a
  · rw [← Category.assoc, lift_braiding_hom]
    exact hGcol a'
  · have e := eG.comp_left ((X' ◁ j) ≫ (β_ X' A).hom)
    have e₀ : ((X' ◁ j) ≫ (β_ X' A).hom) ≫ (A ◁ j') ≫ G = (j' ⊗ₘ j) ≫ (β_ A' A).hom ≫ G := by
      ext k p
      rfl
    rwa [e₀, Category.assoc, SymmetricCategory.symmetry_assoc] at e

omit [Quasicategory X] [Quasicategory X'] [Quasicategory A] [Quasicategory A'] in
/-- **Uniqueness.**  Two extensions of the same functor that preserve small colimits in each
variable are naturally equivalent. -/
theorem IsBicocontinuousExtension.areNaturallyEquivalent {j : X ⟶ A} {j' : X' ⟶ A'}
    (hR : ∃ R : (fullSubcomplex _ (cocontinuousMaps.{w} A E) : SSet.{u}) ⟶
        rightExactFunctors X E,
      R ≫ (rightExactFunctors X E).ι = (fullSubcomplex _ _).ι ≫ (pre j).app E ∧ IsEquivalence R)
    (hR' : ∃ R : (fullSubcomplex _ (cocontinuousMaps.{w} A' E) : SSet.{u}) ⟶
        rightExactFunctors X' E,
      R ≫ (rightExactFunctors X' E).ι = (fullSubcomplex _ _).ι ≫ (pre j').app E ∧
        IsEquivalence R)
    {m : X' ⊗ X ⟶ E} {e e' : A' ⊗ A ⟶ E} (he : IsBicocontinuousExtension.{w} j' j m e)
    (he' : IsBicocontinuousExtension.{w} j' j m e') : AreNaturallyEquivalent e e' := by
  obtain ⟨R, hRi, hRe⟩ := hR
  obtain ⟨R', hRi', hRe'⟩ := hR'
  exact areNaturallyEquivalent_of_biRestriction hRi hRe hRi' hRe' he.1 he'.1
    ((areNaturallyEquivalent_iff_natEquiv.2 he.2).trans
      (areNaturallyEquivalent_iff_natEquiv.2 he'.2).symm)

end InfinityCat
