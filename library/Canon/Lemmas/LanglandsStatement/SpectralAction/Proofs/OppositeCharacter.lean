import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionCharacter
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ExponentialAddition
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.ShiftedInverses

/-!
# The opposite of a root character

The opposite of a root character is a root character, for the opposite trace.  The exponential
crystals of a function and of its opposite are inverse to each other: their product is the inverse
image of the exponential crystal along the sum, a constant.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.3, footnote 6.

## Main results

* `LanglandsStatement.IsRootCharacter.neg`: the opposite character.
* `LanglandsStatement.IsExponentialDModule.isTensorWith_lineNegation`: the inverse crystal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra SSet Simplicial InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf qcohProj qcohMonoidal)

namespace LanglandsStatement

section Character

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom]

/-- The opposite of a trace is a trace. -/
theorem IsCechTrace.neg {U₀ U₁ : C.left.Opens} {t : Γ(Scheme.canonicalBundle C.hom, U₀ ⊓ U₁) → k}
    (ht : IsCechTrace U₀ U₁ t) : IsCechTrace U₀ U₁ fun x => -t x where
  isAffineOpen₀ := ht.isAffineOpen₀
  isAffineOpen₁ := ht.isAffineOpen₁
  sup_eq_top := ht.sup_eq_top
  map_add x y := by rw [ht.map_add, neg_add]
  map_smul a x := by rw [ht.map_smul, mul_neg]
  surjective := neg_surjective.comp ht.surjective
  eq_zero_iff x := neg_eq_zero.trans (ht.eq_zero_iff x)

/-- The value of the opposite of a function. -/
theorem lineValue_comp_lineNegation {Y : ClassicalPrestack k}
    (χ : Y.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory) (y : Y.obj) :
    lineValue (BasedFunctor.comp χ (lineNegation k)) y = -lineValue χ y :=
  map_neg (eqToHom (χ.w_obj y)).hom _

/-- **The opposite of a root character** is a root character. -/
theorem IsRootCharacter.neg [IsAlgClosed k] [CharZero k] {H X : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {P : Pinning k H X}
    {F : SchemeTorsor P.toBorelTorus.torusGroup C}
    {χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
    (hχ : IsRootCharacter P F χ) :
    IsRootCharacter P F (BasedFunctor.comp χ (lineNegation k)) := by
  obtain ⟨κ, U₀, U₁, t, ht, r, hr, hsum⟩ := (isRootCharacter_iff hG).1 hχ
  refine (isRootCharacter_iff hG).2
    ⟨κ, U₀, U₁, fun x => -t x, ht.neg, fun α A => -r α A, fun α => ?_, fun A => ?_⟩
  · obtain ⟨ξ, a, ha, hA⟩ := hr α
    refine ⟨ξ, a, ha, fun A => ?_⟩
    obtain ⟨f₀, f₁, n, c, s, h₀, h₁, hd, hs⟩ := hA A
    exact ⟨f₀, f₁, n, c, s, h₀, h₁, hd, by simp only [hs, neg_smul, Finset.sum_neg_distrib]⟩
  · rw [lineValue_comp_lineNegation, hsum]
    exact (finsum_neg_distrib _).symm

end Character

variable {k : Type u} [Field k] [CharZero k]

/-- Products of two sheaves, as values of a functor. -/
theorem isTensorWith_const_of_isTensorOf {Z : Prestack k} {x y z : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorOf (qcohProj Z) ![x.1, y.1] z.1) :
    IsTensorWith y (SSet.const x : Δ[0] ⟶ QCoh Z) (SSet.const z) := by
  have := quasicategory_dgAlgebra k
  let C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Z
  let U := underlyingToColours C
  have : U.IsEquivalence := isEquivalence_underlyingToColours C
  obtain ⟨z', hz'⟩ := MainEquivalence.VacuumUnique.exists_isTensorWith_const x y
  obtain ⟨i⟩ := hz'.nonempty_objColour_iso (isCoCartesianFamily_moduleFamilyProj k)
  obtain ⟨j⟩ := (isTensorOf_pair_iff (C := C)).1 h
  exact MainEquivalence.VacuumUnique.isTensorWith_const_congr hz' ⟨.refl _⟩ ⟨.refl _⟩
    ⟨U.preimageIso (i.symm ≪≫ j.symm)⟩

/-- **The exponential crystal of the opposite function** is the inverse of the exponential
crystal. -/
theorem IsExponentialDModule.isTensorWith_lineNegation
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialDModule e) :
    IsTensorWith ((underlyingPullback (deRhamMap (lineNegation k))).app _ e)
      (SSet.const e : Δ[0] ⟶ QCoh (affineLine k).deRham)
      (SSet.const (structureSheaf (affineLine k).deRham)) := by
  -- the line of the points `(x, -x)` of the plane, on which the sum of the coordinates is zero
  let δ : forget (CommAlgCat.{u} k) ⟶
      FunctorToTypes.prod (forget (CommAlgCat.{u} k)) (forget (CommAlgCat.{u} k)) :=
    { app := fun A => ↾fun x : A => ((x, -x) : A × A)
      naturality := fun S T f => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact congrArg (Prod.mk (f.hom x)) (map_neg f.hom x).symm }
  let o : FunctorToTypes.prod (forget (CommAlgCat.{u} k)) (forget (CommAlgCat.{u} k)) ⟶
      forget (CommAlgCat.{u} k) :=
    { app := fun A => ↾fun _ : A × A => (0 : A)
      naturality := fun S T f => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact (map_zero f.hom).symm }
  have key {α : FunctorToTypes.prod (forget (CommAlgCat.{u} k)) (forget (CommAlgCat.{u} k)) ⟶
      forget (CommAlgCat.{u} k)}
      {G : (affineLine k).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
      (h : BasedFunctor.comp (ofFunctorMap δ) (ofFunctorMap α) = G) :
      (underlyingPullback (deRhamMap (ofFunctorMap δ))).app _
          ((underlyingPullback (deRhamMap (ofFunctorMap α))).app _ e) =
        (underlyingPullback (deRhamMap G)).app _ e :=
    h ▸ pullback_twist (ofFunctorMap α) (ofFunctorMap δ) e
  have h₀ := key (α := FunctorToTypes.prod.fst) (G := BasedFunctor.id _)
    (basedFunctor_ext_obj fun _ => rfl)
  have h₁ := key (α := FunctorToTypes.prod.snd) (G := lineNegation k)
    (basedFunctor_ext_obj fun _ => rfl)
  have h₂ := (key (α := addition k) (G := BasedFunctor.comp (ofFunctorMap δ) (ofFunctorMap o))
    (basedFunctor_ext_obj fun ⟨A, x⟩ =>
      congrArg (Sigma.mk A) (add_neg_cancel (show A from x)))).trans (key (α := o) rfl).symm
  -- the inverse image along zero
  have ho := pullback_planeToSpec e (t := MvPolynomial.C 0) (χ := o) fun S x => by
    rw [MvPolynomial.aeval_C, map_zero]
    rfl
  have pull {W W' : Prestack k} (f : W' ⟶ W) {x : (QCoh W : SSet.{u + 1}) _⦋0⦌}
      (i : Nonempty (hoObj (structureSheaf W) ≅ hoObj x)) :
      Nonempty (hoObj (structureSheaf W') ≅ hoObj ((underlyingPullback f).app _ x)) := by
    obtain ⟨j⟩ := nonempty_iso_classesMap (underlyingPullback f) i.some
    exact ⟨eqToIso (congrArg hoObj (Prestack.underlyingPullback_structureSheaf f)).symm ≪≫ j⟩
  obtain ⟨j⟩ := pull (deRhamMap (ofFunctorMap δ)) (pull (deRhamMap (ofFunctorMap (planeToSpec k)))
    (he.nonempty_linePullback_C_iso 0))
  refine isTensorWith_const_of_isTensorOf (isTensorOf_congr
    (isTensorOf_pullback (deRhamMap (ofFunctorMap δ)) he.isTensorOf_addition)
    ⟨eqToIso (congrArg hoObj (h₀.trans ?_))⟩ ⟨eqToIso (congrArg hoObj h₁)⟩
    ⟨eqToIso (congrArg hoObj (h₂.trans (congrArg _ ho.symm))) ≪≫ j.symm⟩)
  exact congrArg (fun F => F.app (Opposite.op ⦋0⦌) e) (Prestack.underlyingPullback_id _)

end LanglandsStatement

end
