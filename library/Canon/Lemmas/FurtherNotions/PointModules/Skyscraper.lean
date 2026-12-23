import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangePolynomialAt
import Canon.Lemmas.DerivedGeometry.DGModule.TensorPolynomial
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.InfinityCat.AdjunctionValue
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Lemmas.FurtherNotions.PointModules.BaseChange

/-!
# Skyscrapers and their pullbacks

Let `f` be a map of affine prestacks from `Spec S` to `Spec R`.  The sheaf on `Spec R` whose module
is `S`, as a module over `R`, does not pull back to zero along `f`.  It does along every map of
affine prestacks where a function on `Spec R` that vanishes along `f` is invertible.  On the affine
line it is the skyscraper at a point, whose pullbacks to all other points vanish.

## Main results

* `FurtherNotions.PointModules.exists_isZero_baseChange`: modules.
* `FurtherNotions.PointModules.exists_isZero_pullback`: sheaves on affine prestacks.
* `FurtherNotions.PointModules.exists_isZero_pullback_line`: the points of the affine line.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DGModule CommDGAlgCat
  Limits

noncomputable section

namespace FurtherNotions.PointModules

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A module on which a unit acts as zero is zero. -/
theorem isZero_of_scalarEnd_eq {M : hoFunctor.obj (moduleCategory R)} {r : zeroHomology R.1}
    (hr : IsUnit r) (h : scalarEnd r M = scalarEnd 0 M) : IsZero M := by
  obtain ⟨P, rfl⟩ := exists_hoObj_eq M
  obtain ⟨s, hs⟩ := hr.exists_left_inv
  have h₀ : (1 : zeroHomology R.1) • homId P.toDGModule =
      (0 : zeroHomology R.1) • homId P.toDGModule := by
    rw [← hs, mul_smul, hoClass_bijective.1
      (((scalarEnd_moduleObject r).symm.trans h).trans (scalarEnd_moduleObject 0)), ← mul_smul,
      mul_zero]
  have h₁ : ∀ {Q : SemifreeModule R.1.obj} (y : homHomology P.toDGModule Q.toDGModule 0), y = 0 :=
    fun y => by
      rw [← one_smul (zeroHomology R.1) y, ← homComp_smul_homId, h₀, homComp_smul_homId]
      exact zero_smul (zeroHomology R.1) y
  have h₂ : ∀ {Q : SemifreeModule R.1.obj} (y : homHomology Q.toDGModule P.toDGModule 0), y = 0 :=
    fun y => by
      rw [← one_smul (zeroHomology R.1) y, smul_eq_homComp, h₀, ← smul_eq_homComp]
      exact zero_smul (zeroHomology R.1) y
  refine ⟨fun Y => ?_, fun Y => ?_⟩ <;> obtain ⟨Q, rfl⟩ := exists_hoObj_eq Y <;>
    refine ⟨⟨⟨hoClass 0⟩, fun f => ?_⟩⟩ <;> obtain ⟨y, rfl⟩ := hoClass_bijective.2 f
  · rw [h₁ y]
    rfl
  · rw [h₂ y]
    rfl

/-- **A module at one point**: for a map `φ : R → S` with `S` not zero there is a module over `R`
whose base change along `φ` is not zero, while it is zero along every map that carries a class in
the kernel of `φ` to a unit. -/
theorem exists_isZero_baseChange [Nontrivial S.1.zeroHomology] (φ : R.1 ⟶ S.1) :
    ∃ M : hoFunctor.obj (moduleCategory R),
      ¬IsZero ((hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj M) ∧
      ∀ {T : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ψ : R.1 ⟶ T.1) (t : zeroHomology R.1),
        zeroHomologyMap φ t = 0 → IsUnit (zeroHomologyMap ψ t) →
          IsZero ((hoFunctor.map (moduleCategoryBaseChange ψ)).toFunctor.obj M) := by
  obtain ⟨F, F₁, G, hF, hFm, hF₁, -, hqR, hqS, ⟨adj⟩⟩ := exists_transport_restriction φ
  obtain rfl : F₁ = InfinityCat.underlyingMap F hFm.1 := by
    rw [← cancel_mono (underlying (modProj (algebraVertex S))).ι, hF₁,
      InfinityCat.underlyingMap_ι]
  obtain ⟨i⟩ := (areNaturallyEquivalent_underlyingMap_baseChange φ hF hFm).nonempty_iso_hoFunctor
  obtain ⟨r₀⟩ := (LanglandsTheory.RankOne.isRightAdjointValueAt_of_adjunction adj
    (unitObject S)).nonempty_representableBy
  let r := r₀.ofIso (Functor.isoWhiskerRight (NatIso.op i.symm) (yoneda.obj (hoObj (unitObject S))))
  let Φ := (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  let M : hoFunctor.obj (moduleCategory R) := hoObj (G.app _ (unitObject S))
  -- classes with the same image along `φ` act alike
  have key : ∀ s t, Φ.map (scalarEnd s M) = Φ.map (scalarEnd t M) → scalarEnd s M = scalarEnd t M :=
    fun s t h => r.homEquiv.injective ((r.homEquiv_eq _).trans
      (Eq.trans (congrArg (· ≫ r.homEquiv (𝟙 _)) h) (r.homEquiv_eq _).symm))
  have hM : ¬IsZero M := fun h => by
    have e := moduleBaseChangeUnitShiftIso φ 0
    rw [SemifreeModule.unit_shift_zero, SemifreeModule.unit_shift_zero] at e
    refine zero_ne_one (bijective_scalarEnd_unitObject (R := S).1 ?_)
    exact (cancel_epi e.inv).1 (r.homEquiv.symm.injective (h.eq_of_tgt _ _))
  refine ⟨M, fun h => hM (isZero_of_scalarEnd_eq isUnit_one (key 1 0 (h.eq_of_src _ _))),
    fun ψ t h₀ h₁ => isZero_of_scalarEnd_eq h₁ ?_⟩
  rw [← map_zero (zeroHomologyMap ψ), ← map_baseChange_scalarEnd, ← map_baseChange_scalarEnd]
  refine congrArg _ (key t 0 ?_)
  simp only [Φ, map_baseChange_scalarEnd, h₀, map_zero]

/-- A sheaf on an affine prestack pulls back to zero along a map of affine prestacks if and only if
the base change of its module is zero. -/
theorem isZero_pullback_iff {φ : R.1 ⟶ S.1}
    {f : Prestack.Spec ((toAnimated k).app _ (algebraVertex S)) ⟶
      Prestack.Spec ((toAnimated k).app _ (algebraVertex R))}
    (hf : Prestack.IsMapOfAlgebraEdge ((algebraEdge φ).map (toAnimated k)) f)
    (F : (Prestack.QCoh (Prestack.Spec ((toAnimated k).app _ (algebraVertex R))) :
      SSet.{u + 1}) _⦋0⦌) :
    IsZero (hoObj ((Prestack.underlyingPullback f).app _ F)) ↔
      IsZero ((hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj
        (hoObj ((Prestack.underlyingEvaluation _
          (Prestack.Spec.dgIdentityPoint (algebraVertex R))).app _ F))) := by
  obtain ⟨-, -, hS⟩ :=
    SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint (algebraVertex S)
  obtain ⟨-, -, hR⟩ :=
    SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint (algebraVertex R)
  have := hR.1
  have := hS.2.1
  obtain ⟨i⟩ := (areNaturallyEquivalent_pullback_spec hf).nonempty_iso_hoFunctor
  have := isEquivalence_hoFunctor_map hS
  let V := (hoFunctor.map (Prestack.underlyingEvaluation _
    (Prestack.Spec.dgIdentityPoint (algebraVertex S)))).toFunctor
  refine Iff.trans ⟨fun h => ?_, IsZero.of_full_of_faithful_of_isZero V _⟩
    (i.app (hoObj F)).isZero_iff
  exact IsZero.of_full_of_faithful_of_isZero V.inv _ (h.of_iso (V.asEquivalence.unitIso.app _).symm)

/-- **A sheaf at one point**: for a map `f` from `Spec S` to `Spec R` with `S` not zero there is a
sheaf on `Spec R` whose pullback along `f` is not zero, while it is zero along every map where a
function that vanishes along `f` is invertible. -/
theorem exists_isZero_pullback [Nontrivial S.1.zeroHomology] {φ : R.1 ⟶ S.1}
    {f : Prestack.Spec ((toAnimated k).app _ (algebraVertex S)) ⟶
      Prestack.Spec ((toAnimated k).app _ (algebraVertex R))}
    (hf : Prestack.IsMapOfAlgebraEdge ((algebraEdge φ).map (toAnimated k)) f) :
    ∃ F : (Prestack.QCoh (Prestack.Spec ((toAnimated k).app _ (algebraVertex R))) :
        SSet.{u + 1}) _⦋0⦌,
      ¬IsZero (hoObj ((Prestack.underlyingPullback f).app _ F)) ∧
      ∀ {T : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ψ : R.1 ⟶ T.1)
        (g : Prestack.Spec ((toAnimated k).app _ (algebraVertex T)) ⟶
          Prestack.Spec ((toAnimated k).app _ (algebraVertex R))) (t : zeroHomology R.1),
        Prestack.IsMapOfAlgebraEdge ((algebraEdge ψ).map (toAnimated k)) g →
          zeroHomologyMap φ t = 0 → IsUnit (zeroHomologyMap ψ t) →
            IsZero (hoObj ((Prestack.underlyingPullback g).app _ F)) := by
  obtain ⟨M, hM₀, hM₁⟩ := exists_isZero_baseChange φ
  have := isEquivalence_hoFunctor_map
    (SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint (algebraVertex R)).2.2
  let V := (hoFunctor.map (Prestack.underlyingEvaluation _
    (Prestack.Spec.dgIdentityPoint (algebraVertex R)))).toFunctor
  obtain ⟨F, hF⟩ : ∃ F, hoObj F = V.objPreimage M := ⟨(V.objPreimage M).as.as, rfl⟩
  have e : V.obj (hoObj F) ≅ M := eqToIso (congrArg V.obj hF) ≪≫ V.objObjPreimageIso M
  exact ⟨F, fun h => hM₀ ((Functor.mapIso _ e).isZero_iff.1 ((isZero_pullback_iff hf F).1 h)),
    fun ψ g t hg h₀ h₁ => (isZero_pullback_iff hg F).2
      ((Functor.mapIso _ e).isZero_iff.2 (hM₁ ψ t h₀ h₁))⟩

/-- The value of polynomials at a point of the affine line. -/
def lineValue (a : k) : (polynomialDGAlgebra k 1).1 ⟶ (groundSemifree k).1 :=
  CommDGAlgCat.ofZeroCyclesHom
    (MvPolynomial.aeval fun _ : Fin 1 => algebraMap k (zeroCycles (groundSemifree k).1) a)

omit [Algebra ℚ k] in
/-- The value of a polynomial at a point. -/
theorem zeroHomologyMap_lineValue (a : k) (p : MvPolynomial (Fin 1) k) :
    zeroHomologyMap (lineValue a) (CommDGAlgCat.toZeroHomology (polynomialDGAlgebra k 1).1
      ⟨p, mem_degreeZeroDeg_zero p, rfl⟩) = algebraMap k _ (MvPolynomial.aeval (fun _ => a) p) :=
  (congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext (congrArg Subtype.val
    (MvPolynomial.aeval_algebraMap_apply (B := zeroCycles (groundSemifree k).1)
      (fun _ : Fin 1 => a) p)))).trans
    ((CommDGAlgCat.toZeroHomology (groundSemifree k).1).commutes _)

/-- **The skyscraper at a point of the affine line**: its pullback to that point is not zero, and
its pullbacks to all other points are. -/
theorem exists_isZero_pullback_line [Nontrivial k] {a : k}
    {f : Prestack.Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))) ⟶
      Prestack.Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))}
    (hf : Prestack.IsMapOfAlgebraEdge ((algebraEdge (lineValue a)).map (toAnimated k)) f) :
    ∃ F : (Prestack.QCoh (Prestack.Spec ((toAnimated k).app _ (algebraVertex
        (polynomialDGAlgebra k 1)))) : SSet.{u + 1}) _⦋0⦌,
      ¬IsZero (hoObj ((Prestack.underlyingPullback f).app _ F)) ∧
      ∀ (b : k) (g : Prestack.Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))) ⟶
          Prestack.Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))),
        Prestack.IsMapOfAlgebraEdge ((algebraEdge (lineValue b)).map (toAnimated k)) g →
          IsUnit (b - a) → IsZero (hoObj ((Prestack.underlyingPullback g).app _ F)) := by
  have := (bijective_algebraMap_zeroHomology_scalars (k := k)).1.nontrivial
  obtain ⟨F, h₀, h₁⟩ := exists_isZero_pullback hf
  refine ⟨F, h₀, fun b g hg hb => h₁ (lineValue b) g (CommDGAlgCat.toZeroHomology _
    ⟨MvPolynomial.X 0 - MvPolynomial.C a, mem_degreeZeroDeg_zero _, rfl⟩) hg ?_ ?_⟩ <;>
    rw [zeroHomologyMap_lineValue, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  · rw [Algebra.algebraMap_self_apply, sub_self, map_zero]
  · exact hb.map _

end FurtherNotions.PointModules

end
