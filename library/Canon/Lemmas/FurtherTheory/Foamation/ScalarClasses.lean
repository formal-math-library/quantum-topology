/-
Classes of the images of shifted identities under the 2-functors from the categorified quantum group
of gl_0 to foams.
-/
import Canon.KacMoody.CompletedShift
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.FurtherTheory.Foamation.ScalarFunctor
import Canon.Lemmas.FoamCategories.Foamation.OneSum
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.KacMoody.DividedPowerObject
import Canon.Lemmas.KTheory.SplitK0
import Canon.Lemmas.QuantumGroup.IdempotentedLift

/-!
# Classes of shifts of the empty web

* `FurtherTheory.Foamation.of_scalarFunctor`: the image of `1{t}` under the 2-functor that changes
  the shifts by `τ` has the class of the empty web shifted by `τ t`.
* `FurtherTheory.Foamation.exists_form`: a linear form on classes over `ℚ(q)` that takes the image
  of `1{t}` to `q` to the power `-τ t`.
* `FurtherTheory.Foamation.exists_eq_smul_one`: the identity spans the integral form for `gl_0`.
* `FurtherTheory.Foamation.exists_form_one`: linear forms on the quantum group of `gl_0` itself.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup FoamCat
open Idempotents (functorExtension₂ toKaroubi Karoubi)
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.Foamation

universe u

/-- The class of a sum with one summand is the class of the summand. -/
theorem of_oneSum {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    {a b : FormalSums (Shifted B)} (f : a.as ⟶ b.as) :
    KTheory.SplitK0.of ((toKaroubi _).obj (Shifted.oneSum f : a ⟶ b)) =
      (SplitGrothendieck.classOf f : (SplitGrothendieck.mk a.as : SplitGrothendieck (Shifted B)) ⟶
        SplitGrothendieck.mk b.as) :=
  KTheory.SplitK0.of_iso (eqToIso (Karoubi.ext rfl (by simp)))

section Field

variable (k : Type u) [Field k]

/-- The classes of the webs from the empty sequence of labels to itself. -/
abbrev EmptyClasses (n : ℕ) : Type _ :=
  (SplitGrothendieck.mk ⟨emptySequence k n⟩ : SplitGrothendieck (Shifted (NFoamDiagrams k n))) ⟶
    SplitGrothendieck.mk ⟨emptySequence k n⟩

/-- The empty web shifted by `t`. -/
abbrev emptyWeb (n : ℕ) (t : ℤ) :
    (sumsOf (emptySequence k n) : NFoam k n) ⟶ sumsOf (emptySequence k n) :=
  Shifted.oneSum (Shifted.Hom.mk (𝟙 (emptySequence k n)) t)

/-- The class of the empty web shifted by `t` is the `t`-th power of the variable. -/
theorem of_emptyWeb (n : ℕ) (t : ℤ) :
    KTheory.SplitK0.of ((toKaroubi _).obj (emptyWeb k n t)) =
      (LaurentPolynomial.T t : LaurentPolynomial ℤ) • (𝟙 _ : EmptyClasses k n) := by
  refine (of_oneSum _).trans (Eq.trans ?_ (congrArg (fun x : EmptyClasses k n =>
    (LaurentPolynomial.T t : LaurentPolynomial ℤ) • x) (of_oneSum (𝟙 _))).symm)
  refine Eq.trans ?_ (SplitGrothendieck.T_smul_classOfShiftedIdem (𝟙 (emptySequence k n)) 0 t (𝟙 _)
    (Category.id_comp _) (Grading.id_mem _)).symm
  exact (SplitGrothendieck.classOfShiftedIdem_congr _ (zero_add t) rfl _ _ (Category.id_comp _)
    (Grading.id_mem _)).symm

/-- The shift `1{t}` of the identity of the weight of `gl_0`, as the empty product of divided
powers. -/
def unitShift (t : ℤ) : Karoubi (glZeroWeight k ⟶ glZeroWeight k) :=
  have hα := (ReductiveDatum.gl 0).coroot_root
  have hQ0 (i : Fin (0 - 1)) : glQ k 0 i i = 0 := if_pos rfl
  (U.completedShift k (ReductiveDatum.gl 0).root (ReductiveDatum.gl 0).coroot (glQ k 0)
    (glBubble k 0) (glCartan 0) hα hQ0 (glQ_isWeightedHomogeneous k) 0 0 t).obj
    (U.dividedPower k (ReductiveDatum.gl 0).root (ReductiveDatum.gl 0).coroot (glQ k 0)
      (glBubble k 0) (glCartan 0) hα hQ0 (glQ_isWeightedHomogeneous k) [] 0 0
      (by simp [Udot.wtDiv]))

/-- The class of the image of `1{t}` is that of the empty web shifted by `τ t`. -/
theorem of_scalarFunctor (n : ℕ) (σ : k →+* k) (τ : ℤ →+ ℤ) (t : ℤ) :
    KTheory.SplitK0.of (((functorExtension₂ _ _).obj ((scalarFunctor n σ τ).mapFunctor
        (glZeroWeight k) (glZeroWeight k))).obj (unitShift k t)) =
      KTheory.SplitK0.of ((toKaroubi _).obj (emptyWeb k n (τ t))) := by
  have hp : (unitShift k t).p = 𝟙 (unitShift k t).X := by
    let _ := U.grading k (ReductiveDatum.gl 0).root (ReductiveDatum.gl 0).coroot (glQ k 0)
      (glBubble k 0) (glCartan 0) (ReductiveDatum.gl 0).coroot_root (fun _ => if_pos rfl)
      (glQ_isWeightedHomogeneous k)
    have e := U.translate_dividedPower (glCartan 0) (ReductiveDatum.gl 0).coroot_root
      (fun _ => if_pos rfl) (glQ_isWeightedHomogeneous k) [] 0 0 (by simp [Udot.wtDiv]) t
      (c := glBubble k 0)
    have h1 : U.divIdem k (ReductiveDatum.gl 0).root (ReductiveDatum.gl 0).coroot (glQ k 0)
        (glBubble k 0) [] 0 0 (by simp [Udot.wtDiv]) = 𝟙 _ :=
      divIdem_eq_id_of_le_one [] (by simp) 0 0 _
    suffices H : ∀ P : Karoubi (glZeroWeight k ⟶ glZeroWeight k), P = U.divPowObj k
        (ReductiveDatum.gl 0).root (ReductiveDatum.gl 0).coroot (glQ k 0) (glBubble k 0)
        (glCartan 0) _ _ _ [] 0 0 _ t → P.p = 𝟙 P.X from H _ e
    rintro _ rfl
    funext i j
    cases i
    cases j
    refine Subtype.ext (h1.trans (Eq.symm ?_))
    exact oneSum_id_apply (a := glZeroWeight k) (b := glZeroWeight k) _ _ _
  have hX : ((scalarFunctor n σ τ).mapFunctor (glZeroWeight k) (glZeroWeight k)).obj
      (unitShift k t).X = emptyWeb k n (τ t) := by
    refine congrArg (Mat_.mk PUnit) (funext fun _ => Prod.ext rfl ?_)
    exact congrArg τ (zero_add t)
  refine congrArg KTheory.SplitK0.of (Eq.trans ?_ (congrArg (toKaroubi _).obj hX))
  refine Idempotents.Karoubi.ext rfl ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (congrArg (scalarFunctor n σ τ).map₂ hp).trans ((scalarFunctor n σ τ).map₂_id _)

end Field

/-- The structure of `ℚ(q)` over `ℤ[T, T⁻¹]` in which `T` is `q⁻¹`. -/
abbrev inverseAlgebra : Algebra (LaurentPolynomial ℤ) (RatFunc ℚ) :=
  (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate⁻¹).toAlgebra

attribute [local instance] inverseAlgebra

/-- An additive map that takes multiples by powers of the variable to multiples is linear. -/
def linearOfShift {M A : Type*} [AddCommGroup M] [Module (LaurentPolynomial ℤ) M] [CommRing A]
    [Algebra (LaurentPolynomial ℤ) A] (l : M →+ A)
    (h : ∀ (s : ℤ) (x : M), l ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • x) =
      algebraMap (LaurentPolynomial ℤ) A (LaurentPolynomial.T s) * l x) :
    M →ₗ[LaurentPolynomial ℤ] A where
  toFun := l
  map_add' := map_add l
  map_smul' p x := by
    induction p using LaurentPolynomial.induction_on' with
    | add p p' hp hp' => rw [add_smul, map_add, hp, hp', RingHom.id_apply, RingHom.id_apply,
        RingHom.id_apply, add_smul]
    | C_mul_T s z =>
      rw [show LaurentPolynomial.C z = (z : LaurentPolynomial ℤ) from eq_intCast _ z, mul_smul,
        Int.cast_smul_eq_zsmul, map_zsmul, h, RingHom.id_apply, zsmul_eq_mul, Algebra.smul_def,
        map_mul, map_intCast, mul_assoc]

/-- A linear form on classes over `ℚ(q)` takes the identity of the empty sequence to `1` and the
image of `1{t}` to `q` to the power `-τ t`. -/
theorem exists_form (n : ℕ) (σ : ℚ →+* ℚ) (τ : ℤ →+ ℤ) :
    ∃ L : TensorProduct (LaurentPolynomial ℤ) (RatFunc ℚ) (EmptyClasses ℚ n) →ₗ[RatFunc ℚ]
        RatFunc ℚ,
      L (1 ⊗ₜ 𝟙 _) = 1 ∧ ∀ t : ℤ,
        L (1 ⊗ₜ KTheory.SplitK0.of (((functorExtension₂ _ _).obj ((scalarFunctor n σ τ).mapFunctor
          (glZeroWeight ℚ) (glZeroWeight ℚ))).obj (unitShift ℚ t))) =
            ((Udot.indeterminate⁻¹ ^ τ t : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  let a : NFoam ℚ n := sumsOf (emptySequence ℚ n)
  have ha : eraseObject (FoamTwoCategory.label (underObj a)) = some [] := by
    simp [a, eraseObject, eraseZeros]
    exact ⟨_, rfl, by simp⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : GradedCharacter (underObj a) (underObj a) (RatFunc ℚ),
      χ.val (𝟙 (𝟙 (underObj a))) = 1 :=
    ⟨EmptySequence.character ha (RatFunc ℚ), GradedCharacter.val_id _ _ fun h =>
      id_id_emptySequence_ne_zero ℚ n ((Limits.IsZero.iff_id_eq_zero _).1 h)⟩
  let q := (Udot.indeterminate⁻¹ : (RatFunc ℚ)ˣ)
  have hT : ∀ s : ℤ, algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ) (LaurentPolynomial.T s) =
      ((q ^ s : (RatFunc ℚ)ˣ) : RatFunc ℚ) := fun s => by
    simp [RingHom.algebraMap_toAlgebra, UdotOver.laurentEval, q]
  let l : EmptyClasses ℚ n →ₗ[LaurentPolynomial ℤ] RatFunc ℚ :=
    linearOfShift (χ.classValue q) fun s x => (χ.classValue_T_smul q s x).trans
      (congrArg (· * χ.classValue q x) (hT s).symm)
  have hl (t : ℤ) : l (KTheory.SplitK0.of ((toKaroubi _).obj (emptyWeb ℚ n t))) =
      ((q ^ t : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    refine (χ.classValue_of q _).trans ?_
    refine (Fintype.sum_unique (fun p : PUnit => χ.weighted q
      (((toKaroubi _).obj (emptyWeb ℚ n t)).p p p))).trans ?_
    show ((q ^ t : (RatFunc ℚ)ˣ) : RatFunc ℚ) * χ.val _ = _
    refine (congrArg (_ * ·) ((congrArg χ.val (oneSum_id_apply (a := a) (b := a) _ _ _)).trans
      hχ)).trans ?_
    exact mul_one _
  refine ⟨l.liftBaseChange (RatFunc ℚ), ?_, fun t => ?_⟩
  · refine (LinearMap.liftBaseChange_tmul _ _ _ _).trans ((one_smul _ _).trans ((hl 0).trans ?_))
    rw [zpow_zero, Units.val_one]
  · refine (LinearMap.liftBaseChange_tmul _ _ _ _).trans ((one_smul _ _).trans ?_)
    exact (congrArg l (of_scalarFunctor ℚ n σ τ t)).trans (hl _)

/-- A power of the variable times the empty product of divided powers is the same power of `q` times
the identity. -/
theorem val_T_smul_divWord_nil (s : ℤ)
    (h0 : (0 : Fin 0 → ℤ) + Udot.wtDiv (ReductiveDatum.gl 0).root [] = 0) :
    ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • (AUdot.divWord (glCartan 0)
      (ReductiveDatum.gl 0).root (ReductiveDatum.gl 0).coroot [] 0 0 h0)).1 =
        ((Udot.indeterminate ^ s : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (AUdot.one (glCartan 0)
          (ReductiveDatum.gl 0).root (ReductiveDatum.gl 0).coroot 0).1 :=
  congrArg₂ (fun (r : RatFunc ℚ) (x : AUdot.Hom (glCartan 0) (ReductiveDatum.gl 0).root
    (ReductiveDatum.gl 0).coroot 0 0) => r • x.1) (UdotOver.laurentEval_T _ _ s)
      (AUdotOver.divWord_nil _ _ _ _ _ 0 h0)

/-- The integral form of the idempotented quantum group of `gl_0` is spanned by the identity. -/
theorem exists_eq_smul_one (x : AUdot.Hom (glCartan 0) (ReductiveDatum.gl 0).root
      (ReductiveDatum.gl 0).coroot 0 0) :
    ∃ p : LaurentPolynomial ℤ, x = p • AUdot.one _ _ _ 0 := by
  induction x using AUdot.induction_on with
  | divWord s hs =>
    cases s with
    | nil => exact ⟨1, (AUdotOver.divWord_nil _ _ _ _ _ 0 hs).trans (one_smul _ _).symm⟩
    | cons l s => exact l.2.1.elim0
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨p', rfl⟩ := hy
    exact ⟨p + p', (add_smul _ _ _).symm⟩
  | smul c x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨c * p, smul_smul _ _ _⟩

/-- Linear forms on the weight spaces of the idempotented quantum group of `gl_0` take the
identities to `1`. -/
theorem exists_form_one :
    ∃ ε : ∀ lam mu : Fin 0 → ℤ, Udot.Hom (glCartan 0) (ReductiveDatum.gl 0).root
        (ReductiveDatum.gl 0).coroot lam mu →ₗ[RatFunc ℚ] RatFunc ℚ,
      ∀ lam, ε lam lam (AUdot.one _ _ _ lam).1 = 1 := by
  let φ : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin (0 - 1)) →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (RatFunc ℚ) := FreeAlgebra.lift _ fun l => l.2.elim0
  have hv (lam : Fin 0 → ℤ) : ∀ a ∈ UdotOver.relIdeal (glCartan 0) (ReductiveDatum.gl 0).root
      (ReductiveDatum.gl 0).coroot (RatFunc ℚ) Udot.indeterminate lam, φ a 1 = 0 := fun a ha =>
    UdotOver.rep_apply_eq_zero_of_mem_relIdeal φ (fun _ => ⊤) (fun i => i.elim0)
      (fun s => s.2.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun _ i => i.elim0)
      (lam := lam) trivial ha
  exact ⟨fun lam mu => (UdotOver.evalFrom φ lam 1 (hv lam)).comp (UdotOver.valₗ _ _ _ _ _ lam mu),
    fun lam => congrFun (congrArg DFunLike.coe (map_one φ)) 1⟩

end FurtherTheory.Foamation
