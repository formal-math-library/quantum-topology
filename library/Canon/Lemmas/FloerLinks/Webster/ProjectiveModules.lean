import Canon.Lemmas.FloerLinks.Webster.DerivedClass
import Canon.Lemmas.FloerLinks.Webster.ClassScale
import Canon.Lemmas.FloerLinks.Webster.EulerShift
import Canon.Lemmas.GradedModule.Cokernel
import Canon.Lemmas.KLR.TensorProductK0

/-!
# Projective modules of a block and additive invariants

The projective objects among the finite-dimensional graded modules over a block are the finitely
generated projective ones, so additive invariants of them factor through the Grothendieck group of
the block with degrees in units of `1 / D`.

## Main definitions

* `FloerLinks.Webster.projToMod`, `FloerLinks.Webster.projObj`
* `FloerLinks.Webster.k0Series`

## Main results

* `FloerLinks.Webster.projective_iff`, `FloerLinks.Webster.pieceSeries_projObj`
* `FloerLinks.Webster.exists_mul_pieceSeries_eq_sum`
-/

universe u v

open CategoryTheory Limits

open scoped LaurentPolynomial

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- The finite-dimensional modules are the finitely generated ones. -/
theorem isFiniteDimensional_iff_finite (M : GradedModuleCatB (grading C Q D ls ν)) :
    GradedModuleCatB.isFiniteDimensional k (grading C Q D ls ν) M ↔
      Module.Finite (TensorProductAlgebra Q ls ν) M := by
  have : Module.Finite k (TensorProductAlgebra Q ls ν) :=
    TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
  constructor
  · intro (h : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) M))
    let _ : Module (TensorProductAlgebra Q ls ν)
        (RestrictScalars k (TensorProductAlgebra Q ls ν) M) :=
      RestrictScalars.moduleOrig k _ M
    exact Module.Finite.of_restrictScalars_finite k _
      (RestrictScalars k (TensorProductAlgebra Q ls ν) M)
  · intro (h : Module.Finite (TensorProductAlgebra Q ls ν) M)
    let _ : Module (TensorProductAlgebra Q ls ν)
        (RestrictScalars k (TensorProductAlgebra Q ls ν) M) :=
      RestrictScalars.moduleOrig k _ M
    have : Module.Finite (TensorProductAlgebra Q ls ν)
        (RestrictScalars k (TensorProductAlgebra Q ls ν) M) := h
    exact Module.Finite.trans (TensorProductAlgebra Q ls ν)
      (RestrictScalars k (TensorProductAlgebra Q ls ν) M)

/-- The projective objects are the modules that are projective over the block. -/
theorem projective_iff (P : Mod C Q D ls ν) :
    Projective P ↔ Module.Projective (TensorProductAlgebra Q ls ν) P.obj :=
  GradedModuleCatB.projective_iff_of_forall_iff_finite isFiniteDimensional_iff_finite P

variable (C Q D ls ν) in
/-- A finitely generated projective graded module as a finite-dimensional one. -/
noncomputable def projToMod :
    (GradedModuleCatB.isFGProjective (grading C Q D ls ν)).FullSubcategory ⥤ Mod C Q D ls ν :=
  ObjectProperty.lift _ (ObjectProperty.ι _) fun M => (isFiniteDimensional_iff_finite M.obj).2
    M.property.1

instance : (projToMod C Q D ls ν).Additive where
  map_add := rfl

variable (C Q D) in
/-- The projective module of a triple, with degrees in units of `1 / D`. -/
noncomputable def projObj (t : StendhalTriple ls ν) : Mod C Q D ls ν :=
  (projToMod C Q D ls ν).obj (TensorProductAlgebra.projModule (form C D) (symmetrizer C D) Q ls t)

/-- Its pieces have the dimensions of `gram`. -/
theorem pieceSeries_projObj (s t : StendhalTriple ls ν) :
    pieceSeries s (projObj C Q D t) = gram C Q D ls s t := by
  refine qSeries_ext fun j => ?_
  rw [coeff_pieceSeries, coeff_gram, gramDim]
  refine congrArg Nat.cast (LinearEquiv.finrank_eq ?_)
  let es := TensorProductAlgebra.idem Q ls s
  let et := TensorProductAlgebra.idem Q ls t
  let val : pieceSubspace C Q D ls s j (projObj C Q D t) → TensorProductAlgebra Q ls ν :=
    fun x => (show IdemModule.carrier (Matrix.of fun _ _ : Unit => et) from ofVector x.1).1 ()
  have hfix : ∀ x, es * val x = val x := fun x => congrArg
    (fun z : IdemModule.carrier (Matrix.of fun _ _ : Unit => et) => z.1 ()) x.2.2
  have hright : ∀ x, val x * et = val x := fun x =>
    (Fintype.sum_unique (ι := Unit) fun u => (show IdemModule.carrier
      (Matrix.of fun _ _ : Unit => et) from ofVector x.1).1 u * et).symm.trans
      (congrFun (IdemModule.mem_carrier.1 (show IdemModule.carrier
        (Matrix.of fun _ _ : Unit => et) from ofVector x.1).2) ())
  have hdeg : ∀ x, val x ∈ grading C Q D ls ν j := fun x => by
    have h := x.2.1 ()
    rwa [sub_zero] at h
  have hcut : ∀ y ∈ (grading C Q D ls ν j).map (cutMap Q ls s t),
      es * y = y ∧ y * et = y ∧ y ∈ grading C Q D ls ν j := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show es * (es * x * et) = es * x * et
      rw [← mul_assoc, ← mul_assoc, TensorProductAlgebra.idem_mul_idem Q ls s]
    · show es * x * et * et = es * x * et
      rw [mul_assoc (es * x), TensorProductAlgebra.idem_mul_idem Q ls t]
    · have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
        (TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q ls s) hx)
        (TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q ls t)
      rwa [zero_add, add_zero] at h
  exact
    { toFun := fun x => ⟨val x, val x, hdeg x, by
        exact (congrArg (· * et) (hfix x)).trans (hright x)⟩
      invFun := fun y => ⟨(show IdemModule.carrier (Matrix.of fun _ _ : Unit => et) from
        ⟨fun _ => y.1, IdemModule.mem_carrier.2 (funext fun _ =>
          (Fintype.sum_unique (ι := Unit) fun _ => y.1 * et).trans (hcut _ y.2).2.1)⟩),
        fun _ => by
          show y.1 ∈ grading C Q D ls ν (j - 0)
          rw [sub_zero]
          exact (hcut _ y.2).2.2,
        Subtype.ext (funext fun _ => (hcut _ y.2).1)⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (funext fun _ => rfl))
      right_inv := fun y => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => Subtype.ext (Algebra.smul_def r (val x)).symm }

/-- An additive invariant: the graded dimensions are additive on biproducts. -/
theorem pieceSeries_biprod {l' : ℕ} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
    (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive] (s : StendhalTriple ls' ν')
    {X Y Z : (GradedModuleCatB.isFGProjective (grading C Q D ls ν)).FullSubcategory}
    (e : X ≅ Y ⊞ Z) :
    pieceSeries s (F.obj ((projToMod C Q D ls ν).obj X)) =
      pieceSeries s (F.obj ((projToMod C Q D ls ν).obj Y)) +
        pieceSeries s (F.obj ((projToMod C Q D ls ν).obj Z)) := by
  refine qSeries_ext fun j => ?_
  let G := projToMod C Q D ls ν ⋙ F ⋙ piece C Q D ls' s j
  have := preservesBinaryBiproducts_of_preservesBiproducts G
  have h := (G.mapIso e ≪≫ G.mapBiprod Y Z ≪≫
    ModuleCat.biprodIsoProd (G.obj Y) (G.obj Z)).toLinearEquiv.finrank_eq
  refine Eq.trans ?_ (map_add (coeffHom j) _ _).symm
  show (Module.finrank k (G.obj X) : ℤ) =
    (Module.finrank k (G.obj Y) : ℤ) + (Module.finrank k (G.obj Z) : ℤ)
  rw [h, ← Nat.cast_add]
  have : ∀ W, Module.Finite k (G.obj W) := fun W => finite_pieceSubspace s j _
  exact congrArg Nat.cast Module.finrank_prod

variable {l' : ℕ} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

/-- The graded dimensions of the values of a functor on projective modules, on the Grothendieck
group of the block. -/
noncomputable def k0Series (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive]
    (s : StendhalTriple ls' ν') : KTheory.GradedK0 (grading C Q D ls ν) →+ QSeries :=
  KTheory.SplitK0.lift (fun X => pieceSeries s (F.obj ((projToMod C Q D ls ν).obj X)))
    fun _ _ _ ⟨e⟩ => pieceSeries_biprod F s e

/-- A functor that commutes with the shifts of the grading. -/
abbrev CommutesWithShifts (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') : Prop :=
  ∀ a, Nonempty (gradingShift C Q D ls ν a ⋙ F ≅ F ⋙ gradingShift C Q D ls' ν' a)

/-- The series `q^(-a/D)`, by which a shift by `a` multiplies. -/
noncomputable abbrev shiftSeries (a : ℤ) : QSeries := QSeries.single a 1

/-- It is semilinear. -/
theorem k0Series_T_smul (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive]
    (hF : CommutesWithShifts F) (s : StendhalTriple ls' ν') (a : ℤ)
    (x : KTheory.GradedK0 (grading C Q D ls ν)) :
    k0Series F s ((LaurentPolynomial.T a : ℤ[T;T⁻¹]) • x) = shiftSeries a * k0Series F s x := by
  obtain ⟨b, rfl⟩ : ∃ b, a = -b := ⟨-a, (neg_neg a).symm⟩
  have key : (k0Series F s).comp (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T (-b) : ℤ[T;T⁻¹])) =
      (AddMonoidHom.mulLeft (shiftSeries (-b))).comp (k0Series F s) := by
    refine KTheory.GradedK0.hom_ext fun M => ?_
    show k0Series F s ((LaurentPolynomial.T (-b) : ℤ[T;T⁻¹]) • KTheory.SplitK0.of M) =
      shiftSeries (-b) * k0Series F s (KTheory.SplitK0.of M)
    rw [KTheory.GradedK0.T_smul_of]
    refine qSeries_ext fun j => Eq.trans ?_ (HahnSeries.coeff_single_mul).symm
    rw [one_mul]
    obtain ⟨σ⟩ := hF (-b)
    let e₁ := (piece C Q D ls' s j).mapIso (σ.app ((projToMod C Q D ls ν).obj M))
    let e₂ := (gradingShiftPieceIso C Q D ls' s b j).app
      (F.obj ((projToMod C Q D ls ν).obj M))
    rw [sub_neg_eq_add]
    exact congrArg Nat.cast (e₁.toLinearEquiv.finrank_eq.trans e₂.toLinearEquiv.finrank_eq)
  exact DFunLike.congr_fun key x

/-- The substitution of `q^(-1/D)` for the variable. -/
noncomputable def shiftHom : ℤ[T;T⁻¹] →+* QSeries :=
  QSeries.ofPolynomial.comp LaurentPolynomial.invert.toRingEquiv.toRingHom

/-- It sends `T a` to the series of the shift by `a`. -/
theorem shiftHom_T (a : ℤ) : shiftHom (LaurentPolynomial.T a) = shiftSeries a := by
  show algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.invert (LaurentPolynomial.T a)) = _
  rw [LaurentPolynomial.invert_T, algebraMap_T_eq_single, neg_neg]

/-- The coefficient of `q^(-j/D)` of the image of a polynomial is that of `T ^ j`. -/
theorem coeff_shiftHom (p : ℤ[T;T⁻¹]) (j : ℤ) : QSeries.coeff (shiftHom p) j = p.coeff j := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    refine (map_add (coeffHom j) _ _).trans ?_
    exact (congrArg₂ (· + ·) hp hq).trans (by simp)
  | C_mul_T n a =>
    have hC : LaurentPolynomial.C a * LaurentPolynomial.T n =
        a • (LaurentPolynomial.T n : ℤ[T;T⁻¹]) := by
      rw [zsmul_eq_mul]
      exact congrArg (· * _) (map_intCast (LaurentPolynomial.C (R := ℤ)) a)
    rw [hC, map_zsmul, shiftHom_T, coeff_zsmul]
    show a * HahnSeries.coeff (HahnSeries.single n (1 : ℤ)) j = _
    rw [HahnSeries.coeff_single, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      LaurentPolynomial.T_apply, smul_eq_mul]
    simp [eq_comm]

/-- Distinct polynomials have distinct series. -/
theorem shiftHom_injective : Function.Injective shiftHom := fun p p' h =>
  LaurentPolynomial.ext fun j => by rw [← coeff_shiftHom p j, ← coeff_shiftHom p' j, h]

/-- On polynomials it is semilinear. -/
theorem k0Series_smul (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive]
    (hF : CommutesWithShifts F) (s : StendhalTriple ls' ν') (p : ℤ[T;T⁻¹])
    (x : KTheory.GradedK0 (grading C Q D ls ν)) :
    k0Series F s (p • x) = shiftHom p * k0Series F s x := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_mul]
  | C_mul_T n a =>
    have hC : LaurentPolynomial.C a = (a : ℤ[T;T⁻¹]) := map_intCast LaurentPolynomial.C a
    rw [hC, ← zsmul_eq_mul, smul_assoc, map_zsmul, k0Series_T_smul F hF, map_zsmul, shiftHom_T,
      smul_mul_assoc]

/-- The classes of the triples span the Grothendieck group of the block up to denominators. -/
abbrev HasProjectiveSpan (C : CartanDatum I) [Fact (IsParameterPolynomials C Q)] (D : ℕ)
    (ls : Fin l → I → ℕ) (ν : Multiset I) : Prop :=
  ∀ x : KTheory.GradedK0 (grading C Q D ls ν), ∃ d : ℤ[T;T⁻¹], d ≠ 0 ∧
    ∃ a : StendhalTriple ls ν → ℤ[T;T⁻¹],
      d • x = ∑ t, a t • TensorProductAlgebra.K0.projClass (form C D) (symmetrizer C D) Q ls t

/-- Up to a denominator a projective module has the graded dimensions, and its values have those,
of a combination of the modules of the triples. -/
theorem exists_mul_pieceSeries_eq_sum (hspan : HasProjectiveSpan (Q := Q) C D ls ν)
    (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive] (hF : CommutesWithShifts F)
    (s : StendhalTriple ls' ν') (P : Mod C Q D ls ν) (hP : Projective P) :
    ∃ d : QSeries, d ≠ 0 ∧ ∃ a : StendhalTriple ls ν → QSeries,
      (∀ u, d * pieceSeries u P = ∑ t, a t * pieceSeries u (projObj C Q D t)) ∧
        d * pieceSeries s (F.obj P) = ∑ t, a t * pieceSeries s (F.obj (projObj C Q D t)) := by
  let M : (GradedModuleCatB.isFGProjective (grading C Q D ls ν)).FullSubcategory :=
    ⟨P.obj, (isFiniteDimensional_iff_finite P.obj).1 P.property, (projective_iff P).1 hP⟩
  obtain ⟨d, hd, a, ha⟩ := hspan (KTheory.SplitK0.of M)
  refine ⟨shiftHom d, fun h => hd (shiftHom_injective (h.trans (map_zero shiftHom).symm)), fun t => shiftHom (a t),
    fun u => ?_, ?_⟩
  · have hid : CommutesWithShifts (𝟭 (Mod C Q D ls ν)) := fun _ => ⟨Iso.refl _⟩
    have h := congrArg (k0Series (𝟭 (Mod C Q D ls ν)) u) ha
    rw [k0Series_smul _ hid, map_sum] at h
    simp only [k0Series_smul _ hid] at h
    exact h
  · have h := congrArg (k0Series F s) ha
    rw [k0Series_smul _ hF, map_sum] at h
    simp only [k0Series_smul _ hF] at h
    exact h

end FloerLinks.Webster
