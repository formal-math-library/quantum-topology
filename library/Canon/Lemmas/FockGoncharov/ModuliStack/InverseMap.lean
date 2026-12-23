/-
The inverse of the translates of a family of matrices.
-/
import Canon.Lemmas.FockGoncharov.Moduli.InjectivePoints
import Canon.Lemmas.FockGoncharov.ModuliStack.Translates
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# The inverse of the translates of a family

Let `s` be a family of invertible matrices over a domain `A` of finite type over `ℚ`, thought of as
a family of framed representations over `Spec A`, and suppose that over fields the translates of its
members are all different.  Then the translates of members of the family are parametrised by an
open part of a variety, and over an open part of it the parameters are rational functions of the
entries of the matrices.

## Main definitions and statements

* `FockGoncharov.TranslatesInjective s`: over fields the translates of the members of `s` are
  different.
* `FockGoncharov.TranslateRing`: the functions on the translates.
* `FockGoncharov.TranslatesInjective.exists_inverse`: the functions on the translates are, near the
  general point, rational functions of the entries of the matrices.
-/

open Matrix MvPolynomial
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

variable {m : ℕ} {L F : Type*} {R S : Type*} [CommRing R] [CommRing S]

namespace IsTranslate

variable {a b : GL (Fin m) R} {x y z : L ⊕ F → GL (Fin m) R}

theorem trans (h : IsTranslate a x y) (h' : IsTranslate b y z) : IsTranslate (a * b) x z := by
  refine ⟨fun l => ?_, fun f => ?_⟩
  · obtain ⟨u, hu⟩ := h.loop l
    obtain ⟨v, hv⟩ := h'.loop l
    refine ⟨u * v, ?_⟩
    rw [hu, Units.val_mul, Units.val_mul, Units.val_mul, hv, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  · have e : (a * b * z (.inr f))⁻¹ * x (.inr f) =
        (b * z (.inr f))⁻¹ * y (.inr f) * ((a * y (.inr f))⁻¹ * x (.inr f)) := by group
    rw [e, Units.val_mul]
    exact (h'.flag f).mul (h.flag f)

theorem symm (h : IsTranslate a x y) : IsTranslate a⁻¹ y x := by
  refine ⟨fun l => ?_, fun f => ?_⟩
  · obtain ⟨u, hu⟩ := h.loop l
    refine ⟨u⁻¹, ?_⟩
    rw [Units.val_mul, Units.val_mul, hu, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Units.inv_mul, one_smul, ← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  · have e : (a⁻¹ * x (.inr f))⁻¹ * y (.inr f) = ((a * y (.inr f))⁻¹ * x (.inr f))⁻¹ := by group
    rw [e, coe_units_inv]
    have := ((a * y (.inr f))⁻¹ * x (.inr f)).isUnit.invertible
    exact blockTriangular_inv_of_blockTriangular (h.flag f)

theorem map (h : IsTranslate a x y) (g : R →+* S) : IsTranslate (GeneralLinearGroup.map g a)
    (fun q => GeneralLinearGroup.map g (x q)) fun q => GeneralLinearGroup.map g (y q) := by
  refine ⟨fun l => ?_, fun f => ?_⟩
  · obtain ⟨u, hu⟩ := h.loop l
    refine ⟨Units.map g u, ?_⟩
    rw [← map_mul, ← map_inv, ← map_mul]
    exact (congrArg (fun M : Matrix (Fin m) (Fin m) R => M.map g) hu).trans
      (map_smul' _ _ _ (map_mul g))
  · rw [← map_mul, ← map_inv, ← map_mul]
    exact fun i j hij => (congrArg g (h.flag f hij)).trans (map_zero g)

end IsTranslate

/-! ### Parameters over a field of functions -/

variable [NeZero m] {f₀ : F}

open TranslateVar

/-- Parameters of translates by proportional matrices are equal when the translates are. -/
theorem TranslateVar.eq_of_translate_eq [Fintype L] [Fintype F] {θ θ' : TranslateVar m L f₀ → R}
    (h : IsUnit (discr θ)) {y : L ⊕ F → GL (Fin m) R} {c : R} (hc : mover θ' = c • mover θ)
    (e : ∀ q, translate θ' (fun q => y q) q = translate θ (fun q => y q) q) : θ' = θ := by
  have hu : ∀ f, IsUnit (mover θ * (y (.inr f) : Matrix (Fin m) (Fin m) R)) := fun f =>
    ((isUnit_iff_isUnit_det _).2 (IsUnit.mul_iff.1 (IsUnit.mul_iff.1 h).1).1).mul (y _).isUnit
  have ht : ∀ f, c • triangular θ' f = triangular θ f := fun f => by
    have := e (.inr f)
    simp only [translate, hc, Matrix.smul_mul] at this
    rw [← Matrix.mul_smul] at this
    exact (hu f).mul_left_cancel this
  have hc1 : c = 1 := by
    have := congrFun (congrFun (ht f₀) 0) 0
    rwa [Matrix.smul_apply, triangular_zero_zero, triangular_zero_zero, smul_eq_mul,
      mul_one] at this
  subst hc1
  simp only [one_smul] at hc ht
  refine TranslateVar.ext hc (funext ht) fun l => ?_
  have hd := (IsUnit.mul_iff.1 (IsUnit.mul_iff.1 h).1).1
  have hX : IsUnit (mover θ * (y (.inl l) : Matrix (Fin m) (Fin m) R) * (mover θ).adjugate) := by
    refine (((isUnit_iff_isUnit_det _).2 hd).mul (y _).isUnit).mul ((isUnit_iff_isUnit_det _).2 ?_)
    rw [det_adjugate]
    exact hd.pow _
  have := e (.inl l)
  simp only [translate, hc] at this
  have := hX.mul_left_injective ((Matrix.smul_mul (θ' _) 1 _).trans
    ((congrArg (θ' (.inr (.inr l)) • ·) (one_mul _)).trans (this.trans
      ((congrArg (θ (.inr (.inr l)) • ·) (one_mul _)).symm.trans
        (Matrix.smul_mul (θ _) 1 _).symm))))
  simpa using congrFun (congrFun this 0) 0

/-! ### The ring of parameters -/

section Ring

variable (A : Type*) [CommRing A] [IsDomain A] [Fintype L] [Fintype F] (f₀)

variable (m L) in
/-- The polynomial that is not zero at the parameters of translates. -/
def genericDiscr : MvPolynomial (TranslateVar m L f₀) A :=
  discr X

omit [IsDomain A] in
theorem eval₂_genericDiscr (v : A →+* R) (θ : TranslateVar m L f₀ → R) :
    eval₂Hom v θ (genericDiscr m L f₀ A) = discr θ := by
  rw [genericDiscr, map_discr]
  simp

theorem genericDiscr_ne_zero : genericDiscr m L f₀ A ≠ 0 := fun h => by
  obtain ⟨θ, h1, h2, h3⟩ := exists_param (f₀ := f₀) (1 : Matrix (Fin m) (Fin m) A)
    (fun _ => 1) (fun _ => blockTriangular_one) (one_apply_eq 0) fun _ : L => 1
  have := eval₂_genericDiscr f₀ A (RingHom.id A) θ
  rw [h, map_zero] at this
  simp [discr, h1, h2, h3] at this

variable (m L) in
/-- The functions on the space of a member of a family over `A` and parameters of a translate. -/
abbrev TranslateRing : Type _ :=
  Localization.Away (genericDiscr m L f₀ A)

namespace TranslateRing

variable {A f₀}

/-- The parameters as functions. -/
def param (v : TranslateVar m L f₀) : TranslateRing m L f₀ A :=
  algebraMap (MvPolynomial (TranslateVar m L f₀) A) _ (X v)

/-- The homomorphism given by a member of the family and parameters. -/
def eval (v : A →+* R) {θ : TranslateVar m L f₀ → R} (h : IsUnit (discr θ)) :
    TranslateRing m L f₀ A →+* R :=
  IsLocalization.Away.lift (genericDiscr m L f₀ A) (g := eval₂Hom v θ)
    (by rwa [eval₂_genericDiscr])

omit [IsDomain A] in
@[simp]
theorem eval_algebraMap (v : A →+* R) {θ : TranslateVar m L f₀ → R} (h : IsUnit (discr θ)) (a : A) :
    eval v h (algebraMap A _ a) = v a := by
  rw [IsScalarTower.algebraMap_apply A (MvPolynomial (TranslateVar m L f₀) A), eval,
    IsLocalization.Away.lift_eq]
  simp

omit [IsDomain A] in
@[simp]
theorem eval_param (v : A →+* R) {θ : TranslateVar m L f₀ → R} (h : IsUnit (discr θ))
    (w : TranslateVar m L f₀) : eval v h (param w) = θ w := by
  rw [param, eval, IsLocalization.Away.lift_eq]
  simp

omit [IsDomain A] in
theorem isUnit_discr_param :
    IsUnit (discr (param : TranslateVar m L f₀ → TranslateRing m L f₀ A)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := TranslateRing m L f₀ A)
    (genericDiscr m L f₀ A)
  exact (congrArg IsUnit (map_discr (algebraMap (MvPolynomial (TranslateVar m L f₀) A)
    (TranslateRing m L f₀ A)) X)).mp h

omit [IsDomain A] in
/-- Homomorphisms are determined by their values at the functions on the family and parameters. -/
theorem hom_ext {g g' : TranslateRing m L f₀ A →+* R}
    (h : g.comp (algebraMap A _) = g'.comp (algebraMap A _))
    (h' : ∀ w, g (param w) = g' (param w)) : g = g' := by
  refine IsLocalization.ringHom_ext (.powers (genericDiscr m L f₀ A)) (MvPolynomial.ringHom_ext
    (fun a => ?_) h')
  exact DFunLike.congr_fun h a

variable (s : L ⊕ F → GL (Fin m) A)

/-- The **generic translate** of a family. -/
def generic (q : L ⊕ F) : Matrix (Fin m) (Fin m) (TranslateRing m L f₀ A) :=
  translate param (fun q => (s q : Matrix (Fin m) (Fin m) A).map (algebraMap A _)) q

omit [IsDomain A] in
theorem map_generic (g : TranslateRing m L f₀ A →+* R) (q : L ⊕ F) :
    (generic s q).map g = translate (fun w => g (param w))
      (fun q => GeneralLinearGroup.map (g.comp (algebraMap A _)) (s q)) q :=
  map_translate g _ _ q

variable [Algebra ℚ A]

variable (f₀) in
/-- Polynomials in the entries of matrices, at the generic translate. -/
def entries : MvPolynomial ((L ⊕ F) × Fin m × Fin m) ℚ →ₐ[ℚ] TranslateRing m L f₀ A :=
  aeval fun q => generic s q.1 q.2.1 q.2.2

end TranslateRing

end Ring

/-! ### The inverse -/

section Inverse

open TranslateRing

variable {L F A : Type} [CommRing A] {s : L ⊕ F → GL (Fin m) A}

omit [NeZero m] in
/-- The translates of the members of the family `s` are different over fields, and only scalar
matrices fix them. -/
def TranslatesInjective (s : L ⊕ F → GL (Fin m) A) : Prop :=
  ∀ (K : Type) [Field K] (v v' : A →+* K) (a : GL (Fin m) K),
    IsTranslate a (fun q => GeneralLinearGroup.map v' (s q))
      (fun q => GeneralLinearGroup.map v (s q)) → v' = v ∧
        ∃ c : K, (a : Matrix (Fin m) (Fin m) K) = c • (1 : Matrix (Fin m) (Fin m) K)

variable [Fintype L] [Fintype F] {f₀ : F} [IsDomain A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]

/-- **The inverse of the translates.**  When the translates of the members of a family are different
over fields, the functions on them are, where one polynomial in the entries of the matrices is
invertible, polynomials in these entries and its inverse. -/
theorem TranslatesInjective.exists_inverse (hs : TranslatesInjective s) :
    ∃ c : (entries f₀ s).range, c ≠ 0 ∧ Function.Bijective
      (Localization.awayMap (algebraMap (entries f₀ s).range (TranslateRing m L f₀ A)) c) := by
  have : CharZero A := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℚ A)
  have : IsDomain (TranslateRing m L f₀ A) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (genericDiscr_ne_zero f₀ A))
  have : Algebra.FiniteType (entries f₀ s).range (TranslateRing m L f₀ A) :=
    .of_restrictScalars_finiteType ℚ _ _
  have : CharZero (entries f₀ s).range :=
    charZero_of_injective_algebraMap (algebraMap ℚ (entries f₀ s).range).injective
  refine exists_bijective_awayMap fun K _ g g' h => ?_
  have hentry : ∀ q, (generic s q : Matrix _ _ (TranslateRing m L f₀ A)).map g =
      (generic s q).map g' := fun q => by
    ext i j
    exact DFunLike.congr_fun h ⟨generic s q i j, X (q, i, j), by simp [entries]⟩
  simp only [map_generic] at hentry
  have hd := fun g : TranslateRing m L f₀ A →+* K => (isUnit_discr_param (f₀ := f₀) (A := A)
    (m := m) (L := L)).map g
  simp only [map_discr] at hd
  obtain ⟨a, y, ha, hy, hay⟩ := exists_isTranslate (hd g) fun q =>
    GeneralLinearGroup.map (g.comp (algebraMap A _)) (s q)
  obtain ⟨a', y', ha', hy', hay'⟩ := exists_isTranslate (hd g') fun q =>
    GeneralLinearGroup.map (g'.comp (algebraMap A _)) (s q)
  obtain rfl : y = y' := funext fun q => Units.ext ((hy q).trans ((hentry q).trans (hy' q).symm))
  obtain ⟨hv, c, hc⟩ := hs K _ _ _ (hay'.symm.trans hay)
  have hc' : mover (fun w => g (param w)) = c • mover fun w => g' (param w) := by
    rw [← ha, ← ha', ← mul_one (a' : Matrix (Fin m) (Fin m) K), ← Matrix.mul_smul, ← hc,
      ← Units.val_mul, mul_inv_cancel_left]
  rw [hv] at hentry
  exact hom_ext hv.symm fun w => congrFun (TranslateVar.eq_of_translate_eq (hd g') hc' hentry) w

end Inverse

end FockGoncharov
