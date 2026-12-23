import Canon.Lemmas.DerivedGeometry.Postnikov.SplitLevels
import Canon.Lemmas.LanglandsSpectral.LS.Chart.SplitCospan
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Base change of split sequences of modules

For a map of algebras `ψ : R → R'` and `φ : R → A` the algebra `A ⊗_R R'` receives `A` and `R'`.
A split sequence over `ψ` extends along `φ` to one over `A → A ⊗_R R'`: being split, it stays
exact without flatness.

## Main definitions

* `LanglandsSpectral.ExtendedRing`: the algebra `A ⊗_R R'`, with its maps `inl`, `inr` and `lift`.
* `LanglandsSpectral.SplitSemilinearSequence.extend`: the extended sequence.

## Main results

* `LanglandsSpectral.ExtendedRing.isPushout_map`: maps of algebras under `R` give pushouts.
-/

universe u

open CategoryTheory Limits
open scoped TensorProduct

noncomputable section

open DerivedGeometry DerivedGeometry.ExtendedModule

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] [CommRing A] [Algebra k A]

/-- The algebra `A ⊗_R R'` of two maps out of `R`. -/
def ExtendedRing (φ : R →ₐ[k] A) (ψ : R →ₐ[k] R') : Type u :=
  letI := φ.toRingHom.toAlgebra
  letI := ψ.toRingHom.toAlgebra
  A ⊗[R] R'

namespace ExtendedRing

variable {φ : R →ₐ[k] A} {ψ : R →ₐ[k] R'}

instance : CommRing (ExtendedRing φ ψ) :=
  letI := φ.toRingHom.toAlgebra
  letI := ψ.toRingHom.toAlgebra
  (inferInstance : CommRing (A ⊗[R] R'))

instance : Algebra k (ExtendedRing φ ψ) :=
  letI := φ.toRingHom.toAlgebra
  letI := ψ.toRingHom.toAlgebra
  ((Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] R').comp (algebraMap k A)).toAlgebra

variable (φ ψ) in
/-- The map from `A`. -/
def inl : A →ₐ[k] ExtendedRing φ ψ :=
  letI := φ.toRingHom.toAlgebra
  letI := ψ.toRingHom.toAlgebra
  { (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] R') with
    commutes' := fun _ => rfl }

variable (φ ψ) in
/-- The map from `R'`. -/
def inr : R' →ₐ[k] ExtendedRing φ ψ :=
  letI := φ.toRingHom.toAlgebra
  letI := ψ.toRingHom.toAlgebra
  { (Algebra.TensorProduct.includeRight : R' →ₐ[R] A ⊗[R] R').toRingHom with
    commutes' := fun c => by
      show (1 : A) ⊗ₜ[R] algebraMap k R' c = algebraMap k A c ⊗ₜ[R] (1 : R')
      rw [← ψ.commutes c, ← φ.commutes c]
      exact ((TensorProduct.smul_tmul (algebraMap k R c) (1 : A) (1 : R')).trans
        (congrArg ((1 : A) ⊗ₜ[R] ·) (by
          rw [Algebra.smul_def, mul_one]; rfl))).symm.trans
            (congrArg (· ⊗ₜ[R] (1 : R')) (by rw [Algebra.smul_def, mul_one]; rfl)) }

/-- The two maps agree on `R`. -/
theorem inl_apply_eq_inr (r : R) : inl φ ψ (φ r) = inr φ ψ (ψ r) := by
  let _ := φ.toRingHom.toAlgebra
  let _ := ψ.toRingHom.toAlgebra
  show algebraMap R A r ⊗ₜ[R] (1 : R') = (1 : A) ⊗ₜ[R] algebraMap R R' r
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- A product of elements of `A` and `R'` is their tensor. -/
theorem inl_mul_inr_eq_tmul (a : A) (b : R') :
    letI := φ.toRingHom.toAlgebra
    letI := ψ.toRingHom.toAlgebra
    inl φ ψ a * inr φ ψ b = a ⊗ₜ[R] b := by
  let _ := φ.toRingHom.toAlgebra
  let _ := ψ.toRingHom.toAlgebra
  exact (Algebra.TensorProduct.tmul_mul_tmul a 1 1 b).trans
    (congrArg₂ (fun x y => x ⊗ₜ[R] y) (mul_one a) (one_mul b))

/-- Every element is a sum of products of elements of `A` and `R'`. -/
theorem induction_on {P : ExtendedRing φ ψ → Prop} (x : ExtendedRing φ ψ) (h₀ : P 0)
    (ht : ∀ a r, P (inl φ ψ a * inr φ ψ r)) (ha : ∀ x y, P x → P y → P (x + y)) : P x := by
  let _ := φ.toRingHom.toAlgebra
  let _ := ψ.toRingHom.toAlgebra
  refine TensorProduct.induction_on x h₀ (fun a r => ?_) ha
  exact inl_mul_inr_eq_tmul (φ := φ) (ψ := ψ) a r ▸ ht a r

/-- The additive map on products given on pairs. -/
def liftAdd {P : Type u} [AddCommGroup P] (F : A →+ R' →+ P)
    (hF : ∀ r a b, F (φ r * a) b = F a (ψ r * b)) : ExtendedRing φ ψ →+ P :=
  letI := φ.toRingHom.toAlgebra
  letI := ψ.toRingHom.toAlgebra
  TensorProduct.liftAddHom F fun r a b => by
    rw [Algebra.smul_def, Algebra.smul_def]
    exact hF r a b

/-- The value of the additive map on a product. -/
theorem liftAdd_inl_mul_inr {P : Type u} [AddCommGroup P] (F : A →+ R' →+ P)
    (hF : ∀ r a b, F (φ r * a) b = F a (ψ r * b)) (a : A) (b : R') :
    liftAdd F hF (inl φ ψ a * inr φ ψ b) = F a b := by
  let _ := φ.toRingHom.toAlgebra
  let _ := ψ.toRingHom.toAlgebra
  exact (congrArg (liftAdd F hF) (inl_mul_inr_eq_tmul a b)).trans
    (TensorProduct.liftAddHom_tmul (R := R) F _ a b)

section Lift

variable {C : Type u} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (g : R' →ₐ[k] C)
  (h : ∀ r, f (φ r) = g (ψ r))

/-- The map out of the algebra given on both factors. -/
def lift : ExtendedRing φ ψ →ₐ[k] C :=
  letI := φ.toRingHom.toAlgebra
  letI := ψ.toRingHom.toAlgebra
  letI := (f.comp φ).toRingHom.toAlgebra
  { (Algebra.TensorProduct.lift ({ f.toRingHom with commutes' := fun _ => rfl } : A →ₐ[R] C)
        ({ g.toRingHom with commutes' := fun r => (h r).symm } : R' →ₐ[R] C)
        fun _ _ => Commute.all _ _).toRingHom with
    commutes' := fun c => by
      show Algebra.TensorProduct.lift _ _ _ (algebraMap k A c ⊗ₜ[R] (1 : R')) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact f.commutes c }

/-- The lift on a product. -/
theorem lift_inl_mul_inr (a : A) (b : R') :
    lift f g h (inl φ ψ a * inr φ ψ b) = f a * g b := by
  let _ := φ.toRingHom.toAlgebra
  let _ := ψ.toRingHom.toAlgebra
  let _ := (f.comp φ).toRingHom.toAlgebra
  rw [inl_mul_inr_eq_tmul]
  exact Algebra.TensorProduct.lift_tmul ({ f.toRingHom with commutes' := fun _ => rfl } : A →ₐ[R] C)
    ({ g.toRingHom with commutes' := fun r => (h r).symm } : R' →ₐ[R] C)
    (fun _ _ => Commute.all _ _) a b

/-- The lift on `A`. -/
theorem lift_inl (a : A) : lift f g h (inl φ ψ a) = f a := by
  simpa using lift_inl_mul_inr f g h a 1

/-- The lift on `R'`. -/
theorem lift_inr (b : R') : lift f g h (inr φ ψ b) = g b := by
  simpa using lift_inl_mul_inr f g h 1 b

end Lift

/-- Maps out of the algebra agree when they agree on both factors. -/
theorem algHom_ext {C : Type u} [CommRing C] [Algebra k C] {f g : ExtendedRing φ ψ →ₐ[k] C}
    (h₁ : ∀ a, f (inl φ ψ a) = g (inl φ ψ a)) (h₂ : ∀ b, f (inr φ ψ b) = g (inr φ ψ b))
    (x : ExtendedRing φ ψ) : f x = g x := by
  induction x using induction_on with
  | h₀ => simp only [map_zero]
  | ht a b => rw [map_mul, map_mul, h₁, h₂]
  | ha x y hx hy => rw [map_add, map_add, hx, hy]

variable {B : Type u} [CommRing B] [Algebra k B] {φ' : R →ₐ[k] B}

variable (ψ) in
/-- The map along a map of algebras under `R`. -/
def map (g : A →ₐ[k] B) (h : g.comp φ = φ') : ExtendedRing φ ψ →ₐ[k] ExtendedRing φ' ψ :=
  lift ((inl φ' ψ).comp g) (inr φ' ψ) fun r =>
    (congrArg (inl φ' ψ) (AlgHom.congr_fun h r)).trans (inl_apply_eq_inr r)

/-- The map on `A`. -/
theorem map_inl (g : A →ₐ[k] B) (h : g.comp φ = φ') (a : A) :
    map ψ g h (inl φ ψ a) = inl φ' ψ (g a) :=
  lift_inl _ _ _ a

/-- The map on `R'`. -/
theorem map_inr (g : A →ₐ[k] B) (h : g.comp φ = φ') (b : R') :
    map ψ g h (inr φ ψ b) = inr φ' ψ b :=
  lift_inr _ _ _ b

/-- The map is one under `R'`. -/
theorem map_comp_inr (g : A →ₐ[k] B) (h : g.comp φ = φ') :
    (map ψ g h).comp (inr φ ψ) = inr φ' ψ :=
  AlgHom.ext (map_inr g h)

variable (φ ψ) in
/-- The algebra is the pushout of rings. -/
theorem isPushout : IsPushout (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom ψ.toRingHom)
    (CommRingCat.ofHom (inl φ ψ).toRingHom) (CommRingCat.ofHom (inr φ ψ).toRingHom) := by
  let _ := φ.toRingHom.toAlgebra
  let _ := ψ.toRingHom.toAlgebra
  exact CommRingCat.isPushout_tensorProduct R A R'

/-- **Maps of algebras under `R` give pushouts.** -/
theorem isPushout_map (g : A →ₐ[k] B) (h : g.comp φ = φ') :
    IsPushout (CommRingCat.ofHom (inl φ ψ).toRingHom) (CommRingCat.ofHom g.toRingHom)
      (CommRingCat.ofHom (map ψ g h).toRingHom) (CommRingCat.ofHom (inl φ' ψ).toRingHom) := by
  have e : CommRingCat.ofHom φ.toRingHom ≫ CommRingCat.ofHom g.toRingHom =
      CommRingCat.ofHom φ'.toRingHom :=
    CommRingCat.hom_ext (RingHom.ext fun r => AlgHom.congr_fun h r)
  have e' : CommRingCat.ofHom (inr φ ψ).toRingHom ≫ CommRingCat.ofHom (map ψ g h).toRingHom =
      CommRingCat.ofHom (inr φ' ψ).toRingHom :=
    CommRingCat.hom_ext (RingHom.ext (map_inr g h))
  refine (IsPushout.of_left (h₁₁ := CommRingCat.ofHom φ.toRingHom)
    (h₂₁ := CommRingCat.ofHom (inr φ ψ).toRingHom) (v₁₁ := CommRingCat.ofHom ψ.toRingHom)
    ?_ ?_ (isPushout φ ψ)).flip
  · rw [e, e']
    exact isPushout φ' ψ
  · exact CommRingCat.hom_ext (RingHom.ext fun a => (map_inl g h a).symm)

end ExtendedRing

namespace ExtendedModule

variable {φ : R →ₐ[k] A} {N : Type u} [AddCommGroup N] [Module R N]

/-- The additive map out of an extended module given on pairs. -/
def liftAdd {P : Type u} [AddCommGroup P] (F : A →+ N →+ P)
    (hF : ∀ r a x, F (φ r * a) x = F a (r • x)) : ExtendedModule φ N →+ P :=
  letI := φ.toRingHom.toAlgebra
  TensorProduct.liftAddHom F fun r a x => by
    rw [Algebra.smul_def]
    exact hF r a x

/-- The value of the additive map. -/
theorem liftAdd_tmul {P : Type u} [AddCommGroup P] (F : A →+ N →+ P)
    (hF : ∀ r a x, F (φ r * a) x = F a (r • x)) (a : A) (x : N) :
    liftAdd F hF (tmul φ a x) = F a x :=
  letI := φ.toRingHom.toAlgebra
  TensorProduct.liftAddHom_tmul (R := R) F _ a x

variable (φ N) in
/-- Pairs, additively in both factors. -/
def tmulHom : A →+ N →+ ExtendedModule φ N :=
  letI := φ.toRingHom.toAlgebra
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (tmul φ a) fun x y => TensorProduct.tmul_add a x y)
    fun a b => AddMonoidHom.ext fun x => TensorProduct.add_tmul a b x

/-- Scalars of `R` move across. -/
theorem tmul_mul_eq_smul (r : R) (a : A) (x : N) : tmul φ (φ r * a) x = tmul φ a (r • x) := by
  let _ := φ.toRingHom.toAlgebra
  exact (congrArg (· ⊗ₜ[R] x) (Algebra.smul_def r a).symm).trans (TensorProduct.smul_tmul r a x)

end ExtendedModule

namespace SplitSemilinearSequence

variable {ψ : R →ₐ[k] R'} {M M₁ M₀ : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M₁]
  [Module R' M₁] [AddCommGroup M₀] [Module R' M₀] (φ : R →ₐ[k] A)

open ExtendedModule ExtendedRing

/-- The composite of semilinear maps through the pairs, extended to the algebra `A ⊗_R R'`. -/
def extendBack {N P : Type u} [AddCommGroup N] [Module R' N] [AddCommGroup P]
    (F : A →+ N →+ P) (hF : ∀ r a x, F (φ r * a) x = F a (ψ r • x)) :
    ExtendedModule (ExtendedRing.inr φ ψ) N →+ P :=
  ExtendedModule.liftAdd
    (ExtendedRing.liftAdd
      (AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
          (fun b => AddMonoidHom.mk' (fun x => F a (b • x)) fun x y => by rw [smul_add, map_add])
          fun b b' => AddMonoidHom.ext fun x =>
            (congrArg (F a) (add_smul b b' x)).trans (map_add (F a) _ _))
        fun a a' => AddMonoidHom.ext fun b => AddMonoidHom.ext fun x =>
          DFunLike.congr_fun (map_add F a a') (b • x))
      fun r a b => AddMonoidHom.ext fun x => (hF r a (b • x)).trans
        (congrArg (F a) (mul_smul (ψ r) b x).symm))
    fun s y x => by
      induction y using ExtendedRing.induction_on with
      | h₀ => simp only [mul_zero, map_zero, AddMonoidHom.zero_apply]
      | ht a b =>
        rw [mul_left_comm, ← map_mul, ExtendedRing.liftAdd_inl_mul_inr,
          ExtendedRing.liftAdd_inl_mul_inr]
        exact congrArg (F a) (mul_smul s b x |>.trans (smul_comm s b x))
      | ha y y' hy hy' => simp only [mul_add, map_add, AddMonoidHom.add_apply, hy, hy']

/-- The value of the extension on generators. -/
theorem extendBack_tmul {N P : Type u} [AddCommGroup N] [Module R' N] [AddCommGroup P]
    (F : A →+ N →+ P) (hF : ∀ r a x, F (φ r * a) x = F a (ψ r • x)) (a : A) (b : R') (x : N) :
    extendBack φ F hF (ExtendedModule.tmul _ (ExtendedRing.inl φ ψ a * ExtendedRing.inr φ ψ b) x) =
      F a (b • x) := by
  unfold extendBack
  rw [ExtendedModule.liftAdd_tmul, ExtendedRing.liftAdd_inl_mul_inr]
  rfl

/-- Generators of a module extended to `A ⊗_R R'`. -/
theorem induction_on_extended {N : Type u} [AddCommGroup N] [Module R' N]
    {P : ExtendedModule (ExtendedRing.inr φ ψ) N → Prop}
    (x : ExtendedModule (ExtendedRing.inr φ ψ) N) (h₀ : P 0)
    (ht : ∀ a x, P (ExtendedModule.tmul _ (ExtendedRing.inl φ ψ a) x))
    (ha : ∀ x y, P x → P y → P (x + y)) : P x := by
  induction x using ExtendedModule.induction_on with
  | h₀ => exact h₀
  | ht y x =>
    induction y using ExtendedRing.induction_on with
    | h₀ =>
      rw [show ExtendedModule.tmul (ExtendedRing.inr φ ψ) 0 x = 0 from
        DFunLike.congr_fun (map_zero (tmulHom (ExtendedRing.inr φ ψ) N)) x]
      exact h₀
    | ht a b =>
      rw [mul_comm, ExtendedModule.tmul_mul_eq_smul]
      exact ht a _
    | ha y y' hy hy' =>
      rw [show ExtendedModule.tmul (ExtendedRing.inr φ ψ) (y + y') x =
          ExtendedModule.tmul _ y x + ExtendedModule.tmul _ y' x from
        DFunLike.congr_fun (map_add (tmulHom (ExtendedRing.inr φ ψ) N) y y') x]
      exact ha _ _ hy hy'
  | ha x y hx hy => exact ha x y hx hy

variable (Q : SplitSemilinearSequence ψ M M₁ M₀)

/-- The first map, extended. -/
def extendIncl : ExtendedModule φ M →+ ExtendedModule (ExtendedRing.inr φ ψ) M₁ :=
  ExtendedModule.liftAdd
    (AddMonoidHom.mk' (fun a => ((tmulHom _ M₁) (ExtendedRing.inl φ ψ a)).comp Q.incl) fun a a' =>
      AddMonoidHom.ext fun x => by rw [map_add, map_add]; rfl)
    fun r a x => by
      show ExtendedModule.tmul _ _ (Q.incl x) = ExtendedModule.tmul _ _ (Q.incl (r • x))
      rw [map_mul, inl_apply_eq_inr, tmul_mul_eq_smul, Q.incl_smul]

/-- The first map on generators. -/
theorem extendIncl_tmul (a : A) (x : M) :
    Q.extendIncl φ (tmul φ a x) = tmul _ (ExtendedRing.inl φ ψ a) (Q.incl x) :=
  ExtendedModule.liftAdd_tmul _ _ a x

/-- The second map, extended. -/
def extendProj : ExtendedModule (ExtendedRing.inr φ ψ) M₁ →+
    ExtendedModule (ExtendedRing.inr φ ψ) M₀ :=
  ExtendedModule.liftAdd
    (AddMonoidHom.mk' (fun y => ((tmulHom _ M₀) y).comp Q.proj) fun y y' =>
      AddMonoidHom.ext fun x => by rw [map_add]; rfl)
    fun s y x => by
      show ExtendedModule.tmul _ _ (Q.proj x) = ExtendedModule.tmul _ _ (Q.proj (s • x))
      rw [tmul_mul_eq_smul, Q.proj_smul]

/-- The second map on generators. -/
theorem extendProj_tmul (y : ExtendedRing φ ψ) (x : M₁) :
    Q.extendProj φ (tmul _ y x) = tmul _ y (Q.proj x) :=
  ExtendedModule.liftAdd_tmul _ _ y x

/-- The retraction, extended. -/
def extendRetraction : ExtendedModule (ExtendedRing.inr φ ψ) M₁ →+ ExtendedModule φ M :=
  extendBack φ
    (AddMonoidHom.mk' (fun a => ((tmulHom φ M) a).comp Q.retraction) fun a a' =>
      AddMonoidHom.ext fun x => by rw [map_add]; rfl)
    fun r a x => by
      show ExtendedModule.tmul φ _ (Q.retraction x) = ExtendedModule.tmul φ _ (Q.retraction _)
      rw [tmul_mul_eq_smul, Q.retraction_smul]

/-- The retraction on generators. -/
theorem extendRetraction_tmul (a : A) (x : M₁) :
    Q.extendRetraction φ (tmul _ (ExtendedRing.inl φ ψ a) x) = tmul φ a (Q.retraction x) := by
  have h := extendBack_tmul φ (ψ := ψ) (N := M₁) (P := ExtendedModule φ M)
    (AddMonoidHom.mk' (fun a => ((tmulHom φ M) a).comp Q.retraction) fun a a' =>
      AddMonoidHom.ext fun x => by rw [map_add]; rfl)
    (fun r a x => by
      show ExtendedModule.tmul φ _ (Q.retraction x) = ExtendedModule.tmul φ _ (Q.retraction _)
      rw [tmul_mul_eq_smul, Q.retraction_smul]) a 1 x
  rw [map_one, mul_one, one_smul] at h
  exact h

/-- The section, extended. -/
def extendLift : ExtendedModule (ExtendedRing.inr φ ψ) M₀ →+
    ExtendedModule (ExtendedRing.inr φ ψ) M₁ :=
  extendBack φ
    (AddMonoidHom.mk' (fun a => ((tmulHom _ M₁) (ExtendedRing.inl φ ψ a)).comp Q.lift) fun a a' =>
      AddMonoidHom.ext fun x => by rw [map_add, map_add]; rfl)
    fun r a x => by
      show ExtendedModule.tmul _ _ (Q.lift x) = ExtendedModule.tmul _ _ (Q.lift _)
      rw [map_mul, inl_apply_eq_inr, tmul_mul_eq_smul, Q.lift_smul]

/-- The section on generators. -/
theorem extendLift_tmul (a : A) (x : M₀) :
    Q.extendLift φ (tmul _ (ExtendedRing.inl φ ψ a) x) =
      tmul _ (ExtendedRing.inl φ ψ a) (Q.lift x) := by
  have h := extendBack_tmul φ (ψ := ψ) (N := M₀)
    (P := ExtendedModule (ExtendedRing.inr φ ψ) M₁)
    (AddMonoidHom.mk' (fun a => ((tmulHom _ M₁) (ExtendedRing.inl φ ψ a)).comp Q.lift) fun a a' =>
      AddMonoidHom.ext fun x => by rw [map_add, map_add]; rfl)
    (fun r a x => by
      show ExtendedModule.tmul _ _ (Q.lift x) = ExtendedModule.tmul _ _ (Q.lift _)
      rw [map_mul, inl_apply_eq_inr, tmul_mul_eq_smul, Q.lift_smul]) a 1 x
  rw [map_one, mul_one, one_smul] at h
  exact h

/-- **The extended sequence.** -/
def extend : SplitSemilinearSequence (ExtendedRing.inl φ ψ) (ExtendedModule φ M)
    (ExtendedModule (ExtendedRing.inr φ ψ) M₁) (ExtendedModule (ExtendedRing.inr φ ψ) M₀) where
  incl := Q.extendIncl φ
  incl_smul a y := by
    induction y using ExtendedModule.induction_on with
    | h₀ => simp only [smul_zero, map_zero]
    | ht b x =>
      rw [ExtendedModule.smul_tmul, extendIncl_tmul, extendIncl_tmul, ExtendedModule.smul_tmul,
        map_mul]
    | ha y y' hy hy' => simp only [smul_add, map_add, hy, hy']
  proj := Q.extendProj φ
  proj_smul s y := by
    induction y using ExtendedModule.induction_on with
    | h₀ => simp only [smul_zero, map_zero]
    | ht b x =>
      rw [ExtendedModule.smul_tmul, extendProj_tmul, extendProj_tmul, ExtendedModule.smul_tmul]
    | ha y y' hy hy' => simp only [smul_add, map_add, hy, hy']
  retraction := Q.extendRetraction φ
  retraction_smul a y := by
    induction y using induction_on_extended φ with
    | h₀ => simp only [smul_zero, map_zero]
    | ht b x =>
      rw [ExtendedModule.smul_tmul, ← map_mul, extendRetraction_tmul, extendRetraction_tmul,
        ExtendedModule.smul_tmul]
    | ha y y' hy hy' => simp only [smul_add, map_add, hy, hy']
  lift := Q.extendLift φ
  lift_smul a y := by
    induction y using induction_on_extended φ with
    | h₀ => simp only [smul_zero, map_zero]
    | ht b x =>
      rw [ExtendedModule.smul_tmul, ← map_mul, extendLift_tmul, extendLift_tmul,
        ExtendedModule.smul_tmul, ← map_mul]
    | ha y y' hy hy' => simp only [smul_add, map_add, hy, hy']
  retraction_incl y := by
    induction y using ExtendedModule.induction_on with
    | h₀ => simp only [map_zero]
    | ht b x => rw [extendIncl_tmul, extendRetraction_tmul, Q.retraction_incl]
    | ha y y' hy hy' => simp only [map_add, hy, hy']
  proj_lift y := by
    induction y using induction_on_extended φ with
    | h₀ => simp only [map_zero]
    | ht b x => rw [extendLift_tmul, extendProj_tmul, Q.proj_lift]
    | ha y y' hy hy' => simp only [map_add, hy, hy']
  incl_retraction_add_lift_proj y := by
    induction y using induction_on_extended φ with
    | h₀ => simp only [map_zero, add_zero]
    | ht b x =>
      rw [extendRetraction_tmul, extendIncl_tmul, extendProj_tmul, extendLift_tmul]
      exact ((tmulHom (ExtendedRing.inr φ ψ) M₁ (ExtendedRing.inl φ ψ b)).map_add _ _).symm.trans
        (congrArg (tmul _ _) (Q.incl_retraction_add_lift_proj x))
    | ha y y' hy hy' => rw [map_add, map_add, map_add, map_add, add_add_add_comm, hy, hy']

variable {B : Type u} [CommRing B] [Algebra k B] {φ' : R →ₐ[k] B} (g : A →ₐ[k] B)
  (h : g.comp φ = φ')

/-- The first maps commute with maps of algebras under `R`. -/
theorem map_extend_incl (y : ExtendedModule φ M) :
    ExtendedModule.map (ExtendedRing.map ψ g h) (map_comp_inr g h) ((Q.extend φ).incl y) =
      (Q.extend φ').incl (ExtendedModule.map g h y) := by
  induction y using ExtendedModule.induction_on with
  | h₀ => simp only [map_zero]
  | ht b x =>
    show ExtendedModule.map _ _ (Q.extendIncl φ _) = Q.extendIncl φ' _
    rw [extendIncl_tmul, ExtendedModule.map_tmul, ExtendedModule.map_tmul, extendIncl_tmul,
      map_inl]
  | ha y y' hy hy' => simp only [map_add, hy, hy']

/-- The second maps commute with maps of algebras under `R`. -/
theorem map_extend_proj (y : ExtendedModule (ExtendedRing.inr φ ψ) M₁) :
    ExtendedModule.map (ExtendedRing.map ψ g h) (map_comp_inr g h) ((Q.extend φ).proj y) =
      (Q.extend φ').proj (ExtendedModule.map (ExtendedRing.map ψ g h) (map_comp_inr g h) y) := by
  induction y using ExtendedModule.induction_on with
  | h₀ => simp only [map_zero]
  | ht b x =>
    show ExtendedModule.map _ _ (Q.extendProj φ _) = Q.extendProj φ' _
    rw [extendProj_tmul, ExtendedModule.map_tmul, ExtendedModule.map_tmul, extendProj_tmul]
  | ha y y' hy hy' => simp only [map_add, hy, hy']

end SplitSemilinearSequence

end LanglandsSpectral

end
