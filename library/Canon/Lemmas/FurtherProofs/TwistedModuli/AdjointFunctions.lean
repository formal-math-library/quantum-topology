/-
Sections of rank one of a bundle of algebras on a quotient of the upper half-plane.
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.RankOne
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Unique
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Sections of the adjoint bundle

Let `ρ` be a special unitary representation of a group that acts on the upper half-plane through a
quotient `Γ`.  The matrices of functions with poles that change by conjugation with `ρ` form a ring.
If this ring has a frame of determinant one, then it has an element that has rank at most one at
every point and is not zero.

## Main definitions

* `TwistedModuli.polarFunctions`: the functions with poles in a given set.
* `TwistedModuli.adjointFunctions`: the ring.

## Main results

* `TwistedModuli.exists_adjointFunction_rank_le_one`: **an element of rank one.**
-/

noncomputable section

open UpperHalfPlane Matrix UnitaryBundles CurveField
open scoped MatrixGroups

namespace TwistedModuli

/-- The functions that are holomorphic off `D` and have poles in `D`. -/
def polarFunctions (D : Set ℍ) : Subalgebra ℂ ({z // z ∉ D} → ℂ) where
  carrier := {u | ∃ n, HasPoles n u}
  algebraMap_mem' c := ⟨0, hasPoles_const c⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
  add_mem' := fun ⟨n, h⟩ ⟨m, h'⟩ =>
    ⟨max n m, (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))⟩

variable {D : Set ℍ} {n : ℕ}

/-- The value of a matrix of functions at a point. -/
def valueAt {I : Type*} [Fintype I] [DecidableEq I] (z : {z // z ∉ D}) :
    Matrix I I (polarFunctions D) →+* Matrix I I ℂ :=
  ((Pi.evalRingHom (fun _ => ℂ) z).comp (polarFunctions D).val.toRingHom).mapMatrix

section

variable {I : Type*} [Fintype I] [DecidableEq I] (z : {z // z ∉ D})
  (X : Matrix I I (polarFunctions D))

@[simp]
theorem valueAt_apply (i i' : I) : valueAt z X i i' = (X i i').1 z := rfl

theorem valueAt_mulVec (u : I → polarFunctions D) (i : I) :
    (valueAt z X).mulVec (fun i => (u i).1 z) i = (X.mulVec u i).1 z := by
  simp [mulVec, dotProduct]

theorem det_valueAt : (valueAt z X).det = X.det.1 z :=
  (RingHom.map_det _ X).symm

theorem valueAt_adjugate : valueAt z X.adjugate = (valueAt z X).adjugate :=
  RingHom.map_adjugate _ X

end

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] (j : Γ →* SL(2, ℝ)) (π : Γ' →* Γ)
  (ρ : Γ' →* specialUnitaryGroup (Fin n) ℂ)

/-- The matrices of functions that change under the group by conjugation. -/
def adjointFunctions (D : Set ℍ) : Subring (Matrix (Fin n) (Fin n) (polarFunctions D)) where
  carrier := {X | ∀ γ (z z' : {z // z ∉ D}), j (π γ) • z.1 = z' →
    valueAt z' X * (ρ γ).1 = (ρ γ).1 * valueAt z X}
  mul_mem' {X Y} hX hY γ z z' h := by
    rw [map_mul, map_mul, mul_assoc, hY γ z z' h, ← mul_assoc, hX γ z z' h, mul_assoc]
  one_mem' γ z z' _ := by rw [map_one, map_one, one_mul, mul_one]
  add_mem' {X Y} hX hY γ z z' h := by
    rw [map_add, map_add, add_mul, mul_add, hX γ z z' h, hY γ z z' h]
  zero_mem' γ z z' _ := by rw [map_zero, map_zero, zero_mul, mul_zero]
  neg_mem' {X} hX γ z z' h := by rw [map_neg, map_neg, neg_mul, mul_neg, hX γ z z' h]

variable {j π ρ}

theorem det_coe (γ : Γ') : (ρ γ).1.det = 1 :=
  (mem_specialUnitaryGroup_iff.1 (ρ γ).2).2

/-- The determinant of a matrix in the ring does not change under the group. -/
theorem det_valueAt_eq {X : Matrix (Fin n) (Fin n) (polarFunctions D)}
    (hX : X ∈ adjointFunctions j π ρ D) (γ : Γ') (z z' : {z // z ∉ D}) (h : j (π γ) • z.1 = z') :
    X.det.1 z' = X.det.1 z := by
  have h1 := congrArg det (hX γ z z' h)
  rwa [det_mul, det_mul, det_coe, mul_one, one_mul, det_valueAt, det_valueAt] at h1

/-- The adjugate of a matrix in the ring lies in the ring. -/
theorem adjugate_mem {X : Matrix (Fin n) (Fin n) (polarFunctions D)}
    (hX : X ∈ adjointFunctions j π ρ D) : X.adjugate ∈ adjointFunctions j π ρ D := by
  intro γ z z' h
  have h1 := congrArg (fun Y => (ρ γ).1 * adjugate Y * (ρ γ).1) (hX γ z z' h)
  simp only [adjugate_mul_distrib, ← mul_assoc, mul_adjugate, det_coe, one_smul, one_mul] at h1
  rw [mul_assoc, mul_assoc, adjugate_mul, det_coe, one_smul, mul_one] at h1
  rwa [valueAt_adjugate, valueAt_adjugate]

variable {A : Type} [CommRing A] [Algebra ℂ A] {v : {z // z ∉ D} → A →ₐ[ℂ] ℂ}

/-- The function of an element of the ring of a chart. -/
def chartFunction (hv : IsChart j D v) : A →+* polarFunctions D :=
  RingHom.codRestrict (RingHom.pi fun z => (v z).toRingHom) (polarFunctions D) hv.exists_hasPoles

theorem chartFunction_apply (hv : IsChart j D v) (a : A) (z : {z // z ∉ D}) :
    (chartFunction hv a).1 z = v z a := rfl

/-- The functions without change under the group are those of the ring. -/
theorem exists_chartFunction_eq (hv : IsChart j D v) (hπ : Function.Surjective π)
    {u : polarFunctions D} (hu : ∀ γ (z z' : {z // z ∉ D}), j (π γ) • z.1 = z' → u.1 z' = u.1 z) :
    ∃ a, chartFunction hv a = u := by
  obtain ⟨m, hm⟩ := u.2
  obtain ⟨a, ha, -⟩ := hv.existsUnique m _ hm fun γ z z' h => by
    obtain ⟨γ, rfl⟩ := hπ γ
    exact hu γ z z' h
  exact ⟨a, Subtype.ext (funext ha)⟩

/-- The value of a scalar matrix. -/
theorem valueAt_scalar (hv : IsChart j D v) (z : {z // z ∉ D}) (a : A) :
    valueAt z (scalar (Fin n) (chartFunction hv a)) = v z a • 1 := by
  ext i i'
  by_cases hi : i = i' <;> simp [hi, chartFunction_apply]

/-- Scalar matrices lie in the ring. -/
def scalarFunction (π : Γ' →* Γ) (ρ : Γ' →* specialUnitaryGroup (Fin n) ℂ) (hv : IsChart j D v) :
    A →+* adjointFunctions j π ρ D :=
  ((scalar (Fin n)).comp (chartFunction hv)).codRestrict _ fun a γ z z' h => by
    change valueAt z' (scalar (Fin n) (chartFunction hv a)) * _ =
      _ * valueAt z (scalar (Fin n) (chartFunction hv a))
    rw [valueAt_scalar, valueAt_scalar, hv.apply_smul _ z z' h, smul_one_mul, mul_smul_one]

/-- **The adjoint bundle has a section of rank one.** -/
theorem exists_adjointFunction_rank_le_one [IsDomain A] [IsCurveField ℂ (FractionRing A)] [NeZero n]
    (hv : IsChart j D v) (hπ : Function.Surjective π)
    {F : Matrix (Fin n × Fin n) (Fin n × Fin n) (polarFunctions D)}
    (hF : ∀ l, (of fun p q => F (p, q) l) ∈ adjointFunctions j π ρ D) (hdet : F.det = 1) :
    ∃ X ∈ adjointFunctions j π ρ D, X ≠ 0 ∧ ∀ z, (valueAt z X).rank ≤ 1 := by
  let R := adjointFunctions j π ρ D
  let : Algebra A R := (scalarFunction π ρ hv).toAlgebra' fun a X => Subtype.ext <|
    scalar_commute _ (fun _ => Commute.all _ _) _
  let x (l) : R := ⟨_, hF l⟩
  let φ (z) : R →+* Matrix (Fin n) (Fin n) ℂ := (valueAt z).comp R.subtype
  have hφ {r r' : R} (h : ∀ z, φ z r = φ z r') : r = r' := Subtype.ext <| Matrix.ext fun i i' =>
    Subtype.ext <| funext fun z => congrFun₂ (h z) i i'
  have hs (z a) : φ z (algebraMap A R a) = v z a • 1 := valueAt_scalar hv z a
  have hsmul (z) (a : Fin n × Fin n → A) :
      φ z (∑ l, a l • x l) = ∑ l, v z (a l) • φ z (x l) := by
    rw [map_sum (φ z)]
    exact Finset.sum_congr rfl fun l _ => by rw [Algebra.smul_def, map_mul, hs, smul_one_mul]
  have hρ (γ) : IsUnit (ρ γ).1 := (isUnit_iff_isUnit_det _).2 (by rw [det_coe]; exact isUnit_one)
  -- the coordinates of a matrix
  have hx (z) (M : Matrix (Fin n) (Fin n) ℂ) (c : Fin n × Fin n → ℂ) :
      ∑ l, c l • φ z (x l) = M ↔ (valueAt z F.adjugate).mulVec (fun p => M p.1 p.2) = c := by
    have h1 : (fun p : Fin n × Fin n => (∑ l, c l • φ z (x l)) p.1 p.2) =
        (valueAt z F).mulVec c := funext fun p => by
      rw [Matrix.sum_apply, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    constructor
    · rintro rfl
      rw [h1, mulVec_mulVec, ← map_mul, adjugate_mul, hdet, one_smul, map_one, one_mulVec]
    · rintro rfl
      refine Matrix.ext fun p q => (congrFun h1 (p, q)).trans ?_
      rw [mulVec_mulVec, ← map_mul, mul_adjugate, hdet, one_smul, map_one, one_mulVec]
  have hfin : Module.Finite A R := by
    refine .of_surjective (Fintype.linearCombination A x) fun X => ?_
    have h1 (l) : ∃ a, chartFunction hv a = F.adjugate.mulVec (fun p => X.1 p.1 p.2) l := by
      refine exists_chartFunction_eq hv hπ fun γ z z' h => ?_
      rw [← valueAt_mulVec, ← valueAt_mulVec]
      refine congrFun ((hx z' (φ z' X) _).1 ((hρ γ).mul_left_injective ?_)) l
      have h2 (l) : φ z' (x l) * (ρ γ).1 = (ρ γ).1 * φ z (x l) := (x l).2 γ z z' h
      have h3 : φ z' X * (ρ γ).1 = (ρ γ).1 * φ z X := X.2 γ z z' h
      beta_reduce
      rw [h3, ← (hx z (φ z X) _).2 rfl, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_mul_assoc, h2, mul_smul_comm]; rfl
    choose a ha using h1
    refine ⟨a, hφ fun z => ?_⟩
    rw [Fintype.linearCombination_apply, hsmul, hx]
    exact funext fun l => by rw [← chartFunction_apply hv, ha, ← valueAt_mulVec]; rfl
  obtain ⟨r, hr, h⟩ := exists_forall_rank_le_one ℂ (R := R) (v := fun z => (v z).toRingHom) (φ := φ)
    (fun a h => hv.eq_of_forall fun z => (h z).trans (map_zero _).symm)
    (fun r h => hφ fun z => (h z).trans (map_zero _).symm) hs
    (fun z M => by
      refine ⟨∑ l, algebraMap ℂ A ((valueAt z F.adjugate).mulVec (fun p => M p.1 p.2) l) • x l, ?_⟩
      rw [hsmul, hx]
      exact funext fun l => ((v z).commutes _).symm)
    (fun r h => by
      choose c hc using h
      have h1 (z) : (r.1 0 0).1 z = c z := (congrFun₂ (hc z) 0 0).trans (by simp)
      obtain ⟨a, ha⟩ := exists_chartFunction_eq hv hπ (u := r.1 0 0) fun γ z z' h => by
        rw [h1, h1]
        have h2 : φ z' r * (ρ γ).1 = (ρ γ).1 * φ z r := r.2 γ z z' h
        rw [hc, hc, smul_one_mul, mul_smul_one] at h2
        exact smul_left_injective _ (hρ γ).ne_zero h2
      refine ⟨a, hφ fun z => ?_⟩
      rw [hs, hc, ← h1, ← ha, chartFunction_apply])
    (fun r => by
      obtain ⟨a, ha⟩ := exists_chartFunction_eq hv hπ (det_valueAt_eq r.2)
      refine ⟨⟨_, adjugate_mem r.2⟩, a, hφ fun z => ?_, fun z => ?_⟩
      · rw [map_mul, hs]
        change valueAt z r.1 * valueAt z r.1.adjugate = _
        rw [valueAt_adjugate, mul_adjugate, det_valueAt, ← ha, chartFunction_apply]
      · change v z a = (valueAt z r.1).det
        rw [det_valueAt, ← ha, chartFunction_apply])
  exact ⟨r, r.2, fun h => hr (Subtype.ext h), h⟩

end TwistedModuli
