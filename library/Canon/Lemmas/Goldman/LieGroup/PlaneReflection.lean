/-
A pairing of a reflection of the plane that does not vanish on coboundaries.
-/
import Canon.Goldman.CupPairing
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# A pairing that does not descend to cohomology

The group `{1, -1}` acts on the plane `ℂ` through complex conjugation, and its first cohomology
with coefficients in the Lie algebra of the real linear automorphisms of `ℂ` is zero.  For a
suitable alternating form and the chain `[-1|-1]`, which is no cycle, the pairing is alternating
on cocycles but not zero: it does not descend to cohomology.

## Main definitions

* `Goldman.PlaneReflection.rep`: the representation of `{1, -1}`.
* `Goldman.PlaneReflection.form`: the alternating form.

## Main results

* `Goldman.PlaneReflection.cupPairing_self`: the pairing is alternating on cocycles.
* `Goldman.PlaneReflection.exists_coboundary`: every cocycle is a coboundary.
* `Goldman.PlaneReflection.exists_cupPairing_ne_zero`: two coboundaries with pairing `-4`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Goldman.PlaneReflection

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {φ : ℤˣ →* G}

/-- The image of `-1` changes the sign of the value at `-1` of a cocycle. -/
theorem ad_cocycle
    (u : groupCohomology.cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ))) :
    LieGroup.adRepresentation I G (φ (-1)) (u (-1)) = -u (-1) := by
  have h := (groupCohomology.mem_cocycles₁_iff _).1 u.2 (-1) (-1)
  have h1 := groupCohomology.cocycles₁_map_one u
  rw [neg_mul_neg, one_mul] at h
  exact eq_neg_of_add_eq_zero_left (h.symm.trans h1)

/-- Every cocycle is a coboundary. -/
theorem exists_coboundary
    (u : groupCohomology.cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ))) :
    ∃ X, ∀ γ, u γ = LieGroup.adRepresentation I G (φ γ) X - X := by
  refine ⟨-(2⁻¹ : ℝ) • u (-1), fun γ => ?_⟩
  rcases Int.units_eq_one_or γ with rfl | rfl
  · rw [map_one φ, map_one (LieGroup.adRepresentation I G)]
    exact (groupCohomology.cocycles₁_map_one u).trans (sub_self _).symm
  · rw [map_smul, ad_cocycle]
    module

/-- The image of `-1` changes the sign of the value at `-1` of a coboundary. -/
theorem ad_coboundary (X : GroupLieAlgebra I G) :
    LieGroup.adRepresentation I G (φ (-1)) (LieGroup.adRepresentation I G (φ (-1)) X - X) =
      -(LieGroup.adRepresentation I G (φ (-1)) X - X) := by
  have h : LieGroup.adRepresentation I G (φ (-1)) (LieGroup.adRepresentation I G (φ (-1)) X) =
      X := by
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, neg_mul_neg, one_mul, map_one, map_one]
    rfl
  rw [map_sub, h, neg_sub]

end General

/-- Complex conjugation as an invertible real linear map of the plane. -/
def reflection : (ℂ →L[ℝ] ℂ)ˣ where
  val := Complex.conjCLE
  inv := Complex.conjCLE
  val_inv := by ext; simp
  inv_val := by ext; simp

/-- The representation of `{1, -1}` in which `-1` is the complex conjugation. -/
def rep : ℤˣ →* (ℂ →L[ℝ] ℂ)ˣ where
  toFun ε := if ε = 1 then 1 else reflection
  map_one' := if_pos rfl
  map_mul' := by
    have h : reflection * reflection = 1 := Units.ext (by ext; simp [reflection])
    intro ε δ
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      simp [h]

/-- The alternating form `(S, T) ↦ im S(1) re T(i) - re S(i) im T(1)` on the real linear maps. -/
def form : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ) :=
  show LinearMap.BilinForm ℝ (ℂ →L[ℝ] ℂ) from LinearMap.mk₂ ℝ
    (fun S T => (S 1).im * (T Complex.I).re - (S Complex.I).re * (T 1).im)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

theorem form_apply (S T : ℂ →L[ℝ] ℂ) :
    form S T = (S 1).im * (T Complex.I).re - (S Complex.I).re * (T 1).im := rfl

/-- The chain `[-1|-1]` pairs two cochains to `form (u (-1), Ad (v (-1)))`. -/
theorem cupPairing_eq (u v : ℤˣ → GroupLieAlgebra 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ) :
    cupPairing 𝓘(ℝ, ℂ →L[ℝ] ℂ) form rep (Finsupp.single (-1, -1) 1) u v =
      form (u (-1)) (LieGroup.adRepresentation 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ (rep (-1))
        (v (-1))) := by
  rw [cupPairing, Finsupp.sum_single_index (by simp), one_smul]

/-- The form is alternating. -/
theorem form_self (S : GroupLieAlgebra 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ) : form S S = 0 := by
  show (@id (ℂ →L[ℝ] ℂ) S 1).im * (@id (ℂ →L[ℝ] ℂ) S Complex.I).re -
    (@id (ℂ →L[ℝ] ℂ) S Complex.I).re * (@id (ℂ →L[ℝ] ℂ) S 1).im = 0
  ring

/-- The pairing is alternating on cocycles. -/
theorem cupPairing_self (u : groupCohomology.cocycles₁ (Rep.of
    ((LieGroup.adRepresentation 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ).comp rep))) :
    cupPairing 𝓘(ℝ, ℂ →L[ℝ] ℂ) form rep (Finsupp.single (-1, -1) 1) u u = 0 := by
  rw [cupPairing_eq, ad_cocycle, map_neg, form_self, neg_zero]

/-- The reflection acts on the Lie algebra by conjugation. -/
theorem ad_rep (S : ℂ →L[ℝ] ℂ) (z : ℂ) :
    @id (ℂ →L[ℝ] ℂ) (LieGroup.adRepresentation 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ (rep (-1)) S) z =
      (starRingEnd ℂ) (S ((starRingEnd ℂ) z)) := by
  have h : @id (ℂ →L[ℝ] ℂ) (LieGroup.adRepresentation 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ (rep (-1)) S) =
      (rep (-1) : ℂ →L[ℝ] ℂ) * S * (↑(rep (-1))⁻¹ : ℂ →L[ℝ] ℂ) := Units.mfderiv_conj_apply _ S
  rw [h]
  rfl

/-- The pairing of the coboundaries of two elements on which the reflection acts by `-1`. -/
theorem cupPairing_coboundary {X Y : GroupLieAlgebra 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ}
    (hX : LieGroup.adRepresentation 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ (rep (-1)) X = -X)
    (hY : LieGroup.adRepresentation 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ (rep (-1)) Y = -Y) :
    cupPairing 𝓘(ℝ, ℂ →L[ℝ] ℂ) form rep (Finsupp.single (-1, -1) 1)
      (fun γ => LieGroup.adRepresentation 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ (rep γ) X - X)
      (fun γ => LieGroup.adRepresentation 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ (rep γ) Y - Y) =
        -(4 * form X Y) := by
  rw [cupPairing_eq, ad_coboundary, hX, hY, map_neg, map_sub, map_neg, map_sub, map_neg,
    LinearMap.sub_apply, LinearMap.neg_apply]
  ring

/-- Two coboundaries whose pairing is not zero. -/
theorem exists_cupPairing_ne_zero : ∃ X Y,
    cupPairing 𝓘(ℝ, ℂ →L[ℝ] ℂ) form rep (Finsupp.single (-1, -1) 1)
      (fun γ => LieGroup.adRepresentation 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ (rep γ) X - X)
      (fun γ => LieGroup.adRepresentation 𝓘(ℝ, ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)ˣ (rep γ) Y - Y) ≠ 0 := by
  refine ⟨(Complex.reCLM.smulRight Complex.I : ℂ →L[ℝ] ℂ),
    (Complex.imCLM.smulRight (1 : ℂ) : ℂ →L[ℝ] ℂ), ne_of_eq_of_ne (cupPairing_coboundary
      (ContinuousLinearMap.ext fun z => (ad_rep _ z).trans
        (show _ = -(z.re • Complex.I) by simp))
      (ContinuousLinearMap.ext fun z => (ad_rep _ z).trans
        (show _ = -(z.im • (1 : ℂ)) by simp))) ?_⟩
  rw [form_apply]
  norm_num

end Goldman.PlaneReflection
