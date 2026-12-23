/-
Rotations of three-space and the unit quaternions that act by them.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Rotor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Topology.Homotopy.Lifting

/-!
# Unit quaternions over rotations

Every positive orthonormal frame of three-space is the image of the standard one under the action of
a unit quaternion, which is unique up to the sign.  The unit quaternions are a double cover of the
rotations, so a continuous family of rotations over a simply connected space comes from a continuous
family of unit quaternions.

## Main results

* `FurtherProofs.KuperbergFramed.eq_or_eq_neg_of_rotor_eq`: the quaternion is unique up to the
  sign.
* `FurtherProofs.KuperbergFramed.isCoveringMap_rotor`: the double cover.
* `FurtherProofs.KuperbergFramed.exists_lift_rotor`: families of rotations over simply connected
  spaces.
* `FurtherProofs.KuperbergFramed.exists_lift_rotor_path`: families of paths of rotations.
* `FurtherProofs.KuperbergFramed.exists_rotor_of_orthonormal`: positive orthonormal frames.
-/

open Set Metric Manifold3.KKT
open scoped Quaternion

namespace FurtherProofs.KuperbergFramed

/-- A unit quaternion that acts trivially is `1` or `-1`. -/
theorem eq_one_or_of_rotor_eq_one {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) (h : rotor q = 1) :
    q = 1 ∨ q = -1 := by
  have hc (v : VecThree) : imag v * q = q * imag v := by
    have e : imag v = q * imag v * star q := by
      rw [← imag_rotor, h]
      rfl
    have s : star q * q = 1 := by rw [Quaternion.star_mul_self, hq]; rfl
    calc imag v * q = q * imag v * (star q * q) := by rw [← mul_assoc, ← e]
      _ = q * imag v := by rw [s, mul_one]
  have a₁ := congrArg (·.imK) (hc (EuclideanSpace.single 0 1))
  have a₂ := congrArg (·.imJ) (hc (EuclideanSpace.single 0 1))
  have a₃ := congrArg (·.imK) (hc (EuclideanSpace.single 1 1))
  simp at a₁ a₂ a₃
  have hK : q.imK = 0 := by linarith
  have hJ : q.imJ = 0 := by linarith
  have hI : q.imI = 0 := by linarith
  rw [Quaternion.normSq_def', hI, hJ, hK] at hq
  refine (mul_self_eq_one_iff.1 (by linarith : q.re * q.re = 1)).imp (fun h => ?_) fun h => ?_ <;>
  ext <;> simp [h, hI, hJ, hK]

/-- Unit quaternions with the same action are equal up to the sign. -/
theorem eq_or_eq_neg_of_rotor_eq {p q : ℍ[ℝ]} (hp : Quaternion.normSq p = 1)
    (hq : Quaternion.normSq q = 1) (h : rotor p = rotor q) : p = q ∨ p = -q := by
  have s : star q * q = 1 := by rw [Quaternion.star_mul_self, hq]; rfl
  have s' : q * star q = 1 := by rw [Quaternion.self_mul_star, hq]; rfl
  have e : q * (star q * p) = p := by rw [← mul_assoc, s', one_mul]
  refine (eq_one_or_of_rotor_eq_one (q := star q * p) (by simp [hp, hq]) ?_).imp (fun h => ?_)
    fun h => ?_
  · rw [rotor_mul, h, ← rotor_mul, s, rotor_one]
  · rw [← e, h, mul_one]
  · rw [← e, h, mul_neg, mul_one]

/-- The unit quaternions are the sphere. -/
theorem normSq_eq_one_iff {q : ℍ[ℝ]} : Quaternion.normSq q = 1 ↔ q ∈ sphere (0 : ℍ[ℝ]) 1 := by
  rw [mem_sphere_zero_iff_norm, Quaternion.normSq_eq_norm_mul_self, ← sq,
    pow_eq_one_iff_of_nonneg (norm_nonneg q) two_ne_zero]

/-- **The unit quaternions are a covering** of the rotations. -/
theorem isCoveringMap_rotor :
    IsCoveringMap (rangeFactorization fun q : sphere (0 : ℍ[ℝ]) 1 => rotor q) := by
  let φ : sphere (0 : ℍ[ℝ]) 1 →* EndThree :=
    { toFun := fun q => rotor q
      map_one' := rotor_one
      map_mul' := fun p q => rotor_mul p q }
  have hφ : IsDiscrete (φ.ker : Set (sphere (0 : ℍ[ℝ]) 1)) :=
    ((toFinite {1, -1}).subset fun q hq => (eq_one_or_of_rotor_eq_one (normSq_eq_one_iff.2 q.2)
      hq).imp Subtype.ext Subtype.ext).isDiscrete
  have hf : Continuous (rangeFactorization φ) :=
    (continuous_rotor.comp continuous_subtype_val).subtype_mk _
  exact (hf.isClosedMap.isQuotientMap hf rangeFactorization_surjective
    |>.isQuotientCoveringMap_of_subgroupOp φ.ker hφ fun {p q} =>
      Subtype.ext_iff.trans (eq_comm.trans φ.eq_iff)).isCoveringMap

/-- Rotations as values of the covering. -/
theorem mem_range_rotor {R : EndThree} (h : ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R = rotor q) :
    R ∈ range fun q : sphere (0 : ℍ[ℝ]) 1 => rotor q :=
  let ⟨q, hq, e⟩ := h
  ⟨⟨q, normSq_eq_one_iff.1 hq⟩, e.symm⟩

/-- A continuous family of rotations over a simply connected space comes from unit quaternions. -/
theorem exists_lift_rotor {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {R : A → EndThree} (hR : Continuous R)
    (hR1 : ∀ x, ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R x = rotor q) :
    ∃ Q : A → ℍ[ℝ], Continuous Q ∧ ∀ x, Quaternion.normSq (Q x) = 1 ∧ R x = rotor (Q x) := by
  obtain ⟨x₀⟩ : Nonempty A := inferInstance
  obtain ⟨q₀, hq₀⟩ := mem_range_rotor (hR1 x₀)
  obtain ⟨Q, ⟨-, hQ⟩, -⟩ := isCoveringMap_rotor.existsUnique_continuousMap_lifts
    ⟨fun x => ⟨R x, mem_range_rotor (hR1 x)⟩, hR.subtype_mk _⟩ x₀ q₀ (Subtype.ext hq₀)
  exact ⟨fun x => Q x, by fun_prop, fun x =>
    ⟨normSq_eq_one_iff.2 (Q x).2, (congrArg Subtype.val (congrFun hQ x)).symm⟩⟩

/-- A continuous family of paths of rotations which start at the identity comes from paths of unit
quaternions. -/
theorem exists_lift_rotor_path {A : Type*} [TopologicalSpace A] {R : unitInterval × A → EndThree}
    (hR : Continuous R) (hR1 : ∀ z, ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R z = rotor q)
    (hR0 : ∀ x, R (0, x) = 1) : ∃ Q : unitInterval × A → ℍ[ℝ], Continuous Q ∧
      (∀ z, Quaternion.normSq (Q z) = 1 ∧ R z = rotor (Q z)) ∧ ∀ x, Q (0, x) = 1 := by
  let H : C(unitInterval × A, range fun q : sphere (0 : ℍ[ℝ]) 1 => rotor q) :=
    ⟨fun z => ⟨R z, mem_range_rotor (hR1 z)⟩, hR.subtype_mk _⟩
  have h0 (x) : H (0, x) = rangeFactorization (fun q : sphere (0 : ℍ[ℝ]) 1 => rotor q)
      (ContinuousMap.const A 1 x) := Subtype.ext ((hR0 x).trans rotor_one.symm)
  refine ⟨fun z => isCoveringMap_rotor.liftHomotopy H (.const A 1) h0 z, by fun_prop, fun z =>
    ⟨normSq_eq_one_iff.2 (Subtype.prop _), ?_⟩, fun x => ?_⟩
  · exact (congrArg Subtype.val
      (congrFun (isCoveringMap_rotor.liftHomotopy_lifts H (.const A 1) h0) z)).symm
  · exact congrArg Subtype.val (isCoveringMap_rotor.liftHomotopy_zero H (.const A 1) h0 x)

/-- The scalar product of two vectors by the product of quaternions. -/
theorem imag_mul_imag_add (u v : VecThree) :
    imag u * imag v + imag v * imag u = ((-2 * inner ℝ u v : ℝ) : ℍ[ℝ]) := by
  ext <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- The square of a unit vector. -/
theorem imag_mul_self {u : VecThree} (hu : ‖u‖ = 1) : imag u * imag u = -1 := by
  have h := EuclideanSpace.real_norm_sq_eq u
  rw [hu, Fin.sum_univ_three] at h
  ext
  · simp
    linarith
  all_goals simp; ring

/-- Three quaternions with the relations of the units come from the units by a conjugation. -/
theorem exists_rotor_of_mul_eq {u v w : VecThree} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (hw : imag u * imag v = imag w) :
    ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ rotor q (EuclideanSpace.single 0 1) = u ∧
      rotor q (EuclideanSpace.single 1 1) = v ∧ rotor q (EuclideanSpace.single 2 1) = w := by
  have hba := imag_mul_imag_add u v
  rw [huv, hw] at hba
  replace hba : imag v * imag u = -imag w := by
    rw [eq_neg_iff_add_eq_zero, add_comm, hba]
    simp
  have haa := imag_mul_self hu
  have hbb := imag_mul_self hv
  set a := imag u
  set b := imag v
  set c := imag w
  have hac : a * c = -b := by rw [← hw, ← mul_assoc, haa, neg_one_mul]
  have hcb : c * b = -a := by rw [← hw, mul_assoc, hbb, mul_neg_one]
  have hbc : b * c = a := by rw [← hw, ← mul_assoc, hba, neg_mul, hcb, neg_neg]
  let e : Fin 3 → ℍ[ℝ] := fun i => imag (EuclideanSpace.single i 1)
  have e₀₀ : e 0 * e 0 = -1 := by ext <;> simp [e]
  have e₁₀ : e 1 * e 0 = -e 2 := by ext <;> simp [e]
  have e₂₀ : e 2 * e 0 = e 1 := by ext <;> simp [e]
  have e₀₁ : e 0 * e 1 = e 2 := by ext <;> simp [e]
  have e₁₁ : e 1 * e 1 = -1 := by ext <;> simp [e]
  have e₂₁ : e 2 * e 1 = -e 0 := by ext <;> simp [e]
  let Q : ℍ[ℝ] → ℍ[ℝ] := fun p => p - a * p * e 0 - b * p * e 1 - c * p * e 2
  have h₀ (p) : a * Q p = Q p * e 0 := by
    simp only [Q, mul_sub, sub_mul, mul_assoc _ _ (e 0), e₀₀, e₁₀, e₂₀]
    simp only [← mul_assoc, haa, hw, hac]
    noncomm_ring
  have h₁ (p) : b * Q p = Q p * e 1 := by
    simp only [Q, mul_sub, sub_mul, mul_assoc _ _ (e 1), e₀₁, e₁₁, e₂₁]
    simp only [← mul_assoc, hbb, hba, hbc]
    noncomm_ring
  have h₂ (p) : c * Q p = Q p * e 2 := by
    rw [← hw, mul_assoc, h₁, ← mul_assoc, h₀, mul_assoc, e₀₁]
  obtain ⟨p, hp⟩ : ∃ p, Q p ≠ 0 := by
    by_contra! h
    have r₀ := congrArg (·.re) (h 1)
    have r₁ := congrArg (·.imI) (h (e 0))
    have r₂ := congrArg (·.imJ) (h (e 1))
    have r₃ := congrArg (·.imK) (h (e 2))
    simp [Q, e, a, b, c] at r₀ r₁ r₂ r₃
    linarith
  have hn : ‖Q p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hq : Quaternion.normSq (‖Q p‖⁻¹ • Q p) = 1 := by
    rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self]
    field_simp
  have hr {i} {x : VecThree} (h : imag x * Q p = Q p * e i) :
      rotor (‖Q p‖⁻¹ • Q p) (EuclideanSpace.single i 1) = x := imag_injective <| by
    rw [imag_rotor]
    change ‖Q p‖⁻¹ • Q p * e i * _ = _
    rw [smul_mul_assoc, ← h, ← mul_smul_comm, mul_assoc, Quaternion.self_mul_star, hq]
    exact mul_one _
  exact ⟨_, hq, hr (h₀ p), hr (h₁ p), hr (h₂ p)⟩

/-- Every positive orthonormal frame comes from the standard one by a unit quaternion. -/
theorem exists_rotor_of_orthonormal {w : Fin 3 → VecThree} (hw : Orthonormal ℝ w)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w) :
    ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ ∀ i, rotor q (EuclideanSpace.single i 1) = w i := by
  have ho {i j} (hij : i ≠ j) : imag (w i) * imag (w j) = -(imag (w j) * imag (w i)) := by
    rw [eq_neg_iff_add_eq_zero, imag_mul_imag_add, hw.2 hij]
    simp
  have h : imag (w 0) * imag (w 1) = imag (w 2) := by
    have h₁ : imag (w 0) * imag (w 1) * imag (w 2) = imag (w 2) * (imag (w 0) * imag (w 1)) := by
      rw [mul_assoc, ho (by decide : (1 : Fin 3) ≠ 2), mul_neg, ← mul_assoc,
        ho (by decide : (0 : Fin 3) ≠ 2), neg_mul, neg_neg, mul_assoc]
    have h₂ : imag (w 0) * imag (w 1) * (imag (w 0) * imag (w 1)) = -1 := by
      rw [mul_assoc, ← mul_assoc (imag (w 1)), ho (by decide : (1 : Fin 3) ≠ 0), neg_mul, mul_neg,
        mul_assoc, imag_mul_self (hw.1 1), ← mul_assoc, imag_mul_self (hw.1 0)]
      simp
    have h₃ := imag_mul_self (hw.1 2)
    have h₄ : (imag (w 0) * imag (w 1) - imag (w 2)) *
        (imag (w 0) * imag (w 1) + imag (w 2)) = 0 := by
      rw [sub_mul, mul_add, mul_add, h₂, h₁, h₃]
      abel
    refine (mul_eq_zero.1 h₄).elim sub_eq_zero.1 fun h₅ => ?_
    have h₆ : imag (w 0) * imag (w 1) * imag (w 2) = 1 := by
      rw [eq_neg_of_add_eq_zero_left h₅, neg_mul, h₃, neg_neg]
    have h₇ := congrArg (·.re) h₆
    simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply] at h₇ hdet
    linarith
  obtain ⟨q, hq, h₀, h₁, h₂⟩ := exists_rotor_of_mul_eq (hw.1 0) (hw.1 1) (hw.2 (by decide)) h
  refine ⟨q, hq, fun i => ?_⟩
  fin_cases i
  exacts [h₀, h₁, h₂]

end FurtherProofs.KuperbergFramed
