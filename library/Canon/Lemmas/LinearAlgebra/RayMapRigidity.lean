/-
Linear isomorphisms which induce the same map of rays.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Ray

/-!
# Linear isomorphisms which induce the same map of rays

A linear isomorphism `A : V ≃ₗ[ℝ] W` of real vector spaces induces the bijection
`Module.Ray.map A` between the rays of `V` and the rays of `W`.  Two linear isomorphisms induce
the same bijection only when one is a positive multiple of the other, and then they carry every
orientation of `V` to the same orientation of `W`.  So it makes sense to say that a map of
rays which is induced by a linear isomorphism preserves or reverses orientation.

## Main results

* `LinearEquiv.exists_pos_smul_of_rayMap_eq_self`: a linear automorphism which maps every ray
  to itself is the multiplication by a positive real number.
* `LinearEquiv.exists_pos_smul_of_rayMap_eq`: two linear isomorphisms which induce the same map
  of rays differ by a positive factor.
* `LinearEquiv.orientationMap_eq_of_rayMap_eq`: they carry an orientation to the same
  orientation.
-/

namespace LinearEquiv

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A linear automorphism of a real vector space which maps every ray to itself is the
multiplication by a positive real number. -/
theorem exists_pos_smul_of_rayMap_eq_self (C : V ≃ₗ[ℝ] V) (h : ∀ r, Module.Ray.map C r = r) :
    ∃ a : ℝ, 0 < a ∧ ∀ v, C v = a • v := by
  have hdep : ∀ v, ¬ LinearIndependent ℝ ![v, (C : V →ₗ[ℝ] V) v] := by
    intro v hli
    have hv : v ≠ 0 := by
      have := hli.ne_zero 0
      simpa using this
    have hray := h (rayOfNeZero ℝ v hv)
    rw [Module.Ray.map_apply, ray_eq_iff] at hray
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := hray.exists_pos (C.map_ne_zero_iff.2 hv) hv
    have h0 := (LinearIndependent.pair_iff.1 hli) r₂ (-r₁) (by
      rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]
      exact hr.symm)
    exact hr₂.ne' h0.1
  obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hdep
  have hCa : ∀ v, C v = a • v := fun v => by
    have := congrArg (fun f : V →ₗ[ℝ] V => f v) ha
    simpa using this
  by_cases hV : ∀ v : V, v = 0
  · exact ⟨1, one_pos, fun v => by rw [hV v, map_zero, smul_zero]⟩
  · push Not at hV
    obtain ⟨v, hv⟩ := hV
    refine ⟨a, ?_, hCa⟩
    have hray := h (rayOfNeZero ℝ v hv)
    rw [Module.Ray.map_apply, ray_eq_iff, hCa v] at hray
    rcases lt_trichotomy a 0 with ha0 | ha0 | ha0
    · exact absurd ((sameRay_smul_left_iff_of_ne hv ha0.ne).1 hray) (not_lt.2 ha0.le)
    · exact absurd (hCa v) (by rw [ha0, zero_smul]; exact C.map_ne_zero_iff.2 hv)
    · exact ha0

/-- Two linear isomorphisms of real vector spaces which induce the same map of rays differ by a
positive factor. -/
theorem exists_pos_smul_of_rayMap_eq {A B : V ≃ₗ[ℝ] W}
    (h : ∀ r, Module.Ray.map A r = Module.Ray.map B r) : ∃ a : ℝ, 0 < a ∧ ∀ v, A v = a • B v := by
  obtain ⟨a, ha, hC⟩ := exists_pos_smul_of_rayMap_eq_self (A.trans B.symm) fun r => by
    induction r using Module.Ray.ind with
    | h v hv =>
      have h1 := h (rayOfNeZero ℝ v hv)
      rw [Module.Ray.map_apply, Module.Ray.map_apply] at h1
      rw [Module.Ray.map_apply, ray_eq_iff]
      have h2 : SameRay ℝ (B.symm (A v)) (B.symm (B v)) :=
        ((ray_eq_iff _ _).1 h1).map (B.symm : W →ₗ[ℝ] V)
      simpa using h2
  refine ⟨a, ha, fun v => ?_⟩
  have := congrArg B (hC v)
  simpa using this

/-- Two linear isomorphisms of real vector spaces which induce the same map of rays carry every
orientation of the source to the same orientation of the target. -/
theorem orientationMap_eq_of_rayMap_eq {ι : Type*} [Fintype ι] {A B : V ≃ₗ[ℝ] W}
    (h : ∀ r, Module.Ray.map A r = Module.Ray.map B r) (o : Orientation ℝ V ι) :
    Orientation.map ι A o = Orientation.map ι B o := by
  obtain ⟨a, ha, hAB⟩ := exists_pos_smul_of_rayMap_eq h
  induction o using Module.Ray.ind with
  | h g hg =>
    rw [Orientation.map_apply, Orientation.map_apply, ray_eq_iff]
    have hsymm : ∀ w, B.symm w = a • A.symm w := fun w => by
      apply B.injective
      rw [map_smul, ← hAB, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have hcomp : g.compLinearMap (B.symm : W →ₗ[ℝ] V) =
        a ^ Fintype.card ι • g.compLinearMap (A.symm : W →ₗ[ℝ] V) := by
      ext w
      simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply,
        LinearEquiv.coe_coe]
      rw [show (fun i => B.symm (w i)) = fun i => (fun _ : ι => a) i • A.symm (w i) from
        funext fun i => hsymm (w i), AlternatingMap.map_smul_univ]
      simp
    rw [hcomp]
    exact SameRay.sameRay_pos_smul_right _ (pow_pos ha _)

end LinearEquiv
