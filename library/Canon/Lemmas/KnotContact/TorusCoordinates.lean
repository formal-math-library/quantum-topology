/-
Coordinates on the unit conormal torus of a knot with a Seifert normal field.
-/
import Canon.KnotContact.DiscWeight
import Canon.Lemmas.KnotContact.WeightUnique
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Lemmas

/-!
# Coordinates on the conormal torus

With a Seifert normal field every point of the conormal torus has coordinates, unique up to
periods, so continuous lifts of one path differ by a constant.

## Main statements

* `KnotContact.exists_torusPoint`: coordinates exist.
* `KnotContact.lift_sub_const`: two lifts on a connected set differ by a constant.
-/

open Set Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N : ℝ → Space}

/-- The unit tangent and the normal are orthogonal unit vectors. -/
theorem isUnitPair_unitTangent (hN : IsSeifertNormal K N) (s : ℝ) :
    IsUnitPair (unitTangent K s) (N s) := by
  refine ⟨?_, hN.norm_eq_one _, ?_⟩
  · rw [unitTangent, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s))]
  · simp [unitTangent, real_inner_smul_right, hN.inner_deriv]

/-- A unit vector orthogonal to a unit vector `T` is a combination of `N` and `T × N`, for a unit
vector `N` orthogonal to `T`. -/
theorem eq_smul_add_smul_of_inner_eq_zero {T N v : Space} (h : IsUnitPair T N)
    (hv : ⟪v, T⟫ = 0) : v = ⟪v, N⟫ • N + ⟪v, cross T N⟫ • cross T N := by
  obtain ⟨pp, ee, pe⟩ := h.inner_self
  have hTN : ⟪cross T N, cross T N⟫ = 1 := by rw [inner_cross_cross, pp, ee, pe]; ring
  have hNc : ⟪N, cross T N⟫ = 0 := (inner_self_cross _ _).2
  have hTc : ⟪T, cross T N⟫ = 0 := (inner_self_cross _ _).1
  have e : ‖v - (⟪v, N⟫ • N + ⟪v, cross T N⟫ • cross T N)‖ ^ 2 =
      ⟪v, v⟫ - ⟪v, N⟫ ^ 2 - ⟪v, cross T N⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, ee, hTN, hNc,
      real_inner_comm N (cross T N), real_inner_comm v N, real_inner_comm v (cross T N)]
    ring
  have key := inner_cross_sq T v N
  rw [pp, ee, pe, hv] at key
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, e]
  linarith [key]

/-- Every point of the torus has coordinates, for every field of unit normals. -/
theorem exists_torusPoint_of_isUnitPair (hN : ∀ s, IsUnitPair (unitTangent K s) (N s)) {x : Phase}
    (hx : x ∈ unitConormal K) : ∃ a : ℝ × ℝ, torusPoint K N a.1 a.2 = x := by
  obtain ⟨s, hs, hn, ho⟩ := hx
  have h := hN s
  have hv : ⟪x.2, unitTangent K s⟫ = 0 := by
    rw [unitTangent, real_inner_smul_right, ho, mul_zero]
  have e := eq_smul_add_smul_of_inner_eq_zero h hv
  set z : ℂ := ⟨⟪x.2, N s⟫, ⟪x.2, cross (unitTangent K s) (N s)⟫⟩ with hz
  obtain ⟨pp, ee, pe⟩ := h.inner_self
  have key := inner_cross_sq (unitTangent K s) x.2 (N s)
  rw [pp, ee, pe, hv, real_inner_self_eq_norm_sq x.2, hn] at key
  have hnz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, hz, Real.sqrt_eq_one]
    linarith [key]
  refine ⟨(s, Complex.arg z), Prod.ext hs ?_⟩
  simp only [torusPoint]
  rw [Complex.sin_arg, Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hnz]; exact one_ne_zero)), hnz,
    div_one, div_one]
  exact e.symm

/-- Every point of the torus has coordinates. -/
theorem exists_torusPoint (hN : IsSeifertNormal K N) {x : Phase} (hx : x ∈ unitConormal K) :
    ∃ a : ℝ × ℝ, torusPoint K N a.1 a.2 = x :=
  exists_torusPoint_of_isUnitPair (isUnitPair_unitTangent hN) hx

/-- Coordinates of a point of the torus are unique up to periods, for every periodic field of unit
normals. -/
theorem exists_int_of_torusPoint_eq_of_isUnitPair (hN : ∀ s, IsUnitPair (unitTangent K s) (N s))
    (hp : Function.Periodic N (2 * Real.pi)) {s θ s' θ' : ℝ}
    (h : torusPoint K N s θ = torusPoint K N s' θ') :
    ∃ m n : ℤ, s - s' = m * (2 * Real.pi) ∧ θ - θ' = n * (2 * Real.pi) := by
  simp only [torusPoint, Prod.mk.injEq] at h
  obtain ⟨-, k, hk⟩ := K.injective h.1
  have hper : Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const, show (fun y => K 0 (y + 2 * Real.pi)) = K 0 from
      funext (K.periodic 0)]
  have e : s' + k * (2 * Real.pi) = s := by linarith
  have hT : unitTangent K s = unitTangent K s' := by
    simp only [unitTangent, ← e, hper.int_mul k s']
  have hN' : N s = N s' := by rw [← e, hp.int_mul k s']
  have heq := h.2
  rw [← hT, ← hN'] at heq
  obtain ⟨pp, ee, pe⟩ := (hN s).inner_self
  have hc := congrArg (fun v => ⟪v, N s⟫) heq
  have hd := congrArg (fun v => ⟪v, cross (unitTangent K s) (N s)⟫) heq
  simp only [inner_add_left, real_inner_smul_left, inner_cross_cross] at hc hd
  simp only [inner_cross_swap, (inner_self_cross _ _).2, pp, ee, pe, mul_zero, mul_one, zero_mul,
    neg_zero, add_zero, zero_add, sub_zero] at hc hd
  obtain ⟨n, hn⟩ := exists_int_of_cos_sin hc hd
  exact ⟨k, n, by linarith, hn⟩

/-- Coordinates of a point of the torus are unique up to periods. -/
theorem exists_int_of_torusPoint_eq (hN : IsSeifertNormal K N) {s θ s' θ' : ℝ}
    (h : torusPoint K N s θ = torusPoint K N s' θ') :
    ∃ m n : ℤ, s - s' = m * (2 * Real.pi) ∧ θ - θ' = n * (2 * Real.pi) :=
  exists_int_of_torusPoint_eq_of_isUnitPair (isUnitPair_unitTangent hN) hN.periodic h

/-- Two lifts of one path on a connected set differ by a constant. -/
theorem lift_sub_const (hN : IsSeifertNormal K N) {S : Set ℝ} (hS : IsPreconnected S)
    {f g : ℝ → ℝ × ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (h : ∀ s ∈ S, torusPoint K N (f s).1 (f s).2 = torusPoint K N (g s).1 (g s).2) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : f a - g a = f b - g b := by
  have hc : ((fun s => f s - g s) '' S).Countable := by
    refine (Set.countable_range fun k : ℤ × ℤ =>
      ((k.1 * (2 * Real.pi), k.2 * (2 * Real.pi)) : ℝ × ℝ)).mono ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨m, n, hm, hn⟩ := exists_int_of_torusPoint_eq hN (h s hs)
    exact ⟨(m, n), Prod.ext hm.symm hn.symm⟩
  exact Set.Countable.isTotallyDisconnected hc _ subset_rfl (hS.image _ (hf.sub hg))
    ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩


end KnotContact

end
