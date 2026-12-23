/-
Fixed vectors of finite groups which act on a four-dimensional space and on the quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.RingTheory.IntegralDomain

/-!
# Fixed vectors of finite groups

Let a finite group act on a four-dimensional Euclidean space by rotations, and on the quaternions by
automorphisms.  If only the identity acts trivially on the space, then the fixed quaternions have no
smaller dimension than the fixed vectors.

## Main results

* `FurtherProofs.Orbifold.finrank_fixed_le`: the dimensions.
-/

open scoped Quaternion ContDiff
open Module

namespace FurtherProofs.Orbifold

/-- An isometry which fixes a space pointwise is given by one of the complement. -/
private theorem exists_restrict {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Submodule ℝ V} {a : V ≃ₗᵢ[ℝ] V} (ha : ∀ v ∈ K, a v = v)
    (hdet : LinearMap.det (a.toLinearEquiv : V →ₗ[ℝ] V) = 1) :
    ∃ b : Kᗮ ≃ₗᵢ[ℝ] Kᗮ, (∀ v, (b v : V) = a v) ∧
      LinearMap.det (b.toLinearEquiv : Kᗮ →ₗ[ℝ] Kᗮ) = 1 := by
  have h : Kᗮ ≤ Kᗮ.comap (a.toLinearEquiv : V →ₗ[ℝ] V) := fun v hv => by
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    show inner ℝ u (a v) = 0
    rw [← ha u hu, a.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).1 hv u hu
  let b : Kᗮ →ₗᵢ[ℝ] Kᗮ := ⟨(a.toLinearEquiv : V →ₗ[ℝ] V).restrict h, fun v => a.norm_map v⟩
  refine ⟨b.toLinearIsometryEquiv rfl, fun v => rfl, ?_⟩
  have h1 : Kᗮ.mapQ Kᗮ (a.toLinearEquiv : V →ₗ[ℝ] V) h = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := Kᗮ.mkQ_surjective v
    obtain ⟨k, hk, w, hw, rfl⟩ := K.exists_add_mem_mem_orthogonal v
    refine (Submodule.Quotient.eq Kᗮ).2 ?_
    show a (k + w) - (k + w) ∈ Kᗮ
    rw [map_add, ha k hk, add_sub_add_left_eq_sub]
    exact sub_mem (h hw) hw
  have h2 := (a.toLinearEquiv : V →ₗ[ℝ] V).det_eq_det_mul_det Kᗮ h
  rw [h1, LinearMap.det_id, mul_one, hdet] at h2
  exact h2.symm

/-- **The dimensions of the fixed vectors** of a finite group of rotations of a four-dimensional
space which acts on the quaternions. -/
theorem finrank_fixed_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = 4)
    {S : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))} [Finite S]
    (hdet : ∀ x ∈ S, LinearMap.det (x.1.toLinearEquiv : V →ₗ[ℝ] V) = 1)
    (hmul : ∀ x ∈ S, ∀ p q, x.2 (p * q) = x.2 p * x.2 q) (h1 : ∀ x ∈ S, x.1 = 1 → x.2 = 1)
    {K : Submodule ℝ V} (hK : ∀ v ∈ K, ∀ x ∈ S, x.1 v = v) {K' : Submodule ℝ ℍ[ℝ]}
    (hK' : ∀ q, (∀ x ∈ S, x.2 q = q) → q ∈ K') : finrank ℝ K ≤ finrank ℝ K' := by
  have hone (x) (hx : x ∈ S) : x.2 1 = 1 :=
    (mul_eq_left₀ (show x.2 1 ≠ 0 by simp)).1 (by rw [← hmul x hx, mul_one])
  have hK1 : (1 : ℍ[ℝ]) ∈ K' := hK' 1 hone
  have h2 : 0 < finrank ℝ K' :=
    finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, hK1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
  have h4 (h : ∀ x ∈ S, x.2 = 1) : finrank ℝ K ≤ finrank ℝ K' := by
    have h3 : K' = ⊤ := eq_top_iff.2 fun q _ => hK' q fun x hx => by rw [h x hx]; rfl
    rw [h3, finrank_top, Quaternion.finrank_eq_four, ← hV]
    exact K.finrank_le
  by_cases hS : ∀ x ∈ S, x.1 = 1
  · exact h4 fun x hx => h1 x hx (hS x hx)
  push Not at hS
  obtain ⟨x₀, hx₀, hx₀1⟩ := hS
  by_contra! h5
  choose f hf hfdet using fun x : S => exists_restrict (fun v hv => hK v hv x x.2) (hdet x x.2)
  have hext {x y : S} (h : ∀ v : Kᗮ, f x v = f y v) : x.1.1 = y.1.1 := by
    refine LinearIsometryEquiv.ext fun v => ?_
    obtain ⟨k, hk, w, hw, rfl⟩ := K.exists_add_mem_mem_orthogonal v
    rw [map_add, map_add, hK k hk x x.2, hK k hk y y.2, ← hf x ⟨w, hw⟩, ← hf y ⟨w, hw⟩, h]
  have hsum : finrank ℝ K + finrank ℝ Kᗮ = 4 := hV ▸ K.finrank_add_finrank_orthogonal
  have hfone (v) : f 1 v = v := Subtype.ext (hf 1 v)
  -- the complement is a plane
  have h6 : finrank ℝ Kᗮ = 2 := by
    have h7 : finrank ℝ Kᗮ ≠ 0 := fun h7 => hx₀1 (hext (x := ⟨x₀, hx₀⟩) (y := 1) fun v =>
      have := finrank_zero_iff.1 h7
      Subsingleton.elim _ _)
    have h8 : finrank ℝ Kᗮ ≠ 1 := fun h8 => by
      obtain ⟨u, -, hu⟩ := finrank_eq_one_iff'.1 h8
      obtain ⟨c, hc⟩ := hu (f ⟨x₀, hx₀⟩ u)
      have h9 : ((f ⟨x₀, hx₀⟩).toLinearEquiv : Kᗮ →ₗ[ℝ] Kᗮ) = c • LinearMap.id :=
        LinearMap.ext fun v => by
          obtain ⟨d, rfl⟩ := hu v
          show f ⟨x₀, hx₀⟩ (d • u) = c • d • u
          rw [map_smul, ← hc, smul_comm]
      have h10 := hfdet ⟨x₀, hx₀⟩
      rw [h9, LinearMap.det_smul, LinearMap.det_id, h8, pow_one, mul_one] at h10
      rw [h10, one_smul] at h9
      exact hx₀1 (hext (x := ⟨x₀, hx₀⟩) (y := 1) fun v => (LinearMap.congr_fun h9 v).trans
        (hfone v).symm)
    omega
  have : Fact (finrank ℝ Kᗮ = 2) := ⟨h6⟩
  let o : Orientation ℝ Kᗮ (Fin 2) := (finBasisOfFinrankEq ℝ Kᗮ h6).orientation
  -- so the group is a group of complex numbers
  choose θ hθ using fun x : S =>
    o.exists_linearIsometryEquiv_eq_of_det_pos (f := f x) (by rw [hfdet]; exact one_pos)
  obtain ⟨u, hu⟩ : ∃ u : Kᗮ, u ≠ 0 :=
    have := nontrivial_of_finrank_pos (h6.symm ▸ two_pos : 0 < finrank ℝ Kᗮ)
    exists_ne 0
  have hang {a b : Real.Angle} (h : o.rotation a u = o.rotation b u) : a = b := by
    have h7 : o.rotation (a - b) u = u := by
      rw [sub_eq_neg_add, ← o.rotation_rotation, h, o.rotation_rotation, neg_add_cancel,
        o.rotation_zero]
      rfl
    exact sub_eq_zero.1 ((o.rotation_eq_self_iff_angle_eq_zero hu _).1 h7)
  have hθmul (x y : S) : θ (x * y) = θ x + θ y := hang (by
    rw [← o.rotation_rotation, ← hθ, ← hθ, ← hθ]
    refine Subtype.ext ?_
    rw [hf, hf, hf]
    rfl)
  have hθone : θ 1 = 0 := by simpa using hθmul 1 1
  let φ : S →* ℂ :=
    { toFun x := (θ x).toCircle
      map_one' := by rw [hθone]; simp
      map_mul' x y := by rw [hθmul, Real.Angle.toCircle_add]; simp }
  have hφ : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun x hx => by
    have h7 : θ x = 0 := by
      have h8 := Real.Angle.arg_toCircle (θ x)
      rw [show ((θ x).toCircle : ℂ) = 1 from hx, Complex.arg_one] at h8
      exact h8.symm
    have h8 : x.1.1 = 1 := hext (x := x) (y := 1) fun v => by rw [hθ, hθ, h7, hθone]
    exact Subtype.ext (Prod.ext h8 (h1 x x.2 h8))
  obtain ⟨g, hg⟩ := (isCyclic_of_injective_ringHom φ hφ).exists_generator
  -- a generator is the conjugation with a quaternion, which all elements fix
  obtain ⟨w, -, hw⟩ := InstantonKnot.exists_conj_of_map_mul (P := EuclideanSpace ℝ (Fin 0))
    isOpen_univ convex_univ (τ := fun _ => g.1.2) (fun _ => hmul g g.2) fun _ => contDiffOn_const
  obtain ⟨hw1, hw⟩ := hw 0 trivial
  have hw0 : w 0 ≠ 0 := norm_ne_zero_iff.1 (hw1.trans_ne one_ne_zero)
  have hgen {q : ℍ[ℝ]} (hq : g.1.2 q = q) (x) (hx : x ∈ S) : x.2 q = q := by
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 (hg ⟨x, hx⟩)
    obtain rfl : (g ^ n).1 = x := congrArg Subtype.val hn
    clear hn hx
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (g ^ n).1.2 hq).trans ih
  have h7 : finrank ℝ K' = 1 := by omega
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h7
    (fun h => one_ne_zero (congrArg Subtype.val h) : (⟨1, hK1⟩ : K') ≠ 0)
    ⟨w 0, hK' _ (hgen ((hw _).trans (mul_inv_cancel_right₀ hw0 _)))⟩
  have hwc : w 0 = c • 1 := (congrArg Subtype.val hc).symm
  refine h5.not_ge (h4 fun x hx => LinearIsometryEquiv.ext fun q => hgen ?_ x hx)
  rw [hw, mul_inv_eq_iff_eq_mul₀ hw0, hwc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

end FurtherProofs.Orbifold
