/-
Cochains on the extension given by a 3-cocycle that descend to the group.
-/
import Canon.Lemmas.FusionFieldTheory.Cocycle.Extension
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Descent along the extension of a 3-cocycle

Let `E` be the extension of a finite group `G` by the functions to `A` up to constants that a
3-cocycle `ω` gives. A function `μ` on `E` whose coboundary comes from a 2-cochain `β` on `G` is
given on the kernel by one character `χ` of `A`, applied to the product of the values; so `β` is
a coboundary when `χ` sends the products of `ω` over the first argument to a coboundary. For a
homomorphism on `E` of square one on the kernel, when the values of `ω` are squares, `χ` gives a
character of square one on all of `E`, and what is left comes from `G`.

* `FusionFieldTheory.CocycleExtension.ofFun`: the functions as elements of degree one.
* `FusionFieldTheory.CocycleExtension.exists_prod_mul_eq`: the character `χ`.
* `FusionFieldTheory.CocycleExtension.exists_coboundary_of_comap`: descent of a coboundary.
* `FusionFieldTheory.CocycleExtension.exists_sq_eq_one_mul_comap`: descent of a character.
* `FusionFieldTheory.CocycleExtension.proj_eq_one_of_mem_center`: the centre lies in the kernel
  of the projection when `A` has an element that is not its own inverse.
-/

namespace FusionFieldTheory

open groupCohomology

namespace CocycleExtension

variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A} {h : IsMulCocycle₃B ω}

/-- A function as an element of degree one; the shift by `ω x 1 1` makes this a homomorphism. -/
def ofFun : (G → A) →* CocycleExtension h :=
  MonoidHom.mk'
    (fun w =>
      ⟨fun x => w x * (w 1)⁻¹ * (ω x 1 1)⁻¹, 1,
        by rw [h.map_one_one_one, inv_one, mul_one, mul_inv_cancel]⟩)
    fun v w => by
      ext x
      · simp only [fn_mul, Pi.mul_apply, mul_one, h.map_one_one_one]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_one]
        abel
      · exact (one_mul (1 : G)).symm

/-- A constant function gives the identity. -/
theorem ofFun_const (a : A) : ofFun (fun _ => a) = (1 : CocycleExtension h) := by
  ext x
  · change a * a⁻¹ * (ω x 1 1)⁻¹ = (ω x 1 1)⁻¹
    rw [mul_inv_cancel, one_mul]
  · rfl

/-- The product of a function with an element. -/
theorem fn_ofFun_mul (w : G → A) (e : CocycleExtension h) (x : G) :
    (ofFun w * e).fn x = e.fn x * (w x * (w 1)⁻¹) := by
  change w x * (w 1)⁻¹ * (ω x 1 1)⁻¹ * e.fn (x * 1) * ω x 1 e.deg *
      (e.fn 1 * ω 1 1 e.deg)⁻¹ = _
  rw [mul_one, e.fn_one, h.map_one_mid x e.deg]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

/-- An element moves past a function at the cost of a translation. -/
theorem mul_ofFun (e : CocycleExtension h) (w : G → A) :
    e * ofFun w = ofFun (fun x => w (x * e.deg)) * e := by
  ext x
  · rw [fn_ofFun_mul, fn_mul]
    have key : ∀ x d : G, ω (x * d) 1 1 = ω x d 1 * ω d 1 1 := fun x d => by
      have h0 := h x d 1 1
      simp only [mul_one] at h0
      rw [mul_comm, mul_assoc] at h0
      exact mul_left_cancel h0
    have h1 : ω 1 e.deg 1 = 1 := by simpa using key 1 e.deg
    simp only [ofFun, MonoidHom.mk'_apply, one_mul, h1, key x]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  · change e.deg * 1 = 1 * e.deg
    rw [mul_one, one_mul]

variable (h) in
/-- The element of a degree with constant function one. -/
def lift (g : G) : CocycleExtension h := ⟨fun _ => 1, g, rfl⟩

/-- Every element is the product of its function and the lift of its degree. -/
theorem ofFun_mul_lift (e : CocycleExtension h) : ofFun e.fn * lift h e.deg = e := by
  ext x
  · rw [fn_ofFun_mul, e.fn_one, inv_one, mul_one]
    exact one_mul _
  · exact one_mul _

/-- The product of two lifts is the lift of the product times the function of `ω`. -/
theorem lift_mul_lift (g g' : G) :
    lift h g * lift h g' = ofFun (fun x => ω x g g') * lift h (g * g') := by
  ext x
  · rw [fn_ofFun_mul, fn_mul]
    simp only [lift, one_mul]
  · exact (one_mul (g * g')).symm

/-- When `A` has an element that is not its own inverse, a central element of the extension has
degree one, as it must commute with all functions. -/
theorem proj_eq_one_of_mem_center {a : A} (ha : a ^ 2 ≠ 1) {e : CocycleExtension h}
    (he : e ∈ Subgroup.center (CocycleExtension h)) : proj h e = 1 := by
  classical
  change e.deg = 1
  by_contra hd
  have h0 := congrArg (fun f => f.fn e.deg⁻¹)
    (Subgroup.mem_center_iff.1 he (ofFun (Pi.mulSingle 1 a)))
  simp only [mul_ofFun, fn_ofFun_mul, inv_mul_cancel, one_mul, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne hd, Pi.mulSingle_eq_of_ne (inv_ne_one.2 hd), inv_one, mul_one,
    mul_right_inj] at h0
  exact ha (by rw [pow_two, mul_eq_one_iff_eq_inv]; exact h0.symm)

variable [Fintype G] {M : Type*} [CommGroup M]

/-- A function on the extension whose coboundary comes from a 2-cochain on the group is given on
the functions by the product of one character killed by the order of the group. -/
theorem exists_prod_mul_eq {β : G → G → M} {μ : CocycleExtension h → M}
    (hμ : ∀ a b, μ a * μ b = β a.deg b.deg * μ (a * b)) :
    ∃ χ : A →* M, (∀ a, χ a ^ Fintype.card G = 1) ∧
      ∀ w e, μ (ofFun w * e) = (∏ x, χ (w x)) * μ e := by
  classical
  have hone : ∀ d, β 1 d = μ 1 := fun d => by
    have h0 := hμ 1 (lift h d)
    rw [one_mul] at h0
    exact (mul_right_cancel h0).symm
  have hone' : ∀ d, β d 1 = μ 1 := fun d => by
    have h0 := hμ (lift h d) 1
    rw [mul_one, mul_comm] at h0
    exact (mul_right_cancel h0).symm
  have hleft : ∀ w e, μ (ofFun w * e) = μ (ofFun w) * (μ 1)⁻¹ * μ e := fun w e => by
    have h0 := hμ (ofFun w) e
    rw [show (ofFun (h := h) w).deg = 1 from rfl, hone] at h0
    rw [mul_right_comm, h0, mul_comm (μ 1), mul_inv_cancel_right]
  let ν : (G → A) →* M := MonoidHom.mk' (fun w => μ (ofFun w) * (μ 1)⁻¹) fun v w => by
    rw [map_mul, hleft, mul_assoc]
  have hshift : ∀ (w : G → A) (d : G), ν (fun x => w (x * d)) = ν w := fun w d => by
    have h0 := hμ (lift h d) (ofFun w)
    rw [show (ofFun (h := h) w).deg = 1 from rfl, hone', mul_ofFun, hleft] at h0
    change μ (ofFun fun x => w (x * d)) * (μ 1)⁻¹ = μ (ofFun w) * (μ 1)⁻¹
    apply mul_right_cancel (b := μ (lift h d) * μ 1)
    rw [mul_assoc (μ (ofFun w)), mul_comm (μ (lift h d)) (μ 1), inv_mul_cancel_left,
      mul_comm (μ (ofFun w)), h0, mul_left_comm (μ 1), mul_comm (μ 1) (μ (lift h d))]
    rfl
  let χ : A →* M := ν.comp (MonoidHom.mulSingle (fun _ : G => A) 1)
  have hsingle : ∀ (x : G) (a : A), ν (Pi.mulSingle x a) = χ a := fun x a => by
    change _ = ν (Pi.mulSingle 1 a)
    rw [← hshift (Pi.mulSingle 1 a) x⁻¹]
    congr 1
    funext y
    simp only [Pi.mulSingle_apply, mul_inv_eq_one]
  have hprod : ∀ w, ν w = ∏ x, χ (w x) := fun w => by
    conv_lhs => rw [← Finset.univ_prod_mulSingle w]
    rw [map_prod]
    exact Finset.prod_congr rfl fun x _ => hsingle x _
  refine ⟨χ, fun a => ?_, fun w e => ?_⟩
  · have h0 := hprod fun _ => a
    rw [Finset.prod_const, Finset.card_univ] at h0
    rw [← h0]
    change μ (ofFun fun _ => a) * (μ 1)⁻¹ = 1
    rw [ofFun_const, mul_inv_cancel]
  · rw [hleft, ← hprod]
    rfl

/-- A 2-cochain on the group whose pullback to the extension is a coboundary is a coboundary,
when every character killed by the order of the group sends the products of `ω` over the first
argument to a coboundary. -/
theorem exists_coboundary_of_comap
    (hω : ∀ χ : A →* M, (∀ a, χ a ^ Fintype.card G = 1) →
      ∃ R : G → M, ∀ g g', χ (∏ x, ω x g g') * R (g * g') = R g * R g')
    {β : G → G → M} {μ : CocycleExtension h → M}
    (hμ : ∀ a b, μ a * μ b = β a.deg b.deg * μ (a * b)) :
    ∃ ρ : G → M, ∀ g g', β g g' * ρ (g * g') = ρ g * ρ g' := by
  obtain ⟨χ, hpow, hχ⟩ := exists_prod_mul_eq hμ
  obtain ⟨R, hR⟩ := hω χ hpow
  refine ⟨fun g => μ (lift h g) * (R g)⁻¹, fun g g' => ?_⟩
  rw [mul_mul_mul_comm, ← mul_inv, hμ, lift_mul_lift, hχ, ← map_prod, ← hR]
  apply Additive.ofMul.injective
  simp only [lift, ofMul_mul, ofMul_inv]
  abel

/-- When the values of `ω` are squares, a homomorphism on the extension of square one on the
kernel of the projection is the product of one of square one and one that comes from the
group. -/
theorem exists_sq_eq_one_mul_comap (hω : ∀ a b c, IsSquare (ω a b c))
    (f : CocycleExtension h →* M) (hf : ∀ e, e.deg = 1 → f e ^ 2 = 1) :
    ∃ (ε : CocycleExtension h →* M) (ρ : G →* M),
      (∀ e, ε e ^ 2 = 1) ∧ ∀ e, f e = ε e * ρ (proj h e) := by
  classical
  obtain ⟨χ, hpow, hχ⟩ := exists_prod_mul_eq (β := fun _ _ => 1) (μ := f) fun a b => by
    rw [one_mul, map_mul]
  have hsq : ∀ a, χ a ^ 2 = 1 := fun a => by
    have h0 := hχ (Pi.mulSingle 1 a) 1
    rw [mul_one, map_one, mul_one, ← map_prod, Fintype.prod_pi_mulSingle'] at h0
    exact h0 ▸ hf _ rfl
  have hval : ∀ a b c, χ (ω a b c) = 1 := fun a b c => by
    obtain ⟨r, hr⟩ := hω a b c
    rw [hr, map_mul, ← pow_two, hsq]
  have hlift : ∀ g g', f (lift h g) * f (lift h g') = f (lift h (g * g')) := fun g g' => by
    rw [← map_mul, lift_mul_lift, hχ]
    simp only [hval, Finset.prod_const_one, one_mul]
  refine ⟨MonoidHom.mk' (fun e => ∏ x, χ (e.fn x)) fun a b => ?_,
    MonoidHom.mk' (fun g => f (lift h g)) fun g g' => (hlift g g').symm,
    fun e => ?_, fun e => ?_⟩
  · have e1 : ∏ x, χ (b.fn (x * a.deg)) = ∏ x, χ (b.fn x) :=
      Fintype.prod_equiv (Equiv.mulRight a.deg) _ _ fun _ => rfl
    simp only [fn_mul, map_mul, map_inv, hval, mul_one, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ, hpow, inv_one, e1]
  · simp only [MonoidHom.mk'_apply, ← Finset.prod_pow, hsq, Finset.prod_const_one]
  · conv_lhs => rw [← ofFun_mul_lift e, hχ]
    rfl

end CocycleExtension

end FusionFieldTheory
