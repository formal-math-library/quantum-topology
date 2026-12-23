/-
Extensions of finite groups by abelian groups with unique roots.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Extensions of finite groups by abelian groups with unique roots split

* `MonoidHom.exists_rightInverse_of_bijective_pow`: a surjective homomorphism to a finite group
  whose kernel is abelian with unique roots of the order of that group has a homomorphic section.
* `MonoidHom.bijective_pow_quotient_range`: the cokernel of an injective endomorphism of the
  units of an algebraically closed field has unique roots of all positive orders.
-/

open Finset

namespace MonoidHom

variable {U G : Type*} [Group U] [Group G]

/-- A surjective homomorphism to a finite group, whose kernel is abelian and has unique roots of
the order of that group, has a homomorphic section: the product of a cocycle over one of its
arguments is a cochain whose boundary is a power of the cocycle. -/
theorem exists_rightInverse_of_bijective_pow [Finite G] (π : U →* G)
    (hπ : Function.Surjective π) (hc : ∀ a b : π.ker, a * b = b * a)
    (hn : Function.Bijective fun a : π.ker => a ^ Nat.card G) :
    ∃ s : G →* U, π.comp s = MonoidHom.id G := by
  classical
  have := Fintype.ofFinite G
  let _ : CommGroup π.ker := { (inferInstance : Group π.ker) with mul_comm := hc }
  choose σ hσ using hπ
  -- the cocycle and the conjugation
  let f : G → G → π.ker := fun g h =>
    ⟨σ g * σ h * (σ (g * h))⁻¹, by simp [MonoidHom.mem_ker, hσ]⟩
  let act : G → π.ker →* π.ker := fun g =>
    { toFun := fun a => ⟨σ g * a * (σ g)⁻¹, by simp [MonoidHom.mem_ker, MonoidHom.mem_ker.1 a.2]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  have hf : ∀ g h l : G, f g h * f (g * h) l = act g (f h l) * f g (h * l) := fun g h l =>
    Subtype.ext (by simp [f, act, mul_assoc])
  let c : G → π.ker := fun g => ∏ l, f g l
  have hsum : ∀ g h : G, f g h ^ Nat.card G * c (g * h) = act g (c h) * c g := by
    intro g h
    calc f g h ^ Nat.card G * c (g * h) = ∏ l, (f g h * f (g * h) l) := by
          rw [prod_mul_distrib, prod_const, card_univ, Nat.card_eq_fintype_card]
      _ = ∏ l, (act g (f h l) * f g (h * l)) := prod_congr rfl fun l _ => hf g h l
      _ = act g (c h) * c g := by
          rw [prod_mul_distrib, map_prod,
            Fintype.prod_equiv (Equiv.mulLeft h) (fun l => f g (h * l)) (fun l => f g l)
              (fun _ => rfl)]
  choose d hd using fun g => hn.2 (c g)⁻¹
  have key : ∀ g h : G, d g * act g (d h) * f g h = d (g * h) := fun g h => hn.1 <| by
    have e : ∀ a b : π.ker, (a * b) ^ Nat.card G = a ^ Nat.card G * b ^ Nat.card G :=
      fun a b => mul_pow a b _
    simp only [e, ← map_pow, hd, map_inv]
    calc (c g)⁻¹ * (act g (c h))⁻¹ * f g h ^ Nat.card G
        = (act g (c h) * c g)⁻¹ * f g h ^ Nat.card G := by rw [mul_inv_rev]
      _ = (c (g * h))⁻¹ := by rw [← hsum, mul_inv_rev, inv_mul_cancel_right]
  let s : G → U := fun g => (d g : U) * σ g
  have hmul : ∀ g h, s (g * h) = s g * s h := fun g h => by
    have := congrArg (fun a : π.ker => (a : U)) (key g h)
    simp only [Subgroup.coe_mul] at this
    simp [s, ← this, act, f, mul_assoc]
  exact ⟨MonoidHom.mk' s hmul, MonoidHom.ext fun g => by
    simp [s, MonoidHom.mem_ker.1 (d g).2, hσ]⟩

/-- The cokernel of an injective endomorphism of the units of an algebraically closed field has
unique roots of every positive order, since the endomorphism permutes the roots of unity. -/
theorem bijective_pow_quotient_range {k : Type*} [Field k] [IsAlgClosed k] {χ : kˣ →* kˣ}
    (hχ : Function.Injective χ) {n : ℕ} (hn : n ≠ 0) :
    Function.Bijective fun a : kˣ ⧸ χ.range => a ^ n := by
  have : NeZero n := ⟨hn⟩
  have root : ∀ y : kˣ, ∃ z : kˣ, z ^ n = y := fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : k) (Nat.pos_of_ne_zero hn)
    refine ⟨Units.mk0 z fun h => y.ne_zero ?_, Units.ext hz⟩
    rw [← hz, h, zero_pow hn]
  change Function.Bijective (powMonoidHom (α := kˣ ⧸ χ.range) n)
  refine ⟨(injective_iff_map_eq_one _).2 fun a ha => ?_, fun a => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    rw [powMonoidHom_apply, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at ha
    obtain ⟨y, hy⟩ := ha
    obtain ⟨z, rfl⟩ := root y
    -- `x / χ z` is a root of unity, and these are all values of `χ`
    have hmap : Set.MapsTo χ (rootsOfUnity n k : Set kˣ) (rootsOfUnity n k) := fun w hw => by
      simp only [SetLike.mem_coe, mem_rootsOfUnity] at hw ⊢
      rw [← map_pow, hw, map_one]
    have hfin : (rootsOfUnity n k : Set kˣ).Finite :=
      Set.finite_coe_iff.1 (inferInstanceAs (Finite (rootsOfUnity n k)))
    have hsurj := (hfin.injOn_iff_bijOn_of_mapsTo hmap).1 hχ.injOn
    have hx : x * (χ z)⁻¹ ∈ (rootsOfUnity n k : Set kˣ) := by
      simp [mem_rootsOfUnity, mul_pow, inv_pow, ← map_pow, hy]
    obtain ⟨w, -, hw⟩ := hsurj.surjOn hx
    exact (QuotientGroup.eq_one_iff x).2 ⟨w * z, by rw [map_mul, hw, inv_mul_cancel_right]⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨z, rfl⟩ := root x
    exact ⟨z, rfl⟩

end MonoidHom
