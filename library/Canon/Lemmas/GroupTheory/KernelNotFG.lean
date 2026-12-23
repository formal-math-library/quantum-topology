/-
Degree kernels of amalgams over the trivial group are not finitely generated.
-/
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree kernels

Let `φ : G →* ℤ` be a homomorphism and let `G` have the universal property of the free product of
two groups `A` and `B` mapped into it.  If `φ` is nontrivial on both, its kernel is not finitely
generated (`MonoidHom.not_fg_ker_of_coprod`): the maps `φ` on `A` and a conjugate of `φ` on `B`
give a homomorphism to the group of the translations acting on the functions `ℤ → ZMod 2`, and
the image of the kernel is an infinite abelian group of exponent two.

If the abelianisation of `G` is free abelian, the kernel of such a homomorphism is not of order
two (`MonoidHom.not_nonempty_mulEquiv_ker_zmod_two`).
-/

open Multiplicative

namespace MonoidHom

private abbrev Trans := Multiplicative (ℤ → ZMod 2)

/-- The translations acting on the functions `ℤ → ZMod 2`, as multiplicative groups. -/
def translationAut : Multiplicative ℤ →* MulAut (Multiplicative (ℤ → ZMod 2)) where
  toFun k :=
    { toFun := fun f => ofAdd fun i => f.toAdd (i - k.toAdd)
      invFun := fun f => ofAdd fun i => f.toAdd (i + k.toAdd)
      left_inv := fun f => by simp
      right_inv := fun f => by simp
      map_mul' := fun f g => rfl }
  map_one' := by ext f; simp
  map_mul' k l := by
    ext f
    simp [sub_sub]

private abbrev Lamplighter := Trans ⋊[translationAut] Multiplicative ℤ

variable {G A B : Type*} [Group G] [Group A] [Group B]

/-- The translation part of a conjugate of two translations. -/
theorem left_conj_inl_inr (p q r : Multiplicative ℤ) (f : Trans) (i : ℤ) :
    (SemidirectProduct.inr p * (SemidirectProduct.inl f * SemidirectProduct.inr q *
        SemidirectProduct.inl f⁻¹ * SemidirectProduct.inr r) *
      SemidirectProduct.inr p⁻¹ : Lamplighter).left.toAdd i =
      f.toAdd (i - p.toAdd) - f.toAdd (i - p.toAdd - q.toAdd) := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    map_one, mul_one, one_mul]
  simp [translationAut, sub_eq_add_neg]

/-- **The degree kernel of a free product is not finitely generated.**  If homomorphisms to any
group extend uniquely from `A` and `B` to `G` and `φ : G →* ℤ` is trivial on neither, the kernel
of `φ` is not finitely generated. -/
theorem not_fg_ker_of_coprod (ι : A →* G) (κ : B →* G)
    (hext : ∀ {H : Type} [Group H] (f : A →* H) (g : B →* H),
      ∃! h : G →* H, h.comp ι = f ∧ h.comp κ = g)
    (φ : G →* Multiplicative ℤ) {a : A} {b : B} (ha : φ (ι a) ≠ 1) (hb : φ (κ b) ≠ 1) :
    ¬ φ.ker.FG := by
  intro hfg
  let e : Trans := ofAdd (Pi.single 0 1)
  obtain ⟨h, ⟨hι, hκ⟩, -⟩ := hext
    ((SemidirectProduct.inr : Multiplicative ℤ →* Lamplighter).comp (φ.comp ι))
    ((MulAut.conj (SemidirectProduct.inl e : Lamplighter)).toMonoidHom.comp
      ((SemidirectProduct.inr : Multiplicative ℤ →* Lamplighter).comp (φ.comp κ)))
  -- the second coordinate is `φ`
  have hright : (SemidirectProduct.rightHom : Lamplighter →* Multiplicative ℤ).comp h = φ := by
    obtain ⟨_, -, hu⟩ := hext (φ.comp ι) (φ.comp κ)
    refine (hu _ ⟨?_, ?_⟩).trans (hu φ ⟨rfl, rfl⟩).symm
    · rw [comp_assoc, hι]
      ext x
      simp
    · rw [comp_assoc, hκ]
      ext x
      simp
  have hr : ∀ g, (h g).right = φ g := fun g => DFunLike.congr_fun hright g
  -- on the kernel the first coordinate is a homomorphism, with finite image
  let P : φ.ker →* Trans :=
    { toFun := fun g => (h g).left
      map_one' := by simp
      map_mul' := fun g g' => by
        have h1 : (h (g : G)).right = 1 := (hr _).trans g.2
        simp [SemidirectProduct.mul_left, h1] }
  have : Group.FG φ.ker := (Group.fg_iff_subgroup_fg φ.ker).2 hfg
  have : Group.FG P.range := Group.fg_range P
  have htor : IsMulTorsion P.range := fun x => by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, Subtype.ext ?_⟩
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    simp only [pow_two, Subgroup.coe_mul, Subgroup.coe_one, toAdd_one, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero ((x : Trans).toAdd i)
  have hfin : Finite P.range := CommGroup.finite_of_fg_isMulTorsion P.range htor
  -- conjugates of one element of the kernel have different images
  set m := (φ (ι a)).toAdd with hm
  set l := (φ (κ b)).toAdd with hl
  have hm0 : m ≠ 0 := fun e0 => ha (toAdd_eq_zero.1 e0)
  have hl0 : l ≠ 0 := fun e0 => hb (toAdd_eq_zero.1 e0)
  have hmem : ∀ j : ℤ, ι a ^ j * (κ b ^ m * (ι a ^ l)⁻¹) * (ι a ^ j)⁻¹ ∈ φ.ker := fun j => by
    simp only [mem_ker, map_mul, map_inv, map_zpow]
    refine toAdd.injective ?_
    simp only [toAdd_mul, toAdd_inv, toAdd_zpow, smul_eq_mul, toAdd_one, ← hm, ← hl]
    ring
  have ha' : h (ι a) = SemidirectProduct.inr (φ (ι a)) := DFunLike.congr_fun hι a
  have hb' : h (κ b) = SemidirectProduct.inl e * SemidirectProduct.inr (φ (κ b)) *
      (SemidirectProduct.inl e)⁻¹ := DFunLike.congr_fun hκ b
  have hval : ∀ j i, (P ⟨_, hmem j⟩).toAdd i =
      (Pi.single (j * m) 1 : ℤ → ZMod 2) i + (Pi.single (j * m + l * m) 1 : ℤ → ZMod 2) i := by
    intro j i
    show (h (ι a ^ j * (κ b ^ m * (ι a ^ l)⁻¹) * (ι a ^ j)⁻¹)).left.toAdd i = _
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow, map_zpow, map_zpow, ha', hb',
      conj_zpow, ← map_zpow SemidirectProduct.inr, ← map_zpow SemidirectProduct.inr,
      ← map_zpow SemidirectProduct.inr, ← map_inv SemidirectProduct.inr,
      ← map_inv SemidirectProduct.inr, ← map_inv SemidirectProduct.inl]
    rw [left_conj_inl_inr, CharTwo.sub_eq_add]
    simp [e, Pi.single_apply, sub_eq_iff_eq_add, ← hm, ← hl]
    ring_nf
  refine not_injective_infinite_finite (fun j : ℤ => P.rangeRestrict ⟨_, hmem j⟩) fun j j' hj => ?_
  have hjj := congrArg (fun f : ℤ → ZMod 2 => f (j * m))
    (congrArg (fun x : P.range => (x : Trans).toAdd) hj)
  simp only [coe_rangeRestrict, hval] at hjj
  have hlm : j * m ≠ j * m + l * m := by simp [hm0, hl0]
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hlm, add_zero] at hjj
  by_contra hne
  have h1 : j * m ≠ j' * m := by simpa [hm0] using hne
  rw [Pi.single_eq_of_ne h1, zero_add] at hjj
  have h2 : j * m = j' * m + l * m := by
    by_contra h2
    simp [Pi.single_eq_of_ne h2] at hjj
  have hjj' := congrArg (fun f : ℤ → ZMod 2 => f (j' * m))
    (congrArg (fun x : P.range => (x : Trans).toAdd) hj)
  simp only [coe_rangeRestrict, hval] at hjj'
  have h3 : j' * m ≠ j * m + l * m := fun h3 => by
    have : l * m = 0 := by linarith
    simp [hl0, hm0] at this
  have hlm' : j' * m ≠ j' * m + l * m := by simp [hm0, hl0]
  simp [Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne hlm'] at hjj'

/-- A homomorphism composed with an isomorphism keeps a finitely generated kernel. -/
theorem fg_ker_comp_mulEquiv {G' H : Type*} [Group G'] [Group H]
    (φ : G' →* H) (e : G ≃* G') (hfg : φ.ker.FG) : (φ.comp e.toMonoidHom).ker.FG := by
  classical
  obtain ⟨S, hS⟩ := hfg
  refine ⟨S.image e.symm.toMonoidHom, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hS]
  exact Subgroup.ext fun g => ⟨fun ⟨k, hk, hkg⟩ => hkg ▸ show φ (e (e.symm k)) = 1 by
    rw [e.apply_symm_apply]; exact hk, fun hg => ⟨e g, hg, e.symm_apply_apply g⟩⟩

/-- If the abelianisation of `G` is free abelian of finite rank, the kernel of a homomorphism of
`G` to the integers is not of order two. -/
theorem not_nonempty_mulEquiv_ker_zmod_two {n : ℕ}
    (f : Additive (Abelianization G) ≃+ (Fin n → ℤ)) (φ : G →* Multiplicative ℤ) :
    ¬ Nonempty (φ.ker ≃* Multiplicative (ZMod 2)) := by
  rintro ⟨e⟩
  have hcard : Nat.card φ.ker = 2 := by
    rw [Nat.card_congr e.toEquiv]
    simp
  obtain ⟨z, hz, huniq⟩ := (Nat.card_eq_two_iff' (1 : φ.ker)).1 hcard
  have hcentral : φ.ker ≤ Subgroup.center G := by
    intro k hk
    rw [Subgroup.mem_center_iff]
    intro g
    by_cases hk1 : (⟨k, hk⟩ : φ.ker) = 1
    · rw [show k = 1 from congrArg Subtype.val hk1]
      simp
    have hconj : g * k * g⁻¹ ∈ φ.ker := (normal_ker φ).conj_mem k hk g
    have hc1 : (⟨_, hconj⟩ : φ.ker) ≠ 1 := fun hc => hk1 (Subtype.ext (by
      simpa using congrArg Subtype.val hc))
    have := congrArg Subtype.val ((huniq _ hc1).trans (huniq _ hk1).symm)
    simp only at this
    exact mul_inv_eq_iff_eq_mul.1 this
  have hcomm := φ.isMulCommutative_of_isCyclic_of_ker_le_center hcentral
  -- so the abelianisation has an element of order two
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm.is_comm.comm }
  have hsq : (Abelianization.of (z : G)) * Abelianization.of (z : G) = 1 := by
    rw [← map_mul, ← Subgroup.coe_mul]
    suffices z * z = 1 by simp [this]
    by_contra hzz
    have := huniq _ hzz
    exact hz (mul_eq_left.1 this)
  have h0 := congrArg (fun x => f (Additive.ofMul x)) hsq
  simp only [ofMul_mul, map_add, ofMul_one, map_zero] at h0
  have hz0 : Abelianization.of (z : G) = 1 := by
    apply Additive.ofMul.injective
    apply f.injective
    rw [ofMul_one, map_zero]
    funext i
    have := congrFun h0 i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    simpa using (show f (Additive.ofMul (Abelianization.of (z : G))) i = 0 by omega)
  exact hz (Subtype.ext (Abelianization.equivOfComm.injective
    (a₁ := (z : G)) (a₂ := 1) (by simpa [Abelianization.equivOfComm] using hz0)))

end MonoidHom
