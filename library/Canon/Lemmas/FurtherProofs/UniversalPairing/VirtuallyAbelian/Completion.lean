/-
Groups with a commutative subgroup of finite index are determined by their completion over it.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Completion
import Canon.Lemmas.FurtherProofs.UniversalPairing.Peripheral
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# Completions of virtually commutative groups

Let finitely generated groups `X` and `Y` have a common completion `P`, and let `L` be a subgroup
of both.  If `L` is commutative, torsion-free and of finite index in `X`, then `X` and `Y` are
conjugate in `P` by an element that commutes with `L`.  Indeed a normal subgroup `M` of `X` in `L`
is the intersection of both groups with its closure, and the closure has unique roots modulo `M`,
so that both groups are complements of it up to `M`, and complements are conjugate.

This is the case of a thickened torus and of the twisted interval bundle over the Klein bottle:
the manifold is determined, relative to its boundary, by its flat bundles with finite groups.

## Main definitions

* `UniversalPairing.permClosure M`: the closure of a subgroup in the completion.

## Main results

* `UniversalPairing.exists_map_conj_eq`: complements with unique roots are conjugate.
* `UniversalPairing.IsCompletionMap.exists_mulEquiv`: groups with a common completion and
  commutative peripheral subgroups of finite index are isomorphic over them.
-/

open Function

open scoped IsMulCommutative

namespace UniversalPairing

section Conjugate

/-- Two homomorphisms from a finite group that agree modulo a commutative normal subgroup with
unique roots are conjugate by an element of it. -/
theorem exists_conj_of_bijective_pow {Q P : Type*} [Group Q] [Finite Q] [Group P] (s t : Q →* P)
    (D : Subgroup P) [D.Normal] [IsMulCommutative D] (hst : ∀ q, t q * (s q)⁻¹ ∈ D)
    (hD : Bijective fun d : D => d ^ Nat.card Q) : ∃ w ∈ D, ∀ q, t q = w * s q * w⁻¹ := by
  have := Fintype.ofFinite Q
  let z : Q → D := fun q => ⟨_, hst q⟩
  have hz : ∀ p q, z (p * q) = z p * MulAut.conjNormal (s p) (z q) := fun p q => Subtype.ext (by
    simp [z, mul_assoc])
  have key (p : Q) : ∏ q, z q = z p ^ Nat.card Q * MulAut.conjNormal (s p) (∏ q, z q) :=
    (Equiv.prod_comp (Equiv.mulLeft p) z).symm.trans (by
      simp_rw [Equiv.coe_mulLeft, hz, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Nat.card_eq_fintype_card, map_prod])
  obtain ⟨w, hw⟩ := hD.2 (∏ q, z q)
  refine ⟨w, w.2, fun p => ?_⟩
  have h : w = z p * MulAut.conjNormal (s p) w := hD.1 (by
    beta_reduce at hw ⊢
    rw [mul_pow, ← map_pow, hw]
    exact key p)
  have h' := congrArg Subtype.val h
  simp only [z, Subgroup.coe_mul, MulAut.conjNormal_apply] at h'
  rw [eq_mul_inv_iff_mul_eq, ← mul_inv_eq_iff_eq_mul]
  exact (h'.trans (by group)).symm

variable {P : Type*} [Group P] {Λ M A B : Subgroup P} [Λ.Normal] [M.Normal]

/-- A subgroup `A` that meets every coset of `Λ` gives a homomorphism from the quotient by `Λ` to
the quotient by the intersection. -/
theorem exists_hom_of_inf_eq (hM : A ⊓ Λ = M) (hA : ∀ p : P, ∃ a ∈ A, (a : P ⧸ Λ) = p) :
    ∃ s : P ⧸ Λ →* P ⧸ M, ∀ a ∈ A, s a = a := by
  choose a haA ha using hA
  have key {p x : P} (hx : x ∈ A) (h : (x : P ⧸ Λ) = p) : (a p : P ⧸ M) = x :=
    QuotientGroup.eq.2 (hM ▸ ⟨A.mul_mem (A.inv_mem (haA p)) hx,
      QuotientGroup.eq.1 ((ha p).trans h.symm)⟩)
  let s : P →* P ⧸ M := MonoidHom.mk' (fun p => a p) fun p q =>
    key (A.mul_mem (haA p) (haA q)) (by rw [QuotientGroup.mk_mul, ha, ha, QuotientGroup.mk_mul])
  exact ⟨QuotientGroup.lift Λ s fun p hp =>
    key A.one_mem ((QuotientGroup.eq_one_iff p).2 hp).symm, fun x hx => key hx rfl⟩

/-- **Complements up to a common intersection are conjugate.**  Let `Λ` be a commutative normal
subgroup of finite index, and let `A` and `B` be subgroups that meet every coset of `Λ` and have the
same intersection `M` with it.  If `Λ` has unique roots modulo `M`, then `B` is conjugate to `A` by
an element of `Λ`. -/
theorem exists_map_conj_eq [Λ.FiniteIndex] [IsMulCommutative Λ] (hMA : A ⊓ Λ = M)
    (hMB : B ⊓ Λ = M) (hA : ∀ p : P, ∃ a ∈ A, (a : P ⧸ Λ) = p)
    (hB : ∀ p : P, ∃ b ∈ B, (b : P ⧸ Λ) = p)
    (hroot : ∀ n ≠ 0, ∀ p ∈ Λ, ∃ w ∈ Λ, (w ^ n)⁻¹ * p ∈ M)
    (huniq : ∀ n ≠ 0, ∀ w ∈ Λ, w ^ n ∈ M → w ∈ M) :
    ∃ w ∈ Λ, A.map (MulAut.conj w).toMonoidHom = B := by
  obtain ⟨s, hs⟩ := exists_hom_of_inf_eq hMA hA
  obtain ⟨t, ht⟩ := exists_hom_of_inf_eq hMB hB
  let D : Subgroup (P ⧸ M) := Λ.map (QuotientGroup.mk' M)
  have : D.Normal := (inferInstance : Λ.Normal).map _ (QuotientGroup.mk'_surjective M)
  have hn : Nat.card (P ⧸ Λ) ≠ 0 := Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  have hst (q : P ⧸ Λ) : t q * (s q)⁻¹ ∈ D := by
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, ha, hap⟩ := hA p
    obtain ⟨b, hb, hbp⟩ := hB p
    exact ⟨b * a⁻¹, (inferInstance : Λ.Normal).mem_comm (QuotientGroup.eq.1 (hap.trans hbp.symm)),
      by rw [← hap, hs a ha, hap, ← hbp, ht b hb, map_mul, map_inv]; rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := exists_conj_of_bijective_pow s t D hst
    ⟨(injective_iff_map_eq_one (powMonoidHom (α := D) _)).2 (by
      rintro ⟨_, p, hp, rfl⟩ h
      exact Subtype.ext ((QuotientGroup.eq_one_iff p).2 (huniq _ hn p hp
        ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val h))))), by
      rintro ⟨_, p, hp, rfl⟩
      obtain ⟨w, hw, h⟩ := hroot _ hn p hp
      exact ⟨⟨_, w, hw, rfl⟩, Subtype.ext (QuotientGroup.eq.2 h)⟩⟩
  have key {a b : P} (ha : a ∈ A) (hb : b ∈ B) (hab : (a : P ⧸ Λ) = b) :
      b⁻¹ * (w * a * w⁻¹) ∈ M := by
    refine QuotientGroup.eq.1 ?_
    rw [← ht b hb, h, ← hab, hs a ha]
    rfl
  refine ⟨w, hw, le_antisymm ?_ fun b hb => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := hB a
    exact (B.mul_mem_cancel_left (B.inv_mem hb)).1
      ((hMB ▸ inf_le_left : M ≤ B) (key ha hb hab.symm))
  · obtain ⟨a, ha, hab⟩ := hA b
    have h := (inferInstance : M.Normal).conj_mem _ (key ha hb hab) w⁻¹
    refine ⟨w⁻¹ * b * w, inv_mem_iff.1 ((A.mul_mem_cancel_right ha).1
      ((hMA ▸ inf_le_left : M ≤ A) ?_)), by simp [mul_assoc]⟩
    simpa [mul_assoc] using h

end Conjugate

/-- A finitely generated commutative group whose elements have roots of all orders is trivial. -/
theorem eq_one_of_forall_exists_pow_eq {E : Type*} [CommGroup E] [Group.FG E]
    (h : ∀ n ≠ 0, ∀ x : E, ∃ y, y ^ n = x) (x : E) : x = 1 := by
  have : Module.Finite ℤ (Additive E) := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨r, hr, h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (⊤ : Submodule ℤ (Additive E)) Module.Finite.fg_top fun x _ => by
      obtain ⟨y, hy⟩ := h 2 two_ne_zero x.toMul
      exact (show (2 : ℤ) • Additive.ofMul y = x from (ofNat_zsmul _ _).trans hy) ▸
        Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) trivial
  have hr0 : r ≠ 0 := by
    rintro rfl
    have := Ideal.mem_span_singleton.1 hr
    omega
  obtain ⟨y, rfl⟩ := h r.natAbs (Int.natAbs_ne_zero.2 hr0) x
  exact pow_natAbs_eq_one.2 (h0 (Additive.ofMul y) trivial)

section Closure

variable {X Y : Type*} [Group X] [Group Y]

/-- Subgroups of finite index contain a kernel. -/
theorem exists_permKernel_le (H : Subgroup X) [H.FiniteIndex] : ∃ k, permKernel X k ≤ H :=
  ⟨_, (permKernel_le_ker le_rfl (QuotientGroup.mk' H.normalCore)).trans
    ((QuotientGroup.ker_mk' _).trans_le H.normalCore_le)⟩

/-- All elements of some kernel have roots in a given commutative subgroup of finite index. -/
theorem exists_forall_permKernel_pow_eq [Group.FG X] (M : Subgroup X) [M.FiniteIndex]
    [IsMulCommutative M] {n : ℕ} (hn : n ≠ 0) :
    ∃ k, ∀ x ∈ permKernel X k, ∃ m ∈ M, m ^ n = x := by
  let R : Subgroup M := (powMonoidHom n).range
  have : Finite (M ⧸ R) := CommGroup.finite_of_fg_isMulTorsion _ fun q => by
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn.bot_lt, (QuotientGroup.eq_one_iff _).2 ⟨m, rfl⟩⟩
  have : R.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (R.map M.subtype).FiniteIndex :=
    ⟨Subgroup.index_map_subtype R ▸ mul_ne_zero R.index_ne_zero_of_finite M.index_ne_zero_of_finite⟩
  obtain ⟨k, hk⟩ := exists_permKernel_le (R.map M.subtype)
  refine ⟨k, fun x hx => ?_⟩
  obtain ⟨_, ⟨m, rfl⟩, rfl⟩ := hk hx
  exact ⟨m, m.2, rfl⟩

theorem permProj_eq_of_le {k l : ℕ} (h : k ≤ l) {p q : permLimit X}
    (hp : permProj X l p = permProj X l q) : permProj X k p = permProj X k q := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul] at *
  exact ker_permProj_antitone h hp

/-- The closure of a subgroup in the limit of the quotients. -/
def permClosure (M : Subgroup X) : Subgroup (permLimit X) :=
  ⨅ k, (M.map (QuotientGroup.mk' (permKernel X k))).comap (permProj X k)

variable {M : Subgroup X} {p : permLimit X}

theorem mem_permClosure :
    p ∈ permClosure M ↔ ∀ k, ∃ m ∈ M, (m : X ⧸ permKernel X k) = permProj X k p := by
  simp only [permClosure, Subgroup.mem_iInf]
  rfl

theorem toPermLimit_mem_permClosure {x : X} (hx : x ∈ M) : toPermLimit X x ∈ permClosure M :=
  mem_permClosure.2 fun _ => ⟨x, hx, rfl⟩

instance [M.Normal] : (permClosure M).Normal :=
  Subgroup.normal_iInf_normal fun _ =>
    ((inferInstance : M.Normal).map _ (QuotientGroup.mk'_surjective _)).comap _

/-- The closure of a subgroup that contains a kernel contains the kernel of the projection. -/
theorem mem_permClosure_of_permProj_eq_one {k : ℕ} (hk : permKernel X k ≤ M)
    (hp : permProj X k p = 1) : p ∈ permClosure M := by
  refine mem_permClosure.2 fun l => ?_
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (permProj X (max k l) p)
  have h {i : ℕ} (hi : i ≤ max k l) : (x : X ⧸ permKernel X i) = permProj X i p :=
    permProj_eq_of_le hi (p := toPermLimit X x) hx
  exact ⟨x, hk ((QuotientGroup.eq_one_iff x).1 ((h (le_max_left k l)).trans hp)),
    h (le_max_right k l)⟩

instance [Group.FG X] [M.FiniteIndex] : (permClosure M).FiniteIndex := by
  obtain ⟨k, hk⟩ := exists_permKernel_le M
  exact Subgroup.finiteIndex_of_le (H := (permProj X k).ker) fun p hp =>
    mem_permClosure_of_permProj_eq_one hk hp

/-- A completion meets every coset of the closure of a subgroup of finite index. -/
theorem IsCompletionMap.exists_mk_eq [M.FiniteIndex] {j : Y →* permLimit X}
    (hj : IsCompletionMap j) (p : permLimit X) :
    ∃ a ∈ j.range, (a : permLimit X ⧸ permClosure M) = p := by
  obtain ⟨k, hk⟩ := exists_permKernel_le M
  obtain ⟨y, hy⟩ := hj.surjective k (permProj X k p)
  refine ⟨j y, ⟨y, rfl⟩, QuotientGroup.eq.2 (mem_permClosure_of_permProj_eq_one hk ?_)⟩
  rw [map_mul, map_inv, ← hy]
  exact inv_mul_cancel _

/-- Elements that commute with a subgroup commute with its closure. -/
theorem toPermLimit_mul_comm {x : X} (hx : ∀ m ∈ M, x * m = m * x) (hp : p ∈ permClosure M) :
    toPermLimit X x * p = p * toPermLimit X x :=
  Subtype.ext (funext fun k => by
    obtain ⟨m, hm, h⟩ := mem_permClosure.1 hp k
    change (x : X ⧸ permKernel X k) * permProj X k p = permProj X k p * x
    rw [← h]
    exact congrArg _ (hx m hm))

instance [IsMulCommutative M] : IsMulCommutative (permClosure M) :=
  .of_setLike_mul_comm fun p hp q hq => Subtype.ext (funext fun k => by
    obtain ⟨m, hm, h⟩ := mem_permClosure.1 hp k
    obtain ⟨n, hn, h'⟩ := mem_permClosure.1 hq k
    change permProj X k p * permProj X k q = permProj X k q * permProj X k p
    rw [← h, ← h']
    exact congrArg _ (setLike_mul_comm hm hn))

/-- The conjugates of a completion are completions. -/
theorem IsCompletionMap.conj {j : Y →* permLimit X} (hj : IsCompletionMap j) (g : permLimit X) :
    IsCompletionMap ((MulAut.conj g).toMonoidHom.comp j) := by
  have h (k : ℕ) : (permProj X k).comp ((MulAut.conj g).toMonoidHom.comp j) =
      (MulAut.conj (permProj X k g)).toMonoidHom.comp ((permProj X k).comp j) :=
    MonoidHom.ext fun y => by simp
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [h]
    exact (MulAut.conj (permProj X k g)).surjective.comp (hj.surjective k)
  · rw [h, ← hj.ker_eq]
    ext y
    simp [MonoidHom.mem_ker]

/-- The image of a commutative normal subgroup of finite index in the limit is normal. -/
theorem normal_map_toPermLimit [M.FiniteIndex] [IsMulCommutative M] [M.Normal] :
    (M.map (toPermLimit X)).Normal where
  conj_mem := by
    rintro _ ⟨m, hm, rfl⟩ p
    obtain ⟨_, ⟨x, rfl⟩, h⟩ := isCompletionMap_toPermLimit.exists_mk_eq (M := M) p
    have h' := setLike_mul_comm (QuotientGroup.eq.1 h) (toPermLimit_mem_permClosure hm)
    refine ⟨x * m * x⁻¹, (inferInstance : M.Normal).conj_mem m hm x, eq_mul_inv_of_mul_eq ?_⟩
    rw [map_mul, map_mul, map_inv, mul_assoc, mul_assoc, ← h', mul_assoc, mul_inv_cancel_left]

/-- An element with a trivial projection is a power in the closure of a subgroup, as soon as the
elements of the kernel are powers in the subgroup. -/
theorem exists_pow_eq_of_permProj_eq_one [Group.FG X] {n k : ℕ}
    (hk : ∀ x ∈ permKernel X k, ∃ m ∈ M, m ^ n = x) (hp : permProj X k p = 1) :
    ∃ w ∈ permClosure M, w ^ n = p := by
  let F : ℕ → Type _ := fun l =>
    {u : X ⧸ permKernel X l // (∃ m ∈ M, (m : X ⧸ permKernel X l) = u) ∧ u ^ n = permProj X l p}
  have : ∀ l, Nonempty (F l) := fun l => by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (permProj X (max k l) p)
    have h {i : ℕ} (hi : i ≤ max k l) : (x : X ⧸ permKernel X i) = permProj X i p :=
      permProj_eq_of_le hi (p := toPermLimit X x) hx
    obtain ⟨m, hm, rfl⟩ := hk x ((QuotientGroup.eq_one_iff x).1 ((h (le_max_left k l)).trans hp))
    exact ⟨⟨m, ⟨m, hm, rfl⟩, h (le_max_right k l)⟩⟩
  obtain ⟨u, hu⟩ := exists_coherent (F := F) fun l u => ⟨permStep X l u.1, by
    obtain ⟨m, hm, h⟩ := u.2.1
    exact ⟨m, hm, by rw [← h]; rfl⟩, by rw [← map_pow, u.2.2, permStep_permProj]⟩
  exact ⟨⟨fun l => (u l).1, fun l => congrArg Subtype.val (hu l)⟩,
    mem_permClosure.2 fun l => (u l).2.1, Subtype.ext (funext fun l => (u l).2.2)⟩

variable [Group.FG X] [M.FiniteIndex] [IsMulCommutative M]

/-- The closure of a commutative subgroup of finite index has the roots of its elements modulo the
subgroup. -/
theorem exists_pow_eq_toPermLimit_mul {n : ℕ} (hn : n ≠ 0) (hp : p ∈ permClosure M) :
    ∃ w ∈ permClosure M, ∃ m ∈ M, w ^ n * toPermLimit X m = p := by
  obtain ⟨k, hk⟩ := exists_forall_permKernel_pow_eq M hn
  obtain ⟨m, hm, h⟩ := mem_permClosure.1 hp k
  obtain ⟨w, hw, h'⟩ := exists_pow_eq_of_permProj_eq_one hk (p := p * (toPermLimit X m)⁻¹) (by
    rw [map_mul, map_inv, ← h]
    exact mul_inv_cancel _)
  exact ⟨w, hw, m, hm, by rw [h', inv_mul_cancel_right]⟩

/-- The closure of a commutative torsion-free subgroup of finite index is torsion-free. -/
theorem eq_one_of_pow_eq_one_of_mem_permClosure [IsMulTorsionFree M] {n : ℕ} (hn : n ≠ 0)
    (hp : p ∈ permClosure M) (h : p ^ n = 1) : p = 1 := by
  refine Subtype.ext (funext fun k => ?_)
  have : IsMulCommutative (M ⊓ permKernel X k : Subgroup X) :=
    .of_setLike_mul_comm fun x hx y hy => setLike_mul_comm hx.1 hy.1
  obtain ⟨l, hl⟩ := exists_forall_permKernel_pow_eq (M ⊓ permKernel X k) hn
  obtain ⟨m, hm, hmp⟩ := mem_permClosure.1 hp (max k l)
  obtain ⟨u, hu, hum⟩ := hl (m ^ n) (permKernel_antitone (le_max_right k l)
    ((QuotientGroup.eq_one_iff _).1 (by
      rw [QuotientGroup.mk_pow, hmp, ← map_pow, h, map_one])))
  obtain rfl : u = m := congrArg Subtype.val
    (IsMulTorsionFree.pow_left_injective hn (a₁ := (⟨u, hu.1⟩ : M)) (a₂ := ⟨m, hm⟩)
      (Subtype.ext hum))
  exact (permProj_eq_of_le (le_max_left k l) (p := toPermLimit X u) hmp).symm.trans
    ((QuotientGroup.eq_one_iff u).2 hu.2)

/-- Roots in the closure of elements of the subgroup lie in the subgroup. -/
theorem exists_toPermLimit_eq_of_pow_eq [IsMulTorsionFree M] {n : ℕ} (hn : n ≠ 0)
    (hp : p ∈ permClosure M) {m : X} (h : p ^ n = toPermLimit X m) :
    ∃ x ∈ M, toPermLimit X x = p := by
  obtain ⟨k, hk⟩ := exists_forall_permKernel_pow_eq M hn
  obtain ⟨x, hx, hxp⟩ := mem_permClosure.1 hp k
  obtain ⟨u, hu, hum⟩ := hk ((x ^ n)⁻¹ * m) (QuotientGroup.eq.1 (by
    rw [QuotientGroup.mk_pow, hxp, ← map_pow, h]
    rfl))
  have hxu := toPermLimit_mem_permClosure (M.mul_mem hx hu)
  refine ⟨x * u, M.mul_mem hx hu, (inv_mul_eq_one.1 (eq_one_of_pow_eq_one_of_mem_permClosure hn
    (mul_mem (inv_mem hp) hxu) ?_)).symm⟩
  rw [Commute.mul_pow (setLike_mul_comm (inv_mem hp) hxu), inv_pow, h, ← map_pow,
    Commute.mul_pow (setLike_mul_comm hx hu), hum, mul_inv_cancel_left, inv_mul_cancel]

variable [Group.FG Y] [Group.ResiduallyFinite Y] {j : Y →* permLimit X}

/-- When a completion of `Y` maps onto a commutative subgroup `M` of finite index in `X`, it meets
the closure of `M` in `M`. -/
theorem IsCompletionMap.range_inf_permClosure (hj : IsCompletionMap j)
    (hM : M.map (toPermLimit X) ≤ j.range) :
    j.range ⊓ permClosure M = M.map (toPermLimit X) := by
  refine le_antisymm ?_ (le_inf hM (Subgroup.map_le_iff_le_comap.2 fun m hm =>
    toPermLimit_mem_permClosure hm))
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  let N : Subgroup Y := (permClosure M).comap j
  have : IsMulCommutative N := Subgroup.comap_injective_isMulCommutative _ hj.injective
  have : N.FiniteIndex := ⟨Subgroup.index_comap _ j ▸
    ((permClosure M).subgroupOf j.range).index_ne_zero_of_finite⟩
  let N₀ : Subgroup N := (M.map (toPermLimit X)).comap (j.comp N.subtype)
  have key : ∀ q : N ⧸ N₀, q = 1 := eq_one_of_forall_exists_pow_eq fun n hn q => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := exists_forall_permKernel_pow_eq N hn
    obtain ⟨m, hm, h⟩ := mem_permClosure.1 hy k
    obtain ⟨x, hx⟩ := hM ⟨m, hm, rfl⟩
    obtain ⟨u, hu, hux⟩ := hk (x⁻¹ * y) (by
      rw [← hj.ker_eq, MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.comp_apply, hx,
        MonoidHom.comp_apply, ← h]
      exact inv_mul_cancel _)
    refine ⟨(⟨u, hu⟩ : N), QuotientGroup.eq.2 ⟨m, hm, ?_⟩⟩
    rw [← hx, mul_comm]
    simp [hux]
  exact (QuotientGroup.eq_one_iff (⟨y, hy⟩ : N)).1 (key _)

variable [Group.ResiduallyFinite X] {ι : Type*} {L : ι → Type*} [∀ i, Group (L i)]
  {a : ∀ i, L i →* X} {b : ∀ i, L i →* Y} {q : ι → permLimit X}

/-- **Groups with a common completion and commutative peripheral subgroups of finite index.**  Let
`X` and `Y` have a common completion, in which homomorphisms from groups `L i` to them are
conjugate.  If the images in `X` are commutative and of finite index, and one of them is
torsion-free, then `X` and `Y` are isomorphic over the `L i`, up to conjugation. -/
theorem IsCompletionMap.exists_mulEquiv (hj : IsCompletionMap j)
    (hab : ∀ i c, j (b i c) = q i * toPermLimit X (a i c) * (q i)⁻¹)
    (hfin : ∀ i, (a i).range.FiniteIndex) (hcomm : ∀ i, IsMulCommutative (a i).range) (o : ι)
    (ho : IsMulTorsionFree (a o).range) :
    ∃ (e : X ≃* Y) (r : ι → Y), ∀ i c, e (a i c) = r i * b i c * (r i)⁻¹ := by
  let M := (a o).range.normalCore
  have hMo : M ≤ (a o).range := Subgroup.normalCore_le _
  have : M.FiniteIndex := Subgroup.finiteIndex_normalCore _
  have : IsMulCommutative M :=
    .of_setLike_mul_comm fun x hx y hy => setLike_mul_comm (hMo hx) (hMo hy)
  have : IsMulTorsionFree M :=
    (Subgroup.inclusion_injective hMo).isMulTorsionFree (Subgroup.inclusion hMo)
  let j' := (MulAut.conj (q o)⁻¹).toMonoidHom.comp j
  have hj' : IsCompletionMap j' := hj.conj _
  have hMj : M.map (toPermLimit X) ≤ j'.range := by
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨c, rfl⟩ := hMo hm
    exact ⟨b o c, by simp [j', hab, mul_assoc]⟩
  have := normal_map_toPermLimit (M := M)
  obtain ⟨w, hw, hwj⟩ := exists_map_conj_eq
    (isCompletionMap_toPermLimit.range_inf_permClosure (M := M) (Subgroup.map_le_range _ _))
    (hj'.range_inf_permClosure hMj) isCompletionMap_toPermLimit.exists_mk_eq hj'.exists_mk_eq
    (fun n hn p hp => by
      obtain ⟨w, hw, m, hm, h⟩ := exists_pow_eq_toPermLimit_mul hn hp
      exact ⟨w, hw, m, hm, by rw [← h, inv_mul_cancel_left]⟩)
    fun n hn w hw h => by
      obtain ⟨m, -, hm⟩ := h
      exact exists_toPermLimit_eq_of_pow_eq hn hw hm.symm
  have hcent (i : ι) (c : L i) : ∀ m ∈ M, a i c * m = m * a i c := fun m hm => by
    have := hfin i
    have := hcomm i
    obtain ⟨n, hn, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (a i).range.index_ne_zero_of_finite m
    have h' : (a i c * m * (a i c)⁻¹) ^ n = m ^ n := by
      rw [conj_pow, setLike_mul_comm (MonoidHom.mem_range.2 ⟨c, rfl⟩) h, mul_inv_cancel_right]
    have hM := (inferInstance : M.Normal).conj_mem m hm (a i c)
    exact mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (IsMulTorsionFree.pow_left_injective hn.ne'
      (a₁ := (⟨_, hM⟩ : M)) (a₂ := ⟨m, hm⟩) (Subtype.ext h')))
  choose y hy using fun i => hj'.exists_mk_eq (M := M) ((q o)⁻¹ * q i)
  have key (i : ι) (c : L i) :
      j' (b i c) = y i * (w * toPermLimit X (a i c) * w⁻¹) * (y i)⁻¹ := by
    have hc {v : permLimit X} (hv : v ∈ permClosure M) :
        v * toPermLimit X (a i c) * v⁻¹ = toPermLimit X (a i c) :=
      mul_inv_eq_iff_eq_mul.2 (toPermLimit_mul_comm (hcent i c) hv).symm
    rw [hc hw, ← hc (QuotientGroup.eq.1 (hy i).2)]
    simp [j', hab, mul_assoc]
  obtain ⟨e, r, -, h⟩ := exists_mulEquiv_of_range_eq
    ((MulAut.conj w).toMonoidHom.comp (toPermLimit X)) j'
    ((MulAut.conj w).injective.comp isCompletionMap_toPermLimit.injective) hj'.injective
    (by rw [← hwj, MonoidHom.range_eq_map, MonoidHom.range_eq_map, Subgroup.map_map]) a b y
    (fun i => (hy i).1) key
  exact ⟨e, r, h⟩

end Closure

end UniversalPairing
