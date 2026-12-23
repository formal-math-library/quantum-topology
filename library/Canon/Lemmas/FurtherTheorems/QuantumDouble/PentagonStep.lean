import Canon.Lemmas.QuantumTorus.DilogTwist
import Canon.Lemmas.QuantumTorus.ScaledPentagon

/-!
# The pentagon relation for mutations with two dilogarithms

A quantum mutation of the double of a feed multiplies the monomials of a quantum torus by two
dilogarithm ratios: one of a generator `v` and the inverse of one of a generator `u` that commutes
with the first. This file proves that five such mutations, alternately in two pairs of directions,
compose to a monomial map.

The lattice of the quantum torus contains two planes that are orthogonal to each other, one for
each of the two kinds of directions. On the vectors orthogonal to the first plane the mutations are
scaled quantum mutations in the directions `v`; on the vectors orthogonal to the second plane they
are scaled quantum mutations in the directions `-u`, as
`F_s(u)⁻¹ = q ^ (-s²) u ^ (-s) F_{-s}(u⁻¹)`. For both the pentagon relation
`Skein.scaled_pentagon` holds, and the two kinds of vectors generate the lattice.

## Main definitions and results

* `FurtherTheorems.QuantumDouble.perp`: the vectors orthogonal to two given ones.
* `FurtherTheorems.QuantumDouble.IsDoubleStep`: one of the five mutations.
* `FurtherTheorems.QuantumDouble.double_pentagon`: the pentagon relation.
-/

universe v

namespace FurtherTheorems.QuantumDouble

open Skein

section Perp

variable {L : Type*} [AddCommGroup L]

/-- The sublattice of the vectors on which the form `ω` vanishes against `a` and `b`. -/
def perp (ω : L →+ L →+ ℤ) (a b : L) : AddSubgroup L :=
  (ω.flip a).ker ⊓ (ω.flip b).ker

/-- The vectors orthogonal to two given ones. -/
theorem mem_perp {ω : L →+ L →+ ℤ} {a b x : L} : x ∈ perp ω a b ↔ ω x a = 0 ∧ ω x b = 0 :=
  Iff.rfl

/-- The restriction of a form to a sublattice. -/
def restrictForm (ω : L →+ L →+ ℤ) (H : AddSubgroup L) : H →+ H →+ ℤ :=
  (ω.comp H.subtype).compl₂ H.subtype

end Perp

variable {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D]

section Inverse

variable {L : Type*} [AddCommGroup L]

/-- The inverse of the dilogarithm ratio of a monomial `u` acts on the monomials as the ratio of
`u⁻¹` at the opposite index, up to a shift of the lattice:
`F_s(u)⁻¹ * y = F_{-s}(u⁻¹) * (y - s u)` for `s = σ y`, where `ω x u = c * σ x` and `q = t ^ c`. -/
theorem dilogRatio_inv_mul_eq {t q : Kˣ} {c : ℤ} (hq : q = t ^ c) {ω : L →+ L →+ ℤ}
    (hω : ∀ x, ω x x = 0) {E : L → D} (hE : IsTwisted t ω E) {u : L} {σ : L →+ ℤ}
    (hσ : ∀ x, ω x u = c * σ x) (hu : ∀ a : ℤ, dilogFactor q (E u) a ≠ 0) (y : L) :
    (dilogRatio q (E u) (σ y))⁻¹ * E y =
      dilogRatio q (E (-u)) (-σ y) * E (y - σ y • u) := by
  have h0 := dilogRatio_ne_zero hu (σ y)
  have hc : Commute (dilogRatio q (E u)⁻¹ (-σ y)) (dilogRatio q (E u) (σ y)) :=
    DilogTwist.commute_ratio_ratio (Commute.refl (E u)).inv_left₀ _ _
  have h1 := DilogTwist.ratio_inv_neg_mul_ratio (hE.ne_zero u) hu (σ y)
  have h2 : E u ^ σ y * E (y - σ y • u) = ((q ^ (-(σ y * σ y)) : Kˣ) : K) • E y := by
    rw [hE.zpow hω, hE.mul, add_sub_cancel, map_zsmul, AddMonoidHom.smul_apply, map_sub,
      map_zsmul, hω, smul_zero, sub_zero, form_antisymm hω u y, hσ, hq, ← zpow_mul]
    congr 3
    rw [smul_eq_mul]
    ring
  have h3 : dilogRatio q (E u) (σ y) * (dilogRatio q (E u)⁻¹ (-σ y) * E (y - σ y • u)) = E y := by
    rw [← mul_assoc, ← hc.eq, h1, smul_mul_assoc, h2, smul_smul, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  rw [hE.map_neg hω, ← h3, inv_mul_cancel_left₀ h0]

end Inverse

section Step

variable {L L' : Type*} [AddCommGroup L] [AddCommGroup L']

/-- One step of the pentagon for mutations with two dilogarithms. The family `E'`, on the lattice
`L'`, is obtained from the family `E`, on the lattice `L`, by
`E' x = F_(τ (M x)) (E v) * (F_(σ (M x)) (E u))⁻¹ * E (M x)`, for an isometry `M` of the
lattices. Here `u` and `v` are the two directions, `w` and `z` are the directions of the next
step, carried back to `L`, and `u`, `w` are orthogonal to `v`, `z`. -/
structure IsDoubleStep (t q : Kˣ) (c : ℤ) (ω : L →+ L →+ ℤ) (ω' : L' →+ L' →+ ℤ)
    (E : L → D) (E' : L' → D) (M : L' →+ L) (u w v z : L) (u' w' v' z' : L')
    (σ τ : L →+ ℤ) : Prop where
  /-- The lattice map carries the form of the second lattice to the form of the first. -/
  isometry : ∀ x y, ω (M x) (M y) = ω' x y
  /-- The form against the first direction. -/
  form_fst : ∀ x, ω x u = c * σ x
  /-- The form against the second direction. -/
  form_snd : ∀ x, ω x v = c * τ x
  /-- The second directions are orthogonal to the first ones. -/
  snd_mem : v ∈ perp ω u w
  /-- The next second directions are orthogonal to the first ones. -/
  next_snd_mem : z ∈ perp ω u w
  /-- The old first direction goes to its opposite. -/
  map_old_fst : M w' = -u
  /-- The next first direction. -/
  map_next_fst : M u' = w + if σ w = 1 then u else 0
  /-- The old second direction goes to its opposite. -/
  map_old_snd : M z' = -v
  /-- The next second direction. -/
  map_next_snd : M v' = z + if τ z = -1 then v else 0
  /-- The factors of the dilogarithm of the first direction do not vanish. -/
  factor_ne_zero : ∀ a : ℤ, dilogFactor q (E u) a ≠ 0
  /-- The new family. -/
  apply_eq : ∀ x, E' x =
    dilogRatio q (E v) (τ (M x)) * ((dilogRatio q (E u) (σ (M x)))⁻¹ * E (M x))

namespace IsDoubleStep

variable {t q : Kˣ} {c : ℤ} {ω : L →+ L →+ ℤ} {ω' : L' →+ L' →+ ℤ} {E : L → D} {E' : L' → D}
  {M : L' →+ L} {u w v z : L} {u' w' v' z' : L'} {σ τ : L →+ ℤ}

/-- The form of the new lattice is alternating when the form of the old one is. -/
theorem form_self (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ)
    (hω : ∀ x, ω x x = 0) (x : L') : ω' x x = 0 := by
  rw [← h.isometry, hω]

/-- The form of the new lattice against its two first directions. -/
theorem form_fst_eq (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ) (x : L') :
    ω' x w' = -ω (M x) u ∧ ω' x u' = ω (M x) w + if σ w = 1 then ω (M x) u else 0 := by
  refine ⟨by rw [← h.isometry, h.map_old_fst, map_neg], ?_⟩
  rw [← h.isometry, h.map_next_fst, map_add]
  split_ifs
  · rfl
  · rw [map_zero]

/-- The form of the new lattice against its two second directions. -/
theorem form_snd_eq (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ) (x : L') :
    ω' x z' = -ω (M x) v ∧ ω' x v' = ω (M x) z + if τ z = -1 then ω (M x) v else 0 := by
  refine ⟨by rw [← h.isometry, h.map_old_snd, map_neg], ?_⟩
  rw [← h.isometry, h.map_next_snd, map_add]
  split_ifs
  · rfl
  · rw [map_zero]

/-- The lattice map carries the vectors orthogonal to the first directions to such vectors. -/
theorem map_mem_fst (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ) {x : L'}
    (hx : x ∈ perp ω' u' w') : M x ∈ perp ω u w := by
  obtain ⟨h1, h2⟩ := h.form_fst_eq x
  obtain ⟨h3, h4⟩ := mem_perp.1 hx
  have h5 : ω (M x) u = 0 := by rw [← neg_eq_zero, ← h1, h4]
  rw [h5, ite_self, add_zero] at h2
  exact mem_perp.2 ⟨h5, by rw [← h2, h3]⟩

/-- The lattice map carries the vectors orthogonal to the second directions to such vectors. -/
theorem map_mem_snd (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ) {x : L'}
    (hx : x ∈ perp ω' v' z') : M x ∈ perp ω v z := by
  obtain ⟨h1, h2⟩ := h.form_snd_eq x
  obtain ⟨h3, h4⟩ := mem_perp.1 hx
  have h5 : ω (M x) v = 0 := by rw [← neg_eq_zero, ← h1, h4]
  rw [h5, ite_self, add_zero] at h2
  exact mem_perp.2 ⟨h5, by rw [← h2, h3]⟩

/-- The first directions are orthogonal to the second ones. -/
theorem fst_mem (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ)
    (hω : ∀ x, ω x x = 0) : u ∈ perp ω v z ∧ w ∈ perp ω v z := by
  obtain ⟨h1, h2⟩ := mem_perp.1 h.snd_mem
  obtain ⟨h3, h4⟩ := mem_perp.1 h.next_snd_mem
  refine ⟨mem_perp.2 ⟨?_, ?_⟩, mem_perp.2 ⟨?_, ?_⟩⟩
  · rw [form_antisymm hω, h1, neg_zero]
  · rw [form_antisymm hω, h3, neg_zero]
  · rw [form_antisymm hω, h2, neg_zero]
  · rw [form_antisymm hω, h4, neg_zero]

/-- The second directions of the new lattice are orthogonal to its first ones. -/
theorem new_snd_mem (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ) :
    v' ∈ perp ω' u' w' ∧ z' ∈ perp ω' u' w' := by
  obtain ⟨h1, h2⟩ := mem_perp.1 h.snd_mem
  obtain ⟨h3, h4⟩ := mem_perp.1 h.next_snd_mem
  have hv : ω (M v') u = 0 ∧ ω (M v') w = 0 := by
    rw [h.map_next_snd, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, h3, h4]
    split_ifs
    · exact ⟨by rw [h1, zero_add], by rw [h2, zero_add]⟩
    · simp
  have hz : ω (M z') u = 0 ∧ ω (M z') w = 0 := by
    rw [h.map_old_snd, map_neg, AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, h1, h2, neg_zero]
    exact ⟨rfl, rfl⟩
  refine ⟨mem_perp.2 ⟨?_, ?_⟩, mem_perp.2 ⟨?_, ?_⟩⟩
  · rw [(h.form_fst_eq v').2, hv.1, hv.2, ite_self, add_zero]
  · rw [(h.form_fst_eq v').1, hv.1, neg_zero]
  · rw [(h.form_fst_eq z').2, hz.1, hz.2, ite_self, add_zero]
  · rw [(h.form_fst_eq z').1, hz.1, neg_zero]

/-- The shift of the first direction vanishes on the first direction. -/
theorem shift_fst_self (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ) (hc : c ≠ 0)
    (hω : ∀ x, ω x x = 0) : σ u = 0 := by
  have h1 := h.form_fst u
  rw [hω] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left hc

/-- On the vectors orthogonal to the first directions the step is a scaled quantum mutation in the
second direction. -/
theorem step_snd (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ) (hc : c ≠ 0)
    (hv' : v' ∈ perp ω' u' w') (hz' : z' ∈ perp ω' u' w') :
    IsScaledPentagonStep t q c (restrictForm ω (perp ω u w)) (restrictForm ω' (perp ω' u' w'))
      (fun x => E x) (fun x => E' x)
      ((M.comp (perp ω' u' w').subtype).codRestrict (perp ω u w) fun x => h.map_mem_fst x.2)
      ⟨v, h.snd_mem⟩ ⟨z, h.next_snd_mem⟩ ⟨v', hv'⟩ ⟨z', hz'⟩
      (τ.comp (perp ω u w).subtype) where
  isometry x y := h.isometry x y
  form_eq x := h.form_snd x
  map_snd := Subtype.ext h.map_old_snd
  map_fst := by
    refine Subtype.ext ?_
    change M v' = z + ((if τ z = -1 then (⟨v, h.snd_mem⟩ : perp ω u w) else 0 : perp ω u w) : L)
    rw [h.map_next_snd]
    split_ifs <;> rfl
  apply_eq x := by
    change E' x = dilogRatio q (E v) (τ (M x)) * E (M x)
    have h1 : σ (M x) = 0 := by
      have h2 := h.form_fst (M x)
      rw [(mem_perp.1 (h.map_mem_fst x.2)).1] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left hc
    rw [h.apply_eq, h1, dilogRatio_zero, inv_one, one_mul]

/-- The lattice map of the step in the opposite of the first direction: `x ↦ M x - σ (M x) u`. -/
def shiftedMap (M : L' →+ L) (u : L) (σ : L →+ ℤ) : L' →+ L :=
  M - ((AddMonoidHom.flip (AddMonoidHom.smul : ℤ →+ L →+ L) u).comp σ).comp M

/-- The values of the shifted lattice map. -/
theorem shiftedMap_apply (M : L' →+ L) (u : L) (σ : L →+ ℤ) (x : L') :
    shiftedMap M u σ x = M x - σ (M x) • u :=
  rfl

/-- The shifted lattice map is an isometry. -/
theorem shiftedMap_isometry (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ)
    (hω : ∀ x, ω x x = 0) (x y : L') :
    ω (shiftedMap M u σ x) (shiftedMap M u σ y) = ω' x y := by
  rw [shiftedMap_apply, shiftedMap_apply, map_sub, map_sub, map_zsmul, map_zsmul,
    AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.smul_apply, hω, h.isometry, form_antisymm hω u, h.form_fst, h.form_fst]
  simp only [smul_eq_mul]
  ring

/-- On the vectors orthogonal to the second directions the step is a scaled quantum mutation in the
opposite of the first direction. -/
theorem step_fst (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ) (hc : c ≠ 0)
    (hq : q = t ^ c) (hω : ∀ x, ω x x = 0) (hE : IsTwisted t ω E)
    (hw : σ w = 1 ∨ σ w = -1) (hu' : u' ∈ perp ω' v' z') (hw' : w' ∈ perp ω' v' z') :
    IsScaledPentagonStep t q c (restrictForm ω (perp ω v z)) (restrictForm ω' (perp ω' v' z'))
      (fun x => E x) (fun x => E' x)
      (((shiftedMap M u σ).comp (perp ω' v' z').subtype).codRestrict (perp ω v z) fun x =>
        sub_mem (h.map_mem_snd x.2) (zsmul_mem (h.fst_mem hω).1 _))
      ⟨-u, neg_mem (h.fst_mem hω).1⟩ ⟨-w, neg_mem (h.fst_mem hω).2⟩ ⟨-u', neg_mem hu'⟩
      ⟨-w', neg_mem hw'⟩ (-σ.comp (perp ω v z).subtype) where
  isometry x y := h.shiftedMap_isometry hω x y
  form_eq x := by
    change ω x (-u) = c * -σ x
    rw [map_neg, h.form_fst, mul_neg]
  map_snd := by
    refine Subtype.ext ?_
    change shiftedMap M u σ (-w') = - -u
    rw [shiftedMap_apply, map_neg, h.map_old_fst, neg_neg, h.shift_fst_self hc hω, zero_smul,
      sub_zero]
  map_fst := by
    refine Subtype.ext ?_
    change shiftedMap M u σ (-u') = -w + ((if -σ (-w) = -1 then
      (⟨-u, neg_mem (h.fst_mem hω).1⟩ : perp ω v z) else 0 : perp ω v z) : L)
    rw [shiftedMap_apply, map_neg, h.map_next_fst, map_neg, map_neg, neg_neg]
    rcases hw with h1 | h1
    · rw [if_pos h1, if_neg (by rw [h1]; norm_num), map_add, h1, h.shift_fst_self hc hω,
        ZeroMemClass.coe_zero]
      simp
    · rw [if_neg (by rw [h1]; norm_num), if_pos h1, add_zero, h1, sub_eq_add_neg]
      simp
  apply_eq x := by
    change E' x = dilogRatio q (E (-u)) (-σ (M x - σ (M x) • u)) * E (M x - σ (M x) • u)
    have h1 : τ (M x) = 0 := by
      have h2 := h.form_snd (M x)
      rw [(mem_perp.1 (h.map_mem_snd x.2)).1] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left hc
    rw [h.apply_eq, h1, dilogRatio_zero, one_mul,
      dilogRatio_inv_mul_eq hq hω hE h.form_fst h.factor_ne_zero, map_sub, map_zsmul,
      h.shift_fst_self hc hω, smul_zero, sub_zero]

end IsDoubleStep

end Step

section Pentagon

variable {L₀ L₁ L₂ L₃ L₄ L₅ : Type v} [AddCommGroup L₀] [AddCommGroup L₁] [AddCommGroup L₂]
  [AddCommGroup L₃] [AddCommGroup L₄] [AddCommGroup L₅]

/-- **The pentagon relation for mutations with two dilogarithms.** Six families `E₀, …, E₅` on six
lattices, twisted for the parameter `t` by forms `ω₀, …, ω₅`, are related by five steps
(`FurtherTheorems.QuantumDouble.IsDoubleStep`), whose dilogarithm ratios have the parameter
`q = t ^ c` with `c ≠ 0`. In the last lattice the form against `u₅` and `w₅` is `c` times the
functionals `σ₅` and `ρ₅`. Then the composite of the five steps is monomial: for every isometry
`P` from the last lattice to the first that sends `u₅`, `w₅`, `v₅`, `z₅` to `u₀`, `w₀`, `v₀`,
`z₀` and agrees with the composite of the five lattice maps on the vectors orthogonal to these
four, one has `E₅ x = E₀ (P x)`. -/
theorem double_pentagon {t q : Kˣ} {c : ℤ} (hc : c ≠ 0) (hq : q = t ^ c)
    {ω₀ : L₀ →+ L₀ →+ ℤ} {ω₁ : L₁ →+ L₁ →+ ℤ} {ω₂ : L₂ →+ L₂ →+ ℤ} {ω₃ : L₃ →+ L₃ →+ ℤ}
    {ω₄ : L₄ →+ L₄ →+ ℤ} {ω₅ : L₅ →+ L₅ →+ ℤ}
    {E₀ : L₀ → D} {E₁ : L₁ → D} {E₂ : L₂ → D} {E₃ : L₃ → D} {E₄ : L₄ → D} {E₅ : L₅ → D}
    {M₀ : L₁ →+ L₀} {M₁ : L₂ →+ L₁} {M₂ : L₃ →+ L₂} {M₃ : L₄ →+ L₃} {M₄ : L₅ →+ L₄}
    {u₀ w₀ v₀ z₀ : L₀} {u₁ w₁ v₁ z₁ : L₁} {u₂ w₂ v₂ z₂ : L₂} {u₃ w₃ v₃ z₃ : L₃}
    {u₄ w₄ v₄ z₄ : L₄} {u₅ w₅ v₅ z₅ : L₅} {σ₀ τ₀ : L₀ →+ ℤ} {σ₁ τ₁ : L₁ →+ ℤ}
    {σ₂ τ₂ : L₂ →+ ℤ} {σ₃ τ₃ : L₃ →+ ℤ} {σ₄ τ₄ : L₄ →+ ℤ} {σ₅ ρ₅ : L₅ →+ ℤ}
    (hω₀ : ∀ x, ω₀ x x = 0)
    (hE₀ : IsTwisted t ω₀ E₀) (hE₁ : IsTwisted t ω₁ E₁) (hE₂ : IsTwisted t ω₂ E₂)
    (hE₃ : IsTwisted t ω₃ E₃) (hE₄ : IsTwisted t ω₄ E₄) (hE₅ : IsTwisted t ω₅ E₅)
    (h₀ : IsDoubleStep t q c ω₀ ω₁ E₀ E₁ M₀ u₀ w₀ v₀ z₀ u₁ w₁ v₁ z₁ σ₀ τ₀)
    (h₁ : IsDoubleStep t q c ω₁ ω₂ E₁ E₂ M₁ u₁ w₁ v₁ z₁ u₂ w₂ v₂ z₂ σ₁ τ₁)
    (h₂ : IsDoubleStep t q c ω₂ ω₃ E₂ E₃ M₂ u₂ w₂ v₂ z₂ u₃ w₃ v₃ z₃ σ₂ τ₂)
    (h₃ : IsDoubleStep t q c ω₃ ω₄ E₃ E₄ M₃ u₃ w₃ v₃ z₃ u₄ w₄ v₄ z₄ σ₃ τ₃)
    (h₄ : IsDoubleStep t q c ω₄ ω₅ E₄ E₅ M₄ u₄ w₄ v₄ z₄ u₅ w₅ v₅ z₅ σ₄ τ₄)
    (hσ₀ : σ₀ w₀ = 1 ∨ σ₀ w₀ = -1) (hσ₁ : σ₁ w₁ = 1 ∨ σ₁ w₁ = -1)
    (hσ₂ : σ₂ w₂ = 1 ∨ σ₂ w₂ = -1) (hσ₃ : σ₃ w₃ = 1 ∨ σ₃ w₃ = -1)
    (hσ₄ : σ₄ w₄ = 1 ∨ σ₄ w₄ = -1) (hτ₀ : τ₀ z₀ = 1 ∨ τ₀ z₀ = -1)
    (hσ₅ : ∀ x, ω₅ x u₅ = c * σ₅ x) (hρ₅ : ∀ x, ω₅ x w₅ = c * ρ₅ x)
    (hσw₅ : σ₅ w₅ = 1 ∨ σ₅ w₅ = -1)
    (P : L₅ →+ L₀) (hPu : P u₅ = u₀) (hPw : P w₅ = w₀) (hPv : P v₅ = v₀) (hPz : P z₅ = z₀)
    (hPiso : ∀ x y, ω₀ (P x) (P y) = ω₅ x y)
    (hPM : ∀ y ∈ perp ω₅ u₅ w₅, y ∈ perp ω₅ v₅ z₅ → M₀ (M₁ (M₂ (M₃ (M₄ y)))) = P y)
    (x : L₅) : E₅ x = E₀ (P x) := by
  have hω₁ := h₀.form_self hω₀
  have hω₂ := h₁.form_self hω₁
  have hω₃ := h₂.form_self hω₂
  have hω₄ := h₃.form_self hω₃
  have hω₅ := h₄.form_self hω₄
  have hT : ∀ {L : Type v} [AddCommGroup L] {ω : L →+ L →+ ℤ} {E : L → D} (H : AddSubgroup L),
      IsTwisted t ω E → IsTwisted t (restrictForm ω H) fun x : H => E x :=
    fun H hE => ⟨hE.map_zero, fun x y => hE.mul x y⟩
  have hv₅ := h₄.new_snd_mem
  have hanti := form_antisymm hω₅
  have hu₅ : u₅ ∈ perp ω₅ v₅ z₅ ∧ w₅ ∈ perp ω₅ v₅ z₅ := by
    obtain ⟨h1, h2⟩ := mem_perp.1 hv₅.1
    obtain ⟨h3, h4⟩ := mem_perp.1 hv₅.2
    exact ⟨mem_perp.2 ⟨by rw [hanti, h1, neg_zero], by rw [hanti, h3, neg_zero]⟩,
      mem_perp.2 ⟨by rw [hanti, h2, neg_zero], by rw [hanti, h4, neg_zero]⟩⟩
  -- the vectors orthogonal to the first directions
  have hsnd : ∀ y ∈ perp ω₅ u₅ w₅, E₅ y = E₀ (P y) := by
    intro y hy
    have hP : ∀ y : perp ω₅ u₅ w₅, P y ∈ perp ω₀ u₀ w₀ := fun y => mem_perp.2
      ⟨by rw [← hPu, hPiso]; exact (mem_perp.1 y.2).1,
        by rw [← hPw, hPiso]; exact (mem_perp.1 y.2).2⟩
    exact scaled_pentagon (D := D) (ω₀ := restrictForm ω₀ (perp ω₀ u₀ w₀)) hc hq
      (fun x => hω₀ x) (hT _ hE₀) (hT _ hE₁) (hT _ hE₂) (hT _ hE₃) (hT _ hE₄) (hT _ hE₅)
      (h₀.step_snd hc h₁.snd_mem h₁.next_snd_mem)
      (h₁.step_snd hc h₂.snd_mem h₂.next_snd_mem) (h₂.step_snd hc h₃.snd_mem h₃.next_snd_mem)
      (h₃.step_snd hc h₄.snd_mem h₄.next_snd_mem) (h₄.step_snd hc hv₅.1 hv₅.2) hτ₀
      ((P.comp (perp ω₅ u₅ w₅).subtype).codRestrict (perp ω₀ u₀ w₀) hP)
      (Subtype.ext hPv) (Subtype.ext hPz) (fun x y => hPiso x y)
      (fun y h1 h2 => Subtype.ext (hPM y y.2 (mem_perp.2 ⟨h1, h2⟩))) ⟨y, hy⟩
  -- the vectors orthogonal to the second directions
  have hfst : ∀ y ∈ perp ω₅ v₅ z₅, E₅ y = E₀ (P y) := by
    intro y hy
    have hP : ∀ y : perp ω₅ v₅ z₅, P y ∈ perp ω₀ v₀ z₀ := fun y => mem_perp.2
      ⟨by rw [← hPv, hPiso]; exact (mem_perp.1 y.2).1,
        by rw [← hPz, hPiso]; exact (mem_perp.1 y.2).2⟩
    have hs := fun {L L' : Type v} [AddCommGroup L] [AddCommGroup L'] {ω : L →+ L →+ ℤ}
        {ω' : L' →+ L' →+ ℤ} {E : L → D} {E' : L' → D} {M : L' →+ L} {u w v z : L}
        {u' w' v' z' : L'} {σ τ : L →+ ℤ}
        (h : IsDoubleStep t q c ω ω' E E' M u w v z u' w' v' z' σ τ) (x : L')
        (hx : x ∈ perp ω' u' w') =>
      show IsDoubleStep.shiftedMap M u σ x = M x by
        have h2 := h.form_fst (M x)
        rw [(mem_perp.1 (h.map_mem_fst hx)).1] at h2
        rw [IsDoubleStep.shiftedMap_apply, (mul_eq_zero.mp h2.symm).resolve_left hc, zero_smul,
          sub_zero]
    refine scaled_pentagon (D := D) (ω₀ := restrictForm ω₀ (perp ω₀ v₀ z₀)) hc hq
      (fun x => hω₀ x) (hT _ hE₀) (hT _ hE₁) (hT _ hE₂) (hT _ hE₃) (hT _ hE₄) (hT _ hE₅)
      (h₀.step_fst hc hq hω₀ hE₀ hσ₀ (h₁.fst_mem hω₁).1 (h₁.fst_mem hω₁).2)
      (h₁.step_fst hc hq hω₁ hE₁ hσ₁ (h₂.fst_mem hω₂).1 (h₂.fst_mem hω₂).2)
      (h₂.step_fst hc hq hω₂ hE₂ hσ₂ (h₃.fst_mem hω₃).1 (h₃.fst_mem hω₃).2)
      (h₃.step_fst hc hq hω₃ hE₃ hσ₃ (h₄.fst_mem hω₄).1 (h₄.fst_mem hω₄).2)
      (h₄.step_fst hc hq hω₄ hE₄ hσ₄ hu₅.1 hu₅.2) ?_
      ((P.comp (perp ω₅ v₅ z₅).subtype).codRestrict (perp ω₀ v₀ z₀) hP)
      (Subtype.ext ?_) (Subtype.ext ?_) (fun x y => hPiso x y)
      (fun y h1 h2 => Subtype.ext ?_) ⟨y, hy⟩
    · change -σ₀ (-w₀) = 1 ∨ -σ₀ (-w₀) = -1
      rw [map_neg, neg_neg]
      exact hσ₀
    · change P (-u₅) = -u₀
      rw [map_neg, hPu]
    · change P (-w₅) = -w₀
      rw [map_neg, hPw]
    · have hy5 : (y : L₅) ∈ perp ω₅ u₅ w₅ := by
        change ω₅ y (-u₅) = 0 at h1
        change ω₅ y (-w₅) = 0 at h2
        rw [map_neg, neg_eq_zero] at h1 h2
        exact mem_perp.2 ⟨h1, h2⟩
      have hy4 := h₄.map_mem_fst hy5
      have hy3 := h₃.map_mem_fst hy4
      have hy2 := h₂.map_mem_fst hy3
      have hy1 := h₁.map_mem_fst hy2
      change IsDoubleStep.shiftedMap M₀ u₀ σ₀ (IsDoubleStep.shiftedMap M₁ u₁ σ₁
        (IsDoubleStep.shiftedMap M₂ u₂ σ₂ (IsDoubleStep.shiftedMap M₃ u₃ σ₃
          (IsDoubleStep.shiftedMap M₄ u₄ σ₄ y)))) = P y
      rw [hs h₄ _ hy5, hs h₃ _ hy4, hs h₂ _ hy3, hs h₁ _ hy2, hs h₀ _ hy1]
      exact hPM y hy5 y.2
  -- decomposition of `x` along the first directions and their orthogonal
  have hσu : σ₅ u₅ = 0 := by
    have h1 := hσ₅ u₅
    rw [hω₅] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hc
  have hρw : ρ₅ w₅ = 0 := by
    have h1 := hρ₅ w₅
    rw [hω₅] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hc
  have hρu : ρ₅ u₅ = -σ₅ w₅ := by
    have h1 := hρ₅ u₅
    rw [hanti, hσ₅, ← mul_neg] at h1
    exact (mul_left_cancel₀ hc h1).symm
  have hs1 : σ₅ w₅ * σ₅ w₅ = 1 := by
    rcases hσw₅ with h | h <;> rw [h] <;> norm_num
  set y : L₅ := (σ₅ w₅ * σ₅ x) • w₅ - (σ₅ w₅ * ρ₅ x) • u₅ with hy
  have hy1 : y ∈ perp ω₅ v₅ z₅ := sub_mem (zsmul_mem hu₅.2 _) (zsmul_mem hu₅.1 _)
  have hy2 : x - y ∈ perp ω₅ u₅ w₅ := by
    refine mem_perp.2 ⟨?_, ?_⟩
    · rw [hσ₅, map_sub, hy, map_sub, map_zsmul, map_zsmul, hσu, smul_zero, sub_zero, smul_eq_mul]
      linear_combination (-c * σ₅ x) * hs1
    · rw [hρ₅, map_sub, hy, map_sub, map_zsmul, map_zsmul, hρw, hρu, smul_zero, zero_sub,
        smul_eq_mul]
      linear_combination (-c * ρ₅ x) * hs1
  have hfin := hE₅.eq_add (hE₀.comp_lattice P hPiso) (hfst y hy1) (hsnd (x - y) hy2)
  rw [add_sub_cancel] at hfin
  exact hfin

end Pentagon

end FurtherTheorems.QuantumDouble
