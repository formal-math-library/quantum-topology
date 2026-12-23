import Canon.Lemmas.Lie.RationalForm.Block
import Canon.Lie.Casimir

/-!
# Rescaling an invariant form on the blocks of a Lie algebra

Let `π` be a block family of a Lie algebra `g` spanned by brackets: the projections of a
decomposition of `g` as a product of ideals.  For a symmetric invariant form `B` on `g` that
induces a bijection of `g` onto its dual, and units `c a`, the form

`B₀ x y = ∑ a, c a * B (π a x) (π a y)`,

which multiplies `B` by `c a` on the block `a`, is again symmetric and invariant and induces a
bijection onto the dual.  On the block `a` the Casimir tensor of `(c a)⁻¹ • B₀` is that of `B`,
and the Casimir tensor of `B` is the sum of its block components.

## Main results

* `LieAlgebra.lid_rTensor_flip_casimirTensor`, `LieAlgebra.tensor_ext_of_lid_rTensor_flip`: the
  Casimir tensor of `B` is the tensor whose contraction with `B · z` in the first factor is `z`.
* `LieAlgebra.blockForm`: the form `B₀`; `LieAlgebra.blockForm_isSymm`,
  `LieAlgebra.blockForm_lieInvariant`, `LieAlgebra.IsBlockFamily.blockForm_bijective`,
  `LieAlgebra.IsBlockFamily.blockForm_apply_apply`: its properties.
* `LieAlgebra.IsBlockFamily.map_casimirTensor_inv_smul_blockForm`,
  `LieAlgebra.IsBlockFamily.sum_map_casimirTensor`: the block components of the Casimir tensors.
* `LieAlgebra.IsBlockFamily.exists_blockForm`: the existence of `B₀` with these properties.
* `LieAlgebra.IsBlockFamily.exists_blockForm_family`: the family of forms `(c a)⁻¹ • B₀`.
-/

open scoped TensorProduct

namespace LieAlgebra

section Module

variable {K g : Type*} [CommRing K] [AddCommGroup g] [Module K g]

/-- Contracting the first factor of `(T ⊗ S) s` with a linear form `φ` is applying `S` to the
contraction of the first factor of `s` with `φ ∘ T`. -/
theorem lid_rTensor_map (φ : g →ₗ[K] K) (T S : g →ₗ[K] g) (s : g ⊗[K] g) :
    TensorProduct.lid K g (LinearMap.rTensor g φ (TensorProduct.map T S s)) =
      S (TensorProduct.lid K g (LinearMap.rTensor g (φ ∘ₗ T) s)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add a b ha hb => simp only [map_add, ha, hb]

variable [Module.Finite K g] [Module.Projective K g]

/-- Contracting the first factor of the Casimir tensor of `B` with the linear form `B · z` gives
`z`. -/
theorem lid_rTensor_flip_casimirTensor (B : LinearMap.BilinForm K g)
    (hB : Function.Bijective B) (z : g) :
    TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) (casimirTensor B)) = z := by
  rw [casimirTensor, dif_pos hB]
  have key : ∀ c : Module.Dual K g ⊗[K] g,
      TensorProduct.lid K g (LinearMap.rTensor g (B.flip z)
        (LinearMap.rTensor g (LinearEquiv.ofBijective B hB).symm.toLinearMap c)) =
      dualTensorHom K g g c z := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul φ y =>
      have h : B ((LinearEquiv.ofBijective B hB).symm φ) = φ :=
        (LinearEquiv.ofBijective B hB).apply_symm_apply φ
      simp [h]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  rw [key]
  have h2 : dualTensorHom K g g ((dualTensorHomEquiv K g g).symm LinearMap.id) = LinearMap.id :=
    (dualTensorHomEquiv K g g).apply_symm_apply LinearMap.id
  rw [h2, LinearMap.id_apply]

/-- A tensor in `g ⊗ g` is determined by the contractions of its first factor with the linear
forms `B · z`, when `B` induces a bijection of `g` onto its dual. -/
theorem tensor_ext_of_lid_rTensor_flip (B : LinearMap.BilinForm K g) (hB : Function.Bijective B)
    {s s' : g ⊗[K] g}
    (h : ∀ z, TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) s) =
      TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) s')) : s = s' := by
  let e : g ⊗[K] g ≃ₗ[K] (g →ₗ[K] g) :=
    (LinearEquiv.rTensor g (LinearEquiv.ofBijective B hB)).trans (dualTensorHomEquiv K g g)
  have he : ∀ (t : g ⊗[K] g) (z : g),
      e t z = TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) t) := by
    intro t z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [e]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  apply e.injective
  ext z
  rw [he, he, h]

end Module

section Block

variable {k g A : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] [Fintype A] [DecidableEq A]

omit [LieRing g] [LieAlgebra k g] [Fintype A] [DecidableEq A] in
/-- A unit multiple of a form that induces a bijection onto the dual induces a bijection onto
the dual. -/
theorem bijective_units_smul [AddCommGroup g] [Module k g] {B : LinearMap.BilinForm k g}
    (hB : Function.Bijective B) (u : kˣ) : Function.Bijective ((u : k) • B) := by
  have h : Function.Bijective fun φ : g →ₗ[k] k => (u : k) • φ :=
    Function.bijective_iff_has_inverse.2 ⟨fun φ => ((u⁻¹ : kˣ) : k) • φ,
      fun φ => by simp only [smul_smul, Units.inv_mul, one_smul],
      fun φ => by simp only [smul_smul, Units.mul_inv, one_smul]⟩
  exact h.comp hB

/-- The form `B₀ x y = ∑ a, c a * B (π a x) (π a y)`: the form `B` multiplied by `c a` on the
block `a` of a block family `π`. -/
def blockForm (π : A → g →ₗ⁅k⁆ g) (B : LinearMap.BilinForm k g) (c : A → k) :
    LinearMap.BilinForm k g :=
  ∑ a, c a • B.compl₁₂ (π a : g →ₗ[k] g) (π a : g →ₗ[k] g)

omit [DecidableEq A] in
theorem blockForm_apply (π : A → g →ₗ⁅k⁆ g) (B : LinearMap.BilinForm k g) (c : A → k)
    (x y : g) : blockForm π B c x y = ∑ a, c a * B (π a x) (π a y) := by
  simp [blockForm, LinearMap.sum_apply]

omit [DecidableEq A] in
/-- The rescaled form of a symmetric form is symmetric. -/
theorem blockForm_isSymm (π : A → g →ₗ⁅k⁆ g) {B : LinearMap.BilinForm k g} (hsymm : B.IsSymm)
    (c : A → k) : (blockForm π B c).IsSymm :=
  ⟨fun x y => by
    rw [blockForm_apply, blockForm_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [hsymm.eq]⟩

omit [DecidableEq A] in
/-- The rescaled form of an invariant form is invariant. -/
theorem blockForm_lieInvariant (π : A → g →ₗ⁅k⁆ g) {B : LinearMap.BilinForm k g}
    (hinv : B.lieInvariant g) (c : A → k) : (blockForm π B c).lieInvariant g := fun x y z => by
  rw [blockForm_apply, blockForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LieHom.map_lie, LieHom.map_lie, hinv, mul_neg]

namespace IsBlockFamily

variable {π : A → g →ₗ⁅k⁆ g}

/-- On the image of `π b` the rescaled form is `c b` times the form `B`. -/
theorem blockForm_apply_apply (hπ : IsBlockFamily π) (B : LinearMap.BilinForm k g) (c : A → k)
    (b : A) (x y : g) : blockForm π B c (π b x) (π b y) = c b * B (π b x) (π b y) := by
  rw [blockForm_apply, Finset.sum_eq_single b (fun a _ hab => ?_)
    (fun h => absurd (Finset.mem_univ b) h), hπ.apply_apply, hπ.apply_apply]
  rw [hπ.apply_apply_of_ne hab, map_zero, LinearMap.zero_apply, mul_zero]

variable (hπ : IsBlockFamily π)
  (hg : ∀ x : g, x ∈ Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆))

include hπ hg

/-- The rescaled form is `B (D x) y` for the endomorphism `D = ∑ a, c a • π a`. -/
theorem blockForm_apply_eq {B : LinearMap.BilinForm k g} (hinv : B.lieInvariant g) (c : A → k)
    (x y : g) : blockForm π B c x y = B (∑ a, c a • π a x) y := by
  rw [blockForm_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hπ.bilin_apply_left hg hinv a x y]

/-- The rescaled form of a form that induces a bijection onto the dual, with units as factors,
induces a bijection onto the dual. -/
theorem blockForm_bijective {B : LinearMap.BilinForm k g} (hB : Function.Bijective B)
    (hinv : B.lieInvariant g) (c : A → kˣ) :
    Function.Bijective (blockForm π B fun a => (c a : k)) := by
  have hD : ∀ (d e : A → k) (x : g), (∑ a, d a • π a (∑ b, e b • π b x)) =
      ∑ a, (d a * e a) • π a x := fun d e x => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, Finset.sum_eq_single a (fun b _ hba => ?_)
      (fun h => absurd (Finset.mem_univ a) h), map_smul, hπ.apply_apply, smul_smul]
    rw [map_smul, hπ.apply_apply_of_ne (Ne.symm hba), smul_zero]
  have hinvD : ∀ (d e : A → k), (∀ a, d a * e a = 1) → ∀ x : g,
      (∑ a, d a • π a (∑ b, e b • π b x)) = x := fun d e hde x => by
    rw [hD]
    simp only [hde, one_smul]
    exact hπ.sum_apply x
  have hbij : Function.Bijective fun x : g => ∑ a, (c a : k) • π a x :=
    Function.bijective_iff_has_inverse.2 ⟨fun x => ∑ a, ((c a)⁻¹ : kˣ).val • π a x,
      fun x => hinvD _ _ (fun a => (c a).inv_mul) x, fun x => hinvD _ _ (fun a => (c a).mul_inv) x⟩
  have hcomp : (blockForm π B fun a => (c a : k) : g → g →ₗ[k] k) =
      (B : g → g →ₗ[k] k) ∘ fun x : g => ∑ a, (c a : k) • π a x := by
    funext x
    ext y
    exact hπ.blockForm_apply_eq hg hinv _ x y
  rw [hcomp]
  exact hB.comp hbij

/-- On pairs whose second entry lies in the image of `π a`, the rescaled form is `c a` times the
form `B`. -/
theorem blockForm_apply_right {B : LinearMap.BilinForm k g} (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) (c : A → k) (a : A) (x z : g) :
    blockForm π B c x (π a z) = c a * B x (π a z) := by
  rw [blockForm_apply, Finset.sum_eq_single a (fun b _ hba => ?_)
    (fun h => absurd (Finset.mem_univ a) h), hπ.apply_apply,
    ← hπ.bilin_apply_left hg hinv, hπ.bilin_apply_comm hg hsymm hinv]
  rw [hπ.apply_apply_of_ne hba, map_zero, mul_zero]

variable [Module.Finite k g] [Module.Projective k g]

/-- Contracting the first factor of the block component `(π a ⊗ π a) t` of the Casimir tensor
`t` of a form `B'` with `B · z` gives `π a z`, if `B'` agrees with `B` on the pairs whose second
entry lies in the image of `π a`. -/
theorem lid_rTensor_flip_map_casimirTensor {B B' : LinearMap.BilinForm k g}
    (hB' : Function.Bijective B') (hsymm : B.IsSymm) (hinv : B.lieInvariant g) (a : A)
    (h : ∀ x z, B' x (π a z) = B x (π a z)) (z : g) :
    TensorProduct.lid k g (LinearMap.rTensor g (B.flip z)
      (TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (casimirTensor B'))) = π a z := by
  have e : (B.flip z) ∘ₗ (π a : g →ₗ[k] g) = B'.flip (π a z) := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.flip_apply,
      LieHom.coe_toLinearMap, h, hπ.bilin_apply_comm hg hsymm hinv]
  rw [lid_rTensor_map, e, lid_rTensor_flip_casimirTensor B' hB', LieHom.coe_toLinearMap,
    hπ.apply_apply]

/-- The block component `(π a ⊗ π a) t` of the Casimir tensor `t` of a form `B'` is that of the
Casimir tensor of `B`, if `B'` agrees with `B` on the pairs whose second entry lies in the image
of `π a`. -/
theorem map_casimirTensor_eq {B B' : LinearMap.BilinForm k g} (hB : Function.Bijective B)
    (hB' : Function.Bijective B') (hsymm : B.IsSymm) (hinv : B.lieInvariant g) (a : A)
    (h : ∀ x z, B' x (π a z) = B x (π a z)) :
    TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (casimirTensor B') =
      TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (casimirTensor B) := by
  refine tensor_ext_of_lid_rTensor_flip B hB fun z => ?_
  rw [hπ.lid_rTensor_flip_map_casimirTensor hg hB' hsymm hinv a h,
    hπ.lid_rTensor_flip_map_casimirTensor hg hB hsymm hinv a fun _ _ => rfl]

/-- The Casimir tensor of a symmetric invariant form is the sum of its block components. -/
theorem sum_map_casimirTensor {B : LinearMap.BilinForm k g} (hB : Function.Bijective B)
    (hsymm : B.IsSymm) (hinv : B.lieInvariant g) :
    ∑ a, TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (casimirTensor B) =
      casimirTensor B := by
  refine tensor_ext_of_lid_rTensor_flip B hB fun z => ?_
  rw [lid_rTensor_flip_casimirTensor B hB, map_sum, map_sum]
  simp only [hπ.lid_rTensor_flip_map_casimirTensor hg hB hsymm hinv _ fun _ _ => rfl]
  exact hπ.sum_apply z

/-- On the block `a` the Casimir tensor of `(c a)⁻¹ • B₀`, for the rescaled form `B₀`, is that
of `B`. -/
theorem map_casimirTensor_inv_smul_blockForm {B : LinearMap.BilinForm k g}
    (hB : Function.Bijective B) (hsymm : B.IsSymm) (hinv : B.lieInvariant g) (c : A → kˣ)
    (a : A) :
    TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g)
        (casimirTensor ((((c a)⁻¹ : kˣ) : k) • blockForm π B fun b => (c b : k))) =
      TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (casimirTensor B) := by
  refine hπ.map_casimirTensor_eq hg hB
    (bijective_units_smul (hπ.blockForm_bijective hg hB hinv c) (c a)⁻¹) hsymm hinv a
    fun x z => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    hπ.blockForm_apply_right hg hsymm hinv, ← mul_assoc, Units.inv_mul, one_mul]

/-- **Rescaling a form on the blocks.**  Let `π` be a block family of a Lie algebra `g` spanned
by brackets, `B` a symmetric invariant form on `g` inducing a bijection of `g` onto its dual, and
`c a` units.  The form `B₀ x y = ∑ a, c a * B (π a x) (π a y)` is symmetric and invariant and
induces a bijection onto the dual; on the block `a` the Casimir tensor of `(c a)⁻¹ • B₀` is that
of `B`; and the Casimir tensor of `B` is the sum of its block components. -/
theorem exists_blockForm (B : LinearMap.BilinForm k g) (hB : Function.Bijective B)
    (hsymm : B.IsSymm) (hinv : B.lieInvariant g) (c : A → kˣ) :
    ∃ B₀ : LinearMap.BilinForm k g, Function.Bijective B₀ ∧ B₀.IsSymm ∧ B₀.lieInvariant g ∧
      (∀ x y, B₀ x y = ∑ a, (c a : k) * B (π a x) (π a y)) ∧
      (∀ a, TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g)
          (casimirTensor ((((c a)⁻¹ : kˣ) : k) • B₀)) =
        TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (casimirTensor B)) ∧
      ∑ a, TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (casimirTensor B) =
        casimirTensor B :=
  ⟨blockForm π B fun a => (c a : k), hπ.blockForm_bijective hg hB hinv c,
    blockForm_isSymm π hsymm _, blockForm_lieInvariant π hinv _,
    fun x y => blockForm_apply π B _ x y,
    fun a => hπ.map_casimirTensor_inv_smul_blockForm hg hB hsymm hinv c a,
    hπ.sum_map_casimirTensor hg hB hsymm hinv⟩

/-- **The forms of the blocks.**  In the situation of `LieAlgebra.IsBlockFamily.exists_blockForm`
the forms `B' a = (c a)⁻¹ • B₀`, one for each block, are symmetric and invariant, induce
bijections onto the dual, satisfy `B' a (π b x) (π b y) = (c a)⁻¹ * c b * B (π b x) (π b y)`, so
that `B' a` is `B` on the block `a`, and have on the block `a` the Casimir tensor of `B`. -/
theorem exists_blockForm_family (B : LinearMap.BilinForm k g) (hB : Function.Bijective B)
    (hsymm : B.IsSymm) (hinv : B.lieInvariant g) (c : A → kˣ) :
    ∃ B₀ : LinearMap.BilinForm k g, (∀ x y, B₀ x y = ∑ a, (c a : k) * B (π a x) (π a y)) ∧
      (∀ a, Function.Bijective ((((c a)⁻¹ : kˣ) : k) • B₀)) ∧
      (∀ a, ((((c a)⁻¹ : kˣ) : k) • B₀).IsSymm) ∧
      (∀ a, ((((c a)⁻¹ : kˣ) : k) • B₀).lieInvariant g) ∧
      (∀ a b x y, ((((c a)⁻¹ : kˣ) : k) • B₀) (π b x) (π b y) =
        (((c a)⁻¹ * c b : kˣ) : k) * B (π b x) (π b y)) ∧
      ∀ a, TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g)
          (casimirTensor ((((c a)⁻¹ : kˣ) : k) • B₀)) =
        TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (casimirTensor B) := by
  refine ⟨blockForm π B fun a => (c a : k), fun x y => blockForm_apply π B _ x y,
    fun a => bijective_units_smul (hπ.blockForm_bijective hg hB hinv c) (c a)⁻¹,
    fun a => ⟨fun x y => ?_⟩, fun a x y z => ?_, fun a b x y => ?_,
    fun a => hπ.map_casimirTensor_inv_smul_blockForm hg hB hsymm hinv c a⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      (blockForm_isSymm π hsymm _).eq]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      blockForm_lieInvariant π hinv _ x y z, smul_neg]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hπ.blockForm_apply_apply,
      Units.val_mul, mul_assoc]

end IsBlockFamily

end Block

end LieAlgebra
