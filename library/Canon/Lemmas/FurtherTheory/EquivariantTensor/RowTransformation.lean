/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.PairFactorization
import Canon.Lemmas.OblomkovRozansky.StrongTrivialisation

/-!
# Row transformations of a tensor product of two factorizations of rank two

For regular semi-invariant functions the tensor product of the rank-two factorizations `(a₁, b₁)`
and `(a₂, b₂)` is isomorphic to that of `(a₁ + c a₂, b₁)` and `(a₂, b₂ - c b₁)`.  A factorization
`(a, b)` in which `a` is invertible has null-homotopic identity, and so has its tensor product
with every factorization.

## Main results

* `FurtherTheory.EquivariantTensor.rowIso`: the isomorphism of a row transformation.
* `FurtherTheory.EquivariantTensor.homotopic_id_pairObj`: an invertible entry gives a contraction.
* `FurtherTheory.EquivariantTensor.homotopic_id_tensorObj`: contractibility passes to products.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.EquivariantFactorization
open OblomkovRozansky.PairFactorization
open scoped TensorProduct

namespace FurtherTheory.EquivariantTensor

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The zero map. -/
def nullHom {F : S.Point → ℂ} (X Y : MixedFactorization S F) : X ⟶ Y where
  field := 0
  homogeneous := BorelSpace.isHomogeneous_zero _
  comm m _ := by simp

/-- Tensoring the zero map with any map gives the zero map. -/
theorem tensorHom_nullHom {F F' : S.Point → ℂ} (X X' : MixedFactorization S F)
    {Y Y' : MixedFactorization S F'} (g : Y ⟶ Y') :
    (tensorHom (nullHom X X') g).field = 0 := by
  refine tensorField_ext (X := X) (Y := Y) (tensorSign X' Y') fun w y => ?_
  show S.act _ _ (tensorField X' Y Y' 0 0 _) _ = _
  rw [act_tensorField _ g.homogeneous.parity, BorelSpace.zero_act, Forms.passing_zero]
  exact (Forms.zero_mul _ _ _).trans (BorelSpace.zero_act _).symm

/-- If the identity of the left factor is homotopic to zero, so is that of the product. -/
theorem homotopic_id_tensorObj {F F' : S.Point → ℂ} {X : MixedFactorization S F}
    (h : homotopic (𝟙 X) (nullHom X X)) (Y : MixedFactorization S F') :
    homotopic (𝟙 (tensorObj X Y)) (nullHom (tensorObj X Y) (tensorObj X Y)) := by
  have h' := homotopic_tensorHom_left (𝟙 Y) h
  rw [tensorHom_id, show tensorHom (nullHom X X) (𝟙 Y) = nullHom _ _ from
    Hom.ext (tensorHom_nullHom X X _)] at h'
  exact h'

section Contraction

variable {a a' b : S.Point → ℂ} (ha : a ∈ S.ring) (hb : b ∈ S.ring)
  (χ : EquivGroup G n ℓ →* ℂˣ) (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
  (hroot : ∀ (r : Root n ℓ) t, χ (rootSubgroup r t) = 1)
  (hwa : ∀ (h : EquivGroup G n ℓ) z, (χ h : ℂ) * a (h • z) = (h.2.2.2 : ℂ) * a z)
  (hwb : ∀ (h : EquivGroup G n ℓ) z, b (h • z) = (h.2.2.2 : ℂ) * (χ h : ℂ) * b z)

include hwa in
/-- An inverse of a semi-invariant function has the inverse weight. -/
theorem smul_inverse (hinv : ∀ z, a z * a' z = 1) (h : EquivGroup G n ℓ) (z : S.Point) :
    a' (h • z) = (h.2.2.2 : ℂ)⁻¹ * (χ h : ℂ) * a' z := by
  have h1 := hinv (h • z)
  have h2 := hinv z
  have h3 := hwa h z
  field_simp
  linear_combination (-(h.2.2.2 : ℂ) * a' (h • z)) * h2 + (χ h : ℂ) * a' z * h1
    - a' z * a' (h • z) * h3

/-- An invertible entry makes the identity homotopic to zero. -/
theorem homotopic_id_pairObj (ha' : a' ∈ S.ring) (hinv : ∀ z, a z * a' z = 1) :
    homotopic (𝟙 (pairObj S ha hb χ hχ hroot hwa hwb))
      (nullHom (pairObj S ha hb χ hχ hroot hwa hwb) (pairObj S ha hb χ hχ hroot hwa hwb)) := by
  let X := pairObj S ha hb χ hχ hroot hwa hwb
  let L : S.Point → (ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) := fun z => pairMap 0 (a' z)
  let D : S.Point → (ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) := fun z => pairMap (a z) (b z)
  have hw := smul_inverse χ hwa hinv
  have hreg : ∀ v, (fun z => L z v) ∈ regularMaps S.ring (ℂ × ℂ) := fun v => by
    convert smul_vec_mem_regularMaps ha' ((0, v.1) : ℂ × ℂ) using 1
    funext z
    simp [L, pairMap_apply]
  have hσ : ∀ v : ℂ × ℂ, pairSign (pairSign v) = v := fun v => by simp [pairSign]
  have hodd : ∀ z v, pairSign (L z v) = -L z (pairSign v) := fun z v => by
    simp [L, pairSign, pairMap_apply]
  have hDodd : ∀ z v, pairSign (D z v) = -D z (pairSign v) := fun z v => by
    simp [D, pairSign, pairMap_apply]
  have hρroot : ∀ (r : Root n ℓ) t z v, L (rootSubgroup (G := G) r t • z)
      (pairRep χ (rootSubgroup r t) v) = pairRep χ (rootSubgroup r t) (L z v) := fun r t z v => by
    have hμ : (rootSubgroup r t : EquivGroup G n ℓ).2.2.2 = 1 := rfl
    simp [L, pairMap_apply, pairRep_apply, hroot, hw, hμ]
  have hh : S.IsHomogeneous (pairRep χ) pairSign (pairRep χ) pairSign (-1) (Forms.single ∅ L) :=
    { regular := fun T v => by
        by_cases hT : T = ∅
        · simpa [hT, Forms.single_apply_self] using hreg v
        · simp only [Forms.single_apply_ne hT]
          exact Submodule.zero_mem _
      parity := fun T z v => by
        by_cases hT : T = ∅
        · simp [hT, Forms.single_apply_self, hodd]
        · simp [Forms.single_apply_ne hT]
      equivariant := fun s T z v => by
        by_cases hT : T = ∅
        · subst hT
          simp only [Forms.single_apply_self, L, pairMap_apply, pairRep_apply, hw,
            monomialWeight_empty]
          simp [strongIncl]
          ring
        · simp [Forms.single_apply_ne hT] }
  refine ⟨Forms.single ∅ L, hh, fun (m : Finset (Root n ℓ) → S.Point → ℂ × ℂ)
    (hm : m ∈ S.cochains (ℂ × ℂ)) => ?_⟩
  rw [id_field, show (nullHom X X).field = 0 from rfl, sub_zero]
  show S.act pairSign pairSign (S.idField (ℂ × ℂ)) m =
    S.ce (pairRep χ) (S.act pairSign pairSign (Forms.single ∅ L) m) +
      S.act pairSign pairSign (Forms.single ∅ D) (S.act pairSign pairSign (Forms.single ∅ L) m) +
    S.act pairSign pairSign (Forms.single ∅ L) (S.ce (pairRep χ) m +
      S.act pairSign pairSign (Forms.single ∅ D) m)
  rw [BorelSpace.act_idField hσ, BorelSpace.act_add]
  simp only [BorelSpace.act_single_empty hσ hodd, BorelSpace.act_single_empty hσ hDodd,
    BorelSpace.ce]
  have hρ : IsRationalRep R₀ (pairRep χ) := X.rational
  rw [BorelSpace.ceOn_signedMap hρ hρ hreg hρroot _ hm, Forms.signedMap_signedMap,
    Forms.signedMap_signedMap]
  funext T z
  ext <;> simp [L, D, pairMap_apply]
  · linear_combination -(m T z).1 * hinv z
  · linear_combination -(m T z).2 * hinv z

end Contraction

/-! ### Row transformations -/

/-- The map `e₁ ↦ e₀`. -/
def moveDown : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  (LinearMap.snd ℂ ℂ ℂ).prod 0

/-- The map `e₀ ↦ e₁`. -/
def moveUp : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  (0 : ℂ × ℂ →ₗ[ℂ] ℂ).prod (LinearMap.fst ℂ ℂ ℂ)

/-- The change of generators `θ₁ ↦ θ₁ + c θ₂` on the exterior algebra of two generators. -/
def rowShift (c : ℂ) : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) :=
  LinearMap.id + c • TensorProduct.map moveDown moveUp

/-- The change back. -/
theorem rowShift_neg (c : ℂ) (t : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) : rowShift (-c) (rowShift c t) = t := by
  refine LinearMap.congr_fun (f := rowShift (-c) ∘ₗ rowShift c) (g := LinearMap.id) ?_ t
  refine TensorProduct.ext' fun u v => ?_
  simp [rowShift, moveDown, moveUp, Prod.mk_zero_zero]

/-- The basis `e_i ⊗ e_j`. -/
def pairBasis : Module.Basis (Fin 2 × Fin 2) ℂ ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) :=
  (Module.Basis.finTwoProd ℂ).tensorProduct (Module.Basis.finTwoProd ℂ)

variable {a₁ b₁ a₂ b₂ a₁' b₂' c : S.Point → ℂ} (ha₁ : a₁ ∈ S.ring) (hb₁ : b₁ ∈ S.ring)
  (ha₂ : a₂ ∈ S.ring) (hb₂ : b₂ ∈ S.ring) (ha₁' : a₁' ∈ S.ring) (hb₂' : b₂' ∈ S.ring)
  (χ₁ χ₂ : EquivGroup G n ℓ →* ℂˣ) (hχ₁ : (fun h => (χ₁ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
  (hχ₂ : (fun h => (χ₂ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
  (hr₁ : ∀ (r : Root n ℓ) t, χ₁ (rootSubgroup r t) = 1)
  (hr₂ : ∀ (r : Root n ℓ) t, χ₂ (rootSubgroup r t) = 1)
  (hwa₁ : ∀ (h : EquivGroup G n ℓ) z, (χ₁ h : ℂ) * a₁ (h • z) = (h.2.2.2 : ℂ) * a₁ z)
  (hwb₁ : ∀ (h : EquivGroup G n ℓ) z, b₁ (h • z) = (h.2.2.2 : ℂ) * (χ₁ h : ℂ) * b₁ z)
  (hwa₂ : ∀ (h : EquivGroup G n ℓ) z, (χ₂ h : ℂ) * a₂ (h • z) = (h.2.2.2 : ℂ) * a₂ z)
  (hwb₂ : ∀ (h : EquivGroup G n ℓ) z, b₂ (h • z) = (h.2.2.2 : ℂ) * (χ₂ h : ℂ) * b₂ z)
  (hwa₁' : ∀ (h : EquivGroup G n ℓ) z, (χ₁ h : ℂ) * a₁' (h • z) = (h.2.2.2 : ℂ) * a₁' z)
  (hwb₂' : ∀ (h : EquivGroup G n ℓ) z, b₂' (h • z) = (h.2.2.2 : ℂ) * (χ₂ h : ℂ) * b₂' z)

/-- The two rows `(a₁, b₁)` and `(a₂, b₂)`. -/
abbrev rows : MixedFactorization S ((fun z => a₁ z * b₁ z) + fun z => a₂ z * b₂ z) :=
  tensorObj (pairObj S ha₁ hb₁ χ₁ hχ₁ hr₁ hwa₁ hwb₁) (pairObj S ha₂ hb₂ χ₂ hχ₂ hr₂ hwa₂ hwb₂)

/-- Two rows have the differential without forms alone. -/
theorem rows_diff :
    (rows ha₁ hb₁ ha₂ hb₂ χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁ hwb₁ hwa₂ hwb₂).diff =
      Forms.single ∅ fun z => (pairMap (a₁ z) (b₁ z)).rTensor (ℂ × ℂ) +
        TensorProduct.map pairSign (pairMap (a₂ z) (b₂ z)) := by
  funext T
  by_cases hT : T = ∅
  · subst hT
    rw [Forms.single_apply_self]
    funext z
    show (Forms.single ∅ (fun z => pairMap (a₁ z) (b₁ z)) (∅ : Finset (Root n ℓ)) z).rTensor _ +
      TensorProduct.map (pairSign ^ 1)
        (Forms.single ∅ (fun z => pairMap (a₂ z) (b₂ z)) (∅ : Finset (Root n ℓ)) z) = _
    rw [Forms.single_apply_self, Forms.single_apply_self, pow_one]
  · rw [Forms.single_apply_ne hT]
    funext z
    show (Forms.single ∅ (fun z => pairMap (a₁ z) (b₁ z)) T z).rTensor _ +
      TensorProduct.map _ (Forms.single ∅ (fun z => pairMap (a₂ z) (b₂ z)) T z) = 0
    rw [Forms.single_apply_ne hT, Forms.single_apply_ne hT]
    show (0 : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ).rTensor (ℂ × ℂ) +
      TensorProduct.map (pairSign ^ (1 + (T.card : ℤ)).natAbs) (0 : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) = 0
    rw [TensorProduct.map_zero_right, LinearMap.rTensor_zero, add_zero]

/-- The row transformation as a pointwise map, with `a₁' = a₁ + c a₂` and `b₂' = b₂ - c b₁`. -/
theorem rowShift_comm (hc₁ : ∀ z, a₁' z = a₁ z + c z * a₂ z)
    (hc₂ : ∀ z, b₂' z = b₂ z - c z * b₁ z) (z : S.Point) (t : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) :
    rowShift (c z) (((pairMap (a₁' z) (b₁ z)).rTensor (ℂ × ℂ) +
        TensorProduct.map pairSign (pairMap (a₂ z) (b₂' z))) t) =
      ((pairMap (a₁ z) (b₁ z)).rTensor (ℂ × ℂ) +
        TensorProduct.map pairSign (pairMap (a₂ z) (b₂ z))) (rowShift (c z) t) := by
  refine LinearMap.congr_fun (f := rowShift (c z) ∘ₗ ((pairMap (a₁' z) (b₁ z)).rTensor (ℂ × ℂ) +
      TensorProduct.map pairSign (pairMap (a₂ z) (b₂' z))))
    (g := ((pairMap (a₁ z) (b₁ z)).rTensor (ℂ × ℂ) +
      TensorProduct.map pairSign (pairMap (a₂ z) (b₂ z))) ∘ₗ rowShift (c z)) ?_ t
  refine TensorProduct.ext' fun u v => pairBasis.ext_elem fun ij => ?_
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp [pairBasis, rowShift, moveDown, moveUp, pairSign, pairMap_apply, hc₁, hc₂,
      Module.Basis.tensorProduct_repr_tmul_apply] <;>
    ring

variable (hcmem : c ∈ S.ring)
  (hwc : ∀ (h : EquivGroup G n ℓ) z, (χ₁ h : ℂ) * c (h • z) = (χ₂ h : ℂ) * c z)

include hwc in
/-- The change of generators is equivariant. -/
theorem rowShift_rep (h : EquivGroup G n ℓ) (z : S.Point) (t : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) :
    rowShift (c (h • z)) ((pairRep χ₁).tprod (pairRep χ₂) h t) =
      (pairRep χ₁).tprod (pairRep χ₂) h (rowShift (c z) t) := by
  have e := hwc h z
  refine LinearMap.congr_fun (f := rowShift (c (h • z)) ∘ₗ (pairRep χ₁).tprod (pairRep χ₂) h)
    (g := (pairRep χ₁).tprod (pairRep χ₂) h ∘ₗ rowShift (c z)) ?_ t
  refine TensorProduct.ext' fun u v => pairBasis.ext_elem fun ij => ?_
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp [pairBasis, rowShift, moveDown, moveUp, pairRep_apply, Representation.tprod_apply,
      Module.Basis.tensorProduct_repr_tmul_apply]
  linear_combination (v.1 * u.2) * e

/-- The sign of two rows. -/
theorem rows_odd (z : S.Point) (t : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) :
    TensorProduct.map pairSign pairSign
        (((pairMap (a₁ z) (b₁ z)).rTensor (ℂ × ℂ) +
          TensorProduct.map pairSign (pairMap (a₂ z) (b₂ z))) t) =
      -((pairMap (a₁ z) (b₁ z)).rTensor (ℂ × ℂ) +
          TensorProduct.map pairSign (pairMap (a₂ z) (b₂ z)))
        (TensorProduct.map pairSign pairSign t) := by
  refine LinearMap.congr_fun (f := TensorProduct.map pairSign pairSign ∘ₗ
      ((pairMap (a₁ z) (b₁ z)).rTensor (ℂ × ℂ) +
        TensorProduct.map pairSign (pairMap (a₂ z) (b₂ z))))
    (g := -(((pairMap (a₁ z) (b₁ z)).rTensor (ℂ × ℂ) +
        TensorProduct.map pairSign (pairMap (a₂ z) (b₂ z))) ∘ₗ
      TensorProduct.map pairSign pairSign)) ?_ t
  refine TensorProduct.ext' fun u v => pairBasis.ext_elem fun ij => ?_
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp [pairBasis, pairSign, pairMap_apply, Module.Basis.tensorProduct_repr_tmul_apply] <;>
    ring

/-- The total operator of two rows. -/
theorem rows_total (m : Finset (Root n ℓ) → S.Point → (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) :
    (rows ha₁ hb₁ ha₂ hb₂ χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁ hwb₁ hwa₂ hwb₂).total m =
      S.ceOn ((pairRep χ₁).tprod (pairRep χ₂)) Finset.univ m +
        Forms.signedMap (fun z => (pairMap (a₁ z) (b₁ z)).rTensor (ℂ × ℂ) +
          TensorProduct.map pairSign (pairMap (a₂ z) (b₂ z))) m := by
  show S.ceOn ((pairRep χ₁).tprod (pairRep χ₂)) Finset.univ m +
    S.act (TensorProduct.map pairSign pairSign) (TensorProduct.map pairSign pairSign)
      (rows ha₁ hb₁ ha₂ hb₂ χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁ hwb₁ hwa₂ hwb₂).diff m = _
  rw [rows_diff]
  congr 1
  exact BorelSpace.act_single_empty
    (tensorSign_tensorSign (pairObj S ha₁ hb₁ χ₁ hχ₁ hr₁ hwa₁ hwb₁)
      (pairObj S ha₂ hb₂ χ₂ hχ₂ hr₂ hwa₂ hwb₂)) rows_odd m

/-- The change of generators keeps the parity. -/
theorem rowShift_sign (c : ℂ) (t : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) :
    TensorProduct.map pairSign pairSign (rowShift c t) =
      rowShift c (TensorProduct.map pairSign pairSign t) := by
  refine LinearMap.congr_fun (f := TensorProduct.map pairSign pairSign ∘ₗ rowShift c)
    (g := rowShift c ∘ₗ TensorProduct.map pairSign pairSign) ?_ t
  refine TensorProduct.ext' fun u v => pairBasis.ext_elem fun ij => ?_
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp [pairBasis, rowShift, moveDown, moveUp, pairSign,
      Module.Basis.tensorProduct_repr_tmul_apply]

include hcmem in
/-- The change of generators is regular. -/
theorem rowShift_regular (t : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) :
    (fun z => rowShift (c z) t) ∈ regularMaps S.ring ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) := by
  convert add_mem (const_mem_regularMaps (R := S.ring) t)
    (smul_vec_mem_regularMaps hcmem (TensorProduct.map moveDown moveUp t)) using 1
  funext z
  simp [rowShift]

/-- The row transformation: `(a₁ + c a₂, b₁) ⊗ (a₂, b₂ - c b₁) ≅ (a₁, b₁) ⊗ (a₂, b₂)`. -/
def rowIso (hc₁ : ∀ z, a₁' z = a₁ z + c z * a₂ z) (hc₂ : ∀ z, b₂' z = b₂ z - c z * b₁ z) :
    rows ha₁' hb₁ ha₂ hb₂' χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁' hwb₁ hwa₂ hwb₂' ≅
      ofPotentialEqObj (fun z => by simp [hc₁, hc₂]; ring)
        (rows ha₁ hb₁ ha₂ hb₂ χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁ hwb₁ hwa₂ hwb₂) where
  hom := homOfPointwise (fun z => rowShift (c z)) (rowShift_regular hcmem)
    (fun z => rowShift_sign (c z)) (fun s => rowShift_rep χ₁ χ₂ hwc _) fun m hm => by
      refine Eq.trans ?_ (rows_total ha₁ hb₁ ha₂ hb₂ χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁ hwb₁ hwa₂ hwb₂
        (Forms.applyMap (fun z => rowShift (c z)) m)).symm
      refine (congrArg (Forms.applyMap fun z => rowShift (c z))
        (rows_total ha₁' hb₁ ha₂ hb₂' χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁' hwb₁ hwa₂ hwb₂' m)).trans ?_
      refine (Forms.applyMap_add _ _ _).trans (congr_arg₂ (· + ·) ?_ ?_)
      · exact (BorelSpace.ceOn_applyMap
          (BorelSpace.isRationalRep_tprod
            (pairObj S ha₁ hb₁ χ₁ hχ₁ hr₁ hwa₁ hwb₁).rational
            (pairObj S ha₂ hb₂ χ₂ hχ₂ hr₂ hwa₂ hwb₂).rational)
          (fun r t => rowShift_rep χ₁ χ₂ hwc _) _ hm).symm
      · funext T z
        simp only [Forms.applyMap, Forms.signedMap, LinearMap.map_smul]
        exact congrArg _ (rowShift_comm hc₁ hc₂ z _)
  inv := homOfPointwise (fun z => rowShift (-c z))
    (rowShift_regular (c := fun z => -c z) (S.ring.neg_mem hcmem))
    (fun z => rowShift_sign (-c z))
    (fun s => rowShift_rep χ₁ χ₂ (c := fun z => -c z) (fun h z => by simp [hwc h z]) _)
    fun m hm => by
      refine Eq.trans ?_ (rows_total ha₁' hb₁ ha₂ hb₂' χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁' hwb₁ hwa₂
        hwb₂' (Forms.applyMap (fun z => rowShift (-c z)) m)).symm
      refine (congrArg (Forms.applyMap fun z => rowShift (-c z))
        (rows_total ha₁ hb₁ ha₂ hb₂ χ₁ χ₂ hχ₁ hχ₂ hr₁ hr₂ hwa₁ hwb₁ hwa₂ hwb₂ m)).trans ?_
      refine (Forms.applyMap_add _ _ _).trans (congr_arg₂ (· + ·) ?_ ?_)
      · exact (BorelSpace.ceOn_applyMap
          (BorelSpace.isRationalRep_tprod
            (pairObj S ha₁ hb₁ χ₁ hχ₁ hr₁ hwa₁ hwb₁).rational
            (pairObj S ha₂ hb₂ χ₂ hχ₂ hr₂ hwa₂ hwb₂).rational)
          (fun r t => rowShift_rep χ₁ χ₂ (c := fun z => -c z) (fun h z => by simp [hwc h z]) _)
          _ hm).symm
      · funext T z
        simp only [Forms.applyMap, Forms.signedMap, LinearMap.map_smul]
        exact congrArg _ (rowShift_comm (c := fun z => -c z) (a₁ := a₁') (b₁ := b₁) (a₂ := a₂)
          (b₂ := b₂') (a₁' := a₁) (b₂' := b₂) (fun z => by simp [hc₁]) (fun z => by simp [hc₂]) z
          _)
  hom_inv_id := homOfPointwise_comp fun z => rowShift_neg (c z)
  inv_hom_id := homOfPointwise_comp fun z w => by
    have h := rowShift_neg (-c z) w
    rw [neg_neg] at h
    exact h

end FurtherTheory.EquivariantTensor
