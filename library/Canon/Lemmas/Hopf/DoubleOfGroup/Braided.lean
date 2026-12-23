/-
The braided Hopf algebra structure on the Drinfeld double of a finite group.
-/
import Canon.Hopf.Adjoint
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.DoubleOfGroup.Clasp
import Canon.Lemmas.Hopf.Drinfeld

/-!
# The Drinfeld double of a finite group: the braided comultiplication and antipode

The Drinfeld double `D(G)` of a finite group, with its universal R-matrix `R = ∑_g δ_g 1 ⊗ g`, is
a module over itself by the adjoint action, and it carries a second comultiplication and a
second antipode,

`∇(δ_a b) = ∑_c δ_{a c⁻¹} (c b c⁻¹) ⊗ δ_c b`,  `S̲(δ_a b) = δ_{a b⁻¹ a⁻¹ b a⁻¹} (a b⁻¹ a⁻¹)`,

which together with the product and the counit of `D(G)` make it a braided Hopf algebra. This
file defines the two maps on the basis and proves that `∇` is coassociative, that `S̲` is an
antipode for the product, `∇` and the counit, and that `∇` and `S̲` differ from the
comultiplication and the antipode of `D(G)` when the group is not commutative. It also evaluates
the sums over the R-matrix that give `∇` and `S̲` in a general quasitriangular Hopf algebra.

## Main results

* `HopfAlgebra.GroupDouble.isUniversalRMatrix_rMatrix`: `R` is a universal R-matrix.
* `HopfAlgebra.GroupDouble.lid_rTensor_coord_comm_rMatrix_mul_rMatrix`: every `δ_a b` is a
  contraction of the first leg of the monodromy `R₂₁ R`.
* `HopfAlgebra.GroupDouble.braidedComul_coassoc`,
  `HopfAlgebra.GroupDouble.mul'_rTensor_braidedAntipode_braidedComul`,
  `HopfAlgebra.GroupDouble.mul'_lTensor_braidedAntipode_braidedComul`.
* `HopfAlgebra.GroupDouble.sum_adjoint_tmul_mul_single`,
  `HopfAlgebra.GroupDouble.ribbonElementInv_mul_sum_antipode`: the sums over the R-matrix.
-/

open TensorProduct

namespace HopfAlgebra.GroupDouble

variable {k G : Type*} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

/-- The double `D(G)` is a finite module: it has the finite basis `δ_a b`. -/
instance : Module.Finite k (GroupDouble k G) := Module.Finite.of_basis (basis k G)

/-! ### The R-matrix -/

/-- The element `R = ∑_g δ_g 1 ⊗ g` is a universal R-matrix for the double `D(G)`. -/
theorem isUniversalRMatrix_rMatrix : Hopf.IsUniversalRMatrix k (rMatrix k G) where
  isUnit := isUnit_rMatrix
  mul_comul x := (comul_op_rMatrix x).symm
  comul_fst := comul_left_rMatrix
  comul_snd := comul_right_rMatrix

omit [Group G] in
/-- The coordinate of the basis vector `δ_c d` at `p` is `1` if `p = (c, d)` and `0` if not. -/
theorem coord_single (p : G × G) (c d : G) :
    (basis k G).coord p (single k c d) = if (c, d) = p then 1 else 0 := by
  rw [single, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- Every basis vector `δ_a b` is a contraction of the first leg of the monodromy `R₂₁ R`:
against the coordinate at `(a b a⁻¹, a)`. -/
theorem lid_rTensor_coord_comm_rMatrix_mul_rMatrix (a b : G) :
    TensorProduct.lid k (GroupDouble k G)
        (((basis k G).coord (a * b * a⁻¹, a)).rTensor (GroupDouble k G)
          (TensorProduct.comm k _ _ (rMatrix k G) * rMatrix k G)) = single k a b := by
  rw [comm_rMatrix_mul_rMatrix]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, coord_single]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · rw [if_pos rfl, one_smul]
  · intro h _ hh
    rw [if_neg, zero_smul]
    intro heq
    apply hh
    have h1 : a * h * a⁻¹ = a * b * a⁻¹ := congrArg Prod.fst heq
    exact mul_left_cancel (mul_right_cancel h1)
  · simp
  · intro g _ hg
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [if_neg, zero_smul]
    intro heq
    exact hg (congrArg Prod.snd heq)
  · simp

/-! ### Group elements -/

/-- The counit of a group element of `D(G)` is `1`. -/
theorem counit_ofGroup (g : G) : Coalgebra.counit (R := k) (ofGroup k g) = 1 := by
  change counitLinearMap k G (ofGroup k g) = 1
  simp [ofGroup]

/-- The group elements of `D(G)` are group-like elements. -/
theorem isGroupLikeElem_ofGroup (g : G) : IsGroupLikeElem k (ofGroup k g) :=
  ⟨counit_ofGroup g, comul_ofGroup g⟩

/-- A group element acts on a basis vector by conjugation of both indices:
`g ▷ δ_a b = δ_{g a g⁻¹} (g b g⁻¹)`. -/
theorem adjoint_ofGroup_single (g a b : G) :
    Hopf.adjoint k (ofGroup k g) (single k a b) = single k (g * a * g⁻¹) (g * b * g⁻¹) := by
  rw [Hopf.adjoint_of_isGroupLikeElem (isGroupLikeElem_ofGroup g), antipode_ofGroup,
    ofGroup_mul_single, single_mul_ofGroup]

/-! ### The braided comultiplication -/

variable (k G) in
/-- The braided comultiplication of `D(G)`:
`∇(δ_a b) = ∑_c δ_{a c⁻¹} (c b c⁻¹) ⊗ δ_c b`. -/
noncomputable def braidedComul : GroupDouble k G →ₗ[k] GroupDouble k G ⊗[k] GroupDouble k G :=
  (basis k G).constr k fun p =>
    ∑ c : G, single k (p.1 * c⁻¹) (c * p.2 * c⁻¹) ⊗ₜ single k c p.2

/-- The braided comultiplication on the basis vector `δ_a b`. -/
@[simp]
theorem braidedComul_single (a b : G) :
    braidedComul k G (single k a b) =
      ∑ c : G, single k (a * c⁻¹) (c * b * c⁻¹) ⊗ₜ single k c b :=
  (basis k G).constr_basis k _ (a, b)

/-- The braided comultiplication of `D(G)` is coassociative. -/
theorem braidedComul_coassoc :
    (TensorProduct.assoc k (GroupDouble k G) (GroupDouble k G) (GroupDouble k G)).toLinearMap ∘ₗ
      (braidedComul k G).rTensor (GroupDouble k G) ∘ₗ braidedComul k G =
        (braidedComul k G).lTensor (GroupDouble k G) ∘ₗ braidedComul k G := by
  refine linearMap_ext fun a b => ?_
  simp only [LinearMap.comp_apply, braidedComul_single, map_sum, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, sum_tmul, tmul_sum, LinearEquiv.coe_coe, assoc_tmul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight d) _ _ fun c => ?_
  simp [mul_assoc]

/-- The sum over the R-matrix `R = ∑_g δ_g 1 ⊗ g` that defines the braided comultiplication of
a quasitriangular Hopf algebra, `∑ (R'' ▷ x₂) ⊗ R' x₁`, at the basis vector `x = δ_a b`. -/
theorem sum_adjoint_tmul_mul_single (a b : G) :
    ∑ g : G, ∑ c : G, Hopf.adjoint k (ofGroup k g) (single k (c⁻¹ * a) b) ⊗ₜ[k]
        (single k g 1 * single k c b) = braidedComul k G (single k a b) := by
  rw [braidedComul_single, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · rw [adjoint_ofGroup_single, single_mul_single, if_pos (by group), one_mul]
    congr 2
    group
  · intro g _ hg
    rw [single_mul_single, if_neg (by simpa using hg), tmul_zero]
  · simp

/-- When two elements `s`, `t` of the group do not commute, the braided comultiplication of
`D(G)` is not its comultiplication: they differ at `δ_1 t`. -/
theorem braidedComul_single_ne_comul_single [Nontrivial k] {s t : G} (hst : s * t ≠ t * s) :
    braidedComul k G (single k 1 t) ≠ Coalgebra.comul (R := k) (single k 1 t) := by
  intro h
  have h2 := congrArg ((TensorProduct.lid k k).toLinearMap ∘ₗ
    TensorProduct.map ((basis k G).coord (s⁻¹, s * t * s⁻¹)) ((basis k G).coord (s, t))) h
  simp only [braidedComul_single, comul_single, LinearMap.comp_apply, map_sum,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, coord_single,
    smul_eq_mul, Prod.mk.injEq] at h2
  have hne : ¬t = s * t * s⁻¹ := fun h3 => hst (by
    have := congrArg (· * s) h3
    simpa [mul_assoc] using this.symm)
  rw [Finset.sum_eq_single s (fun c _ hc => by simp [hc]) (by simp)] at h2
  simp [hne] at h2

/-! ### The braided antipode -/

variable (k G) in
/-- The braided antipode of `D(G)`: `S̲(δ_a b) = δ_{a b⁻¹ a⁻¹ b a⁻¹} (a b⁻¹ a⁻¹)`. -/
noncomputable def braidedAntipode : GroupDouble k G →ₗ[k] GroupDouble k G :=
  (basis k G).constr k fun p =>
    single k (p.1 * p.2⁻¹ * p.1⁻¹ * p.2 * p.1⁻¹) (p.1 * p.2⁻¹ * p.1⁻¹)

/-- The braided antipode on the basis vector `δ_a b`. -/
@[simp]
theorem braidedAntipode_single (a b : G) :
    braidedAntipode k G (single k a b) =
      single k (a * b⁻¹ * a⁻¹ * b * a⁻¹) (a * b⁻¹ * a⁻¹) :=
  (basis k G).constr_basis k _ (a, b)

/-- The counit of the basis vector `δ_a b` is `1` if `a = 1` and `0` if not. -/
theorem counit_single (a b : G) :
    Coalgebra.counit (R := k) (single k a b) = if a = 1 then 1 else 0 :=
  counitLinearMap_single a b

/-- The braided antipode is a left inverse of the identity for the convolution of the product
of `D(G)` with the braided comultiplication: `∑ S̲(x₁) x₂ = ε(x) 1`. -/
theorem mul'_rTensor_braidedAntipode_braidedComul (x : GroupDouble k G) :
    LinearMap.mul' k (GroupDouble k G)
        ((braidedAntipode k G).rTensor (GroupDouble k G) (braidedComul k G x)) =
      algebraMap k (GroupDouble k G) (Coalgebra.counit x) := by
  have key : LinearMap.mul' k (GroupDouble k G) ∘ₗ
      (braidedAntipode k G).rTensor (GroupDouble k G) ∘ₗ braidedComul k G =
        Algebra.linearMap k (GroupDouble k G) ∘ₗ Coalgebra.counit := by
    refine linearMap_ext fun a b => ?_
    simp only [LinearMap.comp_apply, braidedComul_single, map_sum, LinearMap.rTensor_tmul,
      braidedAntipode_single, LinearMap.mul'_apply, single_mul_single, counit_single,
      Algebra.linearMap_apply]
    have hc : ∀ c : G, (a * c⁻¹ * (c * b * c⁻¹)⁻¹ * (a * c⁻¹)⁻¹ * (c * b * c⁻¹) * (a * c⁻¹)⁻¹ =
        a * c⁻¹ * (c * b * c⁻¹)⁻¹ * (a * c⁻¹)⁻¹ * c *
          (a * c⁻¹ * (c * b * c⁻¹)⁻¹ * (a * c⁻¹)⁻¹)⁻¹) ↔ a = 1 := by
      intro c
      rw [← mul_inv_eq_one]
      have e : a * c⁻¹ * (c * b * c⁻¹)⁻¹ * (a * c⁻¹)⁻¹ * (c * b * c⁻¹) * (a * c⁻¹)⁻¹ *
          (a * c⁻¹ * (c * b * c⁻¹)⁻¹ * (a * c⁻¹)⁻¹ * c *
            (a * c⁻¹ * (c * b * c⁻¹)⁻¹ * (a * c⁻¹)⁻¹)⁻¹)⁻¹ =
          (a * c⁻¹ * (c * b * c⁻¹)⁻¹ * (a * c⁻¹)⁻¹ * c) * a⁻¹ *
            (a * c⁻¹ * (c * b * c⁻¹)⁻¹ * (a * c⁻¹)⁻¹ * c)⁻¹ := by group
      rw [e, conj_eq_one_iff, inv_eq_one]
    simp only [hc]
    by_cases ha : a = 1
    · subst ha
      simp only [if_true, map_one]
      rw [one_eq_sum]
      refine Fintype.sum_equiv ((Equiv.mulLeft b⁻¹).trans (Equiv.mulRight b)) _ _ fun c => ?_
      simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
      congr 1 <;> group
    · simp [ha]
  exact congrArg (fun f => f x) key

/-- The braided antipode is a right inverse of the identity for the convolution of the product
of `D(G)` with the braided comultiplication: `∑ x₁ S̲(x₂) = ε(x) 1`. -/
theorem mul'_lTensor_braidedAntipode_braidedComul (x : GroupDouble k G) :
    LinearMap.mul' k (GroupDouble k G)
        ((braidedAntipode k G).lTensor (GroupDouble k G) (braidedComul k G x)) =
      algebraMap k (GroupDouble k G) (Coalgebra.counit x) := by
  have key : LinearMap.mul' k (GroupDouble k G) ∘ₗ
      (braidedAntipode k G).lTensor (GroupDouble k G) ∘ₗ braidedComul k G =
        Algebra.linearMap k (GroupDouble k G) ∘ₗ Coalgebra.counit := by
    refine linearMap_ext fun a b => ?_
    simp only [LinearMap.comp_apply, braidedComul_single, map_sum, LinearMap.lTensor_tmul,
      braidedAntipode_single, LinearMap.mul'_apply, single_mul_single, counit_single,
      Algebra.linearMap_apply]
    have hc : ∀ c : G, (a * c⁻¹ = c * b * c⁻¹ * (c * b⁻¹ * c⁻¹ * b * c⁻¹) * (c * b * c⁻¹)⁻¹) ↔
        a = 1 := by
      intro c
      have e : c * b * c⁻¹ * (c * b⁻¹ * c⁻¹ * b * c⁻¹) * (c * b * c⁻¹)⁻¹ = c⁻¹ := by group
      rw [e, mul_eq_right]
    simp only [hc]
    by_cases ha : a = 1
    · subst ha
      simp only [if_true, map_one]
      rw [one_eq_sum]
      refine Fintype.sum_equiv (Equiv.inv G) _ _ fun c => ?_
      simp only [Equiv.inv_apply, one_mul]
      congr 1
      group
    · simp [ha]
  exact congrArg (fun f => f x) key

/-- The Drinfeld element of the R-matrix of `D(G)` is the ribbon element `∑_g δ_g g⁻¹`. -/
theorem drinfeldElement_rMatrix : Hopf.drinfeldElement k (rMatrix k G) = ribbonElement k G := by
  rw [Hopf.drinfeldElement_eq, rMatrix, map_sum]
  simp only [Hopf.drinfeldMap_tmul, antipode_ofGroup, ofGroup_mul_single, ribbonElement]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1 <;> group

/-- The inverse of the ribbon element of `D(G)` is `∑_g δ_g g`. -/
theorem inverse_ribbonElement : Ring.inverse (ribbonElement k G) = ribbonElementInv k G := by
  rw [← mul_one (Ring.inverse (ribbonElement k G)), ← ribbonElement_mul_ribbonElementInv,
    ← mul_assoc, Ring.inverse_mul_cancel _ isUnit_ribbonElement, one_mul]

/-- The sum over the R-matrix `R = ∑_g δ_g 1 ⊗ g` that defines the braided antipode of a
quasitriangular Hopf algebra, `u⁻¹ ∑ S(R'') S(x) R'`, at the basis vector `x = δ_a b`. -/
theorem ribbonElementInv_mul_sum_antipode (a b : G) :
    ribbonElementInv k G * ∑ g : G, HopfAlgebra.antipode k (ofGroup k g) *
        HopfAlgebra.antipode k (single k a b) * single k g 1 =
      braidedAntipode k G (single k a b) := by
  rw [Finset.sum_eq_single a⁻¹]
  · rw [antipode_ofGroup, antipode_single, ofGroup_mul_single, single_mul_single,
      if_pos (by group), ribbonElementInv_mul_single, braidedAntipode_single]
    congr 1 <;> group
  · intro g _ hg
    rw [antipode_ofGroup, antipode_single, ofGroup_mul_single, single_mul_single, if_neg]
    intro h
    apply hg
    have e : g⁻¹ * (b⁻¹ * a⁻¹ * b) * g⁻¹⁻¹ * (g⁻¹ * b⁻¹ * g * (g⁻¹ * b⁻¹)⁻¹)⁻¹ =
        g⁻¹ * b⁻¹ * (a⁻¹ * g⁻¹) * (g⁻¹ * b⁻¹)⁻¹ := by group
    rw [← mul_inv_eq_one, e, conj_eq_one_iff] at h
    have := congrArg (fun z => z * g) h
    simpa using this.symm
  · simp

/-- When two elements `s`, `t` of the group do not commute, the braided antipode of `D(G)` is
not its antipode: they differ at `δ_s t`. -/
theorem braidedAntipode_single_ne_antipode_single [Nontrivial k] {s t : G}
    (hst : s * t ≠ t * s) :
    braidedAntipode k G (single k s t) ≠ HopfAlgebra.antipode k (single k s t) := by
  rw [braidedAntipode_single, antipode_single]
  intro h
  have h2 := congrArg Prod.snd ((basis k G).injective h)
  apply hst
  have h3 : s * t⁻¹ * s⁻¹ = t⁻¹ := h2
  have h4 : t * s = s * t := by
    have := congrArg (fun z => t * z * s * t) h3
    simpa [mul_assoc] using this
  exact h4.symm

end HopfAlgebra.GroupDouble
