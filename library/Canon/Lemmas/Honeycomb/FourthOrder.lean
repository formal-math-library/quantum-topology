import Canon.Honeycomb.EffectiveModel
import Canon.Lemmas.Honeycomb.LowOrders
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic

/-!
# The fourth order of the perturbation theory of the honeycomb model

The fourth-order term `Υ† V G₀′ V G₀′ V G₀′ V Υ` of the perturbation theory of the honeycomb
model about its `z`-links is a constant plus the effective Hamiltonian
`-(J_x² J_y² / (16 |J_z|³)) ∑_p Q_p`, on a periodic lattice with `L ≥ 3`.

The perturbation `V` is a sum of link operators, so the term is a sum over four-tuples of links.
A four-tuple contributes only if it excites no `z`-link, and then its four links are equal in
pairs, which gives a multiple of the identity, or they are the four links around a hexagon. The
four-tuples of the links around one hexagon add up to the middle term of the sum of its four link
operators, which is computed from their commutation relations.
-/

namespace Honeycomb

open Quantum

/-! ## Sums over four-tuples -/

/-- The four-tuples in a type, as functions on `Fin 4`, are the four-fold products. -/
def finFourEquiv (α : Type*) : (Fin 4 → α) ≃ α × α × α × α where
  toFun t := (t 0, t 1, t 2, t 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv t := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

/-- A sum over four-tuples is a four-fold sum. -/
theorem sum_fin_four {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → α → M) :
    ∑ t : Fin 4 → α, f (t 0) (t 1) (t 2) (t 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  rw [Fintype.sum_equiv (finFourEquiv α) (fun t => f (t 0) (t 1) (t 2) (t 3))
    (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2) (fun t => rfl)]
  simp only [Fintype.sum_prod_type]

/-- A product of four equal sums with a fixed factor between them, as a sum over four-tuples. -/
theorem sum_mul_four {R ι : Type*} [Semiring R] [Fintype ι] (x : ι → R) (g : R) :
    (∑ i, x i) * g * (∑ i, x i) * g * (∑ i, x i) * g * (∑ i, x i) =
      ∑ t : Fin 4 → ι, x (t 0) * g * x (t 1) * g * x (t 2) * g * x (t 3) := by
  rw [sum_fin_four (fun a b c d => x a * g * x b * g * x c * g * x d)]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- A product of four equal sums with a fixed factor in the middle, as a sum over four-tuples. -/
theorem sum_mul_four' {R ι : Type*} [Semiring R] [Fintype ι] (x : ι → R) (g : R) :
    (∑ i, x i) * (∑ i, x i) * g * (∑ i, x i) * (∑ i, x i) =
      ∑ t : Fin 4 → ι, x (t 0) * x (t 1) * g * x (t 2) * x (t 3) := by
  rw [sum_fin_four (fun a b c d => x a * x b * g * x c * x d)]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- The scalars of a product of four multiples with a fixed factor between them. -/
theorem smul_mul_four {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]
    (c₀ c₁ c₂ c₃ : ℂ) (a₀ a₁ a₂ a₃ g : R) :
    (c₀ • a₀) * g * (c₁ • a₁) * g * (c₂ • a₂) * g * (c₃ • a₃) =
      (c₀ * c₁ * c₂ * c₃) • (a₀ * g * a₁ * g * a₂ * g * a₃) := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- The scalars of a product of four multiples with a fixed factor in the middle. -/
theorem smul_mul_four' {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]
    (c₀ c₁ c₂ c₃ : ℂ) (a₀ a₁ a₂ a₃ g : R) :
    (c₀ • a₀) * (c₁ • a₁) * g * (c₂ • a₂) * (c₃ • a₃) =
      (c₀ * c₁ * c₂ * c₃) • (a₀ * a₁ * g * a₂ * a₃) := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-! ## Four operators around a hexagon -/

section HexAlgebra

variable {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]

/-- The square of the sum of the four link operators around a hexagon: the two pairs of links
that meet at a spin anticommute, and their products cancel. -/
theorem hex_sq (a b c d : R) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1)
    (hba : b * a = -(a * b)) (hdc : d * c = -(c * d)) (hca : c * a = a * c) (hda : d * a = a * d)
    (hcb : c * b = b * c) (hdb : d * b = b * d) (α β : ℂ) :
    (α • a + β • b + β • c + α • d) * (α • a + β • b + β • c + α • d) =
      (2 * (α ^ 2 + β ^ 2)) • (1 : R) + (2 * α ^ 2) • (a * d) + (2 * β ^ 2) • (b * c) +
        (2 * α * β) • (a * c) + (2 * α * β) • (b * d) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha, hb, hc, hd, hba, hdc, hca, hda,
    hcb, hdb, smul_neg]
  module

/-- The product of two combinations of the products of two commuting link operators around a
hexagon. -/
theorem hex_mul (a b c d : R) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1)
    (hba : b * a = -(a * b)) (hdc : d * c = -(c * d)) (hca : c * a = a * c) (hda : d * a = a * d)
    (hcb : c * b = b * c) (hdb : d * b = b * d) (s p q r x y w : ℂ) :
    (s • (1 : R) + p • (a * d) + q • (b * c) + r • (a * c) + r • (b * d)) *
        (x • (a * d) + y • (b * c) + w • (a * c) + w • (b * d)) =
      (p * x + q * y + 2 * r * w) • (1 : R) + (2 * r * w - p * y - q * x) • (a * b * c * d) +
        (s * x) • (a * d) + (s * y) • (b * c) + (s * w) • (a * c) + (s * w) • (b * d) +
        (p * w - q * w - r * x + r * y) • (a * b) +
        (-(p * w) + q * w + r * x - r * y) • (c * d) := by
  have ha' : ∀ t : R, a * (a * t) = t := fun t => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ t : R, b * (b * t) = t := fun t => by rw [← mul_assoc, hb, one_mul]
  have hba' : ∀ t : R, b * (a * t) = -(a * (b * t)) := fun t => by
    rw [← mul_assoc, hba, neg_mul, mul_assoc]
  have hca' : ∀ t : R, c * (a * t) = a * (c * t) := fun t => by rw [← mul_assoc, hca, mul_assoc]
  have hda' : ∀ t : R, d * (a * t) = a * (d * t) := fun t => by rw [← mul_assoc, hda, mul_assoc]
  have hcb' : ∀ t : R, c * (b * t) = b * (c * t) := fun t => by rw [← mul_assoc, hcb, mul_assoc]
  have hdb' : ∀ t : R, d * (b * t) = b * (d * t) := fun t => by rw [← mul_assoc, hdb, mul_assoc]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc, ha, hb, hc, hd,
    hba, hdc, ha', hb', hba', hca', hda', hcb', hdb', smul_neg, mul_neg, neg_neg, mul_one]
  module

/-- The middle term of the sum of the four link operators around a hexagon, between ground states:
a constant and a multiple of the matrix of the product of the four operators. Here `U` embeds the
ground states, `U'` projects back, and `G` is the Green function, with the value `g₂` after two
links that excite two `z`-links and `g₄` after two links that excite four. -/
theorem hex_core {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (a b c d G : E →L[ℂ] E) (U : F →L[ℂ] E) (U' : E →L[ℂ] F) (Q : F →L[ℂ] F)
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1)
    (hba : b * a = -(a * b)) (hdc : d * c = -(c * d)) (hca : c * a = a * c) (hda : d * a = a * d)
    (hcb : c * b = b * c) (hdb : d * b = b * d) (g₂ g₄ : ℂ)
    (hG : ∀ v, G (U v) = 0)
    (hGad : ∀ v, G (a (d (U v))) = g₄ • a (d (U v)))
    (hGbc : ∀ v, G (b (c (U v))) = g₄ • b (c (U v)))
    (hGac : ∀ v, G (a (c (U v))) = g₂ • a (c (U v)))
    (hGbd : ∀ v, G (b (d (U v))) = g₂ • b (d (U v)))
    (hU : ∀ v, U' (U v) = v)
    (hUad : ∀ v, U' (a (d (U v))) = 0) (hUbc : ∀ v, U' (b (c (U v))) = 0)
    (hUac : ∀ v, U' (a (c (U v))) = 0) (hUbd : ∀ v, U' (b (d (U v))) = 0)
    (hUab : ∀ v, U' (a (b (U v))) = 0) (hUcd : ∀ v, U' (c (d (U v))) = 0)
    (hQ : ∀ v, U' (a (b (c (d (U v))))) = Q v) (α β : ℂ) :
    U'.comp (((α • a + β • b + β • c + α • d) * (α • a + β • b + β • c + α • d) * G *
        (α • a + β • b + β • c + α • d) * (α • a + β • b + β • c + α • d)).comp U) =
      (4 * α ^ 4 * g₄ + 4 * β ^ 4 * g₄ + 8 * α ^ 2 * β ^ 2 * g₂) • (1 : F →L[ℂ] F) +
        (8 * α ^ 2 * β ^ 2 * (g₂ - g₄)) • Q := by
  have hsq := hex_sq a b c d ha hb hc hd hba hdc hca hda hcb hdb α β
  have hmul := hex_mul a b c d ha hb hc hd hba hdc hca hda hcb hdb (2 * (α ^ 2 + β ^ 2))
    (2 * α ^ 2) (2 * β ^ 2) (2 * α * β) (2 * α ^ 2 * g₄) (2 * β ^ 2 * g₄) (2 * α * β * g₂)
  rw [← hsq] at hmul
  refine ContinuousLinearMap.ext fun v => ?_
  have e1 : G (((α • a + β • b + β • c + α • d) * (α • a + β • b + β • c + α • d)) (U v)) =
      ((2 * α ^ 2 * g₄) • (a * d) + (2 * β ^ 2 * g₄) • (b * c) + (2 * α * β * g₂) • (a * c) +
        (2 * α * β * g₂) • (b * d)) (U v) := by
    rw [hsq]
    simp only [_root_.add_apply, smul_apply,
      mul_apply_eq_comp, one_apply_eq_self, map_add, map_smul, hG, hGad,
      hGbc, hGac, hGbd, smul_zero, zero_add, smul_smul]
  have e2 : (U'.comp (((α • a + β • b + β • c + α • d) * (α • a + β • b + β • c + α • d) * G *
      (α • a + β • b + β • c + α • d) * (α • a + β • b + β • c + α • d)).comp U)) v =
      U' ((((α • a + β • b + β • c + α • d) * (α • a + β • b + β • c + α • d)) *
        ((2 * α ^ 2 * g₄) • (a * d) + (2 * β ^ 2 * g₄) • (b * c) + (2 * α * β * g₂) • (a * c) +
          (2 * α * β * g₂) • (b * d))) (U v)) := by
    rw [mul_apply_eq_comp _ ((2 * α ^ 2 * g₄) • (a * d) + (2 * β ^ 2 * g₄) • (b * c) +
      (2 * α * β * g₂) • (a * c) + (2 * α * β * g₂) • (b * d)), ← e1]
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, mul_assoc]
  rw [e2, hmul]
  simp only [_root_.add_apply, smul_apply,
    mul_apply_eq_comp, one_apply_eq_self, map_add, map_smul, hU, hUad,
    hUbc, hUac, hUbd, hUab, hUcd, hQ, smul_zero, add_zero]
  congr 2 <;> ring

end HexAlgebra

variable (L : ℕ) [NeZero L]

/-! ## The fourth-order term as a sum over four-tuples of links -/

/-- The matrix on the ground states of a product of four link operators with the Green function
in the middle. -/
noncomputable def midTerm (Jz : ℝ) (t : Fin 4 → Bool × (ZMod L × ZMod (2 * L))) :
    EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) :=
  (ContinuousLinearMap.adjoint (embedding L Jz)).comp
    ((linkOp L (t 0) * linkOp L (t 1) * excitedGreen L Jz (groundEnergy L Jz) *
      linkOp L (t 2) * linkOp L (t 3)).comp (embedding L Jz))

/-- With three Green functions between four link operators, the outer two have the value
`-1 / (4 |J_z|)` between ground states. -/
theorem adjoint_comp_linkOp_green_eq (Jz : ℝ) (ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Bool × (ZMod L × ZMod (2 * L))) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((linkOp L ℓ₀ * excitedGreen L Jz (groundEnergy L Jz) *
          linkOp L ℓ₁ * excitedGreen L Jz (groundEnergy L Jz) *
          linkOp L ℓ₂ * excitedGreen L Jz (groundEnergy L Jz) *
          linkOp L ℓ₃).comp (embedding L Jz)) =
      ((((4 * |Jz|)⁻¹) ^ 2 : ℝ) : ℂ) •
        (ContinuousLinearMap.adjoint (embedding L Jz)).comp
          ((linkOp L ℓ₀ * linkOp L ℓ₁ * excitedGreen L Jz (groundEnergy L Jz) *
            linkOp L ℓ₂ * linkOp L ℓ₃).comp (embedding L Jz)) := by
  rw [adjoint_comp_linkOp_green, adjoint_comp_linkOp_green_mid, smul_smul]
  by_cases hcl : linkDefect L ℓ₀ + (linkDefect L ℓ₁ + (linkDefect L ℓ₂ + linkDefect L ℓ₃)) = 0
  · have h1 : linkDefect L ℓ₁ + (linkDefect L ℓ₂ + linkDefect L ℓ₃) = linkDefect L ℓ₀ := by
      rw [← sub_eq_zero, ZModModule.sub_eq_add, add_comm]
      exact hcl
    rw [h1, greenCoeff_linkDefect, greenCoeff_linkDefect]
    congr 1
    push_cast
    ring
  · rw [adjoint_comp_linkOp_eq_zero L Jz ℓ₀ ℓ₁ ℓ₂ ℓ₃ hcl, smul_zero, smul_zero]

variable {L} in
/-- The fourth-order term of a sum of multiples of link operators, as a sum over four-tuples. -/
theorem adjoint_comp_fourthOrder_sum {ι : Type*} [Fintype ι] (Jz : ℝ)
    (ℓ : ι → Bool × (ZMod L × ZMod (2 * L))) (k : ι → ℂ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        (((∑ i, k i • linkOp L (ℓ i)) * excitedGreen L Jz (groundEnergy L Jz) *
          (∑ i, k i • linkOp L (ℓ i)) * excitedGreen L Jz (groundEnergy L Jz) *
          (∑ i, k i • linkOp L (ℓ i)) * excitedGreen L Jz (groundEnergy L Jz) *
          (∑ i, k i • linkOp L (ℓ i))).comp (embedding L Jz)) =
      ((((4 * |Jz|)⁻¹) ^ 2 : ℝ) : ℂ) •
        ∑ t : Fin 4 → ι, (k (t 0) * k (t 1) * k (t 2) * k (t 3)) • midTerm L Jz (ℓ ∘ t) := by
  rw [sum_mul_four (fun i => k i • linkOp L (ℓ i)) (excitedGreen L Jz (groundEnergy L Jz))]
  simp only [smul_mul_four (R := EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)),
    ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, adjoint_comp_linkOp_green_eq,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_comm]
  rfl

variable {L} in
/-- The middle term of a sum of multiples of link operators, as a sum over four-tuples. -/
theorem adjoint_comp_midOrder_sum {ι : Type*} [Fintype ι] (Jz : ℝ)
    (ℓ : ι → Bool × (ZMod L × ZMod (2 * L))) (k : ι → ℂ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        (((∑ i, k i • linkOp L (ℓ i)) * (∑ i, k i • linkOp L (ℓ i)) *
          excitedGreen L Jz (groundEnergy L Jz) *
          (∑ i, k i • linkOp L (ℓ i)) * (∑ i, k i • linkOp L (ℓ i))).comp (embedding L Jz)) =
      ∑ t : Fin 4 → ι, (k (t 0) * k (t 1) * k (t 2) * k (t 3)) • midTerm L Jz (ℓ ∘ t) := by
  rw [sum_mul_four' (fun i => k i • linkOp L (ℓ i)) (excitedGreen L Jz (groundEnergy L Jz))]
  simp only [smul_mul_four' (R := EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)),
    ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  rfl

/-! ## The four links around a hexagon -/

/-- The `z`-link `u + n₁` is not `u`. -/
theorem add_one_one_ne (u : ZMod L × ZMod (2 * L)) : u + (1, 1) ≠ u := by
  have : Fact (1 < 2 * L) := ⟨by have := NeZero.pos L; omega⟩
  intro h
  have h1 := congrArg Prod.snd h
  simp at h1

/-- The `z`-link `u + n₂` is not `u`. -/
theorem add_zero_one_ne (u : ZMod L × ZMod (2 * L)) : u + (0, 1) ≠ u := by
  have : Fact (1 < 2 * L) := ⟨by have := NeZero.pos L; omega⟩
  intro h
  have h1 := congrArg Prod.snd h
  simp at h1

omit [NeZero L] in
/-- The `z`-links `u + n₁` and `u + n₂` are different, for `L ≥ 2`. -/
theorem add_one_one_ne_add_zero_one (hL : 2 ≤ L) (u : ZMod L × ZMod (2 * L)) :
    u + (1, 1) ≠ u + (0, 1) := by
  have : Fact (1 < L) := ⟨hL⟩
  intro h
  have h1 := congrArg Prod.fst h
  simp at h1

omit [NeZero L] in
/-- The `z`-link `u + n₁ + n₂` is not `u`, for `L ≥ 2`. -/
theorem add_add_ne (hL : 2 ≤ L) (u : ZMod L × ZMod (2 * L)) : u + (1, 1) + (0, 1) ≠ u := by
  have : Fact (1 < L) := ⟨hL⟩
  intro h
  have h1 := congrArg Prod.fst h
  simp at h1

/-- The product of the four link operators around a hexagon acts on the ground states as the
hexagon operator of the effective spins. -/
theorem adjoint_comp_hexagon_links (hL : 2 ≤ L) (Jz : ℝ) (u : ZMod L × ZMod (2 * L)) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((linkOp L (true, u) * linkOp L (false, u) * linkOp L (false, u + (1, 1)) *
          linkOp L (true, u + (0, 1))).comp (embedding L Jz)) = hexagonOp L (u + (0, 1)) := by
  have hp1 : u + (0, 1) + (1, 0) = u + (1, 1) := by
    ext <;> simp [add_assoc]
  have hp2 : u + (0, 1) + (1, 1) = u + (1, 1) + (0, 1) := add_right_comm _ _ _
  have hp3 : u + (0, 1) - (0, 1) = u := add_sub_cancel_right _ _
  refine ext_single fun m => ?_
  unfold hexagonOp
  rw [hp1, hp2, hp3]
  simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, embedding_single, linkOp_eq,
    smul_apply, pauliString_single, smul_single, pauliY_single, pauliZ_single]
  have hflip : doubled L Jz m + linkFlip L (true, u + (0, 1)) + linkFlip L (false, u + (1, 1)) +
      linkFlip L (false, u) + linkFlip L (true, u) =
      doubled L Jz (m + Pi.single (u + (1, 1)) 1 + Pi.single (u + (0, 1)) 1) := by
    have key : ∀ D d w c b x a : ZMod 2,
        D + (d + w) + (c + w) + (x + b) + (x + a) = D + a + c + b + d := by decide
    rw [← doubled_flip, ← doubled_flip]
    funext s
    simp only [linkFlip, linkStep, if_true, Bool.false_eq_true, if_false, hp2, Pi.add_apply]
    exact key _ _ _ _ _ _ _
  rw [hflip, adjoint_embedding_single_doubled]
  congr 1
  have h01 : u ≠ u + (1, 1) := (add_one_one_ne L u).symm
  have h02 : u ≠ u + (0, 1) := (add_zero_one_ne L u).symm
  have h12 : u + (1, 1) ≠ u + (0, 1) := add_one_one_ne_add_zero_one L hL u
  have h13 : u + (1, 1) + (0, 1) ≠ u + (1, 1) := add_zero_one_ne L _
  have h23 : u + (0, 1) + (1, 1) ≠ u + (0, 1) := add_one_one_ne L _
  have h2' : u + (0, 1) ≠ u + (1, 1) + (0, 1) := fun h => h01 (add_right_cancel h)
  have hm : (m + (Pi.single (u + (1, 1)) 1 : ZMod L × ZMod (2 * L) → ZMod 2)) (u + (0, 1)) =
      m (u + (0, 1)) := by
    rw [Pi.add_apply, Pi.single_eq_of_ne h12.symm, add_zero]
  simp only [linkSigns, if_true, Bool.false_eq_true, if_false, zero_dotProduct, bitSign_zero,
    dotProduct_add, linkFlip_dotProduct, linkStep, hm, linkFlip_apply_one,
    linkFlip_apply_zero, h01, h02, h12, h2', hp2, add_zero]
  have d1 : ∀ j, doubled L Jz m (j, 1) = if 0 < Jz then m j else m j + 1 := fun j => by
    simp [doubled]
  have d0 : ∀ j, doubled L Jz m (j, 0) = m j := fun j => by simp [doubled]
  rw [d1, d1, d0, d0]
  rcases bit_eq_zero_or_one (m u) with h0 | h0 <;>
    rcases bit_eq_zero_or_one (m (u + (1, 1))) with h1 | h1 <;>
    rcases bit_eq_zero_or_one (m (u + (0, 1))) with h2 | h2 <;>
    rcases bit_eq_zero_or_one (m (u + (1, 1) + (0, 1))) with h3 | h3 <;>
    by_cases hJz : 0 < Jz <;>
    simp [h0, h1, h2, h3, hJz, bitSign, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- The four links around the hexagon above the `z`-link `u`: the `x`-link and the `y`-link from
the upper end of `u`, the `y`-link from the upper end of `u + n₁` and the `x`-link from the upper
end of `u + n₂`. -/
def hexLink (u : ZMod L × ZMod (2 * L)) : Fin 4 → Bool × (ZMod L × ZMod (2 * L)) :=
  ![(true, u), (false, u), (false, u + (1, 1)), (true, u + (0, 1))]

/-- The middle term of the four link operators of the perturbation around a hexagon: a constant
and a multiple of the hexagon operator of the effective spins. -/
theorem adjoint_comp_midOrder_hexagon (hL : 2 ≤ L) (Jx Jy Jz : ℝ) (u : ZMod L × ZMod (2 * L)) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        (((∑ i, linkCoeff L Jx Jy (hexLink L u i) • linkOp L (hexLink L u i)) *
          (∑ i, linkCoeff L Jx Jy (hexLink L u i) • linkOp L (hexLink L u i)) *
          excitedGreen L Jz (groundEnergy L Jz) *
          (∑ i, linkCoeff L Jx Jy (hexLink L u i) • linkOp L (hexLink L u i)) *
          (∑ i, linkCoeff L Jx Jy (hexLink L u i) • linkOp L (hexLink L u i))).comp
            (embedding L Jz)) =
      ((-((4 * Jx ^ 4 + 4 * Jy ^ 4) * (8 * |Jz|)⁻¹ + 8 * Jx ^ 2 * Jy ^ 2 * (4 * |Jz|)⁻¹) : ℝ) :
          ℂ) • (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
            EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) +
        ((8 * Jx ^ 2 * Jy ^ 2 * ((8 * |Jz|)⁻¹ - (4 * |Jz|)⁻¹) : ℝ) : ℂ) •
          hexagonOp L (u + (0, 1)) := by
  have hV : (∑ i, linkCoeff L Jx Jy (hexLink L u i) • linkOp L (hexLink L u i)) =
      (-(Jx : ℂ)) • linkOp L (true, u) + (-(Jy : ℂ)) • linkOp L (false, u) +
        (-(Jy : ℂ)) • linkOp L (false, u + (1, 1)) + (-(Jx : ℂ)) • linkOp L (true, u + (0, 1)) := by
    rw [Fin.sum_univ_four]
    simp [hexLink, linkCoeff]
  rw [hV]
  have hp2 : u + (0, 1) + (1, 1) = u + (1, 1) + (0, 1) := add_right_comm _ _ _
  have h01 : u ≠ u + (1, 1) := (add_one_one_ne L u).symm
  have h02 : u ≠ u + (0, 1) := (add_zero_one_ne L u).symm
  have h03 : u ≠ u + (1, 1) + (0, 1) := (add_add_ne L hL u).symm
  have h12 : u + (1, 1) ≠ u + (0, 1) := add_one_one_ne_add_zero_one L hL u
  have h13 : u + (1, 1) ≠ u + (1, 1) + (0, 1) := (add_zero_one_ne L _).symm
  have h23 : u + (0, 1) ≠ u + (1, 1) + (0, 1) := fun h => h01 (add_right_cancel h)
  -- the `z`-links excited by pairs of the four links
  have dA : linkDefect L (true, u) = Pi.single u 1 + Pi.single (u + (1, 1)) 1 := by
    simp [linkDefect, linkStep]
  have dB : linkDefect L (false, u) = Pi.single u 1 + Pi.single (u + (0, 1)) 1 := by
    simp [linkDefect, linkStep]
  have dC : linkDefect L (false, u + (1, 1)) =
      Pi.single (u + (1, 1)) 1 + Pi.single (u + (1, 1) + (0, 1)) 1 := by
    simp [linkDefect, linkStep]
  have dD : linkDefect L (true, u + (0, 1)) =
      Pi.single (u + (0, 1)) 1 + Pi.single (u + (1, 1) + (0, 1)) 1 := by
    simp [linkDefect, linkStep, hp2]
  have key1 : ∀ x y z : ZMod 2, x + y + (y + z) = x + z := by decide
  have key2 : ∀ x y z : ZMod 2, x + y + (x + z) = y + z := by decide
  have key3 : ∀ x y z : ZMod 2, x + z + (y + z) = x + y := by decide
  have dAD : linkDefect L (true, u) + linkDefect L (true, u + (0, 1)) =
      Pi.single u 1 + Pi.single (u + (1, 1)) 1 + Pi.single (u + (0, 1)) 1 +
        Pi.single (u + (1, 1) + (0, 1)) 1 := by
    rw [dA, dD]
    abel
  have dBC : linkDefect L (false, u) + linkDefect L (false, u + (1, 1)) =
      Pi.single u 1 + Pi.single (u + (1, 1)) 1 + Pi.single (u + (0, 1)) 1 +
        Pi.single (u + (1, 1) + (0, 1)) 1 := by
    rw [dB, dC]
    abel
  have dAC : linkDefect L (true, u) + linkDefect L (false, u + (1, 1)) =
      Pi.single u 1 + Pi.single (u + (1, 1) + (0, 1)) 1 := by
    rw [dA, dC]
    funext j
    exact key1 _ _ _
  have dBD : linkDefect L (false, u) + linkDefect L (true, u + (0, 1)) =
      Pi.single u 1 + Pi.single (u + (1, 1) + (0, 1)) 1 := by
    rw [dB, dD]
    funext j
    exact key1 _ _ _
  have dAB : linkDefect L (true, u) + linkDefect L (false, u) =
      Pi.single (u + (1, 1)) 1 + Pi.single (u + (0, 1)) 1 := by
    rw [dA, dB]
    funext j
    exact key2 _ _ _
  have dCD : linkDefect L (false, u + (1, 1)) + linkDefect L (true, u + (0, 1)) =
      Pi.single (u + (1, 1)) 1 + Pi.single (u + (0, 1)) 1 := by
    rw [dC, dD]
    funext j
    exact key3 _ _ _
  have w4 : weight L (Pi.single u 1 + Pi.single (u + (1, 1)) 1 + Pi.single (u + (0, 1)) 1 +
      Pi.single (u + (1, 1) + (0, 1)) 1) = 4 := weight_four_single L h01 h02 h03 h12 h13 h23
  have w03 : weight L (Pi.single u 1 + Pi.single (u + (1, 1) + (0, 1)) 1) = 2 :=
    weight_single_add_single L h03
  have w12 : weight L (Pi.single (u + (1, 1)) 1 + Pi.single (u + (0, 1)) 1) = 2 :=
    weight_single_add_single L h12
  -- the algebra of the four link operators
  have hba : linkOp L (false, u) * linkOp L (true, u) =
      -(linkOp L (true, u) * linkOp L (false, u)) := by
    rw [linkOp_mul_comm]
    simp only [linkSigns, linkFlip_dotProduct_linkFlip, linkStep, h12.symm, bitSign_one, if_true,
      Bool.false_eq_true, if_false, zero_dotProduct, add_zero]
    exact neg_one_smul ℂ (linkOp L (true, u) * linkOp L (false, u))
  have hdc : linkOp L (true, u + (0, 1)) * linkOp L (false, u + (1, 1)) =
      -(linkOp L (false, u + (1, 1)) * linkOp L (true, u + (0, 1))) := by
    rw [linkOp_mul_comm]
    simp only [linkSigns, linkFlip_dotProduct_linkFlip, linkStep, h12, hp2, bitSign_one, if_true,
      Bool.false_eq_true, if_false, zero_dotProduct, zero_add]
    exact neg_one_smul ℂ (linkOp L (false, u + (1, 1)) * linkOp L (true, u + (0, 1)))
  have hca : linkOp L (false, u + (1, 1)) * linkOp L (true, u) =
      linkOp L (true, u) * linkOp L (false, u + (1, 1)) := by
    rw [linkOp_mul_comm]
    simp [linkSigns, linkFlip_dotProduct_linkFlip, linkStep, h01.symm, h13.symm]
  have hda : linkOp L (true, u + (0, 1)) * linkOp L (true, u) =
      linkOp L (true, u) * linkOp L (true, u + (0, 1)) := by
    rw [linkOp_mul_comm]
    simp [linkSigns]
  have hcb : linkOp L (false, u + (1, 1)) * linkOp L (false, u) =
      linkOp L (false, u) * linkOp L (false, u + (1, 1)) := by
    rw [linkOp_mul_comm]
    simp [linkSigns, linkFlip_dotProduct_linkFlip, linkStep, h01, h01.symm, h23, h23.symm]
  have hdb : linkOp L (true, u + (0, 1)) * linkOp L (false, u) =
      linkOp L (false, u) * linkOp L (true, u + (0, 1)) := by
    rw [linkOp_mul_comm]
    simp [linkSigns, linkFlip_dotProduct_linkFlip, linkStep, h02, h23, hp2]
  have h := hex_core (linkOp L (true, u)) (linkOp L (false, u)) (linkOp L (false, u + (1, 1)))
    (linkOp L (true, u + (0, 1))) (excitedGreen L Jz (groundEnergy L Jz)) (embedding L Jz)
    (ContinuousLinearMap.adjoint (embedding L Jz)) (hexagonOp L (u + (0, 1)))
    (linkOp_mul_self L _) (linkOp_mul_self L _) (linkOp_mul_self L _) (linkOp_mul_self L _)
    hba hdc hca hda hcb hdb ((-(4 * |Jz|)⁻¹ : ℝ) : ℂ) ((-(8 * |Jz|)⁻¹ : ℝ) : ℂ)
    (excitedGreen_embedding L Jz)
    (fun v => by rw [excitedGreen_linkOp_linkOp, dAD, greenCoeff_of_weight_four L Jz w4])
    (fun v => by rw [excitedGreen_linkOp_linkOp, dBC, greenCoeff_of_weight_four L Jz w4])
    (fun v => by rw [excitedGreen_linkOp_linkOp, dAC, greenCoeff_of_weight_two L Jz w03])
    (fun v => by rw [excitedGreen_linkOp_linkOp, dBD, greenCoeff_of_weight_two L Jz w03])
    (fun v => by
      have h1 := DFunLike.congr_fun (adjoint_embedding_comp_embedding L Jz) v
      rwa [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1)
    (fun v => adjoint_linkOp_linkOp_eq_zero L Jz
      (by rw [dAD]; exact ne_zero_of_weight_four L w4) v)
    (fun v => adjoint_linkOp_linkOp_eq_zero L Jz
      (by rw [dBC]; exact ne_zero_of_weight_four L w4) v)
    (fun v => adjoint_linkOp_linkOp_eq_zero L Jz
      (by rw [dAC]; exact ne_zero_of_weight_two L w03) v)
    (fun v => adjoint_linkOp_linkOp_eq_zero L Jz
      (by rw [dBD]; exact ne_zero_of_weight_two L w03) v)
    (fun v => adjoint_linkOp_linkOp_eq_zero L Jz
      (by rw [dAB]; exact ne_zero_of_weight_two L w12) v)
    (fun v => adjoint_linkOp_linkOp_eq_zero L Jz
      (by rw [dCD]; exact ne_zero_of_weight_two L w12) v)
    (fun v => by
      have h1 := DFunLike.congr_fun (adjoint_comp_hexagon_links L hL Jz u) v
      simpa only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] using h1)
    (-(Jx : ℂ)) (-(Jy : ℂ))
  rw [h]
  congr 2
  · push_cast
    ring
  · push_cast
    ring

/-! ## The four-tuples of links around a hexagon -/

omit [NeZero L] in
/-- The links in the set of the links around a hexagon are the entries of their four-tuple. -/
theorem mem_hexSet_iff (u : ZMod L × ZMod (2 * L)) (ℓ : Bool × (ZMod L × ZMod (2 * L))) :
    ℓ ∈ hexSet L u ↔ ∃ i, hexLink L u i = ℓ := by
  constructor
  · intro h
    simp only [hexSet, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [hexSet, hexLink]

/-- The four links around a hexagon are distinct. -/
theorem hexLink_injective (u : ZMod L × ZMod (2 * L)) : Function.Injective (hexLink L u) := by
  have h1 : u + (1, 1) ≠ u := add_one_one_ne L u
  have h2 : u + (0, 1) ≠ u := add_zero_one_ne L u
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [hexLink, h1, h2, h1.symm, h2.symm] at h ⊢

omit [NeZero L] in
/-- The hexagon is determined by its two `x`-links. -/
theorem eq_of_mem_hexSet (hL : 2 ≤ L) {u u' : ZMod L × ZMod (2 * L)}
    (h1 : (true, u') ∈ hexSet L u) (h2 : (true, u' + (0, 1)) ∈ hexSet L u) : u' = u := by
  have h11 : (1 : ZMod (2 * L)) ≠ 0 := zmod_one_ne_zero (by omega)
  have h12 : (1 : ZMod (2 * L)) + 1 ≠ 0 := zmod_one_add_one_ne_zero (by omega)
  simp only [hexSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and,
    Bool.true_eq_false, false_and, false_or] at h1 h2
  rcases h1 with h1 | h1
  · exact h1
  · exfalso
    subst h1
    rcases h2 with h2 | h2
    · have h3 := congrArg Prod.snd h2
      simp only [Prod.snd_add, add_assoc, add_eq_left] at h3
      exact h12 h3
    · have h3 := congrArg Prod.snd h2
      simp only [Prod.snd_add, add_eq_left] at h3
      exact h11 h3

/-- A four-tuple of links that are the four links around a hexagon, in some order, is the
four-tuple of exactly one hexagon, in one order. -/
theorem sum_ite_hexLink_comp (hL : 2 ≤ L) {M : Type*} [AddCommMonoid M]
    {t : Fin 4 → Bool × (ZMod L × ZMod (2 * L))} {u₀ : ZMod L × ZMod (2 * L)}
    (h : ({t 0, t 1, t 2, t 3} : Finset (Bool × (ZMod L × ZMod (2 * L)))) = hexSet L u₀) (x : M) :
    ∑ u : ZMod L × ZMod (2 * L), ∑ τ : Fin 4 → Fin 4,
      (if hexLink L u ∘ τ = t then x else 0) = x := by
  have hmem : ∀ i, t i ∈ hexSet L u₀ := by
    intro i
    rw [← h]
    fin_cases i <;> simp
  choose τ₀ hτ₀ using fun i => (mem_hexSet_iff L u₀ (t i)).mp (hmem i)
  have hτ₀' : hexLink L u₀ ∘ τ₀ = t := funext hτ₀
  have hsub : ∀ u (τ : Fin 4 → Fin 4), hexLink L u ∘ τ = t → ∀ ℓ ∈ hexSet L u₀, ℓ ∈ hexSet L u := by
    intro u τ hτ ℓ hℓ
    rw [← h] at hℓ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rw [mem_hexSet_iff]
    rcases hℓ with rfl | rfl | rfl | rfl
    exacts [⟨τ 0, congrFun hτ 0⟩, ⟨τ 1, congrFun hτ 1⟩, ⟨τ 2, congrFun hτ 2⟩, ⟨τ 3, congrFun hτ 3⟩]
  rw [Finset.sum_eq_single u₀, Finset.sum_eq_single τ₀, if_pos hτ₀']
  · intro τ _ hne
    rw [if_neg]
    intro hτ
    apply hne
    funext i
    apply hexLink_injective L u₀
    have h1 := congrFun hτ i
    rw [Function.comp_apply] at h1
    rw [h1, hτ₀ i]
  · intro h'
    exact absurd (Finset.mem_univ _) h'
  · intro u _ hne
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [if_neg]
    intro hτ
    apply hne
    symm
    exact eq_of_mem_hexSet L hL (hsub u τ hτ _ ((mem_hexSet_iff L u₀ _).mpr ⟨0, rfl⟩))
      (hsub u τ hτ _ ((mem_hexSet_iff L u₀ _).mpr ⟨3, rfl⟩))
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-! ## The terms of the fourth-order sum -/

/-- The term of a four-tuple of links in the fourth-order sum. -/
noncomputable def fourTerm (Jx Jy Jz : ℝ) (t : Fin 4 → Bool × (ZMod L × ZMod (2 * L))) :
    EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) :=
  (linkCoeff L Jx Jy (t 0) * linkCoeff L Jx Jy (t 1) * linkCoeff L Jx Jy (t 2) *
    linkCoeff L Jx Jy (t 3)) • midTerm L Jz t

/-- The term of a four-tuple of links that are not the four links around a hexagon is a real
multiple of the identity. -/
theorem isScalar_fourTerm (hL : 3 ≤ L) (Jx Jy Jz : ℝ) (t : Fin 4 → Bool × (ZMod L × ZMod (2 * L)))
    (h : ¬ ∃ u, ({t 0, t 1, t 2, t 3} : Finset (Bool × (ZMod L × ZMod (2 * L)))) = hexSet L u) :
    IsScalar L (fourTerm L Jx Jy Jz t) := by
  have hk : linkCoeff L Jx Jy (t 0) * linkCoeff L Jx Jy (t 1) * linkCoeff L Jx Jy (t 2) *
      linkCoeff L Jx Jy (t 3) =
      (((if (t 0).1 then Jx else Jy) * (if (t 1).1 then Jx else Jy) *
        (if (t 2).1 then Jx else Jy) * (if (t 3).1 then Jx else Jy) : ℝ) : ℂ) := by
    simp only [linkCoeff]
    push_cast
    ring
  rw [fourTerm, hk, midTerm, adjoint_comp_linkOp_green_mid]
  refine IsScalar.smul_ofReal (IsScalar.smul_ofReal ?_ _) _
  by_cases hcl : linkDefect L (t 0) + (linkDefect L (t 1) + (linkDefect L (t 2) +
      linkDefect L (t 3))) = 0
  · rcases pairedOrHex_of_linkDefect_eq_zero L hL _ _ _ _ hcl with hp | hh
    · exact isScalar_adjoint_comp_linkOp_of_paired L Jz hp
    · exact absurd hh h
  · rw [adjoint_comp_linkOp_eq_zero L Jz _ _ _ _ hcl]
    exact isScalar_zero L

/-- The term of a four-tuple of links, minus its occurrences as a four-tuple of links around a
hexagon, is a real multiple of the identity. -/
theorem isScalar_fourTerm_sub (hL : 3 ≤ L) (Jx Jy Jz : ℝ)
    (t : Fin 4 → Bool × (ZMod L × ZMod (2 * L))) :
    IsScalar L (fourTerm L Jx Jy Jz t - ∑ u : ZMod L × ZMod (2 * L), ∑ τ : Fin 4 → Fin 4,
      (if hexLink L u ∘ τ = t then fourTerm L Jx Jy Jz t else 0)) := by
  by_cases h : ∃ u, ({t 0, t 1, t 2, t 3} : Finset (Bool × (ZMod L × ZMod (2 * L)))) = hexSet L u
  · obtain ⟨u₀, h₀⟩ := h
    rw [sum_ite_hexLink_comp L (by omega) h₀, sub_self]
    exact isScalar_zero L
  · have h1 := isScalar_fourTerm L hL Jx Jy Jz t h
    refine h1.sub (isScalar_sum _ _ fun u _ => isScalar_sum _ _ fun τ _ => ?_)
    split_ifs
    · exact h1
    · exact isScalar_zero L

/-! ## The fourth-order term -/

/-- The fourth-order term of the perturbation theory of the honeycomb model with dominant `J_z`
is a constant plus the effective Hamiltonian. -/
theorem exists_fourthOrder_eq_effectiveHamiltonian (hL : 3 ≤ L) (Jx Jy Jz : ℝ) :
    ∃ c : ℝ, (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0).comp (embedding L Jz)) =
      c • 1 + effectiveHamiltonian L Jx Jy Jz := by
  have h1 : (ContinuousLinearMap.adjoint (embedding L Jz)).comp
      ((hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
        hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
        hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
        hamiltonian L Jx Jy 0).comp (embedding L Jz)) =
      ((((4 * |Jz|)⁻¹) ^ 2 : ℝ) : ℂ) •
        ∑ t : Fin 4 → Bool × (ZMod L × ZMod (2 * L)), fourTerm L Jx Jy Jz t := by
    rw [hamiltonian_eq_sum_linkOp]
    exact adjoint_comp_fourthOrder_sum Jz id (linkCoeff L Jx Jy)
  obtain ⟨r, hr⟩ := isScalar_sum Finset.univ _ fun t _ => isScalar_fourTerm_sub L hL Jx Jy Jz t
  have h2 : ∑ t : Fin 4 → Bool × (ZMod L × ZMod (2 * L)), ∑ u : ZMod L × ZMod (2 * L),
      ∑ τ : Fin 4 → Fin 4, (if hexLink L u ∘ τ = t then fourTerm L Jx Jy Jz t else 0) =
      ∑ u : ZMod L × ZMod (2 * L), ∑ τ : Fin 4 → Fin 4, fourTerm L Jx Jy Jz (hexLink L u ∘ τ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have h3 : ∀ u : ZMod L × ZMod (2 * L),
      ∑ τ : Fin 4 → Fin 4, fourTerm L Jx Jy Jz (hexLink L u ∘ τ) =
      ((-((4 * Jx ^ 4 + 4 * Jy ^ 4) * (8 * |Jz|)⁻¹ + 8 * Jx ^ 2 * Jy ^ 2 * (4 * |Jz|)⁻¹) : ℝ) :
          ℂ) • (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
            EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) +
        ((8 * Jx ^ 2 * Jy ^ 2 * ((8 * |Jz|)⁻¹ - (4 * |Jz|)⁻¹) : ℝ) : ℂ) •
          hexagonOp L (u + (0, 1)) := by
    intro u
    rw [← adjoint_comp_midOrder_hexagon L (by omega) Jx Jy Jz u,
      adjoint_comp_midOrder_sum Jz (hexLink L u) fun i => linkCoeff L Jx Jy (hexLink L u i)]
    rfl
  have h4 : ∑ t : Fin 4 → Bool × (ZMod L × ZMod (2 * L)), fourTerm L Jx Jy Jz t =
      (r : ℂ) • (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
        EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) +
      ∑ u : ZMod L × ZMod (2 * L), ∑ τ : Fin 4 → Fin 4,
        fourTerm L Jx Jy Jz (hexLink L u ∘ τ) := by
    rw [← hr, Finset.sum_sub_distrib, h2, sub_add_cancel]
  have h5 : ∑ u : ZMod L × ZMod (2 * L), hexagonOp L (u + (0, 1)) =
      ∑ p : ZMod L × ZMod (2 * L), hexagonOp L p :=
    Fintype.sum_equiv (Equiv.addRight (0, 1)) _ _ fun _ => rfl
  have hκ : ((4 * |Jz|)⁻¹) ^ 2 * (8 * Jx ^ 2 * Jy ^ 2 * ((4 * |Jz|)⁻¹ - (8 * |Jz|)⁻¹)) =
      Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3) := by
    ring
  refine ⟨((4 * |Jz|)⁻¹) ^ 2 * (r + Fintype.card (ZMod L × ZMod (2 * L)) *
    -((4 * Jx ^ 4 + 4 * Jy ^ 4) * (8 * |Jz|)⁻¹ + 8 * Jx ^ 2 * Jy ^ 2 * (4 * |Jz|)⁻¹)), ?_⟩
  rw [h1, h4]
  simp only [h3]
  unfold effectiveHamiltonian
  rw [← hκ, ← h5]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [_root_.add_apply, smul_apply, _root_.neg_apply, one_apply_eq_self, sum_apply,
    ← Complex.coe_smul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

end Honeycomb
