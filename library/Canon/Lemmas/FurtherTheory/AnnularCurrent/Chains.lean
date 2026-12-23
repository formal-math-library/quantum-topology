/-
The dg exterior current superalgebra acts on the chains of an annular diagram.
-/
import Canon.Khovanov.CurrentAlgebraAction
import Canon.Lemmas.Khovanov.AnnularResults

/-!
# The map `Φ` is a representation of `sl₂(∧)_dg`

The parts of the Khovanov differential and of Lee's deformation satisfy the relations of
`KhovanovB.CurrentRelations`, with `∂₀^Lee` in the place of the part of degree `(4, 0)`.  So
`KhovanovB.chainAction` is a representation of `FurtherTheory.AnnularCurrent.slTwoWedgeDg` on the
chains with the parity of the homological degree
(`FurtherTheory.AnnularCurrent.chainAction_isModuleRepresentation`), and on the
kernel of `[d, -]` it differs from `KhovanovB.currentOperator` by maps that send cycles to
boundaries (`FurtherTheory.AnnularCurrent.sub_currentOperator_mem_range`).
-/

namespace FurtherTheory.AnnularCurrent

open KhovanovB Diagram Matrix CircleWeight HomogeneousPart

variable {A : AnnularPD} {w : A.toPD.Edge → ℤ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The part of Lee's map that keeps the annular degree is a part of Lee's matrix. -/
theorem kComponent_phi_zero_eq (hw : IsAnnularWeight A w) :
    kComponent ℂ phiMulCoeff phiComulCoeff A 0 =
      chainHom ℂ A.toPD (part (biDeg A.toPD.circleOf w) (4, 0) (planarLeeCube A.toPD))ᵀ := by
  rw [chainHom_transpose]
  refine congrArg Matrix.vecMulLinear (Matrix.ext fun x y => ?_)
  simp only [Matrix.of_apply, part_apply, biDeg, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    add_zero, hw.kDegree_eq, ← qDegree_eq_cube, cubeIncidence_phi_eq]
  by_cases hk : kDegree A y = kDegree A x
  · rw [if_pos hk]
    by_cases h0 : planarLeeCube A.toPD (EnhancedState.equivSigma A.toPD x)
        (EnhancedState.equivSigma A.toPD y) = 0
    · simp [h0]
    · have h := (isLeeCube_planar A.toPD w hw.abs_le).degree_mem _ _ h0
      simp only [biDeg, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
        Prod.snd_sub, hw.kDegree_eq, ← qDegree_eq_cube] at h
      by_cases hq : y.qDegree = x.qDegree
      · rw [if_pos hq, if_neg (by omega)]
      · rw [if_neg hq, if_pos ⟨by omega, hk⟩]
  · simp [hk]

/-- The current relations, with `∂₀^Lee` as the part of Lee's map that keeps the annular degree. -/
theorem annular_relations (A : AnnularPD) :
    CurrentRelations (evenOperator ℂ A !![0, 1; 0, 0]) (evenOperator ℂ A !![0, 0; 1, 0])
      (evenOperator ℂ A !![1, 0; 0, -1]) (annularDifferential ℂ A) (lowerOperator A)
      (kComponent ℂ phiMulCoeff phiComulCoeff A 0) (raiseOperator A) := by
  rw [kComponent_phi_zero_eq (isAnnularWeight_arcSign A)]
  exact annular_currentRelations ℂ (isAnnularWeight_arcSign A)

section Algebra

variable {E : Type*} [Ring E] [Algebra ℂ E] {e f h d₀ dMinus leeZero leePlus : E}
  (r : CurrentRelations e f h d₀ dMinus leeZero leePlus)
include r

omit [Algebra ℂ E] in
/-- `vZero` anticommutes with `leeZero`. -/
theorem leeZero_vZero :
    leeZero * CurrentRelations.vZero e dMinus + CurrentRelations.vZero e dMinus * leeZero = 0 := by
  rw [show leeZero * CurrentRelations.vZero e dMinus + CurrentRelations.vZero e dMinus * leeZero =
      e * (leeZero * dMinus + dMinus * leeZero) - (leeZero * dMinus + dMinus * leeZero) * e -
        (e * leeZero - leeZero * e) * dMinus - dMinus * (e * leeZero - leeZero * e) by
      rw [CurrentRelations.vZero]; noncomm_ring,
    r.leeZero_dMinus, sub_eq_zero.2 r.e_leeZero.eq]
  noncomm_ring

/-- An odd combination anticommutes with `leeZero`. -/
theorem odd_leeZero (b : Matrix (Fin 2) (Fin 2) ℂ) :
    CurrentRelations.combination (CurrentRelations.vZero e dMinus) leePlus dMinus b * leeZero =
      -(leeZero *
        CurrentRelations.combination (CurrentRelations.vZero e dMinus) leePlus dMinus b) := by
  rw [eq_neg_iff_add_eq_zero]
  have h1 := leeZero_vZero r
  have h2 : leeZero * leePlus + leePlus * leeZero = 0 := r.leeZero_leePlus
  have h3 : leeZero * dMinus + dMinus * leeZero = 0 := r.leeZero_dMinus
  linear_combination (norm := skip) congr(b 0 0 • $h1) + congr(b 0 1 • $h2) + congr(b 1 0 • $h3)
  simp only [CurrentRelations.combination_apply, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    smul_zero]
  module

/-- An even combination commutes with `leeZero`. -/
theorem even_leeZero (a : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (CurrentRelations.combination h e f a) leeZero := by
  rw [CurrentRelations.combination_apply]
  exact ((r.h_leeZero.smul_left _).add_left (r.e_leeZero.smul_left _)).add_left
    (r.f_leeZero.smul_left _)

/-- The anticommutator of `d₀` and `leeZero` commutes with an even combination and with `d₀`,
`leeZero` and an odd combination. -/
theorem anti_central (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (d₀ * leeZero + leeZero * d₀) (CurrentRelations.combination h e f a) ∧
      Commute (d₀ * leeZero + leeZero * d₀)
        (CurrentRelations.combination (CurrentRelations.vZero e dMinus) leePlus dMinus b) ∧
      Commute (d₀ * leeZero + leeZero * d₀) d₀ ∧ Commute (d₀ * leeZero + leeZero * d₀) leeZero := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((r.even_d₀ a).mul_right (even_leeZero r a)).add_right
      ((even_leeZero r a).mul_right (r.even_d₀ a))).symm
  · have h1 := r.odd_d₀ b
    have h2 := odd_leeZero r b
    refine Commute.symm ?_
    rw [commute_iff_eq]
    generalize CurrentRelations.combination (CurrentRelations.vZero e dMinus) leePlus dMinus b = q
      at h1 h2 ⊢
    linear_combination (norm := skip) congr($h1 * leeZero) - congr(d₀ * $h2) +
      congr($h2 * d₀) - congr(leeZero * $h1)
    noncomm_ring
  · rw [commute_iff_eq, add_mul, mul_add]
    simp only [mul_assoc, r.d₀_d₀, mul_zero, zero_add, add_zero, ← mul_assoc d₀ d₀, zero_mul]
  · rw [commute_iff_eq, add_mul, mul_add]
    simp only [mul_assoc, r.leeZero_leeZero, mul_zero, zero_add, add_zero,
      ← mul_assoc leeZero leeZero, zero_mul]

/-- The brackets of homogeneous combinations, with `x` standing for `-(d₀ leeZero + leeZero d₀)`. -/
theorem combination_brackets (htwo : ∀ z : E, z + z = 0 → z = 0) {a c : Matrix (Fin 2) (Fin 2) ℂ}
    (ha : a 1 1 = -a 0 0) (hc : c 1 1 = -c 0 0) (ξ η δ Δ δ' Δ' : ℂ) :
    let x := -(d₀ * leeZero + leeZero * d₀)
    let P := CurrentRelations.combination (R := ℂ) h e f
    let Q := CurrentRelations.combination (R := ℂ) (CurrentRelations.vZero e dMinus) leePlus dMinus
    let qa := Q a + (δ • d₀ + Δ • leeZero)
    let qc := Q c + (δ' • d₀ + Δ' • leeZero)
    ((P a + ξ • x) * (P c + η • x) - (P c + η • x) * (P a + ξ • x) = P (a * c - c * a)) ∧
      (P a + ξ • x) * qc - qc * (P a + ξ • x) = Q (a * c - c * a) ∧
      (qa * (P c + η • x) - (P c + η • x) * qa = Q (a * c - c * a)) ∧
      qa * qc + qc * qa = (Matrix.trace (a * c) - δ * Δ' - Δ * δ') • x := by
  intro x P Q qa qc
  have hx := fun u v => anti_central r u v
  have xP : ∀ u, x * P u = P u * x := fun u => ((hx u u).1.neg_left).eq
  have xQ : ∀ u, x * Q u = Q u * x := fun u => ((hx u u).2.1.neg_left).eq
  have xd : x * d₀ = d₀ * x := ((hx a a).2.2.1.neg_left).eq
  have xD : x * leeZero = leeZero * x := ((hx a a).2.2.2.neg_left).eq
  have Pd : ∀ u, P u * d₀ = d₀ * P u := fun u => (r.even_d₀ u).eq
  have PD : ∀ u, P u * leeZero = leeZero * P u := fun u => (even_leeZero r u).eq
  have Qd : ∀ u, Q u * d₀ = -(d₀ * Q u) := fun u => r.odd_d₀ u
  have QD : ∀ u, Q u * leeZero = -(leeZero * Q u) := fun u => odd_leeZero r u
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [r.even_even ha hc]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, xP]
    module
  · rw [r.even_odd ha hc]
    simp only [qc, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, xQ, xd, xD, Pd, PD]
    module
  · rw [show a * c - c * a = -(c * a - a * c) from (neg_sub _ _).symm, map_neg,
      r.even_odd hc ha]
    simp only [qa, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, xQ, xd, xD, Pd, PD]
    module
  · have hQ : Q a * Q c + Q c * Q a = _ := r.odd_odd htwo a c
    simp only [qa, qc, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Qd, QD, r.d₀_d₀,
      r.leeZero_leeZero, smul_zero]
    linear_combination (norm := skip) hQ
    simp only [x, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ha, hc]
    module

end Algebra

/-- The operator of a pair is the sum of its even and its odd combination. -/
theorem currentOperator_combination (A : AnnularPD)
    (p : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :
    currentOperator A p =
      CurrentRelations.combination (evenOperator ℂ A !![1, 0; 0, -1])
          (evenOperator ℂ A !![0, 1; 0, 0]) (evenOperator ℂ A !![0, 0; 1, 0]) p.1.1 +
        CurrentRelations.combination (CurrentRelations.vZero (evenOperator ℂ A !![0, 1; 0, 0])
          (lowerOperator A)) (raiseOperator A) (lowerOperator A) p.2.1 := by
  rw [currentOperator_eq_pairOperator, CurrentRelations.pairOperator_apply]

/-- The value of `Φ`, with `x` acting by `-(∂₀ ∂₀^Lee + ∂₀^Lee ∂₀)`. -/
theorem chainAction_apply (A : AnnularPD)
    (p : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
    (δ Δ ξ : ℂ) :
    chainAction A (p, δ, Δ, ξ) =
      currentOperator A p + (δ • annularDifferential ℂ A +
        (Δ • kComponent ℂ phiMulCoeff phiComulCoeff A 0 +
          ξ • -(annularDifferential ℂ A * kComponent ℂ phiMulCoeff phiComulCoeff A 0 +
            kComponent ℂ phiMulCoeff phiComulCoeff A 0 * annularDifferential ℂ A))) := by
  rw [← eq_neg_of_add_eq_zero_left (annular_relations A).leePlus_dMinus]
  rfl

/-- `Φ` on two homogeneous elements respects the bracket. -/
theorem chainAction_bracket (A : AnnularPD) {i j : ZMod 2} {p q : DgSpace}
    (hp : p ∈ slTwoWedgeDg.part i) (hq : q ∈ slTwoWedgeDg.part j) :
    chainAction A (slTwoWedgeDg.bracket p q) = chainAction A p * chainAction A q -
      (-1 : ℂ) ^ (i.val * j.val) • (chainAction A q * chainAction A p) := by
  have r := annular_relations A
  have htwo := end_eq_zero_of_add_self ℂ A.toPD
  rcases exists_of_mem_dgPart hp with ⟨rfl, a, ξ, rfl⟩ | ⟨rfl, a, δ, Δ, rfl⟩ <;>
    rcases exists_of_mem_dgPart hq with ⟨rfl, c, η, rfl⟩ | ⟨rfl, c, δ', Δ', rfl⟩
  all_goals
    simp only [slTwoWedgeDg, dgBracket, LinearMap.mk₂_apply, chainAction_apply,
      currentOperator_combination, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
      LieSuperalgebraB.currentBracket, lie_zero, zero_lie, add_zero, zero_add, zero_smul,
      ZeroMemClass.coe_zero, map_zero, mul_zero, zero_mul, sub_zero, Matrix.trace_zero,
      LieAlgebra.SpecialLinear.sl_bracket, show ((1 : ZMod 2).val : ℕ) = 1 from rfl,
      ZMod.val_zero, pow_zero, Nat.mul_one, pow_one, one_smul]
  · exact (combination_brackets r htwo (CurrentRelations.sl_diag a) (CurrentRelations.sl_diag c)
      ξ η 0 0 0 0).1.symm
  · exact (combination_brackets r htwo (CurrentRelations.sl_diag a) (CurrentRelations.sl_diag c)
      ξ 0 0 0 δ' Δ').2.1.symm
  · exact (combination_brackets r htwo (CurrentRelations.sl_diag a) (CurrentRelations.sl_diag c)
      0 η δ Δ 0 0).2.2.1.symm
  · rw [show ∀ u v : Module.End ℂ (EnhancedState A.toPD → ℂ), u - (-1 : ℂ) • v = u + v from
      fun u v => by module]
    exact (combination_brackets r htwo (CurrentRelations.sl_diag a) (CurrentRelations.sl_diag c)
      0 0 δ Δ δ' Δ').2.2.2.symm

/-- The chains are the sum of those of even and those of odd homological degree. -/
theorem isCompl_parityChains (A : AnnularPD) (o : A.toPD.Orientation) :
    IsCompl (parityChains A o 0) (parityChains A o 1) := by
  classical
  refine IsCompl.of_eq ?_ (eq_top_iff.2 fun z _ => ?_)
  · rw [Submodule.eq_bot_iff]
    rintro z ⟨h0, h1⟩
    funext x
    by_contra hx
    exact zero_ne_one (α := ZMod 2)
      (((mem_span_generators _ _).1 h0 x hx).symm.trans ((mem_span_generators _ _).1 h1 x hx))
  · let S : EnhancedState A.toPD → Prop := fun x => (x.homologicalDegree o : ZMod 2) = 0
    refine Submodule.mem_sup.2 ⟨fun x => if S x then z x else 0,
      (mem_span_generators _ _).2 fun x hx => ?_, fun x => if S x then 0 else z x,
      (mem_span_generators _ _).2 fun x hx => ?_, funext fun x => ?_⟩
    · by_contra h
      exact hx (if_neg h)
    · rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) (x.homologicalDegree o : ZMod 2) with h | h
      · exact absurd (if_pos h) hx
      · exact h
    · by_cases h : S x <;> simp [h]

/-- **`Φ` is a representation of `sl₂(∧)_dg` on the chains.** -/
theorem chainAction_isModuleRepresentation (A : AnnularPD) (o : A.toPD.Orientation) :
    slTwoWedgeDg.IsModuleRepresentation (parityChains A o) (chainAction A) := by
  refine ⟨isCompl_parityChains A o, fun i a p hp v hv => ?_,
    fun i j p q hp hq => chainAction_bracket A hp hq⟩
  have hd : ∀ (m Δ : Bool → Bool → Bool → ℤ) (k : ℤ) (b : ZMod 2) (u : EnhancedState A.toPD → ℂ),
      u ∈ parityChains A o b → kComponent ℂ m Δ A k u ∈ parityChains A o (b + 1) :=
    fun m Δ k b u hu => kComponent_parity o m Δ k b hu
  rcases exists_of_mem_dgPart hp with ⟨rfl, c, ξ, rfl⟩ | ⟨rfl, c, δ, Δ, rfl⟩ <;>
    rw [chainAction_apply]
  · have hx : ∀ u, u ∈ parityChains A o a → ∀ (m₁ Δ₁ m₂ Δ₂ : Bool → Bool → Bool → ℤ) (k l : ℤ),
        kComponent ℂ m₁ Δ₁ A k (kComponent ℂ m₂ Δ₂ A l u) ∈ parityChains A o a := by
      intro u hu m₁ Δ₁ m₂ Δ₂ k l
      have h := hd m₁ Δ₁ k _ _ (hd m₂ Δ₂ l _ _ hu)
      rwa [add_assoc, (by decide : (1 : ZMod 2) + 1 = 0), add_zero] at h
    simp only [zero_smul, zero_add, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, Module.End.mul_apply]
    refine add_mem (currentOperator_mem_parityChains o
      (by simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart]) hv)
      (Submodule.smul_mem _ _ (neg_mem (add_mem ?_ ?_))) <;>
    · rw [add_zero]
      exact hx v hv _ _ _ _ _ _
  · simp only [zero_smul, add_zero, LinearMap.add_apply, LinearMap.smul_apply]
    exact add_mem (currentOperator_mem_parityChains o
      (by simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart]) hv)
      (add_mem (Submodule.smul_mem _ _ (hd _ _ _ _ _ hv))
        (Submodule.smul_mem _ _ (hd _ _ _ _ _ hv)))

/-- On the kernel of `[d, -]` the value of `Φ` differs from that of `currentOperator` on a cycle
by a boundary. -/
theorem sub_currentOperator_mem_range (A : AnnularPD) (u : DgSpace)
    (hu : slTwoWedgeDg.bracket (0, 1, 0, 0) u = 0) (z : EnhancedState A.toPD → ℂ)
    (hz : annularDifferential ℂ A z = 0) :
    chainAction A u z - currentOperator A u.1 z ∈ LinearMap.range (annularDifferential ℂ A) := by
  obtain ⟨p, δ, Δ, ξ⟩ := u
  obtain rfl : Δ = 0 := by simpa [slTwoWedgeDg, dgBracket] using hu
  refine ⟨-(ξ • kComponent ℂ phiMulCoeff phiComulCoeff A 0 z), ?_⟩
  simp [chainAction_apply, hz, map_neg, map_smul]

/-- The chains of homological degree `i`. -/
def degreeChains (A : AnnularPD) (o : A.toPD.Orientation) (i : ℤ) :
    Submodule ℂ (EnhancedState A.toPD → ℂ) :=
  Submodule.span ℂ (Pi.basisFun ℂ (EnhancedState A.toPD) '' {x | x.homologicalDegree o = i})

/-- A matrix whose entries raise the homological degree by `n` raises that of chains by `n`. -/
theorem vecMul_mem_degreeChains (o : A.toPD.Orientation) (n : ℤ)
    (M : Matrix (EnhancedState A.toPD) (EnhancedState A.toPD) ℂ)
    (hM : ∀ x y, M x y ≠ 0 → y.homologicalDegree o = x.homologicalDegree o + n)
    (i : ℤ) {v : EnhancedState A.toPD → ℂ} (hv : v ∈ degreeChains A o i) :
    Matrix.vecMul v M ∈ degreeChains A o (i + n) := by
  refine (mem_span_generators _ _).2 fun y hy => ?_
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have := (mem_span_generators _ _).1 hv x (left_ne_zero_of_mul hx)
  simp only [Set.mem_ofPred_eq] at this ⊢
  rw [hM x y (right_ne_zero_of_mul hx), this]

/-- The operator of a matrix keeps the homological degree. -/
theorem evenOperator_mem_degreeChains (o : A.toPD.Orientation) (M : Matrix (Fin 2) (Fin 2) ℂ)
    {i : ℤ} {v : EnhancedState A.toPD → ℂ} (hv : v ∈ degreeChains A o i) :
    evenOperator ℂ A M v ∈ degreeChains A o i := by
  have h := vecMul_mem_degreeChains o 0 (evenMatrix ℂ A M) (fun x y h => by
    simp only [evenMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at h
    obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
    split_ifs at hb with hcond
    · rw [hcond.2, add_zero]
      rfl
    · exact absurd rfl hb) i hv
  rwa [add_zero] at h

/-- A component of a map of the cube of resolutions raises the homological degree by one. -/
theorem kComponent_mem_degreeChains (o : A.toPD.Orientation) (m Δ : Bool → Bool → Bool → ℤ)
    (r : ℤ) {i : ℤ} {v : EnhancedState A.toPD → ℂ} (hv : v ∈ degreeChains A o i) :
    kComponent ℂ m Δ A r v ∈ degreeChains A o (i + 1) := by
  refine vecMul_mem_degreeChains o 1 _ (fun x y hxy => ?_) i hv
  have h : cubeIncidence m Δ A.toPD x y ≠ 0 := fun h0 => hxy (by simp [h0])
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have he := right_ne_zero_of_mul hc
  unfold edgeIncidence at he
  by_cases hcond : x.state c = false ∧ y.state = Function.update x.state c true
  · have hh := CubeDegree.height_of_update (x := EnhancedState.equivSigma A.toPD x)
      (y := EnhancedState.equivSigma A.toPD y) hcond.1 hcond.2
    simp only [CubeDegree.height] at hh
    change (((Finset.univ.filter fun k => y.state k = true).card : ℤ) =
      ((Finset.univ.filter fun k => x.state k = true).card : ℤ) + 1) at hh
    simp only [EnhancedState.homologicalDegree, hh]
    ring
  · rw [if_neg fun hh => hcond ⟨hh.1, hh.2.1⟩] at he
    exact absurd rfl he

/-- **`Φ` respects the integer degrees.** An element of degree `n` raises the homological degree
of chains by `n`. -/
theorem chainAction_mem_degreeChains (o : A.toPD.Orientation) {n i : ℤ} {u : DgSpace}
    (hu : u ∈ dgDegree n) {z : EnhancedState A.toPD → ℂ} (hz : z ∈ degreeChains A o i) :
    chainAction A u z ∈ degreeChains A o (i + n) := by
  have hk := fun (m Δ : Bool → Bool → Bool → ℤ) (r : ℤ) {i : ℤ}
    {v : EnhancedState A.toPD → ℂ} (hv : v ∈ degreeChains A o i) =>
      kComponent_mem_degreeChains o m Δ r hv
  rcases exists_of_mem_dgDegree hu with ⟨rfl, a, rfl⟩ | ⟨rfl, b, δ, Δ, rfl⟩ | ⟨rfl, ξ, rfl⟩ | rfl
  · rw [add_zero, show chainAction A ((a, 0), 0, 0, 0) = evenOperator ℂ A a.1 by
      simp [chainAction, slMatrix]]
    exact evenOperator_mem_degreeChains o _ hz
  · simp only [chainAction, LinearMap.coprod_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      middleOperator, map_zero, zero_add, add_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, Module.End.mul_apply]
    refine add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (hk _ _ _ hz))
      (Submodule.smul_mem _ _ (hk _ _ _ hz))) (Submodule.smul_mem _ _ (sub_mem
        (evenOperator_mem_degreeChains o _ (hk _ _ _ hz))
        (hk _ _ _ (evenOperator_mem_degreeChains o _ hz)))))
      (add_mem (Submodule.smul_mem _ _ (hk _ _ _ hz)) (Submodule.smul_mem _ _ (hk _ _ _ hz)))
  · simp only [chainAction, LinearMap.coprod_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      map_zero, zero_add, LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply]
    refine Submodule.smul_mem _ _ (add_mem ?_ ?_) <;>
    · rw [show i + 2 = i + 1 + 1 by ring]
      exact hk _ _ _ (hk _ _ _ hz)
  · simp

end FurtherTheory.AnnularCurrent
