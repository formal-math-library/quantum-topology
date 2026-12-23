/-
The coordinates of classes in dual bases of the residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamAction

/-!
# Coordinates of classes

A class of a polarised manifold has coordinates in the dual bases of the residual fields: its
products with the elements of the dual basis.  They vanish in the other degrees, so every linear
function of a class is a sum over all basis elements.

## Main definitions

* `FurtherTheorems.BVBFVGluing.coordinateA`, `FurtherTheorems.BVBFVGluing.coordinateB`

## Main results

* `FurtherTheorems.BVBFVGluing.sum_coordinateA`, `FurtherTheorems.BVBFVGluing.sum_coordinateB`: **linear
  functions of a class.**
* `FurtherTheorems.BVBFVGluing.classPairing_eq_sum`,
  `FurtherTheorems.BVBFVGluing.classSeamPairing_eq_sum`

This file contains lemmas and auxiliary definitions only.
-/

open Module
open BVBFV QuantisationTheory.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

section One

variable {n : ℕ} {P : PolarisedManifold n} {g : GaugeFixing P} (c : ResidualBases g) {p q : ℕ}

/-- The coordinates of a class of `H(M, ∂₁M)`. -/
def coordinateA (a : P.cohomologyA p) (r : c.gaugeData.Res) : ℝ :=
  classPairing P p (n + 1 - r.1) (c.basisB r.1 r.2) a

/-- The coordinates of a class of `H(M, ∂₂M)`. -/
def coordinateB (b : P.cohomologyB q) (r : c.gaugeData.Res) : ℝ :=
  classPairing P r.1 q b (c.basisA r.1 r.2)

/-- The product of representatives is that of the classes. -/
theorem wedgeIntegral_rep (b : P.cohomologyB q) (a : P.cohomologyA p) :
    P.wedgeIntegral (g.repB q b).1.1 (g.repA p a).1.1 = classPairing P p q b a := by
  rw [← classPairing_apply, g.classB_repB, g.classA_repA]

/-- The bases are dual. -/
theorem classPairing_basis (p : Fin (n + 2)) (i j : Fin (c.rank p)) :
    classPairing P p (n + 1 - p) (c.basisB p i) (c.basisA p j) = if i = j then 1 else 0 :=
  (wedgeIntegral_rep (g := g) _ _).symm.trans (c.duality p i j)

/-- In its degree the coordinates of a class are those in the basis. -/
theorem coordinateA_eq_repr (p : Fin (n + 2)) (a : P.cohomologyA p) (j : Fin (c.rank p)) :
    coordinateA c a ⟨p, j⟩ = (c.basisA p).repr a j := by
  change classPairing P p (n + 1 - p) (c.basisB p j) a = _
  conv_lhs => rw [← (c.basisA p).sum_repr a]
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_smul, classPairing_basis, if_pos rfl, smul_eq_mul, mul_one]
  · exact fun i _ hi => by rw [map_smul, classPairing_basis, if_neg (Ne.symm hi), smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- In its degree the coordinates of a class are those in the basis. -/
theorem coordinateB_eq_repr (p : Fin (n + 2)) (b : P.cohomologyB (n + 1 - p))
    (j : Fin (c.rank p)) : coordinateB c b ⟨p, j⟩ = (c.basisB p).repr b j := by
  change classPairing P p (n + 1 - p) b (c.basisA p j) = _
  conv_lhs => rw [← (c.basisB p).sum_repr b]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [map_smul, LinearMap.smul_apply, classPairing_basis, if_pos rfl, smul_eq_mul, mul_one]
  · exact fun i _ hi => by
      rw [map_smul, LinearMap.smul_apply, classPairing_basis, if_neg hi, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The coordinates vanish in the other degrees. -/
theorem coordinateA_eq_zero (a : P.cohomologyA p) {r : c.gaugeData.Res}
    (h : c.gaugeData.deg r ≠ p) : coordinateA c a r = 0 := by
  have := r.1.isLt
  rw [coordinateA, classPairing_eq_zero P (show p + (n + 1 - (r.1 : ℕ)) ≠ n + 1 from fun e =>
    h (show (r.1 : ℕ) = p by omega))]
  rfl

/-- The coordinates vanish in the other degrees. -/
theorem coordinateB_eq_zero (b : P.cohomologyB q) {r : c.gaugeData.Res}
    (h : n + 1 - c.gaugeData.deg r ≠ q) : coordinateB c b r = 0 := by
  rw [coordinateB, classPairing_eq_zero P (show (r.1 : ℕ) + q ≠ n + 1 from fun e =>
    h (show n + 1 - (r.1 : ℕ) = q by omega))]
  rfl

/-- **A linear function of a class** of `H(M, ∂₁M)`. -/
theorem sum_coordinateA {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ∀ p, P.cohomologyA p →ₗ[ℝ] E) (a : P.cohomologyA p) :
    ∑ r : c.gaugeData.Res, coordinateA c a r • φ r.1 (c.basisA r.1 r.2) = φ p a := by
  by_cases hp : p < n + 2
  · obtain ⟨p, rfl⟩ : ∃ i : Fin (n + 2), (i : ℕ) = p := ⟨⟨p, hp⟩, rfl⟩
    refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single p (fun i _ hi =>
      Finset.sum_eq_zero fun j _ => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_)
    · rw [coordinateA_eq_zero c a (r := ⟨i, j⟩) fun h => hi (Fin.ext h), zero_smul]
    · conv_rhs => rw [← (c.basisA p).sum_repr a, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [coordinateA_eq_repr, map_smul]
  · rw [P.cohomologyA_eq_zero (by omega) a, map_zero]
    exact Finset.sum_eq_zero fun r _ => by rw [coordinateA, map_zero, zero_smul]

/-- **A linear function of a class** of `H(M, ∂₂M)`. -/
theorem sum_coordinateB {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : ∀ q, P.cohomologyB q →ₗ[ℝ] E) (b : P.cohomologyB q) :
    ∑ r : c.gaugeData.Res, coordinateB c b r • φ (n + 1 - r.1) (c.basisB r.1 r.2) = φ q b := by
  by_cases hq : q < n + 2
  · obtain ⟨p, rfl⟩ : ∃ i : Fin (n + 2), n + 1 - (i : ℕ) = q :=
      ⟨⟨n + 1 - q, by omega⟩, show n + 1 - (n + 1 - q) = q by omega⟩
    refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single p (fun i _ hi =>
      Finset.sum_eq_zero fun j _ => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_)
    · have := i.isLt
      have := p.isLt
      rw [coordinateB_eq_zero c b (r := ⟨i, j⟩) fun h => hi (Fin.ext (by
        change n + 1 - (i : ℕ) = n + 1 - (p : ℕ) at h
        omega)), zero_smul]
    · conv_rhs => rw [← (c.basisB p).sum_repr b, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [coordinateB_eq_repr, map_smul]
  · rw [P.cohomologyB_eq_zero (by omega) b, map_zero]
    exact Finset.sum_eq_zero fun r _ => by
      rw [coordinateB, map_zero, LinearMap.zero_apply, zero_smul]

/-- **The product of classes** in coordinates. -/
theorem classPairing_eq_sum (b : P.cohomologyB q) (a : P.cohomologyA p) :
    classPairing P p q b a = ∑ r, coordinateA c a r * coordinateB c b r :=
  (sum_coordinateA c (fun p => classPairing P p q b) a).symm

end One

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂)
  {p q : ℕ}

/-- **The product of classes on the seam** in coordinates. -/
theorem classSeamPairing_eq_sum (b : P₂.cohomologyB q) (a : P₁.cohomologyA p) :
    G.classSeamPairing p q b a =
      ∑ r, ∑ k, coordinateA c₁ a r * coordinateB c₂ b k * seamProduct G c₁ c₂ k r := by
  refine (sum_coordinateA c₁ (fun p => G.classSeamPairing p q b) a).symm.trans
    (Finset.sum_congr rfl fun r _ => ?_)
  refine (congrArg (coordinateA c₁ a r * ·) (sum_coordinateB c₂ (fun q =>
    (G.classSeamPairing r.1 q).flip (c₁.basisA r.1 r.2)) b).symm).trans ?_
  refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [seamProduct_eq_classSeamPairing, mul_assoc]
  rfl

end FurtherTheorems.BVBFVGluing
