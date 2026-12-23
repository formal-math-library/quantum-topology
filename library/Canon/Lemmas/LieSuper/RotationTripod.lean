import Canon.Lemmas.LieSuper.RotationEnveloping
import Canon.Lemmas.LieSuper.SuperTriangle
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.LieSuper.StateSum

/-!
# The tripod in the enveloping algebra of the rotation algebra

The tensor of the tripod for the rotation algebra, `ℚ³` with the cross product and the dot
product, is minus the triple product of the three basis vectors. Its image in the universal
enveloping algebra, the factors being multiplied in the order of the legs along the Wilson loop,
is minus the Casimir element `e₀² + e₁² + e₂²`. Reversing the cyclic order at the trivalent
vertex, or the direction in which the legs are met along the loop, changes the sign of this
image.

## Main statements

* `LieSuperalgebraB.Witness.envelopingValue_rotation_tripod_map`: the image of the tripod is
  minus the Casimir element.
* `LieSuperalgebraB.Witness.envelopingValue_rotation_tripod_map_swap`: with the cyclic order at
  the vertex reversed, the image is the Casimir element.
* `LieSuperalgebraB.Witness.envelopingValue_rotation_tripod_map_rev`: with the legs numbered in
  the opposite direction, the image is the Casimir element.
-/

namespace LieSuperalgebraB

open Jacobi Matrix LieSuper

section General

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L}

/-- A sum over the triples of indices, written as functions on three points, with values in any
commutative monoid. -/
theorem sum_fin_three_arrow_add {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (f : ι → ι → ι → M) :
    ∑ t : Fin 3 → ι, f (t 0) (t 1) (t 2) = ∑ i, ∑ j, ∑ k, f i j k := by
  have h : ∑ i, ∑ j, ∑ k, f i j k = ∑ q : ι × ι × ι, f q.1 q.2.1 q.2.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
  rw [h]
  refine Fintype.sum_bijective (fun t : Fin 3 → ι => (t 0, t 1, t 2)) ⟨?_, ?_⟩ _ _ fun t => rfl
  · intro t t' h
    simp only [Prod.mk.injEq] at h
    funext c
    fin_cases c
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · rintro ⟨i, j, k⟩
    exact ⟨![i, j, k], rfl⟩

/-- The product of a list of three factors. -/
theorem prod_ofFn_three {A : Type*} [Monoid A] (u : Fin 3 → A) :
    (List.ofFn u).prod = u 0 * (u 1 * u 2) := by
  simp [List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]

/-- The image in `U(g)` of the tensor of a numbered diagram changes sign when two half-edges at
a trivalent vertex exchange their places. -/
theorem envelopingValue_conj_swap_slots (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (v : Fin n) {i j : Fin 3} (hij : i ≠ j) :
    g.envelopingValue B b (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) =
      -g.envelopingValue B b D := by
  unfold envelopingValue
  rw [tensorCoeff_swap_slots h b (h.isUnit_det_toMatrix b.basis) D v hij,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.neg_apply, neg_smul]

end General

namespace Witness

/-- The numbering of the legs of the tripod along the loop is the numbering of its slots: the
leg with the number `i` is the leg `i`. -/
theorem tripod_legIndex_symm (i : Fin 3) : SmallDiagram.tripod.legIndex.symm i = i := by
  fin_cases i <;> rfl

/-- The leg `l` of the tripod has the number `l` along the loop. -/
theorem tripod_legIndex (l : Fin 3) : SmallDiagram.tripod.legIndex l = l :=
  (tripod_legIndex_symm (SmallDiagram.tripod.legIndex l)).symm.trans
    (Equiv.symm_apply_apply SmallDiagram.tripod.legIndex l)

/-- The pairing of the tripod whose vertex is numbered, whose slots are permuted by `σ` and
whose legs, numbered along the loop, are then permuted by `τ`: the slot `i` is joined to the leg
`τ (σ⁻¹ i)`. -/
theorem tripod_map_pair (e : SmallDiagram.tripod.V ≃ Fin 1) (σ τ : Equiv.Perm (Fin 3))
    (x : HalfEdge (Fin 1) (Fin 3)) :
    (SmallDiagram.tripod.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e σ) (SmallDiagram.tripod.legIndex.trans τ))).pair x =
      Sum.elim (fun p => Sum.inr (τ (σ.symm p.2))) (fun l => Sum.inl (0, σ (τ.symm l))) x := by
  rcases x with ⟨v, i⟩ | l
  · have h1 : (Equiv.sumCongr (Equiv.prodCongr e σ) (SmallDiagram.tripod.legIndex.trans τ))
        (Sum.inl ((), σ.symm i)) = Sum.inl (v, i) := by
      change Sum.inl (e (), σ (σ.symm i)) = _
      rw [Equiv.apply_symm_apply, Subsingleton.elim (e ()) v]
    have h2 := Diagram.map_pair_apply
      (Equiv.sumCongr (Equiv.prodCongr e σ) (SmallDiagram.tripod.legIndex.trans τ))
      SmallDiagram.tripod.graph (Sum.inl ((), σ.symm i))
    rw [h1] at h2
    rw [h2]
    change Sum.inr (τ (SmallDiagram.tripod.legIndex (σ.symm i))) = Sum.inr (τ (σ.symm i))
    rw [tripod_legIndex]
  · have h1 : (Equiv.sumCongr (Equiv.prodCongr e σ) (SmallDiagram.tripod.legIndex.trans τ))
        (Sum.inr (τ.symm l)) = Sum.inr l := by
      change Sum.inr (τ (SmallDiagram.tripod.legIndex (τ.symm l))) = _
      rw [tripod_legIndex, Equiv.apply_symm_apply]
    have h2 := Diagram.map_pair_apply
      (Equiv.sumCongr (Equiv.prodCongr e σ) (SmallDiagram.tripod.legIndex.trans τ))
      SmallDiagram.tripod.graph (Sum.inr (τ.symm l))
    rw [h1] at h2
    rw [h2]
    change Sum.inl (e (), σ (τ.symm l)) = Sum.inl (0, σ (τ.symm l))
    rw [Subsingleton.elim (e ()) 0]

/-- The pairing of the tripod in which the half-edges in the slots `i` and `j` have exchanged
their places. -/
theorem tripod_conj_pair (i j : Fin 3) (x : HalfEdge (Fin 1) (Fin 3)) :
    (Diagram.tripod.conj (Equiv.swap (Sum.inl (0, i)) (Sum.inl (0, j)))).pair x =
      Sum.elim (fun p => Sum.inr (Equiv.swap i j p.2)) (fun l => Sum.inl (0, Equiv.swap i j l))
        x := by
  revert i j x
  decide

/-- The tripod with its vertex and its legs numbered is the tripod on the standard vertices. -/
theorem tripod_map_refl (e : SmallDiagram.tripod.V ≃ Fin 1) :
    SmallDiagram.tripod.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) SmallDiagram.tripod.legIndex) =
      Diagram.tripod := by
  ext x
  refine (tripod_map_pair e (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3)) x).trans ?_
  rcases x with ⟨v, i⟩ | l
  · rfl
  · rfl

/-- The numbered tripod in which the slots `0` and `1` are exchanged is the tripod with the
cyclic order at its vertex reversed. -/
theorem tripod_map_swap (e : SmallDiagram.tripod.V ≃ Fin 1) :
    SmallDiagram.tripod.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.swap (0 : Fin 3) 1))
          SmallDiagram.tripod.legIndex) =
      Diagram.tripod.conj (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1))) := by
  ext x
  refine (tripod_map_pair e (Equiv.swap (0 : Fin 3) 1) (Equiv.refl (Fin 3)) x).trans
    ((tripod_conj_pair 0 1 x).trans ?_).symm
  rcases x with ⟨v, i⟩ | l
  · rfl
  · rfl

/-- The numbered tripod whose legs are numbered in the opposite direction is the tripod in which
the slots `0` and `2` are exchanged. -/
theorem tripod_map_rev (e : SmallDiagram.tripod.V ≃ Fin 1) :
    SmallDiagram.tripod.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3)))
          (SmallDiagram.tripod.legIndex.trans Fin.revPerm)) =
      Diagram.tripod.conj (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 2))) := by
  have hrev : ∀ l : Fin 3, (Fin.revPerm : Equiv.Perm (Fin 3)) l = Equiv.swap 0 2 l := by decide
  have hrev' : ∀ l : Fin 3, (Fin.revPerm : Equiv.Perm (Fin 3)).symm l = Equiv.swap 0 2 l := by
    decide
  ext x
  refine (tripod_map_pair e (Equiv.refl (Fin 3)) Fin.revPerm x).trans
    ((tripod_conj_pair 0 2 x).trans ?_).symm
  rcases x with ⟨v, i⟩ | l
  · exact congrArg Sum.inr (hrev i).symm
  · exact congrArg (fun l => Sum.inl (0, l)) (hrev' l).symm

/-- The vectors dual to the standard basis of the rotation algebra for the dot product are the
vectors of the basis. -/
theorem dualVec_dotForm_rotationBasis (a : Fin 3) :
    dualVec dotForm rotationBasis.basis a = rotationBasis.basis a := by
  unfold dualVec
  simp only [casimirMatrix_dotForm_rotationBasis]
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl, one_smul]
  · intro s _ hs
    rw [if_neg hs, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The tensor of the tripod for the rotation algebra with the dot product: minus the triple
product of the three basis vectors. -/
theorem tensorCoeff_rotation_tripod (a : Fin 3 → Fin 3) :
    rotation.tensorCoeff dotForm rotationBasis Diagram.tripod a =
      -(crossProduct (Pi.single (a 0) (1 : ℚ)) (Pi.single (a 1) 1) ⬝ᵥ Pi.single (a 2) 1) := by
  rw [tensorCoeff_tripod isMetrized_rotation_dotForm rotationBasis
    (isMetrized_rotation_dotForm.isUnit_det_toMatrix _) a]
  simp only [dualVec_dotForm_rotationBasis]
  simp only [rotationBasis_degree, Diagram.ksgn_zero_right, one_mul,
    rotationBasis_basis, Pi.basisFun_apply, rotation_bracket, dotForm_apply]

/-- Let `a`, `b`, `c` satisfy the relations of the rotation algebra, `[a, b] = c`, `[b, c] = a`,
`[c, a] = b`. Then the alternating sum of the six products of `a`, `b`, `c` is
`a² + b² + c²`. -/
theorem alternating_sum_of_rotation_relations {A : Type*} [Ring A] (a b c : A)
    (hab : a * b = b * a + c) (hbc : b * c = c * b + a) (hca : c * a = a * c + b) :
    a * (b * c) - a * (c * b) - b * (a * c) + b * (c * a) + c * (a * b) - c * (b * a) =
      a * a + b * b + c * c := by
  have h1 : a * (b * c) - b * (a * c) = c * c := by
    rw [← mul_assoc, ← mul_assoc, hab, add_mul]
    abel
  have h2 : b * (c * a) - c * (b * a) = a * a := by
    rw [← mul_assoc, ← mul_assoc, hbc, add_mul]
    abel
  have h3 : c * (a * b) - a * (c * b) = b * b := by
    rw [← mul_assoc, ← mul_assoc, hca, add_mul]
    abel
  calc a * (b * c) - a * (c * b) - b * (a * c) + b * (c * a) + c * (a * b) - c * (b * a)
      = (a * (b * c) - b * (a * c)) + (b * (c * a) - c * (b * a)) +
          (c * (a * b) - a * (c * b)) := by abel
    _ = a * a + b * b + c * c := by
      rw [h1, h2, h3]
      abel

/-- The image in the enveloping algebra of the rotation algebra of the tensor of the tripod on
the standard vertices: minus the Casimir element `e₀² + e₁² + e₂²`. -/
theorem envelopingValue_rotation_tripod :
    rotation.envelopingValue dotForm rotationBasis Diagram.tripod =
      -(UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] *
          UniversalEnveloping.ι rotation ![0, 0, 1]) := by
  obtain ⟨hab, hbc, hca⟩ := rotation_ι_mul_ι_basis
  have key := alternating_sum_of_rotation_relations _ _ _ hab hbc hca
  have e0 : (Pi.single 0 1 : Fin 3 → ℚ) = ![1, 0, 0] := by
    ext j
    fin_cases j <;> rfl
  have e1 : (Pi.single 1 1 : Fin 3 → ℚ) = ![0, 1, 0] := by
    ext j
    fin_cases j <;> rfl
  have e2 : (Pi.single 2 1 : Fin 3 → ℚ) = ![0, 0, 1] := by
    ext j
    fin_cases j <;> rfl
  have h1 : ∀ a : Fin 3 → Fin 3,
      rotation.tensorCoeff dotForm rotationBasis Diagram.tripod a •
        (List.ofFn fun i => UniversalEnveloping.ι rotation (rotationBasis.basis (a i))).prod =
      (fun i j k : Fin 3 =>
        (-(crossProduct (Pi.single i (1 : ℚ)) (Pi.single j 1) ⬝ᵥ Pi.single k 1)) •
          (UniversalEnveloping.ι rotation (Pi.single i 1) *
            (UniversalEnveloping.ι rotation (Pi.single j 1) *
              UniversalEnveloping.ι rotation (Pi.single k 1)))) (a 0) (a 1) (a 2) := by
    intro a
    rw [tensorCoeff_rotation_tripod, prod_ofFn_three]
    simp only [rotationBasis_basis, Pi.basisFun_apply]
  unfold envelopingValue
  rw [Finset.sum_congr rfl fun a _ => h1 a]
  refine (sum_fin_three_arrow_add (M := UniversalEnveloping rotation) (fun i j k : Fin 3 =>
    (-(crossProduct (Pi.single i (1 : ℚ)) (Pi.single j 1) ⬝ᵥ Pi.single k 1)) •
      (UniversalEnveloping.ι rotation (Pi.single i 1) *
        (UniversalEnveloping.ι rotation (Pi.single j 1) *
          UniversalEnveloping.ι rotation (Pi.single k 1))))).trans ?_
  simp only [Fin.sum_univ_three, e0, e1, e2]
  rw [← key]
  simp [cross_apply]
  abel

/-- The image in the enveloping algebra of the rotation algebra of the tensor of the tripod, for
any numbering of its vertex and the numbering of its legs along the Wilson loop: minus the
Casimir element `e₀² + e₁² + e₂²`. -/
theorem envelopingValue_rotation_tripod_map {n : ℕ} (e : SmallDiagram.tripod.V ≃ Fin n) :
    rotation.envelopingValue dotForm rotationBasis (SmallDiagram.tripod.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) SmallDiagram.tripod.legIndex)) =
      -(UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] *
          UniversalEnveloping.ι rotation ![0, 0, 1]) := by
  obtain rfl : n = 1 := by
    have h := Fintype.card_congr e
    rw [Fintype.card_fin] at h
    exact h.symm
  rw [tripod_map_refl e]
  exact envelopingValue_rotation_tripod

/-- With the cyclic order at the vertex of the tripod reversed, its image in the enveloping
algebra of the rotation algebra is the Casimir element `e₀² + e₁² + e₂²`. -/
theorem envelopingValue_rotation_tripod_map_swap {n : ℕ} (e : SmallDiagram.tripod.V ≃ Fin n) :
    rotation.envelopingValue dotForm rotationBasis (SmallDiagram.tripod.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.swap (0 : Fin 3) 1))
          SmallDiagram.tripod.legIndex)) =
      UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1] := by
  obtain rfl : n = 1 := by
    have h := Fintype.card_congr e
    rw [Fintype.card_fin] at h
    exact h.symm
  exact (congrArg (rotation.envelopingValue dotForm rotationBasis) (tripod_map_swap e)).trans
    ((envelopingValue_conj_swap_slots isMetrized_rotation_dotForm rotationBasis Diagram.tripod 0
      (by decide)).trans ((congrArg Neg.neg envelopingValue_rotation_tripod).trans (neg_neg _)))

/-- With the legs of the tripod numbered in the direction opposite to the Wilson loop, its image
in the enveloping algebra of the rotation algebra is the Casimir element `e₀² + e₁² + e₂²`. -/
theorem envelopingValue_rotation_tripod_map_rev {n : ℕ} (e : SmallDiagram.tripod.V ≃ Fin n) :
    rotation.envelopingValue dotForm rotationBasis (SmallDiagram.tripod.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3)))
          (SmallDiagram.tripod.legIndex.trans Fin.revPerm))) =
      UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1] := by
  obtain rfl : n = 1 := by
    have h := Fintype.card_congr e
    rw [Fintype.card_fin] at h
    exact h.symm
  exact (congrArg (rotation.envelopingValue dotForm rotationBasis) (tripod_map_rev e)).trans
    ((envelopingValue_conj_swap_slots isMetrized_rotation_dotForm rotationBasis Diagram.tripod 0
      (by decide)).trans ((congrArg Neg.neg envelopingValue_rotation_tripod).trans (neg_neg _)))

/-- The Casimir element `e₀² + e₁² + e₂²` of the enveloping algebra of the rotation algebra is
not equal to its negative, so that the images of the tripod and of the tripod with a reversed
orientation are different. -/
theorem rotation_casimir_ne_neg :
    UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1] ≠
      -(UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] *
          UniversalEnveloping.ι rotation ![0, 0, 1]) := by
  intro h
  have h2 : (2 : ℚ) •
      (UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] *
          UniversalEnveloping.ι rotation ![0, 0, 1]) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact rotation_casimir_ne_zero ((smul_eq_zero.mp h2).resolve_left (by norm_num))

end Witness

end LieSuperalgebraB
