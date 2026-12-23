import Canon.Lemmas.LieSuper.Ladder.MercedesCasimir
import Canon.Lemmas.LieSuper.ClosedEnveloping
import Canon.Lemmas.LieSuper.RotationTripod

/-!
# The universal weight system on graphs with three legs and the Casimir element

The universal weight system of a metrized Lie superalgebra `g` sends a connected graph with three
legs, attached to the Wilson loop, to the product in `U(g)` of the three factors of the tensor of
the graph. This file computes with such products in any algebra `A` with a linear map `ρ` from
`g` that sends the bracket to the supercommutator, such as `U(g)` itself or the matrices of a
representation: for the tensor of the tripod, and a Lie superalgebra whose Killing form is `2 t`
times the form, the product is `t` times the image of the Casimir element. In particular it
vanishes when the Killing form is zero.

A linear functional on `U(g)` composed with the universal weight system is a linear map on the
space of closed diagrams over the rational numbers; its value on a combination of connected graphs
with three legs attached to the loop is computed from the tensor of the combination.

## Main definitions

* `LieSuperalgebraB.mulThree`: the linear map on the coordinates of a tensor with three factors
  that applies `ρ` to the factors and multiplies the values.

## Main results

* `LieSuperalgebraB.mulThree_tensorCoeff_tripod_eq`: the product of the factors of the tensor of
  the tripod is `t` times the image of the Casimir element.
* `LieSuperalgebraB.exists_linearMap_comp_closedUniversalWeightSystem`: a functional on `U(g)`
  composed with the universal weight system is defined on the space of closed diagrams.
* `LieSuperalgebraB.map_attachLoop_of_closedUniversalWeightSystem`: its value on a combination
  of connected graphs with three legs attached to the loop.
-/

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

section General

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [Ring A] [Algebra K A]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The linear map on the coordinates of a tensor with three factors that applies a linear map
`ρ` with values in an algebra to the factors and multiplies the three values. -/
noncomputable def mulThree (b : Module.Basis ι K L) (ρ : L →ₗ[K] A) :
    ((Fin 3 → ι) → K) →ₗ[K] A :=
  ∑ a : Fin 3 → ι, (LinearMap.proj a : ((Fin 3 → ι) → K) →ₗ[K] K).smulRight
    (List.ofFn fun i => ρ (b (a i))).prod

omit [DecidableEq ι] in
/-- The value of the linear map `mulThree`. -/
theorem mulThree_apply (b : Module.Basis ι K L) (ρ : L →ₗ[K] A) (f : (Fin 3 → ι) → K) :
    mulThree b ρ f = ∑ a : Fin 3 → ι, f a • (List.ofFn fun i => ρ (b (a i))).prod := by
  simp [mulThree, LinearMap.sum_apply]

/-- A linear map with values in an algebra applied to the three factors of the tensor of the
tripod, and the product of the values: the third factor is the bracket of the dual vectors of
the first two. -/
theorem mulThree_tensorCoeff_tripod (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (ρ : L →ₗ[K] A) :
    mulThree b.basis ρ (g.tensorCoeff B b tripod) =
      -∑ i, ∑ j, (ksgn K (b.degree i) (b.degree i) * ksgn K (b.degree j) (b.degree j) *
        ksgn K (b.degree i) (b.degree j)) •
        (ρ (b.basis i) * ρ (b.basis j) *
          ρ (g.bracket (dualVec B b.basis i) (dualVec B b.basis j))) := by
  have hG := h.isUnit_det_toMatrix b.basis
  rw [mulThree_apply]
  set f : ι → ι → ι → A := fun i j k =>
    (ksgn K (b.degree i) (b.degree j) * ksgn K (b.degree i) (b.degree k) *
      ksgn K (b.degree j) (b.degree k) *
      -B (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) (dualVec B b.basis k)) •
      (ρ (b.basis i) * ρ (b.basis j) * ρ (b.basis k)) with hf
  have hterm : ∀ a : Fin 3 → ι, g.tensorCoeff B b tripod a •
      (List.ofFn fun i => ρ (b.basis (a i))).prod = f (a 0) (a 1) (a 2) := by
    intro a
    rw [tensorCoeff_tripod h b hG a]
    simp [hf, List.ofFn_succ, mul_assoc]
  rw [Finset.sum_congr rfl fun a _ => hterm a, sum_fin_three_arrow_add f,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hU : g.bracket (dualVec B b.basis i) (dualVec B b.basis j) ∈
      g.part (b.degree i + b.degree j) :=
    g.bracket_mem _ _ _ _ (RungCalc.dual_mem h b i) (RungCalc.dual_mem h b j)
  have key := congrArg ((LinearMap.mulLeft K (ρ (b.basis i) * ρ (b.basis j))) ∘ₗ ρ)
    (RungCalc.sum_coord_smul h b hU
      (fun x => ksgn K (b.degree i) x * ksgn K (b.degree j) x))
  simp only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.mulLeft_apply] at key
  rw [← ksgn_mul_add_mul_add (K := K), mul_smul, ← key, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hf]
  rw [smul_smul, ← neg_smul]
  congr 1
  ring

/-- The contraction of the Casimir tensor with the bracket under a linear map `ρ` with values in
an algebra that sends the bracket to the supercommutator: for a metrized Lie superalgebra whose
Killing form is `2 t` times the form, the sum over two vectors of a homogeneous basis of the
products of their images and the image of the bracket of their dual vectors is `-t` times the
image of the Casimir element. -/
theorem sum_mul_mul_bracket_dual (h2 : (2 : K) ≠ 0) (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) {ρ : L →ₗ[K] A}
    (hρ : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j →
      ρ (g.bracket x y) = ρ x * ρ y - (-1 : K) ^ (i.val * j.val) • (ρ y * ρ x)) {t : K}
    (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y) :
    ∑ i, ∑ j, (ksgn K (b.degree i) (b.degree i) * ksgn K (b.degree j) (b.degree j) *
        ksgn K (b.degree i) (b.degree j)) •
        (ρ (b.basis i) * ρ (b.basis j) *
          ρ (g.bracket (dualVec B b.basis i) (dualVec B b.basis j))) =
      -(t • ∑ c, ksgn K (b.degree c) (b.degree c) •
        (ρ (b.basis c) * ρ (dualVec B b.basis c))) := by
  set β : L →ₗ[K] L →ₗ[K] A := (LinearMap.mul K A).compl₁₂ ρ ρ with hβdef
  have hβ : ∀ x y, β x y = ρ x * ρ y := fun _ _ => rfl
  set S := ∑ i, ∑ j, (ksgn K (b.degree i) (b.degree i) * ksgn K (b.degree j) (b.degree j) *
    ksgn K (b.degree i) (b.degree j)) •
    (ρ (b.basis i) * ρ (b.basis j) *
      ρ (g.bracket (dualVec B b.basis i) (dualVec B b.basis j))) with hS
  -- the sum with the two vectors exchanged
  have hswap : S = ∑ i, ∑ j, -((ksgn K (b.degree i) (b.degree i) *
      ksgn K (b.degree j) (b.degree j)) •
      (ρ (b.basis j) * ρ (b.basis i) *
        ρ (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)))) := by
    rw [hS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [RungCalc.bracket_swap (RungCalc.dual_mem h b j) (RungCalc.dual_mem h b i), map_neg,
      map_smul, mul_neg, mul_smul_comm, smul_neg, smul_smul,
      ksgn_comm (R := K) (b.degree j) (b.degree i),
      show ksgn K (b.degree j) (b.degree j) * ksgn K (b.degree i) (b.degree i) *
          ksgn K (b.degree i) (b.degree j) * ksgn K (b.degree i) (b.degree j) =
        ksgn K (b.degree i) (b.degree i) * ksgn K (b.degree j) (b.degree j) by
        linear_combination (ksgn K (b.degree j) (b.degree j) * ksgn K (b.degree i) (b.degree i)) *
          ksgn_mul_self (R := K) (b.degree i) (b.degree j)]
  -- twice the sum, through the brackets of the vectors of the basis
  have htwo : (2 : K) • S = ∑ i, ksgn K (b.degree i) (b.degree i) •
      ∑ j, (ksgn K (b.degree j) (b.degree j) * ksgn K (b.degree i) (b.degree j)) •
        β (g.bracket (b.basis i) (b.basis j))
          (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) := by
    rw [two_smul]
    nth_rewrite 2 [hswap]
    rw [hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hβ, hρ _ _ _ _ (b.mem_part i) (b.mem_part j), neg_one_pow_val_mul, sub_mul,
      smul_mul_assoc, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, sub_eq_add_neg,
      show ksgn K (b.degree i) (b.degree i) * (ksgn K (b.degree j) (b.degree j) *
          ksgn K (b.degree i) (b.degree j)) * ksgn K (b.degree i) (b.degree j) =
        ksgn K (b.degree i) (b.degree i) * ksgn K (b.degree j) (b.degree j) by
        linear_combination (ksgn K (b.degree i) (b.degree i) * ksgn K (b.degree j) (b.degree j)) *
          ksgn_mul_self (R := K) (b.degree i) (b.degree j), mul_assoc]
  -- the bracket with a dual vector moves to the other factor of the Casimir tensor
  have hmove : ∀ i, ∑ j, (ksgn K (b.degree j) (b.degree j) * ksgn K (b.degree i) (b.degree j)) •
      β (g.bracket (b.basis i) (b.basis j))
        (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) =
      -∑ j, ksgn K (b.degree j) (b.degree j) •
        β (g.bracket (b.basis i) (g.bracket (dualVec B b.basis i) (b.basis j)))
          (dualVec B b.basis j) := by
    intro i
    have key := RungCalc.sum_bracket_dual h b ((β.comp (g.bracket (b.basis i))).flip)
      (fun x => ksgn K x x * ksgn K (b.degree i) x) (RungCalc.dual_mem h b i)
    simp only [LinearMap.flip_apply, LinearMap.comp_apply] at key
    rw [key]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rcases RungCalc.zmod_two (b.degree i) with e | e <;>
      rcases RungCalc.zmod_two (b.degree j) with e' | e' <;> simp [e, e', ksgn]
  -- the Casimir operator of the adjoint action
  have hcas : ∀ u v : L, ∑ i, ksgn K (b.degree i) (b.degree i) •
      β (g.bracket (b.basis i) (g.bracket (dualVec B b.basis i) u)) v = (2 * t) • β u v := by
    intro u v
    have key := RungCalc.sum_dual_symm h b
      ((g.bracket.compl₂ (g.bracket.flip u)).compr₂ (β.flip v)) (fun _ => 1)
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.flip_apply, one_mul,
      one_smul] at key
    have e2 := congrArg (fun z => β z v) (RungCalc.sum_dual_bracket_bracket h b ht u)
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply] at e2
    rw [← key]
    exact e2
  have hfin : (2 : K) • S = (2 : K) • -(t • ∑ c, ksgn K (b.degree c) (b.degree c) •
      (ρ (b.basis c) * ρ (dualVec B b.basis c))) := by
    rw [htwo]
    have e1 : ∀ i, ksgn K (b.degree i) (b.degree i) •
        ∑ j, (ksgn K (b.degree j) (b.degree j) * ksgn K (b.degree i) (b.degree j)) •
          β (g.bracket (b.basis i) (b.basis j))
            (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) =
        -∑ j, ksgn K (b.degree j) (b.degree j) • (ksgn K (b.degree i) (b.degree i) •
          β (g.bracket (b.basis i) (g.bracket (dualVec B b.basis i) (b.basis j)))
            (dualVec B b.basis j)) := by
      intro i
      rw [hmove i, smul_neg, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_neg_distrib, Finset.sum_comm,
      smul_neg, Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, hcas, hβ, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  exact smul_right_injective A h2 hfin

/-- **The product of the factors of the tensor of the tripod.** Let `ρ` be a linear map from a
metrized Lie superalgebra, whose Killing form is `2 t` times the form, to an algebra, that sends
the bracket to the supercommutator. Applied to the three factors of the tensor of the tripod,
with the product of the values, it gives `t` times the image of the Casimir element: the sum of
the products of the images of the vectors of a homogeneous basis and of their dual vectors, with
the signs of the degrees. -/
theorem mulThree_tensorCoeff_tripod_eq (h2 : (2 : K) ≠ 0) (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) {ρ : L →ₗ[K] A}
    (hρ : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j →
      ρ (g.bracket x y) = ρ x * ρ y - (-1 : K) ^ (i.val * j.val) • (ρ y * ρ x)) {t : K}
    (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y) :
    mulThree b.basis ρ (g.tensorCoeff B b tripod) =
      t • ∑ c, ksgn K (b.degree c) (b.degree c) • (ρ (b.basis c) * ρ (dualVec B b.basis c)) := by
  rw [mulThree_tensorCoeff_tripod h b ρ, sum_mul_mul_bracket_dual h2 h b hρ ht, neg_neg]

end General

section Closed

open LieSuper TangleDiagram

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- A linear functional on `U(g)` composed with the universal weight system is defined on the
space of closed diagrams with coefficients in any ring `k` over which the field is an algebra:
there is a `k`-linear map on the space of closed diagrams whose value on the class of a diagram
is the functional applied to the value of the universal weight system. -/
theorem exists_linearMap_comp_closedUniversalWeightSystem (k : Type*) [CommRing k] [Algebra k K]
    (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (η : UniversalEnveloping g →ₗ[K] K) :
    ∃ Φ : ClosedSpace k →ₗ[k] K, ∀ D : TangleDiagram Unit,
      Φ (TangleSpace.of k _ D) = η (g.closedUniversalWeightSystem B (TangleSpace.of _ _ D)) :=
  ⟨TangleSpace.lift (fun D => η (g.closedUniversalWeightSystem B (TangleSpace.of _ _ D)))
    (fun _ _ hDE => by rw [closedUniversalWeightSystem_iso hDE])
    (fun D v _ _ hij => by rw [closedUniversalWeightSystem_swapSlots D v hij, map_neg])
    (fun D _ _ hD hvw => by rw [closedUniversalWeightSystem_ihx D hD hvw, map_add])
    (fun D _ _ _ _ _ hpq _ hl => by rw [closedUniversalWeightSystem_fuse D hpq hl, map_sub])
    (fun _ _ _ hs _ => absurd hs (by simp)),
  fun D => TangleSpace.lift_of _ _ _ _ _ _ D⟩

/-- The universal weight system on a graph with three legs, all of whose trivalent vertices are
joined to legs, attached to the Wilson loop with the legs in the order `0, 1, 2`: the sum over
the labellings of the legs of the coefficient of the tensor of the graph times the product in
`U(g)` of the three vectors. -/
theorem closedUniversalWeightSystem_withGraph (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {n : ℕ} (E : Diagram (Fin n) (Fin 3)) (hl : E.LegLinked) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ (mercedesDiagram.withGraph E hl)) =
      mulThree b.basis (UniversalEnveloping.ι g) (g.tensorCoeff B b E) := by
  rw [closedUniversalWeightSystem_eq_envelopingValue h b _ (Equiv.refl (Fin n)), mulThree_apply]
  refine congrArg (g.envelopingValue B b (n := n) (m := 3)) ?_
  set D' : TangleDiagram Unit := mercedesDiagram.withGraph E hl with hD'
  have hs : ∀ l : Fin 3, D'.legIndex.symm l = l := by
    intro l
    fin_cases l <;> rfl
  have hx : ∀ x : Fin 3, D'.legIndex x = x := fun x =>
    (D'.legIndex.symm_apply_eq.mp (hs x)).symm
  have he : ∀ y : HalfEdge (Fin n) (Fin 3),
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin 3))) D'.legIndex) y =
        y := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact congrArg Sum.inr (hx l)
  have he' : ∀ y : HalfEdge (Fin n) (Fin 3),
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin 3)))
        D'.legIndex).symm y = y := fun y => (Equiv.symm_apply_eq _).mpr (he y).symm
  refine Diagram.ext fun x => ?_
  rw [Diagram.map_pair]
  exact (he _).trans (congrArg E.pair (he' x))

/-- A linear functional on `U(g)` composed with the universal weight system, on a combination of
connected graphs with three legs attached to the Wilson loop: the three factors of the tensor of
the combination are multiplied in `U(g)` and the functional is applied. -/
theorem map_attachLoop_of_closedUniversalWeightSystem (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) {η : UniversalEnveloping g →ₗ[K] K}
    {Φ : ClosedSpace ℚ →ₗ[ℚ] K}
    (hΦ : ∀ D : TangleDiagram Unit,
      Φ (TangleSpace.of ℚ _ D) = η (g.closedUniversalWeightSystem B (TangleSpace.of _ _ D)))
    {x : Space ℚ (Fin 3)} (hx : x ∈ connSubmodule ℚ (Fin 3)) :
    Φ (attachLoop ℚ x) =
      η (mulThree b.basis (UniversalEnveloping.ι g) (g.diagramTensor ℚ B b 3 x)) := by
  have key : Set.EqOn (Φ.comp (attachLoop ℚ))
      (((η.comp (mulThree b.basis (UniversalEnveloping.ι g))).restrictScalars ℚ).comp
        (g.diagramTensor ℚ B b 3)) (connSubmodule ℚ (Fin 3)) := by
    refine LinearMap.eqOn_span ?_
    rintro x ⟨n', D', hD', rfl⟩
    show Φ (attachLoop ℚ (Space.of ℚ n' D')) =
      η (mulThree b.basis (UniversalEnveloping.ι g) (g.diagramTensor ℚ B b 3 (Space.of ℚ n' D')))
    have hT : g.diagramTensor ℚ B b 3 (Space.of ℚ n' D') = g.tensorCoeff B b D' := by
      unfold diagramTensor
      rw [dif_pos h]
      exact Space.lift_of _ _ _ _ n' D'
    have hl : D'.LegLinked := fun v => ⟨(0 : Fin 3), hD'.2 _ _⟩
    have e1 : attachLoop ℚ (Space.of ℚ n' D') =
        TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle) (mercedesDiagram.withGraph D' hl) := by
      rw [← Diagram.cls_fin (R := ℚ) n' D']
      exact TangleSpace.ofGraph_cls (fun _ : Unit => SiteKind.circle) mercedesDiagram D' hl
    rw [hT, e1, hΦ, closedUniversalWeightSystem_withGraph h b D' hl]
  exact key hx

end Closed

end LieSuperalgebraB
