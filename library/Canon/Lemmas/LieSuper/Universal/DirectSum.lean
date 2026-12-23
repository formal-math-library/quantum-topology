import Canon.Lemmas.LieSuper.Universal.MercedesCasimir
import Canon.Lemmas.LieSuper.Ladder.DirectSum

/-!
# The universal weight system of a direct sum of simple Lie superalgebras on `u · t₁`

Let `g` be a metrized Lie superalgebra isomorphic to a direct sum of simple Lie superalgebras
`s k`. On a connected graph with three legs attached to the Wilson loop, the universal weight
system of `g` is the sum over `k` of the products in `U(g)` of the factors of the tensor of the
graph for `s k`. For the vertex action of an element `u` of Vogel's algebra `Λ` on the
Mercedes-Benz diagram `t₁` the tensor for `s k` is the value of the character of `s k` at `u`
times the tensor of the tripod, and the product of the factors of the tensor of the tripod is
zero when the Killing form of `s k` is zero. Hence every linear functional on `U(g)` composed
with the universal weight system of `g` vanishes on `u · t₁` as soon as, for every summand, the
character vanishes at `u` or the Killing form is zero.

## Main results

* `LieSuperalgebraB.map_mercedesAct_eq_sum_of_closedUniversalWeightSystem`: the value on `u · t₁`
  as a sum over the summands.
* `LieSuperalgebraB.map_mercedesAct_eq_zero_of_closedUniversalWeightSystem`: it is zero when for
  every summand the character vanishes at `u` or the Killing form is zero.
-/

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram LieSuper

section PiBasis

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ] {V : σ → Type*}
  [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
  {J : σ → Type*} [∀ k, Fintype (J k)] {A : Type*} [Ring A] [Algebra K A]

/-- The linear map that applies a linear map `ρ` from a direct sum to an algebra to the three
factors of a tensor and multiplies the values, on the coordinates in a basis made of bases of
the summands of a tensor that has no coefficient at basis vectors of two summands: the sum over
the summands of the maps of the restrictions of `ρ`. -/
theorem mulThree_pi_basis (b : ∀ k, Module.Basis (J k) K (V k))
    (ρ : (∀ k, V k) →ₗ[K] A) (T : (Fin 3 → Σ k, J k) → K)
    (hT : ∀ a : Fin 3 → Σ k, J k, (∃ l l', (a l).1 ≠ (a l').1) → T a = 0) :
    mulThree (Pi.basis b) ρ T =
      ∑ k, mulThree (b k) (ρ ∘ₗ LinearMap.single K V k) fun a => T (Sigma.mk k ∘ a) := by
  rw [mulThree_apply]
  simp only [mulThree_apply]
  rw [← Fintype.sum_sigma' (f := fun (k : σ) (a : Fin 3 → J k) => T (Sigma.mk k ∘ a) •
      (List.ofFn fun i => (ρ ∘ₗ LinearMap.single K V k) (b k (a i))).prod)]
  symm
  refine Fintype.sum_of_injective (fun ka : Σ k, (Fin 3 → J k) => Sigma.mk ka.1 ∘ ka.2)
    ?_ _ _ (fun a ha => ?_) (fun ka => ?_)
  · rintro ⟨k, a⟩ ⟨k', a'⟩ hka
    have h0 := congrFun hka 0
    obtain rfl : k = k' := congrArg Sigma.fst h0
    have : a = a' := funext fun l => sigma_mk_injective (congrFun hka l)
    rw [this]
  · by_cases hc : ∃ l l', (a l).1 ≠ (a l').1
    · rw [hT a hc, zero_smul]
    · exfalso
      have hk : ∀ l, (a l).1 = (a 0).1 := fun l => by
        by_contra hne
        exact hc ⟨l, 0, hne⟩
      obtain ⟨a', ha'⟩ := exists_eq_sigma_mk_comp a _ hk
      exact ha ⟨⟨_, a'⟩, ha'.symm⟩
  · obtain ⟨k, a⟩ := ka
    simp only [Function.comp_apply, Pi.basis_apply, LinearMap.comp_apply,
      LinearMap.single_apply]

end PiBasis

section Main

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L]
  {σ : Type*} [Fintype σ] [DecidableEq σ] {V : σ → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module K (V k)] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {η : UniversalEnveloping g →ₗ[K] K} {Φ : ClosedSpace ℚ →ₗ[ℚ] K}
  (s : ∀ k, LieSuperalgebraB K (V k))

omit [Algebra ℚ K] [FiniteDimensional K L] [Fintype σ] in
/-- The canonical map to `U(g)`, restricted to a summand of a direct sum isomorphic to `g`,
sends the bracket of the summand to the supercommutator. -/
theorem ι_comp_symm_single_bracket (e : L ≃ₗ[K] ∀ k, V k)
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ (pi s).part i)
    (hb : ∀ x y : L, e (g.bracket x y) = (pi s).bracket (e x) (e y)) (k : σ) (i j : ZMod 2)
    (x y : V k) (hx : x ∈ (s k).part i) (hy : y ∈ (s k).part j) :
    (UniversalEnveloping.ι g ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
        ((s k).bracket x y) =
      (UniversalEnveloping.ι g ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k) x *
        (UniversalEnveloping.ι g ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k) y -
      (-1 : K) ^ (i.val * j.val) •
        ((UniversalEnveloping.ι g ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k) y *
          (UniversalEnveloping.ι g ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ
            LinearMap.single K V k) x) := by
  have hs := symm_mem_part_of_linearEquiv e hp
  simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearEquiv.coe_coe]
  rw [← pi_bracket_single_single s k x y, symm_bracket_of_linearEquiv e hb,
    UniversalEnveloping.ι_mul_ι (hs i _ (single_mem_part_pi s k hx))
      (hs j _ (single_mem_part_pi s k hy)), add_sub_cancel_left]

/-- **The universal weight system of a direct sum on a connected graph put on the Wilson loop.**
Let `g` be a Lie superalgebra of finite dimension, isomorphic to the direct sum of simple Lie
superalgebras `s k`, metrized by a form `B`. A linear functional on `U(g)` composed with the
universal weight system of `g` takes, on a combination of connected graphs with three legs put on
the Wilson loop, the sum over `k` of its values on the products in `U(g)` of the three factors of
the tensors of the combination for the summands `s k`, with the restrictions of `B`. -/
theorem map_attachLoop_eq_sum_of_closedUniversalWeightSystem {J : σ → Type*}
    [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] (hs : ∀ k, (s k).IsSimple)
    (e : L ≃ₗ[K] ∀ k, V k)
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ (pi s).part i)
    (hb : ∀ x y : L, e (g.bracket x y) = (pi s).bracket (e x) (e y))
    (h : g.IsMetrized B)
    (hΦ : ∀ D : TangleDiagram Unit,
      Φ (TangleSpace.of ℚ _ D) = η (g.closedUniversalWeightSystem B (TangleSpace.of _ _ D)))
    (b : ∀ k, (s k).HomogeneousBasis (J k)) {x : Space ℚ (Fin 3)}
    (hx : x ∈ connSubmodule ℚ (Fin 3)) :
    Φ (attachLoop ℚ x) =
      ∑ k, η (mulThree (b k).basis
        (UniversalEnveloping.ι g ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
        ((s k).diagramTensor ℚ
          (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
            ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) (b k) 3 x)) := by
  have h' := h.of_linearEquiv e hp hb
  have horth : ∀ k l : σ, k ≠ l → ∀ (x : V k) (y : V l),
      (B.comp (e.symm : (∀ k, V k) →ₗ[K] L) (e.symm : (∀ k, V k) →ₗ[K] L))
        (Pi.single k x) (Pi.single l y) = 0 :=
    fun _ _ hkl => form_single_single_of_ne s hs h'.invariant hkl
  rw [map_attachLoop_of_closedUniversalWeightSystem h
    ((HomogeneousBasis.pi b).mapEquiv e.symm (symm_mem_part_of_linearEquiv e hp)) hΦ hx,
    diagramTensor_mapEquiv_symm ℚ B e hp hb (HomogeneousBasis.pi b) 3]
  have e1 : mulThree ((HomogeneousBasis.pi b).mapEquiv e.symm
      (symm_mem_part_of_linearEquiv e hp)).basis (UniversalEnveloping.ι g) =
      mulThree (Pi.basis fun k => (b k).basis)
        (UniversalEnveloping.ι g ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L)) := by
    refine LinearMap.ext fun T => ?_
    rw [mulThree_apply, mulThree_apply]
    rfl
  rw [e1, mulThree_pi_basis _ _ _ fun a ⟨l, l', hll⟩ =>
    diagramTensor_pi_eq_zero ℚ h' horth b hx a hll, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e2 : (fun a : Fin 3 → J k =>
      (pi s).diagramTensor ℚ
        (B.comp (e.symm : (∀ k, V k) →ₗ[K] L) (e.symm : (∀ k, V k) →ₗ[K] L))
        (HomogeneousBasis.pi b) 3 x (Sigma.mk k ∘ a)) =
      (s k).diagramTensor ℚ
        (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
          ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) (b k) 3 x :=
    funext fun a => diagramTensor_pi_comp ℚ h' horth b (by norm_num) hx k a
  rw [e2]
  rfl

omit [Algebra ℚ K] [Fintype σ] in
/-- A summand of a direct sum isomorphic to a Lie superalgebra of finite dimension has finite
dimension. -/
theorem finiteDimensional_of_linearEquiv_pi (e : L ≃ₗ[K] ∀ k, V k) (k : σ) :
    FiniteDimensional K (V k) :=
  Module.Finite.of_surjective ((LinearMap.proj k : (∀ k, V k) →ₗ[K] V k) ∘ₗ
    (e : L →ₗ[K] ∀ k, V k)) fun v => ⟨e.symm (Pi.single k v), by simp⟩

/-- **The universal weight system of a direct sum of simple Lie superalgebras on the vertex
action of `Λ` on the Mercedes-Benz diagram.** Let `g` be a Lie superalgebra of finite dimension
over an algebraically closed field, isomorphic to the direct sum of simple Lie superalgebras
`s k`, metrized by a form `B`. A linear functional on `U(g)` composed with the universal weight
system of `g` takes on `u · t₁` the sum over `k` of the value of the character of `s k` at `u`
times its value on the product in `U(g)` of the three factors of the tensor of the tripod for
`s k`, with the restriction of `B`. -/
theorem map_mercedesAct_eq_sum_of_closedUniversalWeightSystem [IsAlgClosed K] {J : σ → Type*}
    [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] (hs : ∀ k, (s k).IsSimple)
    (e : L ≃ₗ[K] ∀ k, V k)
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ (pi s).part i)
    (hb : ∀ x y : L, e (g.bracket x y) = (pi s).bracket (e x) (e y))
    (h : g.IsMetrized B)
    (hΦ : ∀ D : TangleDiagram Unit,
      Φ (TangleSpace.of ℚ _ D) = η (g.closedUniversalWeightSystem B (TangleSpace.of _ _ D)))
    (b : ∀ k, (s k).HomogeneousBasis (J k)) (u : Lambda) :
    Φ (mercedesAct u) =
      ∑ k, (s k).vogelCharacter
          (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
            ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) u *
        η (mulThree (b k).basis
          (UniversalEnveloping.ι g ∘ₗ (e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
          ((s k).tensorCoeff
            (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
              ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) (b k) tripod)) := by
  rw [mercedesAct_eq_attachLoop,
    map_attachLoop_eq_sum_of_closedUniversalWeightSystem s hs e hp hb h hΦ b
      (Lambda.val_mem_conn u)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfin : FiniteDimensional K (V k) := finiteDimensional_of_linearEquiv_pi e k
  have hk := IsMetrized.comp_symm_single s hs e hp hb h k
  have h1 := diagramTensor_act_eq_vogelCharacter_smul_of_isSimple hk (hs k) (b k) u 3 1
    Diagram.tripod Diagram.tripod_connected one_pos
  rw [← Diagram.cls_fin (R := ℚ), Lambda.act_tripod, Diagram.cls_fin,
    diagramTensor_of_isMetrized ℚ hk] at h1
  rw [h1, map_smul, map_smul, smul_eq_mul]

/-- Every linear functional on `U(g)` composed with the universal weight system of a direct sum
of simple Lie superalgebras vanishes on `u · t₁` if, for every summand, the character vanishes
at `u` or the Killing form is zero: in the second case the product in `U(g)` of the three
factors of the tensor of the tripod for the summand is zero. -/
theorem map_mercedesAct_eq_zero_of_closedUniversalWeightSystem [IsAlgClosed K]
    (hs : ∀ k, (s k).IsSimple) (e : L ≃ₗ[K] ∀ k, V k)
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ (pi s).part i)
    (hb : ∀ x y : L, e (g.bracket x y) = (pi s).bracket (e x) (e y))
    (h : g.IsMetrized B)
    (hΦ : ∀ D : TangleDiagram Unit,
      Φ (TangleSpace.of ℚ _ D) =
          η (g.closedUniversalWeightSystem B (TangleSpace.of _ _ D))) (u : Lambda)
    (hu : ∀ k, (s k).vogelCharacter
        (B.comp ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)
          ((e.symm : (∀ k, V k) →ₗ[K] L) ∘ₗ LinearMap.single K V k)) u = 0 ∨
      ∀ x y : V k, (s k).supertrace ((s k).bracket x ∘ₗ (s k).bracket y) = 0) :
    Φ (mercedesAct u) = 0 := by
  have hfin : ∀ k, FiniteDimensional K (V k) := finiteDimensional_of_linearEquiv_pi e
  choose d hd using fun k => nonempty_homogeneousBasis (s k)
  rw [map_mercedesAct_eq_sum_of_closedUniversalWeightSystem s hs e hp hb h hΦ
    (fun k => (hd k).some) u]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases hu k with h0 | h0
  · rw [h0, zero_mul]
  · rw [mulThree_tensorCoeff_tripod_eq two_ne_zero (IsMetrized.comp_symm_single s hs e hp hb h k)
      (hd k).some (ι_comp_symm_single_bracket s e hp hb k) (t := 0)
      fun x y => by rw [h0, mul_zero, zero_mul], zero_smul, map_zero, mul_zero]

end Main

section Semisimple

universe u v

variable {K : Type u} [Field K] [IsAlgClosed K] [Algebra ℚ K] {L : Type v} [AddCommGroup L]
  [Module K L] [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {η : UniversalEnveloping g →ₗ[K] K} {Φ : ClosedSpace ℚ →ₗ[ℚ] K}

/-- **The universal weight systems of the direct sums of simple Lie superalgebras on `u · t₁`.**
Let `u` be an element of `Λ` whose character vanishes for every simple Lie superalgebra of finite
dimension whose Killing form is not zero, with every form that metrizes it. Then every linear
functional on `U(g)` composed with the universal weight system of a Lie superalgebra `g` of
finite dimension that is simple or a direct sum of simple ones, metrized by a form `B`, vanishes
on `u · t₁`, the vertex action of `u` on the Mercedes-Benz diagram: a summand whose Killing form
is not zero contributes the value of its character at `u`, which is zero, and the universal
weight system of a summand whose Killing form is zero vanishes on `t₁`. -/
theorem map_mercedesAct_eq_zero_of_isDirectSumOfSimple (u : Lambda)
    (hu : ∀ (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (s : LieSuperalgebraB K V) (B' : LinearMap.BilinForm K V), s.IsSimple → s.IsMetrized B' →
      (∃ x y : V, s.supertrace (s.bracket x ∘ₗ s.bracket y) ≠ 0) → s.vogelCharacter B' u = 0)
    (hg : g.IsDirectSumOfSimple) (h : g.IsMetrized B)
    (hΦ : ∀ D : TangleDiagram Unit,
      Φ (TangleSpace.of ℚ _ D) = η (g.closedUniversalWeightSystem B (TangleSpace.of _ _ D))) :
    Φ (mercedesAct u) = 0 := by
  obtain ⟨n, V, _, _, s, hs, e, hp, hb⟩ := hg
  refine map_mercedesAct_eq_zero_of_closedUniversalWeightSystem s hs e hp hb h hΦ u fun k => ?_
  have hfin : FiniteDimensional K (V k) := finiteDimensional_of_linearEquiv_pi e k
  by_cases hK : ∃ x y : V k, (s k).supertrace ((s k).bracket x ∘ₗ (s k).bracket y) ≠ 0
  · exact Or.inl (hu (V k) (s k) _ (hs k) (IsMetrized.comp_symm_single s hs e hp hb h k) hK)
  · refine Or.inr fun x y => ?_
    by_contra hne
    exact hK ⟨x, y, hne⟩

end Semisimple

end LieSuperalgebraB
