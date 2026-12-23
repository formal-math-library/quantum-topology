/-
The skein module of crossing changes: the universal property, and the module of the 3-sphere.
-/
import Canon.Knot.CrossingChangeSkeinModule
import Canon.Lemmas.Homfly.LinkClass
import Canon.Lemmas.Knot.CrossingChange
import Canon.Lemmas.SkeinInduction.Ball
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The skein module of crossing changes

## Main results

* `Knot.IsSkeinTriple.isCrossingChange`: the links `L₊`, `L₋` of a skein triple differ by a
  crossing change.
* `Knot.IsCrossingChange.symm`: crossing changes are symmetric.
* `Knot.CrossingChangeSkeinModule.mk_eq_of_isCrossingChange`: the relation `L₊ = L₋`.
* `Knot.CrossingChangeSkeinModule.exists_lift`: the universal property.
* `Knot.CrossingChangeSkeinModule.span_range_mk`: the classes of links span the module.
* `Knot.CrossingChangeSkeinModule.exists_count`: the number of components is a linear map to
  the free module on the natural numbers.
* `Knot.CrossingChangeSkeinModule.mk_eq_mk_unlink`: in the 3-sphere the class of a link is the
  class of the trivial link with the same number of components.
* `Knot.CrossingChangeSkeinModule.exists_linearEquiv_finsupp`: the module of the 3-sphere is
  free on the numbers of components.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n m : ℕ}

/-- The links `L₊` and `L₋` of a skein triple differ by a crossing change. -/
theorem IsSkeinTriple.isCrossingChange [IsManifold I ∞ M] {o : Manifold.Orientation I M} {Lp Lm : Link I M n}
    {L0 : Link I M m} (h : IsSkeinTriple o Lp Lm L0) : IsCrossingChange Lp Lm :=
  h.exists_crossingChange_ball

/-- Crossing changes are symmetric: neither link of a pair is marked as the positive one. -/
theorem IsCrossingChange.symm [T2Space M] {Lp Lm : Link I M n} (h : IsCrossingChange Lp Lm) :
    IsCrossingChange Lm Lp :=
  exists_crossingChange_ball_symm h

/-- The two links of a crossing change are different. -/
theorem IsCrossingChange.ne {Lp Lm : Link I M n} (h : IsCrossingChange Lp Lm) : Lp ≠ Lm := by
  obtain ⟨φ, -, -, hinj, ⟨i, j, a, b, c, d, -, -, hov, -⟩, -⟩ := h
  exact ne_of_crossingChange_ball hinj hov

/-- A crossing change exists only in a manifold of dimension three. -/
theorem IsCrossingChange.finrank_eq {Lp Lm : Link I M n} (h : IsCrossingChange Lp Lm) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨φ, -, hbij, -⟩ := h
  exact finrank_eq_of_crossingChange_ball (hbij 0)

namespace CrossingChangeSkeinModule

open Finsupp Homfly

section Manifold

variable (R : Type*) [CommRing R]

/-- Equivalent oriented links have the same class in the skein module. -/
theorem mk_eq_of_equivalent {K K' : Link I M n} (h : K.Equivalent K') : mk R K = mk R K' := by
  have : LinkClass.of K = LinkClass.of K' := Quot.sound ⟨rfl, h⟩
  unfold mk
  rw [this]

/-- The class of a multiple of a generator of the free module on the classes of links. -/
theorem mk_single (K : Link I M n) (c : R) :
    (Submodule.Quotient.mk (single (LinkClass.of K) c) : CrossingChangeSkeinModule I M R) =
      c • mk R K := by
  have h : single (LinkClass.of K) c = c • single (LinkClass.of K) (1 : R) := by
    rw [smul_single, smul_eq_mul, mul_one]
  show (Submodule.Quotient.mk (single (LinkClass.of K) c) :
    (LinkClass I M →₀ R) ⧸ Submodule.span R (relators I M R)) =
      c • Submodule.Quotient.mk (single (LinkClass.of K) 1)
  rw [h, Submodule.Quotient.mk_smul]
  rfl

/-- The relation `L₊ = L₋` between the classes of two links that differ by a crossing change. -/
theorem mk_eq_of_isCrossingChange {Lp Lm : Link I M n} (h : IsCrossingChange Lp Lm) :
    mk R Lp = mk R Lm := by
  have hmem : single (LinkClass.of Lp) (1 : R) - single (LinkClass.of Lm) 1 ∈
      Submodule.span R (relators I M R) :=
    Submodule.subset_span ⟨n, Lp, Lm, h, rfl⟩
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_sub, sub_eq_zero] at h0
  exact h0

/-- The universal property of the skein module: a function on oriented links with values in an
`R`-module that is constant on classes of equivalent links and takes the same value on two links
that differ by a crossing change factors through the classes of links by a linear map. -/
theorem exists_lift {N : Type*} [AddCommGroup N] [Module R N]
    (g : (n : ℕ) → Link I M n → N)
    (hg : ∀ (n : ℕ) (K K' : Link I M n), K.Equivalent K' → g n K = g n K')
    (hcc : ∀ (n : ℕ) (Lp Lm : Link I M n), IsCrossingChange Lp Lm → g n Lp = g n Lm) :
    ∃ φ : CrossingChangeSkeinModule I M R →ₗ[R] N, ∀ (n : ℕ) (K : Link I M n),
      φ (mk R K) = g n K := by
  let gc : LinkClass I M → N := Quot.lift (fun K => g K.1 K.2) (by
    rintro ⟨n, K⟩ ⟨n', K'⟩ ⟨h, e⟩
    cases h
    exact hg n K K' e)
  have hle : Submodule.span R (relators I M R) ≤ LinearMap.ker (linearCombination R gc) := by
    rw [Submodule.span_le]
    rintro x ⟨n, Lp, Lm, hK, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, linearCombination_single,
      linearCombination_single, one_smul, one_smul, sub_eq_zero]
    exact hcc n Lp Lm hK
  refine ⟨(Submodule.span R (relators I M R)).liftQ _ hle, fun n K => ?_⟩
  show (Submodule.span R (relators I M R)).liftQ _ hle
    (Submodule.Quotient.mk (single (LinkClass.of K) 1)) = g n K
  rw [Submodule.liftQ_apply, linearCombination_single, one_smul]
  rfl

/-- The classes of the oriented links span the skein module. -/
theorem span_range_mk :
    Submodule.span R {x : CrossingChangeSkeinModule I M R | ∃ (n : ℕ) (K : Link I M n),
      x = mk R K} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg =>
    rw [Submodule.Quotient.mk_add]
    exact Submodule.add_mem _ hf hg
  | single c r =>
    obtain ⟨⟨n, K⟩, rfl⟩ := Quot.exists_rep c
    have h1 := mk_single R K r
    unfold LinkClass.of at h1
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, K, rfl⟩)

/-- Two linear maps on the skein module that agree on the classes of links are equal. -/
theorem hom_ext {N : Type*} [AddCommGroup N] [Module R N]
    {φ ψ : CrossingChangeSkeinModule I M R →ₗ[R] N}
    (h : ∀ (n : ℕ) (K : Link I M n), φ (mk R K) = ψ (mk R K)) : φ = ψ := by
  refine LinearMap.ext_on (span_range_mk (I := I) (M := M) R) ?_
  rintro x ⟨n, K, rfl⟩
  exact h n K

/-- **The number of components**: a crossing change keeps the number of components, so there is
a linear map of the skein module to the free module on the natural numbers that sends the class
of every link with `n` components to the generator `n`. -/
theorem exists_count :
    ∃ F : CrossingChangeSkeinModule I M R →ₗ[R] (ℕ →₀ R), ∀ (n : ℕ) (K : Link I M n),
      F (mk R K) = single n 1 :=
  exists_lift R (fun n _ => single n (1 : R)) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

/-- In a manifold whose dimension is not three there are no crossing changes, and two links
have the same class in the skein module, over a nontrivial ring, exactly when they are
equivalent. -/
theorem mk_eq_mk_iff_of_finrank_ne [Nontrivial R] (hE : Module.finrank ℝ E ≠ 3)
    {K K' : Link I M n} : mk R K = mk R K' ↔ K.Equivalent K' := by
  refine ⟨fun h => ?_, mk_eq_of_equivalent R⟩
  have hrel : relators I M R = ∅ := by
    ext x
    simp only [relators, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨n, Lp, Lm, hcc, -⟩
    exact hE hcc.finrank_eq
  have h1 : single (LinkClass.of K) (1 : R) - single (LinkClass.of K') 1 ∈
      Submodule.span R (relators I M R) := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact h
  rw [hrel, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero] at h1
  have h2 : LinkClass.of K = LinkClass.of K' :=
    (Finsupp.single_left_injective (one_ne_zero (α := R))) h1
  exact LinkClass.of_eq_of_iff.1 h2

end Manifold

/-! ### The 3-sphere -/

variable (R : Type*) [CommRing R]

/-- **In the 3-sphere every link is a trivial link in the skein module**: the class of an
oriented link with `n` components is the class of the trivial link with `n` components, since
crossing changes unknot and unlink every link. -/
theorem mk_eq_mk_unlink (n : ℕ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    mk R K = mk R (unlink n).toSphere := by
  cases n with
  | zero =>
    have : K = (unlink 0).toSphere := Link.ext fun i => i.elim0
    rw [this]
  | succ n =>
    refine skein_induction_ball_toSphere
      (Q := fun n K => mk R K = mk R (unlink (n + 1)).toSphere) ?_ ?_ ?_ n K
    · intro n K K' hK
      show mk R K = _ ↔ mk R K' = _
      rw [mk_eq_of_equivalent R hK.equivalent]
    · intro n
      rfl
    · intro n m Kp Km K0 hT _
      show mk R Kp = _ ↔ mk R Km = _
      rw [mk_eq_of_isCrossingChange R hT.isCrossingChange]

/-- **The skein module of crossing changes of the 3-sphere is free on the numbers of
components**: there is a linear isomorphism with the free module on the natural numbers which
sends the class of every oriented link with `n` components to the generator `n`. -/
theorem exists_linearEquiv_finsupp :
    ∃ e : CrossingChangeSkeinModule (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) R
        ≃ₗ[R] (ℕ →₀ R),
      ∀ (n : ℕ) (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        e (mk R K) = single n 1 := by
  obtain ⟨F, hF⟩ := exists_count (I := 𝓡 3)
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) R
  let G : (ℕ →₀ R) →ₗ[R]
      CrossingChangeSkeinModule (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) R :=
    linearCombination R fun n => mk R (unlink n).toSphere
  have hFG : F ∘ₗ G = LinearMap.id := by
    refine Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearMap.id_coe, id_eq, G,
      linearCombination_single, one_smul]
    exact hF n _
  have hGF : G ∘ₗ F = LinearMap.id := by
    refine hom_ext R fun n K => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, hF, G,
      linearCombination_single, one_smul]
    exact (mk_eq_mk_unlink R n K).symm
  exact ⟨LinearEquiv.ofLinearMap F G hFG hGF, hF⟩

end CrossingChangeSkeinModule

end Knot
