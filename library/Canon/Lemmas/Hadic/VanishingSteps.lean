import Canon.Hadic.RibbonElement
import Canon.Lemmas.Hadic.AbelianLift
import Canon.Lemmas.Hadic.PrimitiveRMatrix
import Canon.Lemmas.Hadic.QUEAlgebra
import Canon.Lemmas.Hadic.TwistFormExists
import Mathlib.Algebra.Polynomial.Basis

/-!
# A core subalgebra without twist forms

Let `𝔤` be an abelian Lie algebra over a `ℚ`-algebra `k` with a basis `b₀, b₁, …`, and let `A` be
the algebra `U(𝔤)[[h]]`, a commutative and cocommutative topological Hopf algebra in which the
`bₙ` are primitive.  The elements

`w₀ = h² b₀` and `wₙ = h^(n + 2) bₙ - h^(n + 1) bₙ₋₁` for `n ≥ 1`

are primitive and tend to `0` in `A`, and their sum is `0`, as the sum of the first `n + 1` of them
is `h^(n + 2) bₙ`.  With the R-matrix `exp(-κ / 2)`, for `κ = ∑ wₙ ⊗̂ wₙ`, the algebra `A` is a
topological ribbon Hopf algebra with balanced element `1`, whose clasp element is `exp κ`, the sum
of the tensors `(w ^ α / α!) ⊗̂ w ^ α` over the multi-indices `α`.

The monomials `w ^ α` are a topological basis of the subalgebra `B` of `A` that they generate, and
`B` is a core subalgebra.  As `∑ wₙ = 0` in `A`, an element of the closure of `B` has several
families of coordinates in the `w ^ α`.  So the clasp form of the source, which pairs coordinates,
is not defined for `B`, and neither are the twist forms.

## Main results

* `Hadic.VanishingSteps.isRibbonElement`: the algebra `A` is a topological ribbon Hopf algebra.
* `Hadic.VanishingSteps.isCoreSubalgebra_core`: the subalgebra `B` is a core subalgebra.
* `Hadic.VanishingSteps.hasSum_stepCoeff_smul`: the coordinates in the `w ^ α` are not unique.
* `Hadic.exists_isCoreSubalgebra_forall_not_isTwistForm`: no presentation of the clasp element has a
  twist form.
-/

open PowerSeries

universe u

namespace Hadic

/-- The image of a topological basis under a linear isomorphism, indexed in another way, is a
topological basis. -/
theorem IsTopologicalBasis.map_reindex {k V W ι κ : Type*} [CommRing k] [AddCommGroup V]
    [Module k⟦X⟧ V] [AddCommGroup W] [Module k⟦X⟧ W] {e : ι → V} (he : IsTopologicalBasis k e)
    (f : V ≃ₗ[k⟦X⟧] W) (σ : κ ≃ ι) : IsTopologicalBasis k fun i => f (e (σ i)) := by
  have := he.isAdicComplete
  refine ⟨isAdicComplete_of_linearEquiv (X : k⟦X⟧) f, fun x => ?_⟩
  obtain ⟨a, ⟨ha, hs⟩, hu⟩ := he.existsUnique_coord (f.symm x)
  refine ⟨a ∘ σ, ⟨ha.comp_injective k σ.injective, ?_⟩, fun b hb => ?_⟩
  · simpa using (hs.comp_equiv k σ).map k f.toLinearMap
  · have h := hu (b ∘ σ.symm) ⟨hb.1.comp_injective k σ.symm.injective, by
      simpa [Function.comp_def] using (hb.2.comp_equiv k σ.symm).map k f.symm.toLinearMap⟩
    exact (σ.comp_symm_eq a b).1 h

section Presentation

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}
  {B : Subalgebra k⟦X⟧ A} {ι : Type*} {c' c'' : ι → B}

/-- Whether the coefficients in the second family of a presentation are unique does not depend on
the presentation. -/
theorem IsClaspPresentation.eq_zero_of_unique {κ μ : Type*} {d' d'' : κ → B}
    (hc : IsClaspPresentation k S R B c' c'') (hd : IsClaspPresentation k S R B d' d'')
    {e : μ → A} (he : IsTopologicalBasis k e)
    (hu : ∀ b : κ → k⟦X⟧, HasSum k (fun j => b j • (d'' j : A)) 0 → b = 0) {a : ι → k⟦X⟧}
    (ha : HasSum k (fun i => a i • (c'' i : A)) 0) : a = 0 := by
  classical
  obtain ⟨l, hl⟩ := hc.isTopologicalBasis_left.exists_pairing a
  have hla : ∀ i, l (c' i) = a i := fun i => by
    have h := hasSum_of_eq_zero k
      (x := fun j => a j * hc.isTopologicalBasis_left.coord (c' i) j) {i} fun j hj => by
        rw [hc.isTopologicalBasis_left.coord_basis, Pi.single_eq_of_ne (by simpa using hj),
          mul_zero]
    rw [(hl (c' i)).unique k h, Finset.sum_singleton, hc.isTopologicalBasis_left.coord_basis,
      Pi.single_eq_same, mul_one]
  have hld := hu _ (hc.hasSum_apply_smul_of_presentation hd he l (by simpa only [hla] using ha))
  funext i
  have h := (hd.isTopologicalBasis_left.hasSum_coord (c' i)).map k l
  have e0 : (fun j => l (hd.isTopologicalBasis_left.coord (c' i) j • d' j)) = 0 :=
    funext fun j => (map_smul l _ _).trans ((congrArg _ (congrFun hld j)).trans (smul_zero _))
  rw [e0, hla] at h
  exact h.unique k (hasSum_zero k)

end Presentation

namespace VanishingSteps

open EnvelopingSeries

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The element `w₀ = h² b₀`, and `wₙ = h^(n + 2) bₙ - h^(n + 1) bₙ₋₁` for `n ≥ 1`. -/
noncomputable def step (b : Module.Basis ℕ k g) : ℕ → EnvelopingSeries k g
  | 0 => (X ^ 2 : k⟦X⟧) • gen k g (b 0)
  | n + 1 => (X ^ (n + 3) : k⟦X⟧) • gen k g (b (n + 1)) - (X ^ (n + 2) : k⟦X⟧) • gen k g (b n)

/-- The element `b₀`, and `bₙ - bₙ₋₁` for `n ≥ 1`. -/
noncomputable def increment (b : Module.Basis ℕ k g) : ℕ → EnvelopingSeries k g
  | 0 => gen k g (b 0)
  | n + 1 => gen k g (b (n + 1)) - gen k g (b n)

/-- The sum `w₀ + ⋯ + wₙ` is `h^(n + 2) bₙ`. -/
theorem sum_step (b : Module.Basis ℕ k g) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), step b i = (X ^ (n + 2) : k⟦X⟧) • gen k g (b n) := by
  induction n with
  | zero => rw [Finset.sum_range_one]; rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, step, add_sub_cancel]

/-- The element `wₙ` is a multiple of `h^(n + 1)`. -/
theorem exists_step_eq (b : Module.Basis ℕ k g) (n : ℕ) :
    ∃ y : EnvelopingSeries k g, step b n = (X ^ (n + 1) : k⟦X⟧) • y := by
  cases n with
  | zero => exact ⟨(X : k⟦X⟧) • gen k g (b 0), by rw [step, smul_smul, ← pow_succ]⟩
  | succ n =>
    exact ⟨(X : k⟦X⟧) • gen k g (b (n + 1)) - gen k g (b n), by
      rw [step, smul_sub, smul_smul, ← pow_succ]⟩

/-- The sum of all the `wₙ` is `0`. -/
theorem hasSum_step (b : Module.Basis ℕ k g) : HasSum k (step b) 0 := by
  intro M
  refine ⟨Finset.range (M + 1), fun G hG => ?_⟩
  obtain ⟨y, hy⟩ := exists_sum_eq_smul k (n := M) (G \ Finset.range (M + 1)) (x := step b)
    fun n hn => exists_eq_smul_of_le k (by
      have h := (Finset.mem_sdiff.1 hn).2
      rw [Finset.mem_range] at h
      omega) (exists_step_eq b n)
  refine ⟨-(y + (X ^ 2 : k⟦X⟧) • gen k g (b M)), ?_⟩
  rw [← Finset.sum_sdiff hG, hy, sum_step, smul_neg, smul_add, smul_smul, ← pow_add, zero_sub]

section Embedding

variable (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ℕ k g)

/-- The map of algebras `A → A` that sends `bₙ` to `h^(n + 2) bₙ`. -/
noncomputable def scale : EnvelopingSeries k g →ₐ[k⟦X⟧] EnvelopingSeries k g :=
  liftBasis hg b (series_commute hg) fun n => (X ^ (n + 2) : k⟦X⟧) • gen k g (b n)

/-- The map of algebras `A → A` that sends `b₀` to `b₀` and `bₙ` to `bₙ - bₙ₋₁` for `n ≥ 1`. -/
noncomputable def difference : EnvelopingSeries k g →ₐ[k⟦X⟧] EnvelopingSeries k g :=
  liftBasis hg b (series_commute hg) (increment b)

/-- The map of algebras `A → A` that sends `bₙ` to `b₀ + ⋯ + bₙ`. -/
noncomputable def partialSum : EnvelopingSeries k g →ₐ[k⟦X⟧] EnvelopingSeries k g :=
  liftBasis hg b (series_commute hg) fun n => ∑ i ∈ Finset.range (n + 1), gen k g (b i)

/-- The map `partialSum` is a left inverse of `difference`. -/
theorem partialSum_difference (x : EnvelopingSeries k g) :
    partialSum hg b (difference hg b x) = x := by
  have h : (partialSum hg b).comp (difference hg b) = AlgHom.id k⟦X⟧ (EnvelopingSeries k g) := by
    refine algHom_ext_basis b fun n => ?_
    rw [AlgHom.comp_apply, difference, liftBasis_gen, AlgHom.id_apply]
    cases n with
    | zero => rw [increment, partialSum, liftBasis_gen, Finset.sum_range_one]
    | succ n =>
      rw [increment, map_sub, partialSum, liftBasis_gen, liftBasis_gen,
        Finset.sum_range_succ _ (n + 1), add_sub_cancel_left]
  exact AlgHom.congr_fun h x

/-- The map `scale` multiplies every monomial in the `bₙ` by a power of `h`. -/
theorem exists_scale_monomial_eq (α : ℕ →₀ ℕ) :
    ∃ m : ℕ, scale hg b (monomial hg b α) = (X ^ m : k⟦X⟧) • monomial hg b α := by
  have hmul : ∀ α β : ℕ →₀ ℕ,
      (∃ m : ℕ, scale hg b (monomial hg b α) = (X ^ m : k⟦X⟧) • monomial hg b α) →
      (∃ m : ℕ, scale hg b (monomial hg b β) = (X ^ m : k⟦X⟧) • monomial hg b β) →
      ∃ m : ℕ, scale hg b (monomial hg b (α + β)) = (X ^ m : k⟦X⟧) • monomial hg b (α + β) := by
    rintro α β ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [monomial_add, map_mul, hm, hn, smul_mul_smul_comm, pow_add]⟩
  have hzero : ∃ m : ℕ, scale hg b (monomial hg b 0) = (X ^ m : k⟦X⟧) • monomial hg b 0 :=
    ⟨0, by rw [monomial_zero, map_one, pow_zero, one_smul]⟩
  induction α using Finsupp.induction_linear with
  | zero => exact hzero
  | add α β hα hβ => exact hmul α β hα hβ
  | single n a =>
    induction a with
    | zero =>
      rw [Finsupp.single_zero]
      exact hzero
    | succ a ih =>
      rw [Finsupp.single_add]
      exact hmul _ _ ih ⟨n + 2, by rw [monomial_single, scale, liftBasis_gen]⟩

/-- The map `scale` is injective: it multiplies the members of a topological basis by powers
of `h`. -/
theorem scale_injective : Function.Injective (scale hg b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have he := isTopologicalBasis_monomial hg b
  have := he.isAdicComplete
  obtain ⟨a, ⟨ha, hax⟩, -⟩ := he.existsUnique_coord x
  choose m hm using exists_scale_monomial_eq hg b
  have h1 := hax.map k (scale hg b).toLinearMap
  have h2 : (fun α => (scale hg b).toLinearMap (a α • monomial hg b α)) =
      fun α => (a α * X ^ m α) • monomial hg b α := funext fun α => by
    rw [AlgHom.toLinearMap_apply, map_smul, hm, smul_smul]
  rw [h2, AlgHom.toLinearMap_apply, hx] at h1
  have h0 : HasSum k (fun α => (0 : (ℕ →₀ ℕ) → k⟦X⟧) α • monomial hg b α) 0 := by
    have e : (fun α => (0 : (ℕ →₀ ℕ) → k⟦X⟧) α • monomial hg b α) = 0 :=
      funext fun α => zero_smul _ _
    rw [e]
    exact hasSum_zero k
  have h3 : (fun α => a α * X ^ m α) = 0 :=
    (he.existsUnique_coord 0).unique ⟨ha.smul_right k fun α => (X ^ m α : k⟦X⟧), h1⟩
      ⟨isZeroConvergent_zero k, h0⟩
  have h4 : a = 0 := funext fun α => by
    have h5 : a α * X ^ m α = 0 := congrFun h3 α
    exact X_pow_mul_cancel (k := m α) (by rw [mul_comm, h5, Pi.zero_apply, mul_zero])
  rw [h4] at hax
  exact hax.unique k h0

/-- The map of algebras `A → A` that sends `bₙ` to `wₙ`. -/
noncomputable def embed : EnvelopingSeries k g →ₐ[k⟦X⟧] EnvelopingSeries k g :=
  (scale hg b).comp (difference hg b)

theorem embed_gen (n : ℕ) : embed hg b (gen k g (b n)) = step b n := by
  rw [embed, AlgHom.comp_apply, difference, liftBasis_gen]
  cases n with
  | zero => rw [increment, scale, liftBasis_gen, step]
  | succ n => rw [increment, map_sub, scale, liftBasis_gen, liftBasis_gen, step]

/-- The map `embed` is injective. -/
theorem embed_injective : Function.Injective (embed hg b) := fun x y h => by
  have h1 : scale hg b (difference hg b x) = scale hg b (difference hg b y) := h
  rw [← partialSum_difference hg b x, scale_injective hg b h1, partialSum_difference]

/-- The monomial `w ^ α = ∏ wₙ ^ αₙ` in the elements `wₙ`. -/
noncomputable def stepMonomial (α : ℕ →₀ ℕ) : EnvelopingSeries k g :=
  embed hg b (monomial hg b α)

theorem stepMonomial_zero : stepMonomial hg b 0 = 1 := by
  rw [stepMonomial, monomial_zero, map_one]

theorem stepMonomial_add (α β : ℕ →₀ ℕ) :
    stepMonomial hg b (α + β) = stepMonomial hg b α * stepMonomial hg b β := by
  rw [stepMonomial, monomial_add, map_mul, stepMonomial, stepMonomial]

theorem stepMonomial_single (n : ℕ) : stepMonomial hg b (Finsupp.single n 1) = step b n := by
  rw [stepMonomial, monomial_single, embed_gen]

/-- The element `w ^ α` for `α = single n 1`, which is `wₙ`, is a multiple of `h^(n + 1)`. -/
theorem exists_stepMonomial_single_eq (n : ℕ) : ∃ y : EnvelopingSeries k g,
    stepMonomial hg b (Finsupp.single n 1) = (X ^ (n + 1) : k⟦X⟧) • y := by
  rw [stepMonomial_single]
  exact exists_step_eq b n

/-- The subalgebra `B` of `A` generated topologically by the elements `wₙ`: the range of
`embed`. -/
noncomputable def core : Subalgebra k⟦X⟧ (EnvelopingSeries k g) := (embed hg b).range

/-- The monomial `w ^ α` as an element of `B`. -/
noncomputable def rightBasis (α : ℕ →₀ ℕ) : core hg b :=
  ⟨stepMonomial hg b α, monomial hg b α, rfl⟩

/-- Multiples of the monomials in the elements `wₙ` by units of `k` form a topological basis
of `B`. -/
theorem isTopologicalBasis_smul_rightBasis {c : (ℕ →₀ ℕ) → k} (hc : ∀ α, IsUnit (c α)) :
    IsTopologicalBasis k fun α => (C (c α) : k⟦X⟧) • rightBasis hg b α := by
  have h := (isTopologicalBasis_smul_monomial hg b hc).map_reindex
    (AlgEquiv.ofInjective (embed hg b) (embed_injective hg b)).toLinearEquiv (Equiv.refl _)
  refine (congrArg (IsTopologicalBasis k) (funext fun α => ?_)).mp h
  rw [map_smul]
  rfl

/-- The coefficient `1` at the multi-indices of the elements `wₙ`, and `0` at the others. -/
noncomputable def stepCoeff (k : Type*) [CommRing k] : (ℕ →₀ ℕ) → k⟦X⟧ :=
  Set.indicator (Set.range fun n : ℕ => Finsupp.single n 1) 1

theorem stepCoeff_single (n : ℕ) : stepCoeff k (Finsupp.single n 1) = 1 :=
  Set.indicator_of_mem (s := Set.range fun n : ℕ => Finsupp.single n 1) ⟨n, rfl⟩ _

/-- The elements of the family `w ^ α` do not have unique coordinates: with the coefficients `1`
at the `wₙ`, and `0` otherwise, the family has the sum `∑ wₙ = 0`. -/
theorem hasSum_stepCoeff_smul : HasSum k
    (fun α => stepCoeff k α • (rightBasis hg b α : EnvelopingSeries k g)) 0 := by
  have hinj : Function.Injective fun n : ℕ => (Finsupp.single n 1 : ℕ →₀ ℕ) :=
    Finsupp.single_left_injective one_ne_zero
  have h1 : (fun α => stepCoeff k α • (rightBasis hg b α : EnvelopingSeries k g)) ∘
      (fun n : ℕ => (Finsupp.single n 1 : ℕ →₀ ℕ)) = step b := funext fun n => by
    change stepCoeff k (Finsupp.single n 1) • stepMonomial hg b (Finsupp.single n 1) = step b n
    rw [stepCoeff_single, one_smul, stepMonomial_single]
  let _ := adicTopology k (EnvelopingSeries k g)
  rw [hasSum_iff_hasSum_adicTopology]
  refine (hinj.hasSum_iff fun α hα => ?_).1 ?_
  · rw [stepCoeff, Set.indicator_of_notMem hα, zero_smul]
  · rw [h1]
    exact (hasSum_iff_hasSum_adicTopology k _ _).1 (hasSum_step b)

end Embedding

section Hopf

variable (hg : ∀ x y : g, ⁅x, y⁆ = 0) (b : Module.Basis ℕ k g)

/-- The elements `wₙ` are primitive. -/
theorem comul_step (n : ℕ) :
    comul k g (step b n) = tmul k (step b n) 1 + tmul k 1 (step b n) := by
  cases n with
  | zero =>
    have h := comul_smul_sub_smul k (comul k g) (comul_gen k g (b 0)) (comul_gen k g (b 0))
      (X ^ 2) 0
    rw [zero_smul, sub_zero] at h
    exact h
  | succ n =>
    exact comul_smul_sub_smul k (comul k g) (comul_gen k g (b (n + 1))) (comul_gen k g (b n)) _ _

/-- The antipode changes the signs of the elements `wₙ`. -/
theorem antipodeHom_step (n : ℕ) : antipodeHom hg (step b n) = -step b n := by
  cases n with
  | zero => rw [step, map_smul, antipodeHom_gen, smul_neg]
  | succ n =>
    rw [step, map_sub, map_smul, map_smul, antipodeHom_gen, antipodeHom_gen, smul_neg, smul_neg,
      neg_sub_neg, neg_sub]

/-- The subalgebra `B` is a topological Hopf subalgebra of `A`. -/
theorem isTopologicalHopfSubalgebra_core [Nontrivial k] :
    IsTopologicalHopfSubalgebra k (comul k g) (antipodeHom hg).toLinearMap (core hg b) := by
  have hΔ : (comul k g).comp (embed hg b) =
      (completedTensorMap k (embed hg b) (embed hg b)).comp (comul k g) :=
    algHom_ext_basis b fun n => by
      rw [AlgHom.comp_apply, embed_gen, comul_step, AlgHom.comp_apply, comul_gen, map_add,
        completedTensorMap_tmul, completedTensorMap_tmul, embed_gen, map_one]
  have hS : (antipodeHom hg).comp (embed hg b) = (embed hg b).comp (antipodeHom hg) :=
    algHom_ext_basis b fun n => by
      rw [AlgHom.comp_apply, embed_gen, antipodeHom_step, AlgHom.comp_apply, antipodeHom_gen,
        map_neg, embed_gen]
  exact isTopologicalHopfSubalgebra_range k
    (isTopologicalBasis_smul_rightBasis hg b (c := fun _ => 1)
      fun _ => isUnit_one).isTopologicallyFree
    (AlgHom.congr_fun hΔ) (AlgHom.congr_fun hS) (isAntipode hg).bijective.surjective

variable [Algebra ℚ k]

/-- The universal R-matrix `R = exp(-κ / 2)` of `A`, for `κ = ∑ wₙ ⊗̂ wₙ`. -/
noncomputable def rMatrix : completedTensor k (EnvelopingSeries k g) (EnvelopingSeries k g) :=
  primitiveRMatrix k (stepMonomial hg b)

/-- With the Drinfeld element `u` of `R` as ribbon element, the algebra `A` is a topological
ribbon Hopf algebra. -/
theorem isRibbonElement : IsRibbonElement k (comul k g) (counit k g) (antipodeHom hg).toLinearMap
    (rMatrix hg b) (drinfeldElement k (antipodeHom hg).toLinearMap (rMatrix hg b)) :=
  isRibbonElement_primitiveRMatrix k (exists_stepMonomial_single_eq hg b) (isAntipode hg)
    (series_commute hg) (completedTensorComm_comul k g) (antipodeHom_antipodeHom hg)
    fun n => by rw [stepMonomial_single]; exact comul_step b n

/-- The elements `w ^ α / α!` of `B`. -/
noncomputable def leftBasis (α : ℕ →₀ ℕ) : core hg b :=
  invFactorial k α • rightBasis hg b α

/-- The clasp element of `A` is the sum of the tensors `(w ^ α / α!) ⊗̂ w ^ α`, and the two
families present it. -/
theorem isClaspPresentation_core : IsClaspPresentation k (antipodeHom hg).toLinearMap
    (rMatrix hg b) (core hg b) (leftBasis hg b) (rightBasis hg b) where
  hasSum := hasSum_claspElement_primitiveRMatrix k (exists_stepMonomial_single_eq hg b)
    (stepMonomial_zero hg b) (stepMonomial_add hg b) (antipodeHom hg)
    fun n => by rw [stepMonomial_single]; exact antipodeHom_step hg b n
  isTopologicalBasis_left := isTopologicalBasis_smul_rightBasis hg b fun α =>
    (IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun n _ =>
      inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))).map (algebraMap ℚ k)
  isTopologicalBasis_right := by
    have h := isTopologicalBasis_smul_rightBasis hg b (c := fun _ => 1) fun _ => isUnit_one
    simp only [map_one, one_smul] at h
    exact h
  isZeroConvergent_left := (isZeroConvergent_of_mul k (stepMonomial_zero hg b)
    (stepMonomial_add hg b) (exists_stepMonomial_single_eq hg b)).smul_left k (invFactorial k)
  isZeroConvergent_right := isZeroConvergent_of_mul k (stepMonomial_zero hg b)
    (stepMonomial_add hg b) (exists_stepMonomial_single_eq hg b)

/-- The subalgebra `B` is a core subalgebra of `A`, with balanced element `1`. -/
theorem isCoreSubalgebra_core [Nontrivial k] : IsCoreSubalgebra k (comul k g)
    (antipodeHom hg).toLinearMap (rMatrix hg b) 1 (core hg b) where
  toIsTopologicalHopfSubalgebra := isTopologicalHopfSubalgebra_core hg b
  adjoint_mem a x hx := by
    rw [adjoint_of_commute k (isAntipode hg) (series_commute hg)]
    exact Subalgebra.smul_mem _ hx _
  rMatrix_mem := primitiveRMatrix_mem_closure k (exists_stepMonomial_single_eq hg b)
    (stepMonomial_zero hg b) (stepMonomial_add hg b) fun α => (rightBasis hg b α).2
  balanced_mem _ := ⟨1, one_mem (core hg b), 0, by rw [sub_self, smul_zero]⟩
  exists_presentation :=
    have hc := isClaspPresentation_core hg b
    ⟨ULift (ℕ →₀ ℕ), leftBasis hg b ∘ Equiv.ulift, rightBasis hg b ∘ Equiv.ulift,
      hc.hasSum.comp_equiv k Equiv.ulift,
      hc.isTopologicalBasis_left.map_reindex (LinearEquiv.refl _ _) Equiv.ulift,
      hc.isTopologicalBasis_right.map_reindex (LinearEquiv.refl _ _) Equiv.ulift,
      hc.isZeroConvergent_left.comp_injective k Equiv.ulift.injective,
      hc.isZeroConvergent_right.comp_injective k Equiv.ulift.injective⟩

/-- No presentation of the clasp element gives the elements of the closure of `B` unique
coordinates. -/
theorem not_existsUnique_hasSum [Nontrivial k] {κ : Type*} {d' d'' : κ → core hg b}
    (hd : IsClaspPresentation k (antipodeHom hg).toLinearMap (rMatrix hg b) (core hg b) d' d'') :
    ¬ ∃! a : κ → k⟦X⟧, HasSum k (fun j => a j • (d'' j : EnvelopingSeries k g)) 0 := by
  intro hu
  have h0 : HasSum k (fun j => (0 : κ → k⟦X⟧) j • (d'' j : EnvelopingSeries k g)) 0 := by
    have e : (fun j => (0 : κ → k⟦X⟧) j • (d'' j : EnvelopingSeries k g)) = 0 :=
      funext fun j => zero_smul _ _
    rw [e]
    exact hasSum_zero k
  have h := (isClaspPresentation_core hg b).eq_zero_of_unique hd
    (isTopologicalBasis_monomial hg b) (fun a ha => hu.unique ha h0)
    (hasSum_stepCoeff_smul hg b)
  exact one_ne_zero ((stepCoeff_single 0).symm.trans (congrFun h (Finsupp.single 0 1)))

end Hopf

end VanishingSteps

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- **The coordinates in a presentation of the clasp element can fail to be unique**: there is a
core subalgebra `B` of a topological ribbon Hopf algebra such that for no presentation
`∑ c'(i) ⊗ c''(i)` of the clasp element the family `c''` is a formal basis of the closure of `B`.
So `B` has no twist forms. -/
theorem exists_isCoreSubalgebra_forall_not_isTwistForm :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ⟦X⟧ A)
      (_ : IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) A) (Δ : A →ₐ[ℚ⟦X⟧] completedTensor ℚ A A)
      (η : A →ₐ[ℚ⟦X⟧] ℚ⟦X⟧) (S : A →ₗ[ℚ⟦X⟧] A) (R : completedTensor ℚ A A)
      (B : Subalgebra ℚ⟦X⟧ A) (hB : IsCoreSubalgebra ℚ Δ S R 1 B),
      IsRibbonElement ℚ Δ η S R (drinfeldElement ℚ S R) ∧ ∀ (ι : Type) (c' c'' : ι → B),
        (IsClaspPresentation ℚ S R B c' c'' → ∃ x : closure ℚ (Subalgebra.toSubmodule B),
          ¬ ∃! a : ι → ℚ⟦X⟧, HasSum ℚ (fun i => a i • (c'' i : A)) (x : A)) ∧
        ∀ (ε : ℤˣ) (T : B →ₗ[ℚ⟦X⟧] ℚ⟦X⟧), ¬ IsTwistForm ℚ hB c' c'' ε T := by
  have hg (x y : Polynomial ℚ) : ⁅x, y⁆ = 0 := by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
  let b : Module.Basis ℕ ℚ (Polynomial ℚ) := Polynomial.basisMonomials ℚ
  exact ⟨EnvelopingSeries ℚ (Polynomial ℚ), inferInstance, inferInstance, inferInstance, _, _, _, _,
    _, VanishingSteps.isCoreSubalgebra_core (g := Polynomial ℚ) hg b,
    VanishingSteps.isRibbonElement (g := Polynomial ℚ) hg b, fun _ _ _ =>
      ⟨fun hd => ⟨0, VanishingSteps.not_existsUnique_hasSum (g := Polynomial ℚ) hg b hd⟩,
        fun _ _ h => VanishingSteps.not_existsUnique_hasSum (g := Polynomial ℚ) hg b h.1 (h.2.1 0)⟩⟩

end Hadic
