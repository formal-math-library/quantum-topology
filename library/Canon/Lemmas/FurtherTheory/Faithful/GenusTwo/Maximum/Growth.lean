/-
The growth of flat sections at the maxima of their weighted norms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.ConstantGenusTwo
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.FlatDerivative
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.FrameGrowth
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ModuliTensor
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Operator

/-!
# The growth of flat sections at their maxima

At a maximum of its norm with a weight a flat section grows at a rate that does not depend on the
point, up to the values of Hitchin's tensor at the differential of the weight and a bounded error.

## Main definitions and results

* `FurtherTheory.Faithful.IsPeak`: a maximum of the norm of a section with a weight.
* `FurtherTheory.Faithful.IsFlatAlong`: flat sections along a line in coordinates of Teichmüller
  space.
* `FurtherTheory.Faithful.IsHitchinFrame.exists_growth_le`: the growth at one maximum.
* `FurtherTheory.Faithful.IsHitchinFrame.exists_growth_sub_le`: the growth at two maxima.
-/

open FlatConnection Filter Matrix FurtherNotions.ExplicitFormula QuantumRep.SUn Set Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- Properties that hold near the points of a compact set for large indices hold near the whole set
for one index. -/
theorem exists_eventually_nhdsSet {ι X : Type*} [TopologicalSpace X] [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {K : Set X} (hK : IsCompact K) {R : ι → X → Prop}
    (h : ∀ x ∈ K, ∃ a, ∀ᶠ y in 𝓝 x, R a y) (hR : ∀ x, Monotone fun a => R a x) :
    ∃ a, ∀ᶠ y in 𝓝ˢ K, R a y := by
  obtain ⟨a, ha⟩ := hK.elim_directed_cover (fun a => interior {y | R a y})
    (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.2 ((h x hx).imp fun a => mem_interior_iff_mem_nhds.2))
    (Monotone.directed_le fun a b hab => interior_mono fun y => hR y hab)
  exact ⟨a, mem_of_superset (isOpen_interior.mem_nhdsSet.2 ha) interior_subset⟩

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- The norm of the section `s` with the weight `exp (k ψ)` has its largest value, which is not
zero, at the point `p`. -/
def IsPeak (k : ℕ) (ψ : irreducibleModuli g n d → ℝ) (s : IrrTotal Q → ℂ) (p : IrrTotal Q) : Prop :=
  s p ≠ 0 ∧ ∀ p', ‖s p'‖ * Real.exp (k * ψ (Q.projIrr p')) ≤ ‖s p‖ * Real.exp (k * ψ (Q.projIrr p))

/-- **Growth at the maxima in a compact set.** -/
theorem IsHitchinFrame.exists_growth_le (hF : IsHitchinFrame Q C W Z q)
    (hm : moduliDim g n + 2 = 2 * m) {κ : EuclideanSpace ℝ (Fin N) → Fin N → ℂ}
    (hκ : ∀ y ∈ W, ∀ i p, ∃ μ : ℂ, frameVelocity Z y i p =
        evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1 ∧
      μ + frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p / 2 = κ y i)
    {ψ : irreducibleModuli g n d → ℝ} (hψ : Q.IsSmoothFunction ψ)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ W) {τ : ℝ} (hτ : ∀ᶠ y in 𝓝 y₀, ∀ i m X,
      (∀ Y, Q.curvatureForm m X Y = Q.dFunction ψ m Y) → ‖hitchinTensorValue (Q.curvatureForm m)
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
        (coordVariation Q C y i m) X‖ ≤ τ)
    {K : Set (IrrTotal Q)} (hK : IsCompact K) :
    ∃ A, ∀ᶠ y in 𝓝 y₀, ∀ p ∈ K, ∀ i, ∀ k : ℕ+,
      ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k →
        IsPeak k ψ (fun p => MvPolynomial.eval (Z y p.1) P) p →
        ‖(deriv (fun t : ℝ =>
              MvPolynomial.eval (Z (y + t • EuclideanSpace.single i 1) p.1) P) 0 -
            MvPolynomial.eval (Z y p.1) (SecondOrder.operator (q y i) P) / (2 * (k : ℕ) + m)) /
              MvPolynomial.eval (Z y p.1) P - (k : ℕ) * κ y i‖ ≤ k * τ + A := by
  refine (exists_eventually_nhdsSet ((isCompact_singleton (x := y₀)).prod hK)
    (R := fun (a : ℝ) (x : EuclideanSpace ℝ (Fin N) × IrrTotal Q) => ∀ i, ∀ k : ℕ+,
      ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k →
        IsPeak k ψ (fun p => MvPolynomial.eval (Z x.1 p.1) P) x.2 →
        ‖(deriv (fun t : ℝ =>
              MvPolynomial.eval (Z (x.1 + t • EuclideanSpace.single i 1) x.2.1) P) 0 -
            MvPolynomial.eval (Z x.1 x.2.1) (SecondOrder.operator (q x.1 i) P) /
              (2 * (k : ℕ) + m)) /
              MvPolynomial.eval (Z x.1 x.2.1) P - (k : ℕ) * κ x.1 i‖ ≤ k * τ + a) ?_
    fun x a b hab h i k P hP hp => (h i k P hP hp).trans (by gcongr)).imp fun A hA => ?_
  swap
  · rw [isCompact_singleton.nhdsSet_prod_eq hK, nhdsSet_singleton] at hA
    exact hA.curry.mono fun y hy p hp => hy.self_of_nhdsSet p hp
  rintro ⟨_, p₀⟩ ⟨rfl, -⟩
  obtain ⟨A, hA⟩ := hF.exists_growth hm hψ hy₀ p₀
  refine ⟨A, ?_⟩
  filter_upwards [hA, continuous_fst.continuousAt.eventually hτ,
    continuous_fst.continuousAt.eventually (hF.isOpen.mem_nhds hy₀)] with ⟨y, p⟩ h hτ hy i k P hP hp
  obtain ⟨μ, hμ, hκ'⟩ := hκ y hy i p
  obtain ⟨X, hX⟩ := exists_curvatureForm_eq Q (C.isTeichmullerPoint_lift y) (Q.projIrr p)
    (show EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ from letI := Q.charted
      mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) ψ (Q.projIrr p)).toLinearMap
  have h1 := h i k P hP hp.1 hp.2 μ hμ X hX
  have h2 := hτ i _ X hX
  rw [hκ'] at h1
  refine (norm_le_add_norm_add _ _).trans ((add_le_add_left h1 _).trans ?_)
  rw [norm_mul, Complex.norm_natCast]
  linarith [mul_le_mul_of_nonneg_left h2 (k : ℕ).cast_nonneg]

/-- The family `T` is the restriction to the line `y + t v` of a covariantly constant section of the
projectivised Verlinde bundle of level `k`, smooth in time. -/
def IsFlatAlong (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N)
    (y v : EuclideanSpace ℝ (Fin N)) (k : ℕ+) (T : ℝ → IrrTotal Q → ℂ) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × IrrTotal Q => T q.1 q.2) ∧
    ∃ u, HasHeatLaws Q k u ∧ ∃ S, Q.IsFlatSection k u S ∧ ∀ t, T t = S (C.lift (y + t • v))

/-- **The growth of a flat section at two maxima** of its norm with two weights is the same up to
the values of Hitchin's tensor and a bounded error. -/
theorem IsHitchinFrame.exists_growth_sub_le {Q : QuantumModuli 2 2 0}
    {C : TeichmullerCoordinates 2 N} {W : Set (EuclideanSpace ℝ (Fin N))}
    {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
    {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}
    (hF : IsHitchinFrame Q C W Z q) {ψ : Fin 2 → irreducibleModuli 2 2 0 → ℝ}
    (hψ : ∀ j, Q.IsSmoothFunction (ψ j))
    {y v : EuclideanSpace ℝ (Fin N)} {t₀ : ℝ} (ht₀ : y + t₀ • v ∈ W) {τ : ℝ}
    (hτ : ∀ j, ∀ᶠ y in 𝓝 (y + t₀ • v), ∀ i m X,
      (∀ Y, Q.curvatureForm m X Y = Q.dFunction (ψ j) m Y) →
        ‖hitchinTensorValue (Q.curvatureForm m)
          (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
          (coordVariation Q C y i m) X‖ ≤ τ)
    {K : Set (IrrTotal Q)} (hK : IsCompact K) :
    ∃ A, ∀ᶠ t in 𝓝 t₀, ∀ (k : ℕ+) (T : _), IsFlatAlong Q C y v k T →
      ∀ p : Fin 2 → IrrTotal Q, (∀ j, p j ∈ K ∧ IsPeak k (ψ j) (T t) (p j)) →
        ‖deriv (fun t => T t (p 0)) t / T t (p 0) - deriv (fun t => T t (p 1)) t / T t (p 1)‖ ≤
          k * (2 * (∑ i, |v i|) * τ) + A := by
  have hD := differentiable_complexStructure_lift Q C
  have hy : Continuous fun t : ℝ => y + t • v := by fun_prop
  choose! κ hκ using fun y hy i => hF.exists_const_genusTwo (y := y) hy i
  choose A hA using fun j => hF.exists_growth_le rfl hκ (hψ j) ht₀ (hτ j) hK
  refine ⟨(∑ i, |v i|) * (A 0 + A 1), ?_⟩
  filter_upwards [hy.continuousAt.eventually (hF.isOpen.mem_nhds ht₀),
    hy.continuousAt.eventually (hA 0), hy.continuousAt.eventually (hA 1)] with
    t ht h0 h1 k T hT p hp
  obtain ⟨hTs, u, hu, S, hS, hTS⟩ := hT
  simp only [hTS] at hTs hp ⊢
  obtain ⟨U, hU⟩ := exists_isCoordinateFamily_of_isHitchinFrame rfl hD
    (exists_isHitchinFrame_genusTwo Q C) k
  obtain ⟨s, -, hs⟩ := hF.exists_hasDerivAt_flat (isRigid_genusTwo Q k) hU hu hS y v hTs
  obtain ⟨P, hP, hSP⟩ := hF.exists_isHomogeneous _ ht k _ (hS.1 _ (C.isTeichmullerPoint_lift _)).1
  have h2 : ∀ j, deriv (fun t : ℝ => S (C.lift (y + t • v)) (p j)) t /
      S (C.lift (y + t • v)) (p j) = ∑ i, v i * ((deriv (fun τ : ℝ => MvPolynomial.eval
          (Z (y + t • v + τ • EuclideanSpace.single i 1) (p j).1) P) 0 -
        MvPolynomial.eval (Z (y + t • v) (p j).1) (SecondOrder.operator (q (y + t • v) i) P) /
          (2 * (k : ℕ) + 4)) / MvPolynomial.eval (Z (y + t • v) (p j).1) P) + s t := fun j => by
    rw [(hs t ht P hP hSP (p j)).deriv, add_div, mul_div_cancel_right₀ _ (hp j).2.1, Finset.sum_div,
      hSP]
    simp only [mul_div_assoc]
  rw [funext hSP] at hp
  rw [h2, h2, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (b := ∑ i, |v i| * ((k * τ + A 0) + (k * τ + A 1))) ?_)
  · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      ← sub_sub_sub_cancel_right _ _ ((k : ℕ) * κ (y + t • v) i)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · exact h0 _ (hp 0).1 i k P hP (hp 0).2
    · exact h1 _ (hp 1).1 i k P hP (hp 1).2
  · rw [← Finset.sum_mul]
    ring

end FurtherTheory.Faithful
