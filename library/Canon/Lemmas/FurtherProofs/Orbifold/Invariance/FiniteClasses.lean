/-
Regular problems of dimension zero have finitely many classes of solutions, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.LevelNumber

/-!
# Finitely many classes of solutions over orbifolds

If all solutions of an equation of gauge theory are regular, of dimension zero, and compact up to
gauge transformations, then they have finitely many classes.

## Main result

* `FurtherProofs.Orbifold.Problem.HasSlices.finite_quotient`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (IsPart)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The part of an isomorphism is an isomorphism. -/
private theorem isInvertible_of_isPart {X₁ X F₁ F : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace X₁]
    [CompleteSpace F₁] {i : X₁ →L[ℝ] X} {q : F₁ →L[ℝ] F} {L₁ : X₁ →L[ℝ] F₁} {L : X →L[ℝ] F}
    (h : IsPart i q L₁ L) (hL : L.IsInvertible) : L₁.IsInvertible := by
  have hL := hL.bijective
  refine ⟨.ofBijective L₁ (LinearMap.ker_eq_bot.2 fun x x' hx => h.injective (hL.1 ?_))
    (LinearMap.range_eq_top.2 fun y => ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · rw [← h.apply_eq, ← h.apply_eq]
    exact congrArg q hx
  · exact (h.exists_apply_eq (hL.2 (q y)).choose_spec).imp fun _ => And.right

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Problem 𝒯 Λ Φ}
  {X Y S G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {W : SliceSpaces 𝒯 Λ X Y} [PseudoEMetricSpace S] [Group G] [MulAction G S]
  {K : Set (Λ × (M → V))} {f : S → Λ × (M → V)} [CompleteSpace Λ] [CompleteSpace Φ]
  [CompleteSpace X] [CompleteSpace Y]

namespace Problem.HasSlices

variable (h : P.HasSlices W K G f)
include h

/-- A regular solution of dimension zero is isolated modulo the group. -/
theorem eventually_exists_smul_eq_of_isRegular [I.Boundaryless] {z : S} (hz : P.IsRegular (f z)) :
    ∀ᶠ y in 𝓝 z, ∃ g : G, g • z = y := by
  obtain ⟨Ψ, U, hΨ⟩ := h.exists_isSlice z
  obtain ⟨L, hL, hi⟩ := hz
  rw [← hΨ.isLinearization.eq hL] at hi
  obtain ⟨e, he⟩ := isInvertible_of_isPart hΨ.isPart hi
  have h1 : ∀ᶠ x in 𝓝 0, Ψ x = 0 → x = 0 := by
    filter_upwards [eventually_nhdsWithin_iff.1 (hΨ.differentiableAt.hasFDerivAt.eventually_ne
      (c := 0) ⟨_, by rw [← he]; exact e.antilipschitz⟩)] with x hx h0
    by_contra h1
    exact hx h1 h0
  filter_upwards [hΨ.eventually_exists _ h1] with y ⟨x, hx, hx0, g, hg⟩
  obtain rfl := hx hx0
  obtain ⟨g', hg'⟩ := h.exists_smul_eq ((isTranslate_variation_zero W z).eq hg)
  exact ⟨g⁻¹ * g', by rw [mul_smul, hg', inv_smul_smul]⟩

/-- **Finitely many classes of solutions**, if they are regular and compact modulo the group. -/
theorem finite_quotient [I.Boundaryless] (hcompact : ∀ y : ℕ → S, ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hr : ∀ z ∈ P.solutions K, P.IsRegular z) : Finite (Quotient (P.setoid K)) := by
  obtain ⟨R, -, hR⟩ := PropertyP.Invariance.exists_finset_representatives (G := G)
    (τ := fun _ : S => (0 : ℝ)) (a := 0) (fun _ _ => rfl) continuous_const (fun y _ => hcompact y)
    fun z _ => (h.eventually_exists_smul_eq_of_isRegular (hr _ (h.mem_solutions z))).mono
      fun y hy _ => hy
  refine .of_surjective (fun r : R => (⟦⟨f r, h.mem_solutions r⟩⟧ : Quotient (P.setoid K)))
    fun c => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Quotient.exists_rep c
  rw [← h.range_eq] at hz
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨r, ⟨hr, hg⟩, -⟩ := hR y rfl
  obtain ⟨h1, h2⟩ := h.exists_smul_eq_iff.1 hg
  exact ⟨⟨r, hr⟩, Quotient.sound ⟨h1.symm, 𝒯.equivalence.symm h2⟩⟩

end Problem.HasSlices

end FurtherProofs.Orbifold
