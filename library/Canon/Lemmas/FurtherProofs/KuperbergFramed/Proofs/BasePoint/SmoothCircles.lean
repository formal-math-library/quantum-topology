/-
The lower circles of a framed Heegaard diagram as smooth circles.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseScalar
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.AngleCrossing
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BaseArc
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.CrossingParameters

/-!
# The lower circles as smooth circles

The lower circles of a diagram which presents a framing loosely are the images of smoothly embedded
circles, which cross the upper circles transversally and off their base points.

## Main results

* `IsLooseElement.exists_smoothCircles`: these smooth circles.
* `IsLooseElement.finite_common`: the circles have finitely many common points.
-/

open CategoryTheory MonoidalCategory Set Kuperberg
open scoped Manifold ContDiff Topology Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C} [HopfObj H]
  {P : TypedIntegrals H L} {z : End (𝟙_ C)}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- Two circles whose rotations at a common point do not differ by a half-integer have independent
velocities there. -/
theorem exists_linearIndependent_of_isAngle {a b : Circle → M} {s u ϑ ϑ' : ℝ}
    (hab : a (Circle.exp s) = b (Circle.exp u))
    (hϑ : IsAngle
      (frameVelocity F a s 0 * Real.sqrt (∑ i, frameGradient F h (a (Circle.exp s)) i ^ 2))
      (frameVelocity F a s 1 * frameGradient F h (a (Circle.exp s)) 2 -
        frameVelocity F a s 2 * frameGradient F h (a (Circle.exp s)) 1) ϑ)
    (hϑ' : IsAngle
      (frameVelocity F b u 0 * Real.sqrt (∑ i, frameGradient F h (b (Circle.exp u)) i ^ 2))
      (frameVelocity F b u 1 * frameGradient F h (b (Circle.exp u)) 2 -
        frameVelocity F b u 2 * frameGradient F h (b (Circle.exp u)) 1) ϑ')
    (hn : ∀ n : ℤ, (n : ℝ) ≠ 2 * (ϑ - ϑ')) :
    ∃ V W : EuclideanSpace ℝ (Fin 3),
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => a (Circle.exp t)) s (1 : ℝ) = V ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => b (Circle.exp t)) u (1 : ℝ) = W ∧
          LinearIndependent ℝ ![V, W] := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (F (a (Circle.exp s))).symm.toLinearMap
  have hv : ∀ {c : Circle → M} {τ : ℝ}, c (Circle.exp τ) = a (Circle.exp s) →
      ∀ w : EuclideanSpace ℝ (Fin 3),
        w = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ) →
          frameVelocity F c τ = L w := by
    intro c τ hp w hw
    simp only [L]
    generalize a (Circle.exp s) = p at hp
    subst hp hw
    rfl
  rw [← hab] at hϑ'
  refine ⟨_, _, rfl, rfl, (LinearIndependent.pair_iff' fun h0 => ?_).2 fun r hr => ?_⟩
  · rw [(hv rfl 0 h0.symm).trans L.map_zero] at hϑ
    simpa using hϑ.2
  · have h2 := (hv hab.symm _ hr).trans (L.map_smul r _)
    rw [← hv rfl _ rfl] at h2
    rw [h2] at hϑ'
    obtain ⟨n, h3⟩ := exists_int_eq_two_mul_sub hϑ hϑ' (by
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring)
    exact hn n h3

/-- **The lower circles of a diagram with a scalar are smooth circles**, with other parameters. They
cross the upper circles transversally, off their base points. -/
theorem IsLooseElement.exists_smoothCircles (hz : IsLooseElement P o F h α β χ z) :
    ∃ a : Fin g → Circle → M,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (a i) ∧ range (a i) = range (α i)) ∧
      ∀ i j w₀ w, a i w₀ = β j w → ∃ s, ∃ u ∈ Ioo 0 (2 * π), Circle.exp s = w₀ ∧
        Circle.exp u = w ∧ ∃ V W : EuclideanSpace ℝ (Fin 3),
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => a i (Circle.exp t)) s (1 : ℝ) = V ∧
            mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => β j (Circle.exp t)) u (1 : ℝ) = W ∧
              LinearIndependent ℝ ![V, W] := by
  obtain ⟨hp, θl, ϑl, ψl, θu, ϑu, ψu, hC, c, lower, upper, n, t, ⟨i, j, s, u, hx, -, hall, -, -⟩,
    -⟩ := hz
  have hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := fun p hp h0 => by
    obtain ⟨i, hi⟩ := hC.regular p hp
    rw [frameGradient, h0] at hi
    exact hi rfl
  have hD := hC.isHeegaardDiagram
  obtain ⟨δ, hδ, hδx⟩ := exists_pos_forall_mem_Ioo (fun x => (hx x).1) fun x => (hx x).2.1
  obtain ⟨G, Θ, -, hΘ⟩ := hp.lower
  have hα : ∀ i, ∃ ψ₀, IsCircleRotation F h (α i) (-1) (ϑl i) (ψl i) (θl i) ψ₀ := fun i => by
    obtain ⟨ψ₀, -, h1, -⟩ := hC.lower i
    exact ⟨ψ₀, h1⟩
  have hβ : ∀ j, ∃ ψ₀, IsCircleRotation F h (β j) 1 (ϑu j) (ψu j) (θu j) ψ₀ := fun j => by
    obtain ⟨ψ₀, -, h1, -⟩ := hC.upper j
    exact ⟨ψ₀, h1⟩
  choose a ha har haα using fun i => exists_isSmoothEmbedding_of_isFan hΘ (by norm_num)
    hC.contMDiff hreg i (hD.lower_isEmbedding i).injective (hα i).choose_spec.1
    (fun s hs => mfderiv_ne_zero_of_isCircleRotation (hα i).choose_spec hs) hδ
  refine ⟨a, fun i => ⟨ha i, har i⟩, fun i₀ j₀ w₀ w e => ?_⟩
  obtain ⟨z₁, hz₁⟩ := (har i₀).le (mem_range_self w₀)
  obtain ⟨x, hx₁⟩ := hall i₀ j₀ z₁ w (hz₁.trans e)
  obtain ⟨hs, hu, hαβ, hn₁, hn₂, -⟩ := hx x
  have hax := haα (i x) _ (le_abs_arg_exp (hδx x).1 hδ)
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_disjoint (fun i => (ha i).isEmbedding.injective)
    (by simpa only [har] using hD.lower_disjoint) (hax.trans (hx₁.trans hz₁))
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_disjoint (fun j => (hD.upper_isEmbedding j).injective)
    hD.upper_disjoint (hαβ.symm.trans (hx₁.trans (hz₁.trans e)))
  have hva : frameVelocity F (a (i x)) (s x) = frameVelocity F (α (i x)) (s x) :=
    frameVelocity_congr ((isOpen_Ioo.eventually_mem (hδx x).1).mono fun s' hs' =>
      haα _ _ (le_abs_arg_exp hs' hδ)) rfl
  refine ⟨s x, u x, hu, rfl, rfl, exists_linearIndependent_of_isAngle (F := F) (h := h) e
    (by rw [hva, hax]; exact ((hα (i x)).choose_spec.2.2.2.1 _ hs).1)
    ((hβ (j x)).choose_spec.2.2.2.1 _ hu).1 fun m hm => ?_⟩
  rw [← hm] at hn₁ hn₂
  have h1 : n x < m := by exact_mod_cast hn₁
  have h2 : m < n x + 1 := by exact_mod_cast hn₂
  omega

/-- The lower and the upper circles of a diagram with a scalar have finitely many common points, and
none of them is a base point. -/
theorem IsLooseElement.finite_common (hz : IsLooseElement P o F h α β χ z) :
    {p | (∃ i, p ∈ range (α i)) ∧ ∃ j, p ∈ range (β j)}.Finite ∧
      ∀ i j w, α i 1 ≠ β j w ∧ β j 1 ≠ α i w := by
  obtain ⟨-, θl, ϑl, ψl, θu, ϑu, ψu, hC, c, lower, upper, n, t, ⟨i, j, s, u, hx, -, hall, -, -⟩,
    -⟩ := hz
  have hD := hC.isHeegaardDiagram
  have h1 : ∀ {τ : ℝ}, τ ∈ Ioo 0 (2 * π) → Circle.exp τ ≠ 1 := fun {τ} hτ e =>
    hτ.1.ne' (Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp) ⟨hτ.1.le, hτ.2⟩
      ⟨le_rfl, Real.two_pi_pos⟩ (e.trans Circle.exp_zero.symm))
  refine ⟨(finite_range fun x => α (i x) (Circle.exp (s x))).subset ?_, fun i₀ j₀ w =>
    ⟨fun e => ?_, fun e => ?_⟩⟩
  · rintro _ ⟨⟨i₀, w₀, rfl⟩, j₀, w, e⟩
    obtain ⟨x, hx⟩ := hall i₀ j₀ w₀ w e.symm
    exact ⟨x, hx⟩
  · obtain ⟨x, hx'⟩ := hall i₀ j₀ 1 w e
    exact h1 (hx x).1 (eq_and_eq_of_disjoint (fun i => (hD.lower_isEmbedding i).injective)
      hD.lower_disjoint hx').2
  · obtain ⟨x, hx'⟩ := hall i₀ j₀ w 1 e.symm
    exact h1 (hx x).2.1 (eq_and_eq_of_disjoint (fun i => (hD.upper_isEmbedding i).injective)
      hD.upper_disjoint ((hx x).2.2.1.symm.trans (hx'.trans e.symm))).2

end FurtherProofs.KuperbergFramed
