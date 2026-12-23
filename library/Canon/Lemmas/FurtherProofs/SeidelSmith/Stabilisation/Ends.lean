import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Composition
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Spheres

/-!
# The ends of joins and links

The submanifolds at the ends of the paths of the second Markov move are graded, and the gradings of
bundles of spheres may be changed by integers.

## Main results

* `SeidelSmith.areJoined_right`: the end of a path of graded Lagrangian submanifolds.
* `SeidelSmith.IsGradedPotentialPath.isGrading`, `SeidelSmith.LinkedAlong.isGrading`: the end of a
  link is graded.
* `SeidelSmith.IsSumGrading.add_int`, `SeidelSmith.IsSumGrading.congr`.
-/

open Set Function EmbeddedKahler SymplecticKhovanov FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

/-- The end of a path of graded Lagrangian submanifolds. -/
theorem areJoined_right {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {F : ℝ → Set E} {L L' : Set E}
    {a a' : E → ℝ} (h : AreJoined η F L a L' a') :
    IsExactPath d (fun _ => F 1) L' (fun _ => id) ∧ IsGrading η L' a' := by
  refine ⟨?_, h.isGrading_right⟩
  obtain ⟨f, θ, hf, -, rfl, -⟩ := h
  exact hf.member (right_mem_Icc.2 zero_le_one)

/-- The end of a path of graded submanifolds is graded. -/
theorem IsGradedPotentialPath.isGrading {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {F : ℝ → Set E} {Φ : ℝ → E → ℝ}
    {K : Set E} {f : ℝ → E → E} {θ : E → ℝ → ℝ} (hf : IsGradedPotentialPath η F Φ K f θ)
    {a' : E → ℝ} (ha' : ∀ y ∈ K, a' (f 1 y) = θ y 1) : IsGrading η (f 1 '' K) a' := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hρf⟩ := SeidelSmith.exists_leftInverse hf.isCompact hf.isSubmanifold
      (isClosed_Icc (a := (0 : ℝ)) (b := 1)) hf.contDiff hf.injOn fun s hs y hy v hv h => by
        refine hf.injective_fderiv s hs y hy v (Submodule.subset_span hv) ?_
        rwa [← fderiv_section (hf.contDiff.differentiable (by simp) (s, y)) v] at h
    have hc : ContinuousOn (fun y => θ (ρ (1, y)) 1) (f 1 '' K) :=
      hf.continuousOn.comp ((hρ.continuous.comp (by fun_prop)).continuousOn.prodMk
        continuousOn_const) (by
          rintro _ ⟨y, hy, rfl⟩
          exact ⟨(congrArg (· ∈ K) (hρf 1 h1 y hy)).mpr hy, h1⟩)
    refine hc.congr ?_
    rintro _ ⟨y, hy, rfl⟩
    have h2 : ρ (1, f 1 y) = y := hρf 1 h1 y hy
    simp only [h2, ha' y hy]
  · rintro _ ⟨y, hy, rfl⟩
    rw [ha' y hy]
    exact hf.hasSquaredPhase y hy 1 h1

/-- The end of a link is graded. -/
theorem LinkedAlong.isGrading {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ}
    {p : Path x y} {K K' : Set (Slice m)} {a a' : Slice m → ℝ} (h : LinkedAlong p K a K' a') :
    IsGrading (fibreVolume m) K' a' := by
  obtain ⟨c, q, Φ, f, θ, -, -, -, -, hf, -, rfl, ha'⟩ := h
  exact hf.isGrading ha'

variable {n : ℕ} {c c' : Fin (2 * n) → ℂ} {η : ℂ} {A : Set (Slice n)} {a : Slice n → ℝ} {α : ℝ}
  {b : Slice (n + 1) → ℝ}

/-- A grading may be changed by an integer. -/
theorem IsSumGrading.add_int (h : IsSumGrading c η A a α b) (m : ℤ) :
    IsSumGrading c η A a (α + m) fun y => b y + m := by
  refine ⟨⟨h.1.1.add continuousOn_const, fun y hy => ?_⟩, fun Q hQ N h1 h2 h3 => by
    simp only [h.2 Q hQ N h1 h2 h3, add_assoc]⟩
  have e : Circle.exp (2 * Real.pi * (b y + m)) = Circle.exp (2 * Real.pi * b y) :=
    Circle.exp_eq_exp.2 ⟨m, by ring⟩
  rw [e]
  exact h.1.2 y hy

/-- The bundle of spheres depends only on the sum of the points. -/
theorem productSphere_congr (h : ∑ k, c k = ∑ k, c' k) (η : ℂ) (A : Set (Slice n)) :
    productSphere c η A = productSphere c' η A := by
  simp only [productSphere, place, h]

/-- Its gradings too. -/
theorem IsSumGrading.congr (hb : IsSumGrading c η A a α b) (h : ∑ k, c k = ∑ k, c' k) :
    IsSumGrading c' η A a α b := by
  have hp : place c = place c' := by simp only [place, h]
  rw [IsSumGrading, productSphere_congr h, hp] at hb
  exact hb

end SeidelSmith
