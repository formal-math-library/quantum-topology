/-
Solving a smooth family of Fredholm equations with finitely many additional parameters.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-!
# Smooth families of Fredholm equations

For a smooth family of operators `1 + T`, with `T` compact at one parameter, every vector near this
parameter is the sum of a vector in the range and of a combination of given vectors, as soon as no
functional vanishes on the range and on the given vectors.  The solution depends smoothly on the
parameter.

## Main results

* `FurtherTheory.Faithful.exists_solution_family`
-/

open Filter Topology Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherTheory.Faithful

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {I : Type*}

omit [CompleteSpace X] in
/-- A Fredholm operator is onto up to given vectors when no functional vanishes on its range and on
these vectors. -/
theorem exists_add_sum_eq {A : X →L[ℂ] X} (hA : IsFredholm A) {e : I → X}
    (hd : ∀ l : X →L[ℂ] ℂ, (∀ g, l (A g) = 0) → (∀ i, l (e i) = 0) → l = 0) (y : X) :
    ∃ (u : X) (a : I →₀ ℂ), A u + (a.sum fun i c => c • e i) = y := by
  have hcl : IsClosed (A.range : Set X) := hA.isClosed_range
  have hfin : FiniteDimensional ℂ (X ⧸ A.range) := hA.finite_coker
  suffices h : A.range ⊔ Submodule.span ℂ (Set.range e) = ⊤ by
    obtain ⟨_, ⟨u, rfl⟩, z, hz, hy⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : y ∈ _)
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
    exact ⟨u, a, hy⟩
  by_contra hne
  set W := (A.range ⊔ Submodule.span ℂ (Set.range e)).map A.range.mkQ with hW
  have hWt : W < ⊤ := lt_top_iff_ne_top.2 fun hWt => hne (by
    have := congrArg (Submodule.comap A.range.mkQ) hWt
    rwa [hW, Submodule.comap_map_mkQ, Submodule.comap_top, ← sup_assoc, sup_idem] at this)
  obtain ⟨f, hf, hfW⟩ := Submodule.exists_le_ker_of_lt_top W hWt
  have h0 := hd ((LinearMap.toContinuousLinearMap f).comp A.range.mkQL) (fun g => ?_) fun i => ?_
  · refine hf (LinearMap.ext fun q => ?_)
    obtain ⟨x, rfl⟩ := A.range.mkQ_surjective q
    exact congrArg (fun l : X →L[ℂ] ℂ => l x) h0
  · exact hfW (Submodule.mem_map_of_mem (Submodule.mem_sup_left ⟨g, rfl⟩))
  · exact hfW (Submodule.mem_map_of_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)))

/-- **Smooth families of Fredholm equations.**  The operators are `1 + T x`, with `T x₀` compact,
and the vectors `e i x` complete the range at `x₀`. -/
theorem exists_solution_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → X →L[ℂ] X} {e : I → E → X} {x₀ : E} {n : WithTop ℕ∞} (hT : ContDiffAt ℝ n T x₀)
    (he : ∀ i, ContDiffAt ℝ n (e i) x₀) (hc : IsCompactOperator (T x₀))
    (hd : ∀ l : X →L[ℂ] ℂ, (∀ g, l (g + T x₀ g) = 0) → (∀ i, l (e i x₀) = 0) → l = 0) :
    ∃ (s : Finset I) (R : E → X →L[ℂ] X) (c : I → E → X →L[ℂ] ℂ),
      ContDiffAt ℝ n R x₀ ∧ (∀ i, ContDiffAt ℝ n (c i) x₀) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ g, R x g + T x (R x g) + ∑ i ∈ s, c i x g • e i x = g := by
  classical
  have h1 : IsFredholm (1 : X →L[ℂ] X) := IsFredholm.of_isQuasiInverse (v := 1)
    ⟨by simp [LinearMap.IsLeftQuasiInverse]; rfl, by simp [LinearMap.IsRightQuasiInverse]; rfl⟩
  have hA : IsFredholm (1 + T x₀) := (FloerAnalysis.isFredholm_add_compact h1 hc).1
  obtain ⟨v, -, hv⟩ := hA.exists_isQuasiInverse
  -- the error of the approximate inverse has finite rank
  set F : X →L[ℂ] X := 1 - (1 + T x₀) ∘L v with hF
  have hFr : FiniteDimensional ℂ F.range := by
    have h2 := LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.1 hv.equiv
    have h3 := h2.neg.isNoetherian_range
    rw [neg_sub] at h3
    exact @Module.IsNoetherian.finite ℂ _ _ _ _ h3
  set b := Module.finBasis ℂ F.range with hb
  choose u a hua using fun k => exists_add_sum_eq hA hd (b k : X)
  let l : Fin (finrank ℂ F.range) → X →L[ℂ] ℂ := fun k =>
    (LinearMap.toContinuousLinearMap (b.coord k)).comp (F.codRestrict F.range fun x => ⟨x, rfl⟩)
  have hl : ∀ g, ∑ k, l k g • (b k : X) = F g := fun g => by
    have h2 := congrArg (F.range.subtype) (b.sum_repr ⟨F g, g, rfl⟩)
    rw [map_sum] at h2
    exact h2
  let s : Finset I := Finset.univ.biUnion fun k => (a k).support
  let R₀ : X →L[ℂ] X := v + ∑ k, (l k).smulRight (u k)
  let c₀ : I → X →L[ℂ] ℂ := fun i => ∑ k, a k i • l k
  let M : E → X →L[ℂ] X := fun x => (1 + T x) ∘L R₀ + ∑ i ∈ s, (c₀ i).smulRight (e i x)
  have hM₀ : M x₀ = 1 := by
    ext g
    have h2 : ∑ i ∈ s, c₀ i g • e i x₀ = ∑ k, l k g • ((a k).sum fun i c => c • e i x₀) := by
      simp only [c₀, FunLike.coe_sum, Finset.sum_apply, Finset.sum_smul, smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finsupp.sum_of_support_subset (a k) (Finset.subset_biUnion_of_mem
        (fun k => (a k).support) (Finset.mem_univ k)) (fun i c => c • e i x₀)
        fun i _ => zero_smul _ _, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    have h3 : (1 + T x₀) (∑ k, l k g • u k) + ∑ i ∈ s, c₀ i g • e i x₀ = F g := by
      rw [h2, map_sum, ← Finset.sum_add_distrib, ← hl]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, ← smul_add, hua]
    have h4 : M x₀ g = (1 + T x₀) (R₀ g) + ∑ i ∈ s, c₀ i g • e i x₀ := by simp [M]
    have h5 : R₀ g = v g + ∑ k, l k g • u k := by simp [R₀]
    rw [h4, h5, map_add, add_assoc, h3, hF]
    simp
  have hM : ContDiffAt ℝ n M x₀ := by
    refine ((contDiffAt_const.add hT).mul contDiffAt_const).add (ContDiffAt.sum fun i _ => ?_)
    exact ((ContinuousLinearMap.smulRightL ℂ X X (c₀ i)).restrictScalars ℝ).contDiff.contDiffAt.comp
      x₀ (he i)
  have hinv : ContDiffAt ℝ n (fun x => Ring.inverse (M x)) x₀ := by
    have h2 := contDiffAt_ringInverse ℝ (n := n) (1 : (X →L[ℂ] X)ˣ)
    rw [Units.val_one, ← hM₀] at h2
    exact h2.comp x₀ hM
  refine ⟨s, fun x => R₀ * Ring.inverse (M x), fun i x => c₀ i ∘L Ring.inverse (M x),
    contDiffAt_const.mul hinv, fun i => ?_, ?_⟩
  · exact ((ContinuousLinearMap.compL ℂ X X ℂ (c₀ i)).restrictScalars ℝ).contDiff.contDiffAt.comp
      x₀ hinv
  · have hu : ∀ᶠ x in 𝓝 x₀, IsUnit (M x) := hM.continuousAt.eventually
      (Units.isOpen.mem_nhds (by rw [hM₀]; exact isUnit_one))
    filter_upwards [hu] with x hx g
    have h2 := congrArg (fun B : X →L[ℂ] X => B g) (Ring.mul_inverse_cancel _ hx)
    simpa [M] using h2

end FurtherTheory.Faithful

end
