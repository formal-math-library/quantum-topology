/-
Linear equations on a union of surfaces whose further unknowns and equations live on one part.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.SumCurve
import Canon.Lemmas.FloerApplications.Taubes.Systems.UnionOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Summand

/-!
# Unknowns and equations on a part of a surface

Let a punctured surface be the union of two parts, and let the functions of the further unknowns and
equations of a linear equation be zero on the second part. Then the operator of the equation is the
direct sum of its restriction to the first part, with the further unknowns and equations, and of its
restriction to the second one, without them.

## Main results

* `FarFloer.Taubes.exists_isSumWith`: the operator is the direct sum.
* `FarFloer.Taubes.isSubsurface_sum`: some of the pieces of a union of curves are a part.
* `FarFloer.Taubes.IsSubsurface.memLp_iff`, `FarFloer.Taubes.IsSubsurface.integral_eq`: functions
  that are zero off a part.
-/

universe u

open Complex EmbeddedContact Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v v' : Parametrisation M} [T2Space v.Domain] [T2Space v'.Domain]
  [CompactSpace v'.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] [IsManifold 𝓘(ℂ) ω v'.Domain]
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ} {j : v'.Domain → v.Domain}

/-- The areas on a part of the surface. -/
private theorem IsSubsurface.map_volume [Nonempty (surface v')] (h : IsSubsurface v' v j)
    (hY : IsSurfaceField v σ l Y)
    (hY' : IsSurfaceField v' (fun z => σ (j z)) (fun z => l (j z)) fun z => Y (j z)) :
    (surfaceMetric hY').volume.map h.map = (surfaceMetric hY).volume.restrict (range h.map) := by
  have h3 := (h.isIdentification hY hY').map_restrict
  rwa [show (h.isOpenEmbedding_map.toOpenPartialHomeomorph h.map).target = range h.map by simp,
    show (h.isOpenEmbedding_map.toOpenPartialHomeomorph h.map).source = univ by simp,
    Measure.restrict_univ] at h3

/-- A function that is zero off a part of the surface is square integrable if its restriction is. -/
theorem IsSubsurface.memLp_iff (h : IsSubsurface v' v j) (hY : IsSurfaceField v σ l Y)
    (hY' : IsSurfaceField v' (fun z => σ (j z)) (fun z => l (j z)) fun z => Y (j z))
    {f : v.Domain → ℂ} (hf : ∀ z ∈ v.interior, z ∉ range j → f z = 0) :
    MemLp (fun z : surface v' => f (j z)) 2 (surfaceMetric hY').volume ↔
      MemLp (fun z : surface v => f z) 2 (surfaceMetric hY).volume := by
  have h1 : (range h.map).indicator (fun z : surface v => f z) = fun z : surface v => f z :=
    indicator_eq_self.2 fun z hz => h.mem_range_map.2 (not_not.1 fun h' => hz (hf z z.2 h'))
  have h2 := h.isOpenEmbedding_map.measurableEmbedding
  rw [← h1, memLp_indicator_iff_restrict h2.measurableSet_range]
  rcases isEmpty_or_nonempty (surface v') with h0 | h0
  · rw [range_eq_empty, Measure.restrict_empty,
      Measure.eq_zero_of_isEmpty (surfaceMetric hY').volume]
    simp
  · rw [← h.map_volume hY hY']
    exact (h2.memLp_map_measure_iff (f := h.map) (g := fun z : surface v => f z)).symm

/-- The integral of a function that is zero off a part of the surface. -/
theorem IsSubsurface.integral_eq (h : IsSubsurface v' v j) (hY : IsSurfaceField v σ l Y)
    (hY' : IsSurfaceField v' (fun z => σ (j z)) (fun z => l (j z)) fun z => Y (j z))
    {f : v.Domain → ℝ} (hf : ∀ z ∈ v.interior, z ∉ range j → f z = 0) :
    ∫ z : surface v', f (j z) ∂(surfaceMetric hY').volume =
      ∫ z : surface v, f z ∂(surfaceMetric hY).volume := by
  have h1 (z : surface v) (hz : z ∉ range h.map) : f z = 0 := hf z z.2 (h.mem_range_map.not.1 hz)
  have h2 := h.isOpenEmbedding_map.measurableEmbedding
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h1]
  rcases isEmpty_or_nonempty (surface v') with h0 | h0
  · rw [range_eq_empty, Measure.restrict_empty,
      Measure.eq_zero_of_isEmpty (surfaceMetric hY').volume, integral_zero_measure,
      integral_zero_measure]
  · rw [← h.map_volume hY hY', h2.integral_map]
    rfl

variable {v₁ v₂ : Parametrisation M} [CompactSpace v.Domain] [CompactSpace v₁.Domain]
  [T2Space v₁.Domain] [IsManifold 𝓘(ℂ) ω v₁.Domain] [CompactSpace v₂.Domain] [T2Space v₂.Domain]
  [IsManifold 𝓘(ℂ) ω v₂.Domain] {j₁ : v₁.Domain → v.Domain} {j₂ : v₂.Domain → v.Domain}

/-- An equation on the union of two surfaces, whose further unknowns and equations are zero on the
second one, is the direct sum of the equations on the parts. -/
theorem exists_isSumWith (hY : IsSurfaceField v σ l Y)
    (hY₁ : IsSurfaceField v₁ (fun z => σ (j₁ z)) (fun z => l (j₁ z)) fun z => Y (j₁ z))
    (hY₂ : IsSurfaceField v₂ (fun z => σ (j₂ z)) (fun z => l (j₂ z)) fun z => Y (j₂ z))
    (h₁ : IsSubsurface v₁ v j₁) (h₂ : IsSubsurface v₂ v j₂) (hj : range j₂ = (range j₁)ᶜ) :
    ∃ (a : SobolevField hY ≃L[ℝ] SobolevField hY₁ × SobolevField hY₂)
      (b : SquareField hY ≃L[ℝ] SquareField hY₁ × SquareField hY₂),
      ∀ {B} (hB : IsBoundedTerm v B) (hB₁ : IsBoundedTerm v₁ fun z => B (j₁ z))
        (hB₂ : IsBoundedTerm v₂ fun z => B (j₂ z)) {m n : ℕ} {c : Fin m → v.Domain → ℂ}
        {d : Fin n → v.Domain → ℂ},
        (∀ z ∈ v₂.interior, (∀ i, c i (j₂ z) = 0) ∧ ∀ i, d i (j₂ z) = 0) →
        IsSumWith a b (borderedBy (termOperator hY hB) (fun i => squareVector hY (c i))
            (fun i => squareForm hY (d i)) 0)
          (borderedBy (termOperator hY₁ hB₁) (fun i => squareVector hY₁ fun z => c i (j₁ z))
            (fun i => squareForm hY₁ fun z => d i (j₁ z)) 0) (termOperator hY₂ hB₂) := by
  obtain ⟨a, b, h3, h4⟩ := exists_unionEquiv hY hY₁ hY₂ h₁ h₂ hj
  have h5 {f : v.Domain → ℂ} (hf : ∀ z ∈ v₂.interior, f (j₂ z) = 0) :
      b (squareVector hY f) = (squareVector hY₁ fun z => f (j₁ z), 0) ∧
        ∀ K, squareForm hY f K = squareForm hY₁ (fun z => f (j₁ z)) (a K).1 := by
    have h6 : (squareVector hY₂ fun z => f (j₂ z)) = 0 := by
      rw [squareVector]
      split_ifs with h6
      · exact Lp.ext ((h6.coeFn_toLp.trans (.of_forall fun z => hf z z.2)).trans
          (Lp.coeFn_zero _ _ _).symm)
      · rfl
    by_cases h7 : MemLp (fun z : surface v => f z) 2 (surfaceMetric hY).volume
    · refine ⟨(h3 f h7).1.trans (by rw [h6]), fun K => ((h3 f h7).2 K).trans ?_⟩
      rw [squareForm, squareForm, h6]
      simp
    · have h8 : ¬MemLp (fun z : surface v₁ => f (j₁ z)) 2 (surfaceMetric hY₁).volume := by
        rwa [h₁.memLp_iff hY hY₁ fun z hz hz₁ => ?_]
        obtain ⟨w, rfl⟩ : z ∈ range j₂ := hj ▸ hz₁
        exact hf w fun hw => hz ((h₂.mem_punctures w).2 hw)
      have h9 : squareVector hY f = 0 := dif_neg h7
      have h10 : (squareVector hY₁ fun z => f (j₁ z)) = 0 := dif_neg h8
      refine ⟨?_, fun K => ?_⟩
      · rw [h9, h10, map_zero]
        rfl
      · rw [squareForm, squareForm, h9, h10]
        simp
  refine ⟨a, b, fun {B} hB hB₁ hB₂ {m n c d} h x => ?_⟩
  have h6 (i : Fin m) := h5 fun z hz => (h z hz).1 i
  have h7 (i : Fin n) := h5 fun z hz => (h z hz).2 i
  refine ⟨?_, ?_⟩
  · simp only [borderedBy_apply, map_add, map_sum, map_smul, h4 hB hB₁ hB₂, (h6 _).1]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  · simp only [borderedBy_apply, (h7 _).2]

/-- The restriction of a bounded term. -/
theorem IsSubsurface.isBoundedTerm {v v' : Parametrisation M} {j : v'.Domain → v.Domain}
    (h : IsSubsurface v' v j) {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} (hB : IsBoundedTerm v B) :
    IsBoundedTerm v' fun z => B (j z) :=
  have h1 (z : v'.Domain) (hz : z ∈ v'.interior) : j z ∈ v.interior :=
    fun h2 => hz ((h.mem_punctures z).1 h2)
  ⟨hB.continuousOn.comp h.isOpenEmbedding.continuous.continuousOn h1,
    hB.exists_norm_le.imp fun _ hC z hz => hC _ (h1 z hz)⟩

/-- Some of the pieces of a union of curves. -/
theorem isSubsurface_sum {m n : ℕ} {u : Fin m → Parametrisation M} {f : Fin n → Fin m}
    (hf : Injective f) : IsSubsurface (sumCurve (.refl (Fin n)) fun k => u (f k))
      (sumCurve (.refl (Fin m)) u) fun z => ⟨f z.1, z.2⟩ where
  isOpenEmbedding := (Topology.isOpenEmbedding_sigmaMap (σ := fun k => (u (f k)).Domain)
    (τ := fun k => (u k).Domain) (f₂ := fun _ => id) hf).2 fun k => .id
  mem_punctures z := (toSum_mem_punctures (e := .refl (Fin m)) (u := u) (k := f z.1)
    (z := z.2)).trans (toSum_mem_punctures (e := .refl (Fin n)) (u := fun k => u (f k))
      (k := z.1) (z := z.2)).symm
  chartAt_eq := by
    rintro ⟨k, z⟩ ⟨k', w⟩
    rcases eq_or_ne k k' with rfl | hk
    · exact (chartAt_toSum (e := .refl (Fin m)) (u := u) (k := f k) z w).trans
        (chartAt_toSum (e := .refl (Fin n)) (u := fun k => u (f k)) (k := k) z w).symm
    · have h1 : ¬∃ a, (⟨f k, a⟩ : Σ k, (u k).Domain) = ⟨f k', w⟩ :=
        fun ⟨_, ha⟩ => hk (hf (congrArg Sigma.fst ha))
      have h2 : ¬∃ a, (⟨k, a⟩ : Σ k, (u (f k)).Domain) = ⟨k', w⟩ :=
        fun ⟨_, ha⟩ => hk (congrArg Sigma.fst ha)
      exact (extend_apply' _ (fun _ => Classical.arbitrary ℂ) _ h1).trans
        (extend_apply' _ (fun _ => Classical.arbitrary ℂ) _ h2).symm

end FarFloer.Taubes
