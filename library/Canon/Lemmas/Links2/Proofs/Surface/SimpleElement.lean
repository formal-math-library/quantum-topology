import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.CircleLoops
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Manifold.Surface.SimpleElement
import Canon.Surface.SimpleElement

/-!
# Simple elements of the fundamental group of a surface

A non-trivial element of the fundamental group is simple when it is freely homotopic to a simple
closed curve.  In `Canon.IsSimpleElement` the curve is a smooth embedding of the circle, officially,
in `Surface.IsSimpleElement`, a topological one.  On a closed surface every topological embedding of
the circle is carried to a smooth one by an isotopy, so the two notions agree.

## Main results

* `Published2.Links.SimpleElement.isSimpleElement_iff`: the two notions agree on closed surfaces.
-/

open Function Set Topology
open scoped Manifold ContDiff unitInterval

namespace Published2.Links.SimpleElement

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {x : M}

/-- On every manifold an element that is freely homotopic to a smooth simple closed curve is simple
in the official sense. -/
theorem isSimpleElement_of_smooth {γ : FundamentalGroup M x} (h : Canon.IsSimpleElement J γ) :
    Surface.IsSimpleElement γ := by
  obtain ⟨hne, p, c, F, hp, hF0, hF1, hF⟩ := h
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap p
  obtain ⟨K, hK⟩ := FundamentalGroup.exists_cylinder_of_square F hF
  refine ⟨hne, p, ℓ, K.comp (.prodMk (.const _ 1) (.id _)), hp.symm, fun t => (hℓ t).symm,
    FundamentalGroup.homotopic_of_square F hF (fun t => (hℓ t).trans (hF0 t).symm)
      fun t => hK 1 t, ?_⟩
  refine ((K.comp (.prodMk (.const _ 1) (.id _))).continuous.isClosedEmbedding ?_).isEmbedding
  intro z w h
  obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
  obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
  have h' : c s = c t := by
    rw [← hF1, ← hF1, ← hK, ← hK]
    exact h
  obtain ⟨m, hm⟩ := c.injective_mod s t h'
  exact Circle.exp_eq_exp.2 ⟨-m, by rw [hm]; push_cast; ring⟩

end Manifold

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {x : S}

/-- On a closed surface an element of the fundamental group is simple in the sense of the proofs,
freely homotopic to a smooth simple closed curve, exactly when it is simple in the official sense,
freely homotopic to a topological one. -/
theorem isSimpleElement_iff (γ : FundamentalGroup S x) :
    Canon.IsSimpleElement (𝓡 2) γ ↔ Surface.IsSimpleElement γ := by
  refine ⟨isSimpleElement_of_smooth, fun ⟨hne, p, ℓ, η, hγ, hp, hh, hη⟩ => ?_⟩
  obtain ⟨c, F, hF, h0, -, h1⟩ := Surface.exists_isotopy_image_eq_smooth (P := ∅) isClosed_empty
    ⟨η, hη, rfl⟩ (disjoint_empty _)
  let α : ℝ → S := fun t => η (Circle.exp (2 * Real.pi * t))
  have hα : Continuous α := hη.continuous.comp (by fun_prop)
  have hαp : Periodic α 1 := fun t => by simp [α, mul_add, Circle.exp_add, Circle.exp_two_pi]
  have hαi : ∀ s t, α s = α t → ∃ k : ℤ, t = s + k := fun s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hη.injective h)
    refine ⟨-m, mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_⟩
    push_cast
    linarith
  have hFα : Surface.LoopHomotopic α fun t => F 1 (α t) :=
    ⟨fun q => F (projIcc 0 1 zero_le_one q.1) (α q.2),
      hF.comp (f := fun q : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one q.1, α q.2))
        ((continuous_projIcc.comp continuous_fst).prodMk (hα.comp continuous_snd)),
      fun t => by simp [h0], fun t => by simp, fun u t => by simp only [hαp t]⟩
  obtain ⟨ε, hε, hc⟩ := Surface.LoopHomotopic.of_range_subset_range (α := fun t => F 1 (α t))
    (β := c.toFun) ((F 1).continuous.comp hα) (fun t => congrArg _ (hαp t))
    (fun s t h => hαi s t ((F 1).injective h)) c.contMDiff_toFun.continuous c.periodic
    c.injective_mod (by
      rintro _ ⟨t, rfl⟩
      exact h1.subset ⟨_, ⟨_, rfl⟩, rfl⟩)
  obtain ⟨G, hG, hG0, hG1, hGp⟩ := ((FurtherProofs.InstantonKnot.loopHomotopic_circle hh).trans
    hFα).trans hc
  have hu : Canon.SimpleClosedCurve.IsParameterChange fun t => ε * t :=
    ⟨contDiff_const.mul contDiff_id, fun t => by rcases hε with rfl | rfl <;> simp, by
      rcases hε with rfl | rfl
      exacts [⟨1, .inl rfl, fun t => by push_cast; ring⟩,
        ⟨-1, .inr rfl, fun t => by push_cast; ring⟩]⟩
  refine ⟨hne, p, c.reparam _ hu, ⟨fun q => G (q.1, q.2), hG.comp (by fun_prop)⟩, hγ.symm,
    fun t => ?_, fun t => hG1 t, fun u => ?_⟩
  · exact (hG0 t).trans (hp t).symm
  · simpa using (hGp u 0).symm

end Published2.Links.SimpleElement
