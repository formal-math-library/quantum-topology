/-
Splitting sets from a cut which rises with the function.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence

/-!
# Splitting sets from a rising cut

A smooth function whose negative side holds exactly the low critical points of a Morse function on a
closed three-manifold, and which at each of its zeros rises in some direction together with that
function, cuts out a splitting set of it.

## Main results

* `HandleCalculus.isSplittingSet_of_forall`: the criterion;
* `HandleCalculus.IsSplitting.exists_rise`: conversely the cut of a splitting rises so.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {f k : M → ℝ}

/-- Where two functions rise in one direction some field makes both rise nearby. -/
private theorem exists_local_field_pos_pair (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) {x : M} {w : TangentSpace (𝓡 3) x}
    (hwf : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x w) (hwk : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x w) :
    ∃ W ∈ 𝓝 x, ∃ V : (y : M) → TangentSpace (𝓡 3) y,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) M)) W ∧
      ∀ y ∈ W, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f y (V y) ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k y (V y) := by
  set e := chartAt E3 x
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ e.source := mem_chart_source _ x
  set v := differential (𝓡 3) (𝓡 3) e x w
  obtain ⟨V, hV, hVd⟩ := exists_chartField he (v := fun _ => v) contDiff_const
  have hVx : V x = w :=
    (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩ hx).1 (hVd x hx).1
  have key : ∀ u : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u x w →
      ∀ᶠ y in 𝓝 x, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u y (V y) := fun u hu hpos => by
    have hc : ContinuousAt (fun y => fderiv ℝ (u ∘ e.symm) (e y) v) x :=
      ((((contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas he))).fderiv_of_isOpen e.open_target (m := 0)
          (by simp)).continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hx))).comp
            (e.continuousAt hx)).clm_apply continuousAt_const
    have hx0 : 0 < fderiv ℝ (u ∘ e.symm) (e x) v := by
      rw [← (hVd x hx).2 u (hu.mdifferentiableAt (by simp)), hVx]; exact hpos
    filter_upwards [hc.eventually (eventually_gt_nhds hx0), e.open_source.eventually_mem hx]
      with y hy hys
    rwa [(hVd y hys).2 u (hu.mdifferentiableAt (by simp))]
  exact ⟨_, (key f hf hwf).and ((key k hk hwk).and (e.open_source.eventually_mem hx)), V,
    hV.mono fun y hy => hy.2.2, fun y hy => ⟨hy.1, hy.2.1⟩⟩

variable [T2Space M] [CompactSpace M]

/-- **The criterion.** A function holding exactly the low critical points on its negative side
which rises with the Morse function at its zeros cuts out a splitting set of it. -/
theorem isSplittingSet_of_forall (hf : IsMorseFunction (𝓡 3) f)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hrise : ∀ x, k x = 0 → ∃ w : TangentSpace (𝓡 3) x,
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x w ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x w)
    (hiff : ∀ p, IsCriticalPoint (𝓡 3) f p → (k p < 0 ↔ IsLowCritical f p)) :
    IsSplittingSet f {x | k x < 0} := by
  set L : Set M := {x | k x = 0}
  have hLc : IsClosed L := isClosed_eq hk.continuous continuous_const
  have hnc : ∀ x ∈ L, ¬IsCriticalPoint (𝓡 3) f x := fun x hx hc => by
    obtain ⟨w, hw, -⟩ := hrise x hx
    exact hw.ne' (DFunLike.congr_fun hc.2 w)
  -- a field which makes both functions rise along the zeros
  set t : (x : M) → Set (TangentSpace (𝓡 3) x) := fun x =>
    {v | x ∈ L → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x v ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x v}
  have key : ∀ (D : E3 →L[ℝ] ℝ) (a b : ℝ) (u v : E3),
      a * D u + b * D v = D (a • u + b • v) := fun D a b u v => by simp
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab hx =>
    ⟨lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (hu hx).1 (hv hx).1 ha hb hab) (key _ a b u v),
      lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (hu hx).2 (hv hx).2 ha hb hab) (key _ a b u v)⟩
  obtain ⟨X₀, hX₀⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := ⊤)
    (TangentSpace (𝓡 3) : M → Type _) t ht fun x₀ => by
    by_cases hx : x₀ ∈ L
    · obtain ⟨w, hwf, hwk⟩ := hrise x₀ hx
      obtain ⟨W, hW, V, hV, hVp⟩ := exists_local_field_pos_pair hf.1 hk hwf hwk
      exact ⟨W, hW, V, hV, fun y hy _ => hVp y hy⟩
    · obtain ⟨V, hV, -⟩ := exists_chartField (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) x₀)
        (v := fun _ => (0 : E3)) contDiff_const
      exact ⟨_, inter_mem ((chartAt E3 x₀).open_source.mem_nhds (mem_chart_source _ x₀))
        (hLc.isOpen_compl.mem_nhds hx), V, hV.mono inter_subset_left,
        fun y hy hyL => absurd hyL hy.2⟩
  obtain ⟨i, e, he, hdis, hdisL⟩ := hf.exists_normalCharts hLc fun p hp hpL => hnc p hpL hp
  have : Finite {p // IsCriticalPoint (𝓡 3) f p} := hf.finite_setOf_isCriticalPoint.to_subtype
  obtain ⟨Z, hZ, hZX, -⟩ := exists_linearField hf.1 (fun q => (he q).2.1) (fun q => q.2)
    (fun p hp => ⟨⟨p, hp⟩, rfl⟩) hdis (K := fun q => {q.1}) (fun q => isClosed_singleton)
    (fun q => singleton_subset_iff.2 (he q).2.1.mem_source) (fun q => rfl) hdisL
    (fun x => X₀ x) fun x₀ hx₀ => by
      by_cases hxL : x₀ ∈ L
      · obtain ⟨W, hW, hpos⟩ : ∃ W ∈ 𝓝 x₀, ∀ y ∈ W,
            0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f y (X₀ y) := by
          refine ⟨_, ?_, fun y hy => hy⟩
          exact (continuous_differential_apply X₀.contMDiff hf.1).continuousAt.eventually
            (eventually_gt_nhds (hX₀ x₀ hxL).1)
        exact ⟨W, hW, fun y => X₀ y, X₀.contMDiff.contMDiffOn,
          fun y hy => ⟨fun _ => hpos y hy, fun _ => rfl⟩⟩
      · obtain ⟨W, hW, V, hV, hVp⟩ := exists_local_field_pos hf.1 hx₀
        exact ⟨_, inter_mem hW (hLc.isOpen_compl.mem_nhds hxL), V, hV.mono inter_subset_left,
          fun y hy => ⟨fun _ => hVp y hy.1, fun hyL => absurd hyL hy.2⟩⟩
  exact ⟨Z, k, ⟨hZ, ⟨hk, fun x hx => (hX₀ x hx).2.trans_eq (by rw [hZX hx])⟩, hiff⟩, rfl⟩

omit [T2Space M] [CompactSpace M] in
/-- At the zeros of the cut of a splitting the function rises with the cut. -/
theorem IsSplitting.exists_rise {X : M → E3} (hs : IsSplitting f X k) {x : M} (hx : k x = 0) :
    ∃ w : TangentSpace (𝓡 3) x,
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x w ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x w :=
  ⟨X x, hs.pseudoGradient.pos x fun hc => (hs.cut.pos x hx).ne' (by
    rw [hs.pseudoGradient.eq_zero x hc]; exact ContinuousLinearMap.map_zero _), hs.cut.pos x hx⟩

end HandleCalculus

end
