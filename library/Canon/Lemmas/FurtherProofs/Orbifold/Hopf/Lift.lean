/-
Lifts of diffeomorphisms which keep two complex functions.
-/
import Canon.Lemmas.Manifold.ZeroSetLift
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Lift

/-!
# Lifts to the orbifolds of two complex functions

A Hopf map `ψ` makes a manifold an orbifold, over which the square roots of `ψ` are smooth.  A local
diffeomorphism which carries one such map to another one lifts to the manifolds over the orbifolds,
and the lift can be chosen to carry given square roots to given ones.

## Main results

* `FurtherProofs.Orbifold.IsHopfSpace.exists_isLift`: the lift.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Where the square of one function is that of another one, both have the same critical
directions. -/
theorem fderiv_eq_zero_of_sq_eq {a b : E → ℂ} {a' b' : E →L[ℝ] ℂ} {z v : E}
    (ha : HasFDerivAt a a' z) (hb : HasFDerivAt b b' z) (h : ∀ᶠ w in 𝓝 z, a w ^ 2 = b w ^ 2)
    (hv : a' v = 0) : b' v = 0 := by
  by_cases h0 : b z = 0
  · have h1 : a z = 0 := by simpa [h0] using h.self_of_nhds
    have h2 := ((ha.hasLineDerivAt v).tendsto_slope_zero.pow 2).congr' (f₂ := fun t =>
      (t⁻¹ • (b (z + t • v) - b z)) ^ 2) ?_
    · have h3 := tendsto_nhds_unique ((hb.hasLineDerivAt v).tendsto_slope_zero.pow 2) h2
      simpa [hv] using h3
    · have hc : Tendsto (fun t : ℝ => z + t • v) (𝓝[≠] 0) (𝓝 z) := by
        have : Continuous fun t : ℝ => z + t • v := by fun_prop
        simpa using this.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ) (a := 0))
      filter_upwards [hc.eventually h] with t ht
      simp only [h0, h1, sub_zero, smul_pow, ht]
  · have h1 := (ha.pow 2).unique ((hb.pow 2).congr_of_eventuallyEq h)
    have h2 := congrArg (fun L : E →L[ℝ] ℂ => L v) h1
    simpa [hv, h0] using h2

variable [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M]
  {ψ : M → ℂ × ℂ}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [OrbifoldSpace I' M']
  {ψ' : M' → ℂ × ℂ} {j : OpenPartialHomeomorph M' M}

omit [FiniteDimensional ℝ E] in
/-- The derivative of a function in the chart at the given point. -/
theorem hasFDerivAt_comp_extChartAt_symm {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : N → F} {y : N}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f y) {f' : E →L[ℝ] F} (hf' : f' = mfderiv I 𝓘(ℝ, F) f y) :
    HasFDerivAt (f ∘ (extChartAt I y).symm) f' (extChartAt I y y) := by
  have h : HasFDerivWithinAt (f ∘ (extChartAt I y).symm) f' (range I) (extChartAt I y y) :=
    hf' ▸ hf.hasMFDerivAt.2
  rwa [I.range_eq_univ, hasFDerivWithinAt_univ] at h

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Two square roots of the same functions have the same critical directions. -/
theorem IsRoot.mfderiv_eq_zero {W W₀ : Set (Cover I M)} {r r₀ : Cover I M → ℂ × ℂ}
    (hr : IsRoot I ψ W r) (hr₀ : IsRoot I ψ W₀ r₀) {y : Cover I M} (hy : y ∈ W) (hy₀ : y ∈ W₀)
    {v : TangentSpace I y} (hv : mfderiv I 𝓘(ℝ, ℂ × ℂ) r y v = 0) :
    mfderiv I 𝓘(ℝ, ℂ × ℂ) r₀ y v = 0 := by
  have h1 := hasFDerivAt_comp_extChartAt_symm
    ((hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)) rfl
  have h2 := hasFDerivAt_comp_extChartAt_symm
    ((hr₀.contMDiffOn.contMDiffAt (hr₀.isOpen.mem_nhds hy₀)).mdifferentiableAt (by simp)) rfl
  have h3 : ∀ᶠ w in 𝓝 (extChartAt I y y), (extChartAt I y).symm w ∈ W ∩ W₀ :=
    (continuousAt_extChartAt_symm y).eventually_mem (by
      rw [extChartAt_to_inv]
      exact (hr.isOpen.inter hr₀.isOpen).mem_nhds ⟨hy, hy₀⟩)
  have h4 := h3.mono fun w hw => (hr.sq_eq hw.1).trans (hr₀.sq_eq hw.2).symm
  exact Prod.ext
    (fderiv_eq_zero_of_sq_eq h1.fst h2.fst (h4.mono fun w hw => congrArg Prod.fst hw)
      (congrArg Prod.fst hv))
    (fderiv_eq_zero_of_sq_eq h1.snd h2.snd (h4.mono fun w hw => congrArg Prod.snd hw)
      (congrArg Prod.snd hv))

omit [IsManifold I ∞ M] in
/-- A square root and coordinates of the manifold are coordinates of the manifold over the
orbifold. -/
theorem IsHopfSpace.injective_mfderiv (h : IsHopfSpace I ψ) {W : Set (Cover I M)}
    {r : Cover I M → ℂ × ℂ} (hr : IsRoot I ψ W r) {y : Cover I M} (hy : y ∈ W) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F}
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g (proj y))
    (hgi : Injective (mfderiv I 𝓘(ℝ, F) g (proj y))) :
    Injective (mfderiv I 𝓘(ℝ, F × ℂ × ℂ) (fun z => (g (proj z), r z)) y) := by
  obtain ⟨W₀, r₀, hy₀, hr₀, hi⟩ := h.exists_isRoot y
  have hp : MDifferentiableAt I I (proj : Cover I M → M) y :=
    h.contMDiff_proj.mdifferentiableAt (by simp)
  have hd : ∀ {W r}, IsRoot I ψ W r → y ∈ W → MDifferentiableAt I 𝓘(ℝ, ℂ × ℂ) r y :=
    fun hr hy => (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc := ((hg.comp y hp).prodMk_space (hd hr hy)).hasMFDerivAt
  have h1 := hasMFDerivAt_unique (hg.hasMFDerivAt.comp y hp.hasMFDerivAt)
    ((ContinuousLinearMap.fst ℝ F (ℂ × ℂ)).hasMFDerivAt.comp y hc)
  have h2 := hasMFDerivAt_unique (hd hr hy).hasMFDerivAt
    ((ContinuousLinearMap.snd ℝ F (ℂ × ℂ)).hasMFDerivAt.comp y hc)
  refine (injective_iff_map_eq_zero (mfderiv I 𝓘(ℝ, F × ℂ × ℂ) _ y)).2 fun v hv => ?_
  have h3 : mfderiv I I (proj : Cover I M → M) y v = 0 := hgi <|
    (congrArg (fun L : E →L[ℝ] F => L v) h1).trans
      ((congrArg Prod.fst hv).trans (mfderiv I 𝓘(ℝ, F) g (proj y)).map_zero.symm)
  have h4 : mfderiv I 𝓘(ℝ, ℂ × ℂ) r y v = 0 :=
    (congrArg (fun L : E →L[ℝ] ℂ × ℂ => L v) h2).trans (congrArg Prod.snd hv)
  refine hi y hy₀ ((congrArg (fun L : E →L[ℝ] E × ℂ × ℂ => L v)
    (mfderiv_prodMk hp (hd hr₀ hy₀))).trans ?_)
  exact (Prod.ext h3 (hr.mfderiv_eq_zero hr₀ hy hy₀ h4)).trans (map_zero _).symm

omit [FiniteDimensional ℝ E] [OrbifoldSpace I M] [IsManifold I ∞ M] in
/-- The points of the manifold with square roots of the functions at them are the regular zeros of
two complex functions. -/
theorem IsHopfMap.exists_hasStrictFDerivAt (hψ : IsHopfMap I ψ) {m : M} {u : ℂ × ℂ}
    (hu : (u.1 ^ 2, u.2 ^ 2) = ψ m) : ∃ G' : E × ℂ × ℂ →L[ℝ] ℂ × ℂ, Surjective G' ∧
      HasStrictFDerivAt (fun w : E × ℂ × ℂ =>
        (w.2.1 ^ 2, w.2.2 ^ 2) - ψ ((extChartAt I m).symm w.1)) G' (extChartAt I m m, u) := by
  let P' : E →L[ℝ] ℂ × ℂ := mfderiv I 𝓘(ℝ, ℂ × ℂ) ψ m
  have hd := hψ.contMDiff.mdifferentiableAt (x := m) (by simp)
  have hP : HasStrictFDerivAt (ψ ∘ (extChartAt I m).symm) P' (extChartAt I m m) := by
    have h : ContDiffAt ℝ ∞ (ψ ∘ (extChartAt I m).symm) (extChartAt I m m) := by
      have := (contMDiffAt_iff.1 (hψ.contMDiff m)).2
      rwa [I.range_eq_univ, contDiffWithinAt_univ] at this
    have h' : fderiv ℝ _ _ = P' := (hasFDerivAt_comp_extChartAt_symm hd rfl).fderiv
    exact h' ▸ h.hasStrictFDerivAt (by simp)
  have hw : HasStrictFDerivAt (fun w : E × ℂ × ℂ => w.2) (.snd ℝ E (ℂ × ℂ)) (extChartAt I m m, u) :=
    hasStrictFDerivAt_snd
  refine ⟨_, ?_, ((hw.fst.pow 2).prodMk (hw.snd.pow 2)).sub (HasStrictFDerivAt.comp
    (g := ψ ∘ (extChartAt I m).symm) (extChartAt I m m, u) hP hasStrictFDerivAt_fst)⟩
  have h1 : (ψ m).1 = 0 → Surjective fun v => (P' v).1 := fun h => by
    have h' := ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasMFDerivAt.comp m hd.hasMFDerivAt).mfderiv
    exact fun s => (hψ.surjective_fst h s).imp fun v hv =>
      (congrArg (fun L : E →L[ℝ] ℂ => L v) h').symm.trans hv
  have h2 : (ψ m).2 = 0 → Surjective fun v => (P' v).2 := fun h => by
    have h' := ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasMFDerivAt.comp m hd.hasMFDerivAt).mfderiv
    exact fun s => (hψ.surjective_snd h s).imp fun v hv =>
      (congrArg (fun L : E →L[ℝ] ℂ => L v) h').symm.trans hv
  rintro ⟨s, t⟩
  obtain ⟨v, a, b, rfl, rfl⟩ : ∃ (v : E) (a b : ℂ),
      2 * u.1 * a - (P' v).1 = s ∧ 2 * u.2 * b - (P' v).2 = t := by
    have hne := hψ.ne_zero m
    rw [← hu] at h1 h2 hne
    by_cases hu₁ : u.1 = 0
    · have hu₂ : u.2 ≠ 0 := fun hu₂ => hne (by simp [hu₁, hu₂])
      obtain ⟨v, hv⟩ := h1 (by simp [hu₁]) (-s)
      refine ⟨v, 0, (t + (P' v).2) / (2 * u.2), by simp [hv], ?_⟩
      field_simp
      ring
    · by_cases hu₂ : u.2 = 0
      · obtain ⟨v, hv⟩ := h2 (by simp [hu₂]) (-t)
        refine ⟨v, (s + (P' v).1) / (2 * u.1), 0, ?_, by simp [hv]⟩
        field_simp
        ring
      · refine ⟨0, s / (2 * u.1), t / (2 * u.2), ?_, ?_⟩ <;> simp <;> field_simp
  refine ⟨(v, a, b), ?_⟩
  simp
  rfl

omit [IsManifold I' ∞ M'] in
/-- **Lifts.** A local diffeomorphism which carries a Hopf map to a Hopf map lifts to the manifolds
over the orbifolds, and the lift carries given square roots to each other. -/
theorem IsHopfSpace.exists_isLift (hψ : IsHopfMap I ψ) (h : IsHopfSpace I ψ)
    (h' : IsHopfSpace I' ψ') (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target) (hψ' : ∀ x ∈ j.source, ψ (j x) = ψ' x) {x : M'}
    (hx : x ∈ j.source) {W W' r r'} (hr : IsRoot I ψ W r) (hr' : IsRoot I' ψ' W' r')
    (hW : lift (j x) ∈ W) (hW' : lift x ∈ W') (h0 : r (lift (j x)) = r' (lift x)) :
    ∃ e, OrbifoldSpace.IsLift j x e ∧ ∀ y ∈ e.source, r (e y) = r' y := by
  let φ := extChartAt I (j x)
  have hφ : IsOpen φ.source := isOpen_extChartAt_source (j x)
  have hjφ : IsOpen (j.source ∩ j ⁻¹' φ.source) := j.isOpen_inter_preimage hφ
  have hmd : j.MDifferentiable I' I :=
    ⟨hj.mdifferentiableOn (by simp), hj'.mdifferentiableOn (by simp)⟩
  have hb := hmd.mfderiv_bijective hx
  have hE : finrank ℝ E' = finrank ℝ E :=
    (LinearEquiv.ofBijective (mfderiv I' I j x).toLinearMap hb).finrank_eq
  obtain ⟨G', hG', hG⟩ := hψ.exists_hasStrictFDerivAt (m := j x) (u := r (lift (j x)))
    (by rw [hr.sq_eq hW, proj_lift])
  have hm := mem_extChartAt_source (I := I) (j x)
  have hφi : Injective (mfderiv I 𝓘(ℝ, E) φ (j x)) := (isInvertible_mfderiv_extChartAt hm).injective
  have hφd : MDifferentiableAt I 𝓘(ℝ, E) φ (j x) :=
    mdifferentiableAt_extChartAt (mem_chart_source H (j x))
  have hφc : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hc : ContMDiffOn I 𝓘(ℝ, E × ℂ × ℂ) ∞ (fun y => (φ (proj y), r y)) (W ∩ proj ⁻¹' φ.source) :=
    (hφc.comp h.contMDiff_proj.contMDiffOn fun y hy => hy.2).prodMk_space
      (hr.contMDiffOn.mono inter_subset_left)
  have hi : Injective (mfderiv I 𝓘(ℝ, E × ℂ × ℂ) (fun y => (φ (proj y), r y)) (lift (j x))) :=
    h.injective_mfderiv hr hW (by rwa [proj_lift]) (by rwa [proj_lift])
  have hc' : ContMDiffOn I' 𝓘(ℝ, E × ℂ × ℂ) ∞ (fun y => (φ (j (proj y)), r' y))
      (W' ∩ proj ⁻¹' (j.source ∩ j ⁻¹' φ.source)) :=
    (hφc.comp (hj.comp h'.contMDiff_proj.contMDiffOn fun y hy => hy.2.1)
      fun y hy => hy.2.2).prodMk_space (hr'.contMDiffOn.mono inter_subset_left)
  have hi' : Injective (mfderiv I' 𝓘(ℝ, E × ℂ × ℂ) (fun y => (φ (j (proj y)), r' y)) (lift x)) :=
    h'.injective_mfderiv (g := φ ∘ j) hr' hW' (by
      rw [proj_lift]
      exact hφd.comp x (hmd.mdifferentiableAt hx)) (by
      rw [proj_lift, mfderiv_comp x hφd (hmd.mdifferentiableAt hx)]
      exact hφi.comp hb.1)
  obtain ⟨e, h1, h2, h3, h4, h5, h6, h7⟩ := Manifold.exists_lift_of_injective_mfderiv
    (G := fun w : E × ℂ × ℂ => (w.2.1 ^ 2, w.2.2 ^ 2) - ψ (φ.symm w.1)) (G' := G')
    (by rw [proj_lift]; exact hG) hG' finrank_prod.symm hE
    (hr.isOpen.inter (hφ.preimage continuous_proj)) hc
    ⟨hW, by rw [mem_preimage, proj_lift]; exact hm⟩ hi
    (fun y hy => sub_eq_zero.2 ((hr.sq_eq hy.1).trans (congrArg ψ (φ.left_inv hy.2)).symm))
    (hr'.isOpen.inter (hjφ.preimage continuous_proj)) hc'
    ⟨hW', by rw [mem_preimage, proj_lift]; exact ⟨hx, hm⟩⟩ hi'
    (fun y hy => sub_eq_zero.2 ((hr'.sq_eq hy.1).trans ((hψ' _ hy.2.1).symm.trans
      (congrArg ψ (φ.left_inv hy.2.2)).symm))) (by rw [proj_lift, proj_lift, h0])
  have hp : ∀ {y}, y ∈ e.source → proj (e y) = j (proj y) := fun {y} hy =>
    φ.injOn (h4 (e.map_source hy)).2 (h3 hy).2.2 (congrArg Prod.fst (h5 y hy))
  exact ⟨e, ⟨h6, h7, h1, h2, fun hy => (h3 hy).2.1, hp, fun hy => by
    rw [h.mem_regular_iff, h'.mem_regular_iff, hp hy, hψ' _ (h3 hy).2.1]⟩,
    fun y hy => congrArg Prod.snd (h5 y hy)⟩

end FurtherProofs.Orbifold
