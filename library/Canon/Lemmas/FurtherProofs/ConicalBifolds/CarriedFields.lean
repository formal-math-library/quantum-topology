/-
Vector fields of conical bifolds which are carried along isotopies.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.FurtherProofs.ConicalBifolds.CarriedVectors

/-!
# Vector fields over conical bifolds

An isotopy of a manifold which keeps the points of the singular set need not be smooth over a bifold
in normal coordinates.  But it carries continuous vector fields over the bifold to continuous ones.

## Main definition

* `FurtherProofs.ConicalBifolds.IsFieldOver`: continuous vector fields over a bifold.

## Main result

* `FurtherProofs.ConicalBifolds.IsFieldOver.continuousWithinAt`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open GaugeAnalysis (isRegularPoint_iff)
open FurtherProofs.Orbifold (eventually_contMDiffAt_of_isLocalDiffeomorphAt)

namespace FurtherProofs.ConicalBifolds

section Regular

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {c c' : V → M} {x₀ x₀' : V}

/-- Vectors in coordinates which are carried along a smooth family of maps depend continuously on
the vectors and on the points. -/
private theorem tendsto_carried_of_isLocalDiffeomorphAt
    (hc : IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ c x₀) (hc' : IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ c' x₀')
    {Θ : ℝ → M → M} (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => Θ q.1 q.2) {κ : Type*}
    {l : Filter κ} {s : κ → ℝ} {s₀ : ℝ} (hs : Tendsto s l (𝓝 s₀)) {x x' : κ → V}
    (hx : Tendsto x l (𝓝 x₀)) (hx' : Tendsto x' l (𝓝 x₀')) (h₀ : c' x₀' = Θ s₀ (c x₀))
    (hxx' : ∀ k, c' (x' k) = Θ (s k) (c (x k))) {v v' : κ → V} {v₀ v₀' : V}
    (hv : Tendsto v l (𝓝 v₀))
    (hv₀ : mfderiv 𝓘(ℝ, V) I c' x₀' v₀' = mfderiv I I (Θ s₀) (c x₀) (mfderiv 𝓘(ℝ, V) I c x₀ v₀))
    (hvv' : ∀ k, mfderiv 𝓘(ℝ, V) I c' (x' k) (v' k) =
      mfderiv I I (Θ (s k)) (c (x k)) (mfderiv 𝓘(ℝ, V) I c (x k) (v k))) :
    Tendsto v' l (𝓝 v₀') := by
  let F (q : ℝ × V) : V := hc'.localInverse (Θ q.1 (c q.2))
  have hF : ContDiffAt ℝ ∞ F (s₀, x₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod I) ∞ (fun q => (q.1, c q.2)) (s₀, x₀) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        (hc.contMDiffAt.comp (s₀, x₀) contDiff_snd.contMDiff.contMDiffAt)
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp_of_eq hc'.localInverse_contMDiffAt
      ((hΘ _).comp _ h1) h₀.symm)
  have key : ∀ᶠ q : (ℝ × V) × V in 𝓝 ((s₀, x₀), x₀'), c' q.2 = Θ q.1.1 (c q.1.2) →
      ∀ v v', mfderiv 𝓘(ℝ, V) I c' q.2 v' =
        mfderiv I I (Θ q.1.1) (c q.1.2) (mfderiv 𝓘(ℝ, V) I c q.1.2 v) →
          fderiv ℝ F q.1 (0, v) = v' := by
    have h1 := continuousAt_fst (p := ((s₀, x₀), x₀'))
    have h2 := continuousAt_snd (p := ((s₀, x₀), x₀'))
    have h3 := hc'.localInverse_isLocalDiffeomorphAt
    filter_upwards [h1.eventually ((hF.of_le (m := 1) (by simp)).eventually (by simp)),
      h1.eventually (continuousAt_snd.eventually
        (eventually_contMDiffAt_of_isLocalDiffeomorphAt hc)),
      h2.eventually (eventually_contMDiffAt_of_isLocalDiffeomorphAt hc'),
      h2.eventually hc'.localInverse_eventuallyEq_left.eventuallyEq_nhds,
      h2.eventually (hc'.contMDiffAt.continuousAt.eventually
        (eventually_contMDiffAt_of_isLocalDiffeomorphAt h3))]
      with ⟨⟨s, x⟩, x'⟩ hF h4 h5 h6 hi h7 v v' h8
    have hi := hi.mdifferentiableAt (by simp)
    have h4 := h4.mdifferentiableAt (by simp)
    have h9 : MDifferentiableAt I I (Θ s) (c x) :=
      (hΘ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have h10 := mfderiv_comp x' hi (h5.mdifferentiableAt (by simp))
    rw [h6.mfderiv_eq, mfderiv_id] at h10
    have h11 : HasFDerivAt (fun x => F (s, x)) ((fderiv ℝ F (s, x)).comp (.inr ℝ ℝ V)) x :=
      (hF.differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)
    have h12 := mfderiv_comp x (g := hc'.localInverse ∘ Θ s) (f := c) ((h7 ▸ hi).comp (c x) h9) h4
    rw [mfderiv_comp (c x) (h7 ▸ hi) h9] at h12
    refine (DFunLike.congr_fun (h11.hasMFDerivAt.mfderiv.symm.trans h12) v).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun h10 v').symm
    exact (congrArg (fun m => (mfderiv I 𝓘(ℝ, V) hc'.localInverse m : E →L[ℝ] V)
      (mfderiv I I (Θ s) (c x) (mfderiv 𝓘(ℝ, V) I c x v) : E)) h7.symm).trans
        (congrArg (mfderiv I 𝓘(ℝ, V) hc'.localInverse (c' x')) h8.symm)
  have h1 := key.self_of_nhds h₀ _ _ hv₀
  have h2 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
    (((hF.continuousAt_fderiv (by simp)).tendsto.comp (hs.prodMk_nhds hx)).prodMk_nhds
      ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds hv))
  dsimp only at h2
  rw [h1] at h2
  refine h2.congr' ?_
  filter_upwards [((hs.prodMk_nhds hx).prodMk_nhds hx').eventually key] with k hk
  exact hk (hxx' k) _ _ (hvv' k)

end Regular

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- A vector field over a bifold is kept by the sign changes which keep the point. -/
private theorem signAct_eq_of_continuousAt {i : A.Index} {x₀ : Coord n} (hx₀ : x₀ ∈ A.domain i)
    {v : Coord n → Coord n} (hv : ContinuousAt v x₀) {s : Fin n → ℤˣ}
    (hs : s ∈ signGroup (A.axes i)) (h : ∀ x, A.IsRegularPoint i x →
      mfderiv 𝓘(ℝ, Coord n) I (A.chart i) (signAct s x) (v (signAct s x)) =
        mfderiv 𝓘(ℝ, Coord n) I (A.chart i) x (v x)) (hsx : signAct s x₀ = x₀) :
    signAct s (v x₀) = v x₀ := by
  set σ := GaugeAnalysis.BifoldCone.signMap s
  have hσ (x) : σ x = signAct s x := congrFun (GaugeAnalysis.BifoldCone.coe_signMap s) x
  have h1 (x) (hx : A.IsRegularPoint i x) : v (σ x) = σ (v x) := by
    have h2 {y} (hy : y ∈ A.domain i) : A.chart i (σ y) = A.chart i y := (congrArg _ (hσ y)).trans
      ((A.chart_eq_iff i y hy _ (A.stable_domain i s hs hy)).2 ⟨s, hs, rfl⟩).symm
    have h3 : A.IsRegularPoint i (σ x) := by
      have h3 : σ x ∈ A.domain i := hσ x ▸ A.stable_domain i s hs hx.1
      exact (isRegularPoint_iff h3).2 (h2 hx.1 ▸ (isRegularPoint_iff hx.1).1 hx)
    have h4 := mfderiv_comp x ((A.contMDiffAt_chart i _ h3.1 h3.2).mdifferentiableAt (by simp))
      σ.mdifferentiableAt
    have h5 : A.chart i ∘ σ =ᶠ[𝓝 x] A.chart i :=
      eventually_of_mem ((A.isOpen_domain i).mem_nhds hx.1) fun y => h2
    rw [h5.mfderiv_eq, σ.mfderiv_eq] at h4
    have h6 := h x hx
    rw [← hσ] at h6
    exact (A.bijective_mfderiv i _ h3.1 h3.2).1 (h6.trans (DFunLike.congr_fun h4 (v x)))
  have : (𝓝[A.domain i ∩ {x | IsFree (A.axes i) x}] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (GaugeAnalysis.mem_closure_isFree (A.isOpen_domain i) hx₀)
  have h2 : Tendsto σ (𝓝 x₀) (𝓝 x₀) := σ.continuous.tendsto' _ _ ((hσ _).trans hsx)
  have h3 := ((σ.continuous.tendsto _).comp hv).mono_left
    (nhdsWithin_le_nhds (s := A.domain i ∩ {x | IsFree (A.axes i) x}))
  rw [← hσ]
  refine tendsto_nhds_unique (h3.congr' ?_) ((hv.tendsto.comp h2).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with x hx using (h1 x hx).symm

/-- In the charts `c i` the vector field `τ` off the singular set has the coordinates `v i`.  They
are continuous also at the singular points. -/
structure IsFieldOver {ι : Type*} (c : ι → A.Index) (τ : (m : M) → TangentSpace I m)
    (v : ι → Coord n → Coord n) : Prop where
  exists_chart (m : M) : m ∉ S → ∃ i, ∃ x ∈ A.domain (c i), A.chart (c i) x = m
  continuousAt {i : ι} {x : Coord n} : x ∈ A.domain (c i) → ContinuousAt (v i) x
  mfderiv_chart {i : ι} {x : Coord n} : A.IsRegularPoint (c i) x →
    mfderiv 𝓘(ℝ, Coord n) I (A.chart (c i)) x (v i x) = τ (A.chart (c i) x)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- **Vector fields which are carried along an isotopy** of the manifold are continuous over the
bifold, at the singular points in the limits from the regular ones. -/
theorem IsFieldOver.continuousWithinAt (hA : ∀ p ∈ S, A.IsConicalAt p)
    (hS : ∀ p ∈ S, ∃ f : M → ℂ, (∀ᶠ y in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y ∧
      (f y = 0 ↔ y ∈ S)) ∧ Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) f p))
    {ι : Type*} {c : ι → A.Index} {τ : (m : M) → TangentSpace I m} {v : ι → Coord n → Coord n}
    (hv : IsFieldOver c τ v) {Θ : ℝ → M ≃ₘ⟮I, I⟯ M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => Θ q.1 q.2)
    (hΘS : ∀ s, ∀ y ∈ S, Θ s y = y) {i : ι} {v' : ℝ → Coord n → Coord n}
    (h : ∀ s x, A.IsRegularPoint (c i) x → mfderiv 𝓘(ℝ, Coord n) I (A.chart (c i)) x (v' s x) =
      mfderiv I I (Θ s) ((Θ s).symm (A.chart (c i) x)) (τ ((Θ s).symm (A.chart (c i) x))))
    (hvS : ∀ s, ∀ x ∈ A.domain (c i), A.chart (c i) x ∈ S → v' s x = v i x) {s₀ : ℝ} {x₀ : Coord n}
    (hx₀ : x₀ ∈ A.domain (c i)) : ContinuousWithinAt (fun q : ℝ × Coord n => v' q.1 q.2)
      (univ ×ˢ {x | A.IsRegularPoint (c i) x}) (s₀, x₀) := by
  have hΘS' {s y} (hy : y ∈ S) : (Θ s).symm y = y := by
    nth_rw 1 [← hΘS s y hy, Diffeomorph.symm_apply_apply]
  have hΘS'' {s y} (hy : y ∉ S) : (Θ s).symm y ∉ S := fun h => hy (by
    rwa [← (Θ s).apply_symm_apply y, hΘS s _ h])
  -- a chart around the point which goes to the given one
  obtain ⟨i', u₀, hu₀, hu, h0⟩ : ∃ i', ∃ u₀ ∈ A.domain (c i'), A.chart (c i') u₀ =
      (Θ s₀).symm (A.chart (c i) x₀) ∧ (A.chart (c i) x₀ ∈ S → i' = i ∧ u₀ = x₀) := by
    by_cases hx : A.chart (c i) x₀ ∈ S
    · exact ⟨i, x₀, hx₀, (hΘS' hx).symm, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨i', u₀, hu₀, hu⟩ := hv.exists_chart _ (hΘS'' hx)
      exact ⟨i', u₀, hu₀, hu, fun h => absurd h hx⟩
  let κ := {q : (ℝ × Coord n) × Coord n // A.IsRegularPoint (c i) q.1.2 ∧
    A.IsRegularPoint (c i') q.2 ∧ A.chart (c i) q.1.2 = Θ q.1.1 (A.chart (c i') q.2)}
  set l : Filter κ := comap Subtype.val (𝓝 ((s₀, x₀), u₀))
  have h1 : 𝓝[univ ×ˢ {x | A.IsRegularPoint (c i) x}] (s₀, x₀) ≤ map (fun k : κ => k.1.1) l := by
    intro W hW
    obtain ⟨N, hN, hNW⟩ := mem_comap.1 (mem_map.1 hW)
    obtain ⟨N₁, hN₁, N₂, hN₂, h1⟩ := mem_nhds_prod_iff.1 hN
    have h2 : ContinuousAt (fun q : ℝ × Coord n => (Θ q.1).symm (A.chart (c i) q.2)) (s₀, x₀) :=
      ContinuousAt.comp (g := fun q : ℝ × M => (Θ q.1).symm q.2)
        (f := fun q : ℝ × Coord n => (q.1, A.chart (c i) q.2))
        (Manifold.contMDiffAt_symm_family hΘ BoundarylessManifold.isInteriorPoint).continuousAt
        (continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (s₀, x₀))
          (BifoldAtlas.continuousAt_chart hx₀) continuousAt_snd))
    have h3 : A.chart (c i') '' (N₂ ∩ A.domain (c i')) ∈ 𝓝 ((Θ s₀).symm (A.chart (c i) x₀)) :=
      hu ▸ BifoldAtlas.nhds_le_map hu₀
        (image_mem_map (inter_mem hN₂ ((A.isOpen_domain (c i')).mem_nhds hu₀)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hN₁, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (h2 h3)] with ⟨s, x⟩ h4 h5 ⟨u, hu, h6⟩
    have h7 := (isRegularPoint_iff hu.2).2 (h6 ▸ hΘS'' ((isRegularPoint_iff h5.2.1).1 h5.2))
    exact hNW (a := ⟨((s, x), u), h5.2, h7, by
      rw [h6]
      exact ((Θ s).apply_symm_apply _).symm⟩) (h1 ⟨h4, hu.1⟩)
  refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) h1
  have h2 : Tendsto (fun k : κ => k.1) l (𝓝 ((s₀, x₀), u₀)) := tendsto_comap
  have hs : Tendsto (fun k : κ => k.1.1.1) l (𝓝 s₀) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp h2
  have hx : Tendsto (fun k : κ => k.1.1.2) l (𝓝 x₀) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp h2
  have hu' : Tendsto (fun k : κ => k.1.2) l (𝓝 u₀) := continuous_snd.continuousAt.tendsto.comp h2
  have h3 (k : κ) : mfderiv 𝓘(ℝ, Coord n) I (A.chart (c i)) k.1.1.2 (v' k.1.1.1 k.1.1.2) =
      mfderiv I I (Θ k.1.1.1) (A.chart (c i') k.1.2)
        (mfderiv 𝓘(ℝ, Coord n) I (A.chart (c i')) k.1.2 (v i' k.1.2)) := by
    have h3 := h k.1.1.1 k.1.1.2 k.2.1
    rw [k.2.2.2, Diffeomorph.symm_apply_apply] at h3
    rw [hv.mfderiv_chart k.2.2.1]
    exact h3
  have h4 : Tendsto (fun k : κ => v i' k.1.2) l (𝓝 (v i' u₀)) :=
    (hv.continuousAt hu₀).tendsto.comp hu'
  show Tendsto (fun k : κ => v' k.1.1.1 k.1.1.2) _ (𝓝 (v' s₀ x₀))
  by_cases hxS : A.chart (c i) x₀ ∈ S
  · obtain ⟨rfl, rfl⟩ := h0 hxS
    obtain ⟨f, hf, hfs⟩ := hS _ hxS
    rw [hvS s₀ _ hx₀ hxS]
    refine tendsto_carried hx₀ hxS (hA _ hxS) hf hfs hΘ hΘS hs hu' hx
      (fun k => (isRegularPoint_iff k.2.2.1.1).1 k.2.2.1) (fun k => k.2.2.2) h4 (fun g hg hgx =>
        signAct_eq_of_continuousAt hx₀ (hv.continuousAt hx₀) hg (fun x hx => ?_) hgx) h3
    have h5 := A.stable_domain (c i') g hg hx.1
    have h6 := (A.chart_eq_iff (c i') x hx.1 _ h5).2 ⟨g, hg, rfl⟩
    rw [hv.mfderiv_chart hx, hv.mfderiv_chart ((isRegularPoint_iff h5).2
      (h6 ▸ (isRegularPoint_iff hx.1).1 hx)), h6]
  · have h5 : A.IsRegularPoint (c i) x₀ := (isRegularPoint_iff hx₀).2 hxS
    have h6 : A.IsRegularPoint (c i') u₀ := (isRegularPoint_iff hu₀).2 (hu ▸ hΘS'' hxS)
    have h7 : A.chart (c i) x₀ = Θ s₀ (A.chart (c i') u₀) := by
      rw [hu]
      exact ((Θ s₀).apply_symm_apply _).symm
    exact tendsto_carried_of_isLocalDiffeomorphAt (Θ := fun s => Θ s)
      (BifoldAtlas.isLocalDiffeomorphAt_chart h6) (BifoldAtlas.isLocalDiffeomorphAt_chart h5) hΘ hs
      hu' hx h7 (fun k => k.2.2.2) (v' := fun k => v' k.1.1.1 k.1.1.2) h4
      (h3 ⟨((s₀, x₀), u₀), h5, h6, h7⟩) h3

end FurtherProofs.ConicalBifolds
