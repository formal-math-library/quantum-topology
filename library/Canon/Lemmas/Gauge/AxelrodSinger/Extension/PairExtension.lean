/-
Pull-backs of two-forms on pairs of points at coinciding points.
-/
import Canon.Lemmas.Jacobi.PointClusters.PairPull
import Canon.Lemmas.Jacobi.PointClusters.Tree
import Canon.Lemmas.Jacobi.PointClusters.WedgeForm
import Canon.Lemmas.Gauge.AxelrodSinger.Interface

/-!
# Pull-backs that extend across coinciding points

A two-form on pairs of distinct points extends to the blow-up over a point `x` when in the polar
coordinates of every chart at `x` it extends smoothly to an open neighbourhood of radius zero.
Pulled back by two points of a family whose difference in a chart is a scale times a non-zero
vector, it then agrees at positive scales with a smooth family.  The wedge product over the edges
of a graph, read through a family of configurations, is the antisymmetrised product of these
pull-backs, so it extends with them.

## Main definitions

* `Gauge.AxelrodSinger.ExtendsToBlowupAt`: the extension over a point.
* `Gauge.AxelrodSinger.ExtendsAlong`: a pull-back to a family agrees on a set with a smooth one
  near a parameter.
* `Gauge.AxelrodSinger.edgePull`: the wedge product over the edges read through a family of
  configurations.

## Main results

* `Gauge.AxelrodSinger.extendsAlong_of_apart`, `Gauge.AxelrodSinger.extendsAlong_of_polar`: the
  two kinds of edge between distinct vertices.
* `Gauge.AxelrodSinger.ExtendsAlong.comp`: change of the parameters.
* `Gauge.AxelrodSinger.exists_alternatingMap_edgeWedge`: the wedge product is alternating and
  multilinear.
* `Gauge.AxelrodSinger.exists_contDiffOn_edgePull`: it extends when all the edges do.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- In the polar coordinates of every chart at `x` the pull-back of `η` at positive radius extends
smoothly to a neighbourhood of radius zero over `x`, in each direction. -/
def ExtendsToBlowupAt (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x : M) : Prop :=
  ∀ c : M, x ∈ (extChartAt (𝓡 3) c).source → ∀ v : E3, v ≠ 0 →
    ∃ O ∈ 𝓝 ((extChartAt (𝓡 3) c x, 0, v) : E3 × ℝ × E3),
      ∃ F : E3 × ℝ × E3 → (E3 × ℝ × E3) [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F O ∧
        ∀ p ∈ O, 0 < p.2.1 →
          pairPull η (fun p => (chartPair c p).1) (fun p => (chartPair c p).2) p = F p

/-- The pull-back of `η` by `(X, Y)` agrees on `s` near `q₀` with a smooth family. -/
def ExtendsAlong (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (X Y : W → M) (s : Set W) (q₀ : W) : Prop :=
  ∃ N ∈ 𝓝 q₀, ∃ f : W → W [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ f N ∧
    EqOn (pairPull η X Y) f (N ∩ s)

/-- Where the two points are apart and the form is smooth, the pull-back is smooth. -/
theorem extendsAlong_of_apart {X Y : W → M} {Ω : Set W} {q₀ : W} {S : Set (M × M)}
    (hS : IsOpen S) (hη : ∀ p₀ : M × M, ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ η)
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
        (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹' S))
    (hΩ : IsOpen Ω) (hq₀ : q₀ ∈ Ω) (hX : ∀ q ∈ Ω, ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ X q)
    (hY : ∀ q ∈ Ω, ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ Y q) (hmem : (X q₀, Y q₀) ∈ S) (s : Set W) :
    ExtendsAlong η X Y s q₀ := by
  have hev : ∀ᶠ q in 𝓝 q₀, q ∈ Ω ∧ (X q, Y q) ∈ S :=
    (hΩ.eventually_mem hq₀).and
      (((hX q₀ hq₀).continuousAt.prodMk (hY q₀ hq₀).continuousAt).preimage_mem_nhds
        (hS.mem_nhds hmem))
  refine ⟨_, hev, pairPull η X Y, fun q hq => ?_, fun q _ => rfl⟩
  have hsm : ∀ᶠ w in 𝓝 q, ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ X w ∧
      ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ Y w :=
    Filter.mem_of_superset (hΩ.mem_nhds hq.1) fun w hw => ⟨hX w hw, hY w hw⟩
  refine ((contDiffAt_pullback hS hη (hsm.mono fun w hw => hw.1.prodMk hw.2)
    hq.2).congr_of_eventuallyEq
    (hsm.mono fun w hw => ?_)).contDiffWithinAt
  exact pairPull_eq_mfderiv (hw.1.mdifferentiableAt (by simp)) (hw.2.mdifferentiableAt (by simp))

omit [IsManifold (𝓡 3) ∞ M] in
/-- An extension carried along a smooth change of the parameters. -/
theorem ExtendsAlong.comp {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] {X Y : W → M}
    {s : Set W} {Φ : W' → W} {Ω : Set W'} {q₀ : W'} (h : ExtendsAlong η X Y s (Φ q₀))
    (hXY : ∀ᶠ p in 𝓝 (Φ q₀), MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) X p ∧
      MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) Y p)
    (hΩ : IsOpen Ω) (hq₀ : q₀ ∈ Ω) (hΦ : ContDiffOn ℝ ∞ Φ Ω) :
    ExtendsAlong η (X ∘ Φ) (Y ∘ Φ) (Φ ⁻¹' s) q₀ := by
  obtain ⟨O, hO, F, hF, hFη⟩ := h
  have hΦc : ContinuousAt Φ q₀ := hΦ.continuousOn.continuousAt (hΩ.mem_nhds hq₀)
  obtain ⟨V, hVsub, hV, hqV⟩ := mem_nhds_iff.1 (inter_mem hO hXY)
  refine ⟨Ω ∩ Φ ⁻¹' V, inter_mem (hΩ.mem_nhds hq₀) (hΦc.preimage_mem_nhds (hV.mem_nhds hqV)),
    fun q => (F (Φ q)).compContinuousLinearMap (fderiv ℝ Φ q), ?_, fun q hq => ?_⟩
  · have hpair : ContDiffOn ℝ ∞ (fun q => (F (Φ q), fderiv ℝ Φ q)) (Ω ∩ Φ ⁻¹' V) :=
      (hF.comp (hΦ.mono inter_subset_left) fun q hq => (hVsub hq.2).1).prodMk
        ((hΦ.fderiv_of_isOpen hΩ (by simp)).mono inter_subset_left)
    exact (contDiff_alternating_compContinuousLinearMap (E := W) (E' := W') (k := 2)
      (V := ℝ)).comp_contDiffOn hpair
  · obtain ⟨hqO, hX, hY⟩ := hVsub hq.1.2
    rw [pairPull_comp hX hY ((hΦ.contDiffAt (hΩ.mem_nhds hq.1.1)).differentiableAt (by simp)),
      hFη ⟨hqO, hq.2⟩]

/-- Where two points that differ in a chart by a scale times a non-zero vector coincide, the
pull-back extends from the positive scales. -/
theorem extendsAlong_of_polar {x c : M} (h : ExtendsToBlowupAt η x)
    (hc : x ∈ (extChartAt (𝓡 3) c).source) {Φ : W → E3 × ℝ × E3} {Ω : Set W} {q₀ : W}
    (hΩ : IsOpen Ω) (hq₀ : q₀ ∈ Ω) (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (h1 : (Φ q₀).1 = extChartAt (𝓡 3) c x) (h2 : (Φ q₀).2.1 = 0) (h3 : (Φ q₀).2.2 ≠ 0) :
    ExtendsAlong η (fun q => (chartPair c (Φ q)).1) (fun q => (chartPair c (Φ q)).2)
      {q | 0 < (Φ q).2.1} q₀ := by
  obtain ⟨O, hO, F, hF, hFη⟩ := h c hc (Φ q₀).2.2 h3
  have h0 : Φ q₀ = (extChartAt (𝓡 3) c x, (0 : ℝ), (Φ q₀).2.2) :=
    Prod.ext h1 (Prod.ext h2 rfl)
  set T := (extChartAt (𝓡 3) c).target
  have hT : IsOpen T := isOpen_extChartAt_target c
  have hs : ∀ z ∈ T, MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) c).symm z :=
    fun z hz => ((contMDiffOn_extChartAt_symm (n := ∞) c).contMDiffAt
      (hT.mem_nhds hz)).mdifferentiableAt (by simp)
  have hpT : {p : E3 × ℝ × E3 | (polarMap p).1 ∈ T ∧ (polarMap p).2 ∈ T} ∈ 𝓝 (Φ q₀) := by
    refine IsOpen.mem_nhds ((hT.preimage continuous_fst).inter
      (hT.preimage (f := fun p : E3 × ℝ × E3 => p.1 + p.2.1 • p.2.2) (by fun_prop))) ?_
    have hcT : extChartAt (𝓡 3) c x ∈ T := (extChartAt (𝓡 3) c).map_source hc
    rw [h0]
    refine ⟨hcT, ?_⟩
    show extChartAt (𝓡 3) c x + (0 : ℝ) • (Φ q₀).2.2 ∈ T
    rwa [zero_smul, add_zero]
  refine ExtendsAlong.comp (X := fun p => (chartPair c p).1) (Y := fun p => (chartPair c p).2)
    (s := {p | 0 < p.2.1}) ⟨O, by rwa [h0], F, hF, fun p hp => hFη p hp.1 hp.2⟩ ?_ hΩ hq₀ hΦ
  filter_upwards [hpT] with p hp
  exact ⟨(hs _ hp.1).comp p (f := fun p : E3 × ℝ × E3 => p.1)
      (by fun_prop : DifferentiableAt ℝ (fun p : E3 × ℝ × E3 => p.1) p).mdifferentiableAt,
    (hs _ hp.2).comp p (f := fun p : E3 × ℝ × E3 => p.1 + p.2.1 • p.2.2)
      (by fun_prop : DifferentiableAt ℝ (fun p : E3 × ℝ × E3 => p.1 + p.2.1 • p.2.2)
        p).mdifferentiableAt⟩

/-- The wedge product over the edges of `D` of the forms `η h`, read through the family `A` of
configurations at the vectors `a` of the parameters. -/
def edgePull (D : Diagram (Fin m) Empty)
    (η : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (A : Fin m → W → M) (q : W) (a : Fin m × Fin 3 → W) : ℝ :=
  D.edgeWedge η (fun v => A v q) fun s v => mfderiv 𝓘(ℝ, W) (𝓡 3) (A v) q (a s)

variable {D : Diagram (Fin m) Empty}
  {ζ : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value of a pulled back two-form on two vectors. -/
theorem compContinuousLinearMap_pair {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (θ : V [⋀^Fin 2]→L[ℝ] ℝ) (L : V' →L[ℝ] V)
    (a b : V') : θ.compContinuousLinearMap L ![a, b] = θ ![L a, L b] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg θ (funext fun i => by fin_cases i <;> rfl)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The wedge product read through a family is the antisymmetrised product of the pull-backs. -/
theorem edgePull_eq_wedgeForm (A : Fin m → W → M) (q : W) (a : Fin m × Fin 3 → W) :
    edgePull D ζ A q a = ((2 : ℝ) ^ D.tailSlots.card)⁻¹ *
      wedgeForm (slotPair_involutive D) (mem_tailSlots_iff D)
        (fun h => pairPull (ζ h) (A h.1) (A (D.slotPair h).1) q) a := by
  rw [wedgeForm_apply]
  unfold edgePull Diagram.edgeWedge
  refine congrArg (((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ·) (Finset.sum_congr rfl fun σ _ =>
    congrArg (((Equiv.Perm.sign σ : ℤ) : ℝ) * ·) (Finset.prod_congr rfl fun h _ => ?_))
  let θ : (E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := ζ h (A h.1 q, A (D.slotPair h).1 q)
  let L : W →L[ℝ] E3 × E3 := (mfderiv 𝓘(ℝ, W) (𝓡 3) (A h.1) q : W →L[ℝ] E3).prod
    (mfderiv 𝓘(ℝ, W) (𝓡 3) (A (D.slotPair h).1) q : W →L[ℝ] E3)
  show θ ![L (a (σ h)), L (a (σ (D.slotPair h)))] =
    θ.compContinuousLinearMap L ![a (σ h), a (σ (D.slotPair h))]
  exact (compContinuousLinearMap_pair θ L _ _).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The wedge product over the edges is alternating and multilinear in the tangent vectors. -/
theorem exists_alternatingMap_edgeWedge (x : Fin m → M) :
    ∃ ψ : ((i : Fin m) → TangentSpace (𝓡 3) (x i)) [⋀^(Fin m × Fin 3)]→ₗ[ℝ] ℝ,
      ∀ w, D.edgeWedge ζ x w = ψ w := by
  let θ : Fin m × Fin 3 → (E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := fun h => ζ h (x h.1, x (D.slotPair h).1)
  let ψ : (Fin m → E3) [⋀^(Fin m × Fin 3)]→ₗ[ℝ] ℝ := ((2 : ℝ) ^ D.tailSlots.card)⁻¹ •
    wedgeForm (slotPair_involutive D) (mem_tailSlots_iff D) fun h =>
      (θ h).compContinuousLinearMap (endsProj D h)
  have key : ∀ w : Fin m × Fin 3 → Fin m → E3, D.edgeWedge ζ x w = ψ w := fun w => by
    simp only [ψ, AlternatingMap.smul_apply, smul_eq_mul, wedgeForm_apply,
      compContinuousLinearMap_pair]
    rfl
  exact ⟨ψ, key⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The wedge product over the edges extends when each edge does, at all vectors at once. -/
theorem exists_contDiffOn_edgePull {A : Fin m → W → M} {s : Set W} {q₀ : W}
    (h : ∀ t ∈ D.tailSlots, ExtendsAlong (ζ t) (A t.1) (A (D.slotPair t).1) s q₀) :
    ∃ N ∈ 𝓝 q₀, ∀ a : Fin m × Fin 3 → W, ∃ f : W → ℝ, ContDiffOn ℝ ∞ f N ∧
      ∀ q ∈ N, q ∈ s → f q = edgePull D ζ A q a := by
  choose! N hN f hf hfeq using h
  refine ⟨⋂ t ∈ D.tailSlots, N t, (biInter_finset_mem _).2 hN, fun a =>
    ⟨fun q => ((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ∑ σ : Equiv.Perm (Fin m × Fin 3),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ t ∈ D.tailSlots,
        f t q ![a (σ t), a (σ (D.slotPair t))], ?_, fun q hq hs => ?_⟩⟩
  · refine contDiffOn_const.mul (ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun t ht => ?_))
    exact (ContinuousAlternatingMap.apply ℝ W ℝ _).contDiff.comp_contDiffOn
      ((hf t ht).mono (biInter_subset_of_mem ht))
  · rw [edgePull_eq_wedgeForm, wedgeForm_apply]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
      (Finset.prod_congr rfl fun t ht => ?_))
    exact congrArg (fun θ : W [⋀^Fin 2]→L[ℝ] ℝ => θ ![a (σ t), a (σ (D.slotPair t))])
      (hfeq t ht ⟨biInter_subset_of_mem ht hq, hs⟩).symm

end Gauge.AxelrodSinger

end
