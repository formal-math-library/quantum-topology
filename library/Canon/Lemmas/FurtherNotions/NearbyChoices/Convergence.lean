/-
Convergence of smooth paths of endomorphisms is local.
-/
import Canon.Lemmas.FurtherNotions.NearbyChoices.Transfer

/-!
# Convergence of paths of endomorphisms

Smooth paths of endomorphisms converge with all derivatives when they do so near every point, and
this can be tested after a local diffeomorphism.  On a Lindelöf manifold the smooth paths near a
given one have a countable basis of neighbourhoods.

## Main results

* `FurtherNotions.tendsto_of_forall_tendstoOver`: convergence is local.
* `FurtherNotions.exists_tendstoOver`: convergence and local diffeomorphisms.
* `FurtherNotions.isCountablyGenerated_nhdsWithin_smoothPaths`: the neighbourhoods.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients Set Filter FloerAnalysis FloerAnalysis.PathSpace

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X X' : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [TopologicalSpace X'] [ChartedSpace E X'] [IsManifold 𝓘(ℝ, E) ∞ X']

/-- **Convergence of smooth paths is local.** -/
theorem tendsto_of_forall_tendstoOver {ι : Type*} {l : Filter ι}
    {J : ι → EndomorphismPath 𝓘(ℝ, E) X} {J₀ : EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (J i) x₀) (chartDomain E x₀))
    (hJ₀ : ∀ x₀, ContDiffOn ℝ ∞ (coefficients J₀ x₀) (chartDomain E x₀))
    (h : ∀ x : X, ∃ W ∈ 𝓝 x, TendstoOver l J J₀ W) : Tendsto J l (𝓝 J₀) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  choose W hW hlim using h
  have hr : ∀ x : X, ∃ r > 0, Metric.closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆
      (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' W x := fun x =>
    Metric.nhds_basis_closedBall.mem_iff.1 <| inter_mem (extChartAt_target_mem_nhds x)
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds (by rw [extChartAt_to_inv]; exact hW x))
  choose r hr0 hrW using hr
  exact tendsto_nhds_of_cover (t := univ) (r := r)
    (fun z => ⟨z, mem_univ z, mem_extChartAt_source z, Metric.mem_ball_self (hr0 z)⟩) hJ hJ₀
    fun x _ k => hlim x x k _ (isCompact_Icc.prod (isCompact_closedBall _ _))
      (prod_mono subset_rfl (hrW x))

/-- **Convergence is kept by local diffeomorphisms.**  If the derivative of a local diffeomorphism
`Ψ` carries converging smooth paths on a neighbourhood of `x` to the paths `J i` and `J₀`, then
these converge near `Ψ x`. -/
theorem exists_tendstoOver {Ψ : X' → X} {x : X'} {A : Set X'} (hA : A ∈ 𝓝 x)
    (hΨ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ψ x) {ι : Type*} {l : Filter ι}
    {J : ι → EndomorphismPath 𝓘(ℝ, E) X} {J₀ : EndomorphismPath 𝓘(ℝ, E) X}
    {J' : ι → EndomorphismPath 𝓘(ℝ, E) X'} {J'₀ : EndomorphismPath 𝓘(ℝ, E) X'}
    (h : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x (J' i r x v) =
      J i r (Ψ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x v))
    (h₀ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x (J'₀ r x v) =
      J₀ r (Ψ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x v))
    (hJ' : ∀ i x₁, ContDiffOn ℝ ∞ (coefficients (J' i) x₁) (chartDomain E x₁))
    (hJ'₀ : ∀ x₁, ContDiffOn ℝ ∞ (coefficients J'₀ x₁) (chartDomain E x₁))
    (hlim : Tendsto J' l (𝓝 J'₀)) : ∃ W ∈ 𝓝 (Ψ x), TendstoOver l J J₀ W := by
  obtain ⟨Φ, hx, hΦ⟩ := hΨ
  have hxt : Ψ x ∈ Φ.target := hΦ hx ▸ Φ.map_source hx
  have hback : Φ.symm (Ψ x) = x := (congrArg Φ.symm (hΦ hx)).trans (Φ.left_inv hx)
  have hW : IsOpen (Φ.target ∩ Φ.symm ⁻¹' interior A) :=
    Φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_target isOpen_interior
  have hxA : Φ.symm (Ψ x) ∈ interior A := hback.symm ▸ mem_interior_iff_mem_nhds.2 hA
  refine ⟨_, hW.mem_nhds ⟨hxt, hxA⟩, ?_⟩
  have key : ∀ {I : EndomorphismPath 𝓘(ℝ, E) X} {I' : EndomorphismPath 𝓘(ℝ, E) X'},
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x (I' r x v) =
        I r (Ψ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x v)) →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ Φ.target ∩ Φ.symm ⁻¹' interior A, ∀ v,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm y (I r y v) =
          I' r (Φ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm y v) := by
    rintro I I' hI r hr y ⟨hy, hyA⟩ v
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Φ.source, Ψ z = y :=
      ⟨Φ.symm y, Φ.map_target hy, (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)⟩
    have hzy : Φ.symm (Ψ z) = z := (congrArg Φ.symm (hΦ hz)).trans (Φ.left_inv hz)
    have hev : Ψ =ᶠ[𝓝 z] Φ := hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hz)
    have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ z :=
      (Φ.mdifferentiableAt (by simp) hz).congr_of_eventuallyEq hev
    have hsd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Ψ z) :=
      Φ.symm.mdifferentiableAt (by simp) hy
    have h1 : ∀ w : E, (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Ψ z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ z w)) = w := fun w => by
      have h2 : Φ.symm ∘ Ψ =ᶠ[𝓝 z] id := by
        filter_upwards [Φ.open_source.mem_nhds hz] with y hy
        exact (congrArg Φ.symm (hΦ hy)).trans (Φ.left_inv hy)
      have h3 := mfderiv_comp z (g := Φ.symm) (f := Ψ) hsd hd
      rw [h2.mfderiv_eq, mfderiv_id] at h3
      exact (DFunLike.congr_fun h3 w).symm
    have h2 : ∀ w : E, (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ z
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Ψ z) w)) = w := fun w => by
      have hinj := (show IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ.symm (Ψ z) from
        ⟨Φ.symm, hy, fun _ _ => rfl⟩).mfderivToContinuousLinearEquiv (by simp) |>.injective
      exact hinj (h1 _)
    rw [mem_preimage, hzy] at hyA
    have h3 := hI r hr z (interior_subset hyA) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Ψ z) v)
    have h4 := congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Ψ z)) h3
    have key : ∀ y : X', y = z → (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Ψ z) (I r (Ψ z) v)) =
        I' r y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Ψ z) v) := by
      rintro z rfl
      exact ((h1 _).symm.trans (h4.trans (congrArg (fun u => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Ψ z)
        (I r (Ψ z) u)) (h2 v)))).symm
    exact key _ hzy
  exact tendstoOver_of_intertwines hW (fun y hy => ⟨Φ.symm, hy.1, fun _ _ => rfl⟩)
    (fun i => key (h i)) (key h₀) hJ' hJ'₀ hlim

/-- **Countable bases of neighbourhoods.**  On a Lindelöf manifold the smooth paths near a smooth
path have a countable basis of neighbourhoods. -/
theorem isCountablyGenerated_nhdsWithin_smoothPaths [LindelofSpace X]
    {A : ℝ → X → Set (E →L[ℝ] E)} {J : EndomorphismPath 𝓘(ℝ, E) X} (hJ : J ∈ smoothPaths E A) :
    (𝓝[smoothPaths E A] J).IsCountablyGenerated := by
  have h : ∀ x : X, ∃ r > 0, Metric.closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆
      (extChartAt 𝓘(ℝ, E) x).target := fun x =>
    Metric.nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds x)
  choose r hr0 hr using h
  obtain ⟨t, htc, ht⟩ := isLindelof_univ.elim_countable_subcover
    (fun x : X => (extChartAt 𝓘(ℝ, E) x).source ∩
      extChartAt 𝓘(ℝ, E) x ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    (fun x => isOpen_extChartAt_preimage' x Metric.isOpen_ball)
    (fun z _ => mem_iUnion.2 ⟨z, mem_extChartAt_source z, Metric.mem_ball_self (hr0 z)⟩)
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : Countable t := htc.to_subtype
  have : ∀ i : t × ℕ, CompactSpace
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X) i.1) (r i.1) : Set _) :=
    fun i => isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hind := isInducing_coeffDeriv (A := A) (t := t) (fun x _ => hr x) fun z => by
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
    exact ⟨x, hx, hz.1, hz.2⟩
  have : FirstCountableTopology (smoothPaths E A) := by
    have key : ∀ {ι : Type _} [Countable ι] {B G : ι → Type _} [∀ i, TopologicalSpace (B i)]
        [∀ i, CompactSpace (B i)] [∀ i, NormedAddCommGroup (G i)],
        FirstCountableTopology (∀ i, C(B i, G i)) := inferInstance
    have := key (ι := t × ℕ) (B := fun i =>
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (extChartAt 𝓘(ℝ, E) (i.1 : X) i.1) (r i.1) : Set _))
      (G := fun i => ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E) (E →L[ℝ] E))
    exact hind.firstCountableTopology
  rw [nhdsWithin_eq_map_subtype_coe hJ]
  infer_instance

end FurtherNotions
