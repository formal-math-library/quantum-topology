/-
Unique continuation for sections of local class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Reading
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckWeight

/-!
# Unique continuation for sections of local class `L²_1`

A section of local class `L²_1` which on a connected open set solves an equation of Dirac type with
a smooth potential, and vanishes on an open part of it, vanishes there.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.ae_eq_zero`: unique continuation.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A function of local class `L²_1` agrees on a compact set with one of class `L²_1`. -/
theorem PropertyP.IsLocalJet.exists_mem_frameSobolevJets {ι : Type*} [Fintype ι]
    {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {f : M → V}
    {g : ι → M → V} (h : PropertyP.IsLocalJet he f g) {K : Set M} (hK : IsCompact K) :
    ∃ J : ↥(frameSobolevJets V he),
      ∀ᵐ x ∂frameVolume e, x ∈ K → J.1 x = (f x, fun i => g i x) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hK.isClosed hKL
  obtain ⟨h1, h2, h3⟩ := h.cut θ.contMDiff (HasCompactSupport.intro hL hθ0)
  have h4 : MemLp (fun x => (θ x • f x, fun i => θ x • g i x + frameDeriv e i θ x • f x)) 2
      (frameVolume e) := memLp_prod_iff.2 ⟨h1, memLp_pi_iff.2 h2⟩
  refine ⟨sobolevJetOf he _ h4 h3, ?_⟩
  filter_upwards [sobolevJetOf_ae he _ h4 h3] with x hx hxK
  have h5 : θ =ᶠ[𝓝 x] fun _ => 1 := hθ1.filter_mono (nhds_le_nhdsSet hxK)
  have h6 (i : ι) : frameDeriv e i θ x = 0 := by
    unfold frameDeriv
    rw [h5.mfderiv_eq, mfderiv_const]
    rfl
  rw [hx, h5.self_of_nhds]
  simp [h6]

namespace InstantonKnot.MetricBundle

variable {n : ℕ} {T : MetricFrame I M n}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {f : M → V}
  {g : M → PiLp 2 fun _ : Fin n => V}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ W] in
/-- A field of linear maps is smooth on a set if its values on every vector are. -/
private theorem contMDiffOn_clm_of_apply {A : M → V →L[ℝ] W} {s : Set M}
    (h : ∀ p, ContMDiffOn I 𝓘(ℝ, W) ∞ (fun x => A x p) s) :
    ContMDiffOn I 𝓘(ℝ, V →L[ℝ] W) ∞ A s := by
  set b := stdOrthonormalBasis ℝ V
  have hA : A = fun x => ∑ j, (innerSL ℝ (b j)).smulRight (A x (b j)) := by
    funext x
    refine ContinuousLinearMap.ext fun p => ?_
    conv_lhs => rw [← b.sum_repr p, map_sum]
    simp [b.repr_apply_apply]
  rw [hA]
  exact contMDiffOn_finsetSum fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ V W (innerSL ℝ (b j))).contMDiff.comp_contMDiffOn (h _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ W] in
/-- The equation in a gauge. -/
private theorem sum_read_eq_zero (hF : IsParallelSymbol F F' γ) {k : T.Index} {x : M}
    (hk : x ∈ T.source k) {p : V} {q : PiLp 2 fun _ : Fin n => V} {B : V →L[ℝ] W}
    (h : ∑ i, γ i (q i) + B p = 0) :
    ∑ i, γ i (∑ j, T.turn k x i j • F.turn k x (q j) - F.gaugeForm k i x (F.turn k x p)) +
      (F'.turn k x (B ((F.turn k x).symm (F.turn k x p))) +
        ∑ i, γ i (F.gaugeForm k i x (F.turn k x p))) = 0 := by
  have h1 := congrArg (F'.turn k x) h
  simp only [map_add, map_sum, map_zero, hF.turn hk] at h1
  rw [Finset.sum_comm] at h1
  rw [LinearIsometryEquiv.symm_apply_apply, ← h1]
  simp only [map_sub, map_sum, map_smul, Finset.sum_sub_distrib]
  abel

variable [NeZero n]

/-- Unique continuation inside a gauge. -/
private theorem ae_eq_zero_of_subset (hγ : PropertyP.IsDiracSymbol γ) (hF : IsParallelSymbol F F' γ)
    (h : F.IsLocalJet f g) {k : T.Index} {K U : Set M} (hK : IsCompact K) (hKk : K ⊆ T.source k)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUK : U ⊆ K) {B : M → V →L[ℝ] W}
    (hB : ∀ p, ContMDiffOn I 𝓘(ℝ, W) ∞ (fun x => F'.turn k x (B x ((F.turn k x).symm p))) U)
    (hfg : ∀ᵐ x ∂T.volume, x ∈ U → ∑ i, γ i (g x i) + B x (f x) = 0) {O : Set M} (hO : IsOpen O)
    (hne : (U ∩ O).Nonempty) (h0 : ∀ᵐ x ∂T.volume, x ∈ O → f x = 0) :
    ∀ᵐ x ∂T.volume, x ∈ U → f x = 0 := by
  have := T.sigmaCompactSpace_piece k
  have hval : Continuous (Subtype.val : T.piece k → M) := continuous_subtype_val
  have hUk : U ⊆ T.source k := hUK.trans hKk
  obtain ⟨J, hJ⟩ := (h.read k).exists_mem_frameSobolevJets
    ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff fun x hx => ⟨⟨x, hKk hx⟩, rfl⟩).2 hK)
  have h1 {p : M → Prop} (hp : ∀ᵐ x ∂T.volume, p x) :
      ∀ᵐ x : T.piece k ∂frameVolume (T.gaugeFrame k), p x :=
    (T.ae_gaugeFrame_iff k).2 (hp.mono fun _ hx _ => hx)
  have hB' : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] W) ∞ (fun x : T.piece k =>
      (F'.turn k x : W →L[ℝ] W) ∘L B x ∘L ((F.turn k x).symm : V →L[ℝ] V) +
        ∑ i, γ i ∘L F.gaugeForm k i x) (Subtype.val ⁻¹' U) := by
    refine (contMDiffOn_clm_of_apply fun p => ?_).comp contMDiff_subtype_val.contMDiffOn
      (subset_refl _) (g := fun x : M =>
        (F'.turn k x : W →L[ℝ] W) ∘L B x ∘L ((F.turn k x).symm : V →L[ℝ] V) +
          ∑ i, γ i ∘L F.gaugeForm k i x)
    have h2 : ContMDiffOn I 𝓘(ℝ, W) ∞ (fun x => ∑ i, γ i (F.gaugeForm k i x p)) U :=
      contMDiffOn_finsetSum fun i _ => (γ i).contMDiff.comp_contMDiffOn (by
        simpa only [gaugeForm_apply] using (F.contMDiffOn_form k i p).mono hUk)
    exact ((hB p).add h2).congr fun x _ => by simp
  have h2 := hγ.ae_eq_zero_of_jet (hU.preimage hval)
    (hUc.preimage_of_isOpenMap Subtype.val_injective (T.piece k).isOpen.isOpenMap_subtype_val
      (by rwa [Subtype.range_coe])) hB' (J := J) (by
        filter_upwards [h1 hfg, hJ] with x h3 h4 hx
        rw [h4 (hUK hx)]
        simpa [read] using sum_read_eq_zero hF (hUk hx) (h3 hx)) ((hU.inter hO).preimage hval) (by
        obtain ⟨x, hxU, hxO⟩ := hne
        exact ⟨⟨x, hUk hxU⟩, hxU, hxU, hxO⟩) (by
        filter_upwards [h1 h0, hJ] with x h3 h4 hx
        rw [h4 (hUK hx.1), read, h3 hx.2, map_zero])
  have h6 := (T.ae_gaugeFrame_iff k (p := fun x => x ∈ U → f x = 0)).1 (by
    filter_upwards [h2, hJ] with x h7 h8 hx
    have h9 : F.read k f x = 0 := congrArg Prod.fst ((h8 (hUK hx)).symm.trans (h7 hx))
    exact (F.turn k x).map_eq_zero_iff.1 h9)
  filter_upwards [h6] with x hx hxU using hx (hUk hxU) hxU

/-- **Unique continuation.**  A section of local class `L²_1` which on a connected open set solves
an equation of Dirac type with a smooth potential, and vanishes on an open set that meets it,
vanishes there. -/
theorem IsLocalJet.ae_eq_zero (h : F.IsLocalJet f g) (hγ : PropertyP.IsDiracSymbol γ)
    (hF : IsParallelSymbol F F' γ) {Ω : Set M} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {B : M → V →L[ℝ] W} (hB : ∀ k p, ContMDiffOn I 𝓘(ℝ, W) ∞
      (fun x => F'.turn k x (B x ((F.turn k x).symm p))) (T.source k ∩ Ω))
    (hfg : ∀ᵐ x ∂T.volume, x ∈ Ω → ∑ i, γ i (g x i) + B x (f x) = 0) {O : Set M} (hO : IsOpen O)
    (hne : (Ω ∩ O).Nonempty) (h0 : ∀ᵐ x ∂T.volume, x ∈ O → f x = 0) :
    ∀ᵐ x ∂T.volume, x ∈ Ω → f x = 0 := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨x₀, hx₀⟩ := hne
  refine PropertyP.ae_eq_zero_of_forall_mem fun x hx => hΩc.induction₂'
    (fun x y => (∃ U ∈ 𝓝 x, ∀ᵐ z ∂T.volume, z ∈ U → f z = 0) →
      ∃ U ∈ 𝓝 y, ∀ᵐ z ∂T.volume, z ∈ U → f z = 0)
    (fun x hx => ?_) (fun _ _ _ _ _ _ h1 h2 h => h2 (h1 h)) hx₀.1 hx ⟨O, hO.mem_nhds hx₀.2, h0⟩
  have hk := (T.isOpen_source (T.index x)).inter hΩ
  obtain ⟨K, hKx, hKk, hK⟩ := local_compact_nhds (hk.mem_nhds ⟨T.mem_source_index x, hx⟩)
  obtain ⟨C, hCK, hC, hxC, hCc⟩ := PropertyP.exists_isOpen_isPreconnected (I := I) hKx
  have h1 (y z : M) (hy : y ∈ C) (hz : z ∈ C) (h2 : ∃ U ∈ 𝓝 y, ∀ᵐ w ∂T.volume, w ∈ U → f w = 0) :
      ∃ U ∈ 𝓝 z, ∀ᵐ w ∂T.volume, w ∈ U → f w = 0 := by
    obtain ⟨U, hU, hU0⟩ := h2
    refine ⟨C, hC.mem_nhds hz, ae_eq_zero_of_subset hγ hF h hK (hKk.trans inter_subset_left) hC hCc
      hCK (fun p => (hB _ p).mono (hCK.trans hKk)) ?_ isOpen_interior
      ⟨y, hy, mem_interior_iff_mem_nhds.2 hU⟩ ?_⟩
    · filter_upwards [hfg] with w hw hwC using hw (hKk (hCK hwC)).2
    · filter_upwards [hU0] with w hw hwU using hw (interior_subset hwU)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hC.mem_nhds hxC)] with y hy
    using ⟨h1 x y hxC hy, h1 y x hy hxC⟩

end InstantonKnot.MetricBundle

end FurtherProofs
