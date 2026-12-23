/-
Smoothness of weak solutions of systems of Dirac type on open subsets of framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Smooth
import Canon.Lemmas.Manifold.FrameIdentification.Cut
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracSymbol
import Canon.Lemmas.SeibergWitten.Generic.FieldsOfMaps

/-!
# Local smoothness of weak solutions

A square integrable function on a framed manifold which on an open set is a weak solution of a
system of Dirac type with smooth coefficients is smooth there.  The open set is a framed manifold of
its own, on which smoothness is known.

## Main result

* `FurtherProofs.PropertyP.exists_contMDiffOn_ae_eq_of_weakSolution`.
-/

open Set MeasureTheory Filter Topology Manifold TopologicalSpace
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F]

/-- The extension by zero of a smooth function with compact support on an open subset. -/
theorem contMDiff_extend_zero [NormedSpace ℝ F] {S : Opens M} {φ : S → F}
    (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ) (hφc : HasCompactSupport φ) :
    ContMDiff I 𝓘(ℝ, F) ∞ (Function.extend Subtype.val φ 0) ∧
      HasCompactSupport (Function.extend Subtype.val φ 0) ∧
      tsupport (Function.extend Subtype.val φ 0) ⊆ S := by
  have hK : IsCompact (Subtype.val '' tsupport φ) := hφc.isCompact.image continuous_subtype_val
  have h0 : ∀ y ∉ Subtype.val '' tsupport φ, Function.extend Subtype.val φ 0 y = 0 := fun y hy => by
    by_cases hyS : y ∈ S
    · show Function.extend Subtype.val φ 0 ((⟨y, hyS⟩ : S) : M) = 0
      rw [Subtype.val_injective.extend_apply]
      exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, rfl⟩
    · exact Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hyS (hp ▸ p.2)
  have hs : Function.support (Function.extend Subtype.val φ 0) ⊆ Subtype.val '' tsupport φ :=
    fun y hy => by_contra fun h => hy (h0 y h)
  refine ⟨fun y => ?_, HasCompactSupport.intro hK h0, (closure_minimal hs hK.isClosed).trans ?_⟩
  · by_cases hyS : y ∈ S
    · refine (contMDiffAt_subtype_iff (x := (⟨y, hyS⟩ : S))).1 ?_
      refine (hφ ⟨y, hyS⟩).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      exact Subtype.val_injective.extend_apply _ _ p
    · refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun ⟨p, _, h⟩ => hyS (h ▸ p.2)] with z hz
        using h0 z hz
  · rintro _ ⟨p, -, rfl⟩
    exact p.2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Local smoothness.**  A square integrable weak solution of a system of Dirac type on an open
set, with a smooth potential there, is almost everywhere equal to a smooth function there. -/
theorem exists_contMDiffOn_ae_eq_of_weakSolution (he : IsLocalFrameOn I E ∞ e univ)
    {σ : ι → F →L[ℝ] F} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {Ω : Set M} (hΩ : IsOpen Ω) {Z : M → F →L[ℝ] F} (hZ : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F) ∞ Z Ω)
    {h : M → F} (hh : MemLp h 2 (frameVolume e))
    (hweak : ∀ φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, (⟪h x, ∑ i, σ i (frameDeriv e i φ x)⟫ + ⟪Z x (h x), φ x⟫) ∂frameVolume e = 0) :
    ∃ h₀ : M → F, ContMDiffOn I 𝓘(ℝ, F) ∞ h₀ Ω ∧ ∀ᵐ x ∂frameVolume e, x ∈ Ω → h x = h₀ x := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨0, fun x hx => hx.elim, ae_of_all _ fun x hx => hx.elim⟩
  set S : Opens M := ⟨Ω, hΩ⟩
  have : Nonempty S := ⟨⟨p, hp⟩⟩
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace S := hΩ.locallyCompactSpace
  have : SigmaCompactSpace S := sigmaCompactSpace_of_locallyCompact_secondCountable
  set e' : ι → (x : S) → TangentSpace I x := fun i x => (e i (x : M) : E)
  have he' : IsLocalFrameOn I E ∞ e' univ := by
    simpa using isLocalFrameOn_opens (S := S) he (a := fun _ _ => (1 : ℝ))
      (fun _ => contMDiff_const) fun _ _ => one_ne_zero
  obtain ⟨j, hj0, hsrc, htgt, hj⟩ := exists_identification_opens (S := S) S.isOpen Subset.rfl
    (e := e) (e' := e') fun _ _ _ => rfl
  have hsrc' : j.source = univ := hsrc.trans (eq_univ_of_forall fun x => x.2)
  have hmap : (frameVolume e').map Subtype.val = (frameVolume e).restrict Ω := by
    have h1 := hj.map_restrict
    rwa [hsrc', Measure.restrict_univ, hj0, htgt] at h1
  have hemb : MeasurableEmbedding (Subtype.val : S → M) :=
    MeasurableEmbedding.subtype_coe hΩ.measurableSet
  have hh' : MemLp (fun x : S => h x) 2 (frameVolume e') := by
    have h1 := (hj.memLp_indicator_comp hh).1
    rwa [hsrc', indicator_univ, hj0] at h1
  have hZ' : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ fun x : S => Z x := fun x =>
    contMDiffAt_subtype_iff.2 (hZ.contMDiffAt (hΩ.mem_nhds x.2))
  obtain ⟨u, hu, hue⟩ := FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution he' hskew hcl hZ'
    hh' (k := 0) contMDiff_const fun φ hφ hφc => by
      obtain ⟨h1, h2, h3⟩ := contMDiff_extend_zero hφ hφc
      set φ' : M → F := Function.extend Subtype.val φ 0
      have hval : ∀ x : S, φ' x = φ x := fun x => Subtype.val_injective.extend_apply _ _ x
      have hd : ∀ (x : S) i, frameDeriv e' i φ x = frameDeriv e i φ' x := fun x i => by
        have h4 := hj.frameDeriv_comp (x := x) (by rw [hsrc']; trivial) i
          (h1.mdifferentiableAt (by simp))
        rw [hj0, show φ' ∘ Subtype.val = φ from funext hval] at h4
        exact h4
      have h5 := hweak φ' h1 h2 h3
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
          have hx' : x ∉ tsupport φ' := fun h' => hx (h3 h')
          simp [image_eq_zero_of_notMem_tsupport hx',
            frameDeriv_eq_zero_of_notMem_tsupport e _ hx'],
        ← hmap, hemb.integral_map] at h5
      simpa only [hval, ← hd, Pi.zero_apply, inner_zero_left, integral_zero] using h5
  refine ⟨Function.extend Subtype.val u 0, fun x hx => ?_, ?_⟩
  · refine ((contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : S))).1
      ((hu ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_))).contMDiffWithinAt
    exact Subtype.val_injective.extend_apply _ _ p
  · rw [← ae_restrict_iff' hΩ.measurableSet, ← hmap, hemb.ae_map_iff]
    filter_upwards [hue] with x hx
    rw [hx]
    exact (Subtype.val_injective.extend_apply _ _ x).symm

omit [DecidableEq ι] [T2Space M] [SigmaCompactSpace M] in
/-- **Weak derivatives by parts** against vector valued test functions. -/
theorem integral_inner_isWeakFrameDeriv {he : IsLocalFrameOn I E ∞ e univ} {i : ι} {h g : M → F}
    (hg : IsWeakFrameDeriv he i h g) {φ : M → F} (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun x => ⟪g x, φ x⟫) (frameVolume e) ∧
      Integrable (fun x => ⟪h x, frameDeriv e i φ x + frameDivergence he i x • φ x⟫)
        (frameVolume e) ∧
      ∫ x, ⟪g x, φ x⟫ ∂frameVolume e =
        -∫ x, ⟪h x, frameDeriv e i φ x + frameDivergence he i x • φ x⟫ ∂frameVolume e := by
  set o := stdOrthonormalBasis ℝ F
  set w := fun n x => ⟪o n, φ x⟫
  have hd : ∀ n x, frameDeriv e i (w n) x = ⟪o n, frameDeriv e i φ x⟫ := fun n x =>
    frameDeriv_clm_apply e i (innerSL ℝ (o n)) (hφ.mdifferentiableAt (by simp))
  have h1 := fun n => hg.clm_comp (innerSL ℝ (o n)) (w n)
    ((innerSL ℝ (o n)).contMDiff.comp hφ) (hφc.comp_left (inner_zero_right _))
  have e1 : ∀ x, ⟪g x, φ x⟫ = ∑ n, w n x • innerSL ℝ (o n) (g x) := fun x => by
    rw [← o.sum_inner_mul_inner (g x) (φ x)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_eq_mul, innerSL_apply_apply, mul_comm, real_inner_comm (o n) (g x)]
  have e2 : ∀ x, ⟪h x, frameDeriv e i φ x + frameDivergence he i x • φ x⟫ =
      ∑ n, (frameDeriv e i (w n) x + frameDivergence he i x * w n x) • innerSL ℝ (o n) (h x) :=
    fun x => by
    rw [← o.sum_inner_mul_inner (h x)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_eq_mul, innerSL_apply_apply, mul_comm, real_inner_comm (o n) (h x), hd,
      inner_add_right, real_inner_smul_right]
  simp only [e1, e2]
  refine ⟨integrable_finsetSum _ fun n _ => (h1 n).1, integrable_finsetSum _ fun n _ => (h1 n).2.1,
    ?_⟩
  rw [integral_finsetSum _ fun n _ => (h1 n).1, integral_finsetSum _ fun n _ => (h1 n).2.1,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ => (h1 n).2.2

/-- **Local smoothness with weak derivatives.**  A square integrable function with weak derivatives
`g i` which solve `∑ i, σ i (g i) + Y h = 0` on an open set, for a system of Dirac type and a smooth
potential, is smooth there, with derivatives `g i`. -/
theorem exists_contMDiffOn_of_isWeakFrameDeriv {he : IsLocalFrameOn I E ∞ e univ}
    {σ : ι → F →L[ℝ] F} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {Ω : Set M} (hΩ : IsOpen Ω) {Y : M → F →L[ℝ] F} (hY : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F) ∞ Y Ω)
    {h : M → F} {g : ι → M → F} (hh : MemLp h 2 (frameVolume e))
    (hg : ∀ i, IsWeakFrameDeriv he i h (g i))
    (heq : ∀ᵐ x ∂frameVolume e, x ∈ Ω → ∑ i, σ i (g i x) + Y x (h x) = 0) :
    ∃ u : M → F, ContMDiffOn I 𝓘(ℝ, F) ∞ u Ω ∧
      ∀ᵐ x ∂frameVolume e, x ∈ Ω → h x = u x ∧ ∀ i, g i x = frameDeriv e i u x := by
  set Z : M → F →L[ℝ] F := fun x => Y x - ∑ i, frameDivergence he i x • σ i
  have hZ : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F) ∞ Z Ω := hY.sub (ContMDiff.contMDiffOn
    (ContMDiff.sum fun i _ => (contMDiff_frameDivergence he i).smul contMDiff_const))
  obtain ⟨u, hu, huh⟩ := exists_contMDiffOn_ae_eq_of_weakSolution he hskew hcl hΩ hZ hh
    fun φ hφ hφc hφΩ => by
      have h1 := fun i => integral_inner_isWeakFrameDeriv ((hg i).clm_comp (σ i)) hφ hφc
      have h2 : ∀ᵐ x ∂frameVolume e, ⟪h x, ∑ i, σ i (frameDeriv e i φ x)⟫ + ⟪Z x (h x), φ x⟫ =
          -∑ i, (⟪σ i (g i x), φ x⟫ +
            ⟪σ i (h x), frameDeriv e i φ x + frameDivergence he i x • φ x⟫) := by
        filter_upwards [heq] with x hx
        by_cases hxΩ : x ∈ Ω
        · simp only [Z, _root_.sub_apply, eq_neg_of_add_eq_zero_right (hx hxΩ), inner_sub_left,
            FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, inner_neg_left, sum_inner,
            real_inner_smul_left, inner_sum, map_add, map_smul, inner_add_right,
            real_inner_smul_right, Finset.sum_add_distrib, hskew _ (h x), Finset.sum_neg_distrib,
            mul_neg]
          ring
        · have hx' : x ∉ tsupport φ := fun h => hxΩ (hφΩ h)
          simp [image_eq_zero_of_notMem_tsupport hx', frameDeriv_eq_zero_of_notMem_tsupport e _ hx']
      rw [integral_congr_ae h2, integral_neg, integral_finsetSum _ fun i _ =>
        (h1 i).1.fun_add (h1 i).2.1, Finset.sum_eq_zero fun i _ => ?_, neg_zero]
      rw [integral_add (h1 i).1 (h1 i).2.1, (h1 i).2.2, neg_add_cancel]
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have := isLocallyFiniteMeasure_frameVolume he
  refine ⟨u, hu, ?_⟩
  suffices hd : ∀ᵐ x ∂frameVolume e, x ∈ Ω → ∀ i, g i x = frameDeriv e i u x by
    filter_upwards [huh, hd] with x h1 h2 hx using ⟨h1 hx, h2 hx⟩
  refine ae_iff.2 (measure_null_of_locally_null _ fun p hp => ?_)
  have hpΩ : p ∈ Ω := by_contra fun h => hp fun h' => (h h').elim
  obtain ⟨L, hL, hpL, hLΩ⟩ := exists_compact_between isCompact_singleton hΩ
    (singleton_subset_iff.2 hpΩ)
  obtain ⟨θ, hθ1, hθ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) isClosed_singleton hpL
  have hv : ContMDiff I 𝓘(ℝ, F) ∞ fun x => θ x • u x := fun x => by
    by_cases hx : x ∈ Ω
    · exact θ.contMDiff.contMDiffAt.smul (hu.contMDiffAt (hΩ.mem_nhds hx))
    · refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hx (hLΩ h)] with y hy
      rw [hθ0 y hy, zero_smul]
  have hθv : (fun x => θ x • h x) =ᵐ[frameVolume e] fun x => θ x • u x := by
    filter_upwards [huh] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hx hxΩ]
    · rw [hθ0 x fun h => hxΩ (hLΩ h), zero_smul, zero_smul]
  have hd : ∀ i, (fun x => θ x • g i x + frameDeriv e i θ x • h x) =ᵐ[frameVolume e]
      frameDeriv e i fun x => θ x • u x := fun i =>
    (((hg i).smul_left θ.contMDiff (continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous θ.contMDiff (by simp))
      (hh.locallyIntegrable one_le_two)).congr hθv (ae_eq_refl _)).ae_eq
      (isWeakFrameDeriv_frameDeriv he i (hv.of_le (by simp)))
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (nhdsSet_singleton (x := p) ▸ hθ1)
  refine ⟨{x | x ∈ U ∧ ¬∀ i, g i x = frameDeriv e i u x}, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hpU)]
      with x hx hxU using ⟨hxU, fun h => hx fun _ => h⟩
  · have h1 : ∀ᵐ x ∂frameVolume e, ¬(x ∈ U ∧ ¬∀ i, g i x = frameDeriv e i u x) := by
      filter_upwards [ae_all_iff.2 hd] with x hx
      rintro ⟨hxU, hn⟩
      refine hn fun i => ?_
      have hev : (θ : M → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [hUo.mem_nhds hxU] with y hy using hU y hy
      have h2 := hx i
      have h3 : frameDeriv e i θ x = 0 := by
        unfold frameDeriv
        rw [hev.mfderiv_eq, mfderiv_const]
        rfl
      have h4 : frameDeriv e i (fun x => θ x • u x) x = frameDeriv e i u x := by
        unfold frameDeriv
        rw [Filter.EventuallyEq.mfderiv_eq (f₁ := fun x => θ x • u x) (f := u) ?_]
        · rfl
        · filter_upwards [hev] with y hy
          rw [hy, one_smul]
      rwa [hU x hxU, one_smul, h3, zero_smul, add_zero, h4] at h2
    simpa [ae_iff] using h1

/-- **Local smoothness of jets.**  A jet of class `L²_1` which on an open set solves
`∑ i, γ i (e i u) + B u = 0`, with a symbol of Dirac type and a smooth potential, is there the jet
of a smooth function. -/
theorem IsDiracSymbol.exists_contMDiffOn_of_jet {he : IsLocalFrameOn I E ∞ e univ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {γ : ι → V →L[ℝ] W} (hγ : IsDiracSymbol γ) {Ω : Set M} (hΩ : IsOpen Ω) {B : M → V →L[ℝ] W}
    (hB : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] W) ∞ B Ω) {J : ↥(frameSobolevJets V he)}
    (hJ : ∀ᵐ x ∂frameVolume e, x ∈ Ω → ∑ i, γ i ((J.1 x).2 i) + B x (J.1 x).1 = 0) :
    ∃ u : M → V, ContMDiffOn I 𝓘(ℝ, V) ∞ u Ω ∧
      ∀ᵐ x ∂frameVolume e, x ∈ Ω → J.1 x = (u x, fun i => frameDeriv e i u x) := by
  set inl : V →L[ℝ] WithLp 2 (V × W) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ V W
  set inr : W →L[ℝ] WithLp 2 (V × W) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ V W
  set fst : WithLp 2 (V × W) →L[ℝ] V := ContinuousLinearMap.fst ℝ V W ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).toContinuousLinearMap
  have hfst : ∀ v, fst (inl v) = v := fun v => rfl
  have hσl : ∀ i v, doubleSymbol γ i (inl v) = inr (γ i v) := fun i v =>
    (WithLp.equiv 2 (V × W)).injective
      (Prod.ext (by
        show -ContinuousLinearMap.adjoint (γ i) 0 = 0
        rw [map_zero, neg_zero]) rfl)
  obtain ⟨u, hu, huJ⟩ := exists_contMDiffOn_of_isWeakFrameDeriv (he := he) (doubleSymbol_skew γ)
    (doubleSymbol_anticomm hγ) hΩ (Y := fun x => inr ∘L B x ∘L fst)
    (contMDiffOn_const.clm_comp (hB.clm_comp contMDiffOn_const))
    (h := fun x => inl (J.1 x).1) (g := fun i x => inl ((J.1 x).2 i))
    ((inl ∘L ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp J.1))
    (fun i => (J.2 i).clm_comp inl) (by
      filter_upwards [hJ] with x hx hxΩ
      simp only [hσl, ContinuousLinearMap.comp_apply, hfst, ← map_sum, ← map_add]
      rw [hx hxΩ, map_zero])
  refine ⟨fun x => fst (u x), fst.contMDiff.comp_contMDiffOn hu, ?_⟩
  filter_upwards [huJ] with x hx hxΩ
  obtain ⟨h1, h2⟩ := hx hxΩ
  refine Prod.ext (by rw [← h1, hfst]) (funext fun i => ?_)
  show _ = frameDeriv e i (fun x => fst (u x)) x
  rw [frameDeriv_clm_apply e i fst
    ((hu.contMDiffAt (hΩ.mem_nhds hxΩ)).mdifferentiableAt (by simp)), ← h2 i, hfst]

end FurtherProofs.PropertyP
