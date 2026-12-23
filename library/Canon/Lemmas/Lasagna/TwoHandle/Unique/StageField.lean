/-
Fields along the stages of a flat isotopy which near the cocores are the constant one.
-/
import Canon.Lemmas.Lasagna.SurfaceField
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Defs
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Tubes
import Canon.Lemmas.Manifold.FamilyInverse

/-!
# Fields of the stages

Along a flat isotopy the framings carried along have the normal part `I` near the cocores; mixed
there with the field `I` of the second coordinate they stay nowhere tangent, and on a given
compact part of the tubes they do not depend on the time.

## Main results

* `Lasagna.HandleChart.IsFlatIsotopy.exists_stageField`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

/-- The constant vector of the second coordinate, as a field on the tubes, is continuous. -/
theorem exists_constField (H : HandleChart o g η T) {δ : ℝ} (hδ : δ ≤ 1) :
    ∃ J : W → TangentBundle (𝓡∂ 4) W, ContinuousOn J (H.tubes δ) ∧
      (∀ y ∈ H.tubes δ, (J y).proj = y) ∧
      ∀ i, ∀ q ∈ handleTube δ, J (H i q) = H.push i q (0, Complex.I) := by
  classical
  have hmem : ∀ y : H.tubes δ, ∃ i, ∃ q ∈ handleTube δ, H i q = y.1 := fun y => by
    obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 y.2
    exact ⟨i, q, hq, he⟩
  choose i q hq he using hmem
  let J : W → TangentBundle (𝓡∂ 4) W := fun y =>
    if hy : y ∈ H.tubes δ then H.push (i ⟨y, hy⟩) (q ⟨y, hy⟩) (0, Complex.I) else ⟨y, 0⟩
  have hJ : ∀ j, ∀ p ∈ handleTube δ, J (H j p) = H.push j p (0, Complex.I) := fun j p hp => by
    have hy : H j p ∈ H.tubes δ := mem_iUnion.2 ⟨j, p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := H.injective' _ j _ (handleTube_subset hδ (hq ⟨_, hy⟩)) p
      (handleTube_subset hδ hp) (he ⟨_, hy⟩)
    simp only [J, dif_pos hy, h1, h2]
  refine ⟨J, ?_, fun y hy => ?_, hJ⟩
  · have hT : IsOpen (handleTube δ) := isOpen_ball.prod isOpen_ball
    refine (H.isOpen_tubes hδ).continuousOn_iff.2 fun y hy => ?_
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
    have hinj : InjOn (H j) (handleTube δ) := (H.injOn_apply j).mono (handleTube_subset hδ)
    have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (H j) p :=
      H.isLocalDiffeomorphAt' j p (handleTube_subset hδ hp)
    have hinv := (Manifold.isLocalDiffeomorphAt_invFunOn hT hinj hp hl).contMDiffAt.continuousAt
    have hinvp : invFunOn (H j) (handleTube δ) (H j p) = p := hinj
      (invFunOn_mem (mem_image_of_mem _ hp)) hp (invFunOn_eq (mem_image_of_mem _ hp))
    have hpush : ContinuousAt (fun q : ℂ × ℂ => H.push j q (0, Complex.I)) p := by
      have h1 : ContinuousOn (fun q : ℂ × ℂ => tangentMapWithin 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j)
          (handleTube δ) ⟨q, (0, Complex.I)⟩) (handleTube δ) := by
        refine (((H.contMDiffOn_apply j).mono
          (handleTube_subset hδ)).continuousOn_tangentMapWithin (by simp) hT.uniqueMDiffOn).comp
          ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).symm.continuous.comp
            (continuous_id.prodMk continuous_const)).continuousOn fun q hq => hq
      refine (h1.continuousAt (hT.mem_nhds hp)).congr ?_
      filter_upwards [hT.mem_nhds hp] with q hq
      exact tangentMapWithin_eq_tangentMap (hT.uniqueMDiffWithinAt hq)
        ((H.isLocalDiffeomorphAt' j q (handleTube_subset hδ hq)).contMDiffAt.mdifferentiableAt
          (by simp))
    refine ((ContinuousAt.comp (g := fun q : ℂ × ℂ => H.push j q (0, Complex.I))
      (by rw [hinvp]; exact hpush) hinv).congr ?_)
    filter_upwards [(H.isOpen_image j hT (handleTube_subset hδ)).mem_nhds
      (mem_image_of_mem _ hp)] with y hy
    obtain ⟨p', hp', rfl⟩ := hy
    rw [comp_apply, hJ j p' hp', hinj (invFunOn_mem (mem_image_of_mem _ hp')) hp'
      (invFunOn_eq (mem_image_of_mem _ hp'))]
  · simp only [J, dif_pos hy]
    exact he ⟨y, hy⟩

variable [T2Space W] [CompactSpace W] {H : HandleChart o g η T} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink} {k : (Fin m → ℕ) × (Fin m → ℕ)} {δ : ℝ}
  {φ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} {F G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

/-- **Fields of the stages.**  Fields nowhere tangent along the stages of a flat isotopy, the
framings at both ends, carried along by the isotopy off the tubes, and independent of the time
on a compact part `K` of the tubes. -/
theorem IsFlatIsotopy.exists_stageField (h : H.IsFlatIsotopy k δ φ F G) {K : Set W}
    (hK : IsCompact K) (hKT : K ⊆ H.tubes δ)
    (hint : ∀ x ∈ F.surface.carrier, (𝓡∂ 4).IsInteriorPoint x) :
    ∃ N : ℝ → W → TangentBundle (𝓡∂ 4) W,
      ContinuousOn (uncurry N)
        {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ φ q.1 '' F.surface.carrier} ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ φ u '' F.surface.carrier, (N u y).proj = y) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ F.surface.frames,
        ((N u (φ u p.1.proj)).snd : EuclideanSpace ℝ (Fin 4)) ∉ Submodule.span ℝ
          ({(tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u) p.1).snd, (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u) p.2).snd} :
            Set (EuclideanSpace ℝ (Fin 4)))) ∧
      F.surface.normal = N 0 '' F.surface.carrier ∧
      G.surface.normal = N 1 '' G.surface.carrier ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ F.surface.carrier, φ u x ∉ H.tubes δ →
        N u (φ u x) = tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u) (N 0 x)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, N u y = N u' y := by
  classical
  obtain ⟨hφ, hF, hG, -, hst⟩ := h
  obtain ⟨hs, h0, hb, -, hc, hf, hn⟩ := id hφ
  have hδ : δ ≤ 1 := hF.le_one
  obtain ⟨N₀, hN₀, hN₀p, hN₀n, hN₀t⟩ := F.surface.exists_continuousOn_field
  obtain ⟨J, hJc, hJp, hJ⟩ := H.exists_constField hδ
  obtain ⟨L₀, hL₀, hKL, hLT⟩ := exists_compact_between hK (H.isOpen_tubes hδ) hKT
  obtain ⟨μ, hμ1, hμ0, -, hμr⟩ := exists_continuous_one_zero_of_isCompact hK
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hKL)
  have hμ0' : ∀ y ∉ L₀, μ y = 0 := fun y hy => hμ0 fun h => hy (interior_subset h)
  let V : ℝ → W → TangentBundle (𝓡∂ 4) W := fun u y =>
    tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u) (N₀ ((φ u).symm y))
  have hVp : ∀ u, ∀ x ∈ F.surface.carrier, (V u (φ u x)).proj = φ u x := fun u x hx => by
    show φ u (N₀ ((φ u).symm (φ u x))).proj = φ u x
    rw [Diffeomorph.symm_apply_apply, hN₀p x hx]
  let vV : ℝ → W → EuclideanSpace ℝ (Fin 4) := fun u y => (V u y).snd
  let vJ : W → EuclideanSpace ℝ (Fin 4) := fun y => (J y).snd
  let comb : ℝ → W → TangentBundle (𝓡∂ 4) W := fun u y =>
    ⟨y, (1 - μ y) • vV u y + μ y • vJ y⟩
  let N : ℝ → W → TangentBundle (𝓡∂ 4) W := fun u y => if y ∈ K then J y else comb u y
  have hNK : ∀ u y, y ∈ K → N u y = J y := fun u y hy => if_pos hy
  -- on the stages the choice does not matter
  have hNc : ∀ u, ∀ x ∈ F.surface.carrier, N u (φ u x) = comb u (φ u x) := fun u x hx => by
    by_cases hy : φ u x ∈ K
    · rw [hNK u _ hy]
      refine Bundle.TotalSpace.ext (hJp _ (hKT hy)) (heq_of_eq ?_)
      show vJ (φ u x) = (1 - μ (φ u x)) • vV u (φ u x) + μ (φ u x) • vJ (φ u x)
      rw [show μ (φ u x) = 1 from hμ1 hy, sub_self, zero_smul, one_smul, zero_add]
    · exact if_neg hy
  have hVc : ContinuousOn (uncurry V)
      {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ φ q.1 '' F.surface.carrier} := by
    have h1 : ContinuousOn (fun q : ℝ × W => (φ q.1).symm q.2)
        {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ φ q.1 '' F.surface.carrier} := by
      rintro ⟨u, y⟩ ⟨-, x, hx, he⟩
      obtain rfl : φ u x = y := he
      refine (Manifold.contMDiffAt_symm_family hs ?_).continuousAt.continuousWithinAt
      rw [Diffeomorph.symm_apply_apply]
      exact hint x hx
    exact (Manifold.continuous_tangentMap_family (θ := fun u => ⇑(φ u)) hs).comp_continuousOn
      (continuousOn_fst.prodMk (hN₀.comp h1 fun q hq => by
        obtain ⟨x, hx, he⟩ := hq.2
        show (φ q.1).symm q.2 ∈ F.surface.carrier
        rw [← he, Diffeomorph.symm_apply_apply]
        exact hx))
  have hJt : ∀ u, ∀ a : Strand k, ∀ w ∈ ball (0 : ℂ) δ, ∀ x ∈ F.surface.carrier,
      φ u x = H a.1 (w, a.point) → J (φ u x) = H.push a.1 (w, a.point) (0, Complex.I) :=
    fun u a w hw x _ he => by
      rw [he, hJ _ _ ⟨hw, mem_ball_zero_iff.2 a.norm_point_lt⟩]
  -- over the tubes
  have htube : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ F.surface.carrier, φ u x ∈ H.tubes δ →
      ∃ (a : Strand k) (w : ℂ) (ν : Strand k → ℂ → ℂ × ℂ), w ∈ ball (0 : ℂ) δ ∧
        H.IsSheets δ (F.surface.push (φ u)) (fun a _ => a.point) ν ∧
        (ν a w).2 = Complex.I ∧ φ u x = H a.1 (w, a.point) ∧
        V u (φ u x) = H.push a.1 (w, a.point) (ν a w) := fun u hu x hx hy => by
    obtain ⟨ν, hν, hν2⟩ := hst u hu
    obtain ⟨i, ⟨w, z⟩, ⟨hw, hz⟩, he⟩ := mem_iUnion.1 hy
    have hcar : H i (w, z) ∈ (F.surface.push (φ u)).carrier := he ▸ mem_image_of_mem _ hx
    obtain ⟨a, rfl, rfl⟩ := (hν.carrier_iff i w hw z (mem_ball_zero_iff.1 hz)).1 hcar
    refine ⟨a, w, ν, hw, hν, hν2 a w hw, he.symm, (hν.normal_iff a w hw _ ?_).1 ?_⟩
    · rw [hVp u x hx, he]
    · refine ⟨N₀ x, hN₀n ▸ mem_image_of_mem _ hx, ?_⟩
      simp only [V, Diffeomorph.symm_apply_apply]
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hid : ∀ x, φ 0 x = x := h0
  have hN00 : ∀ x ∈ F.surface.carrier, N₀ x = N 0 x := fun x hx => by
    have hV0 : V 0 x = N₀ x := by
      simp only [V]
      rw [show (φ 0).symm x = x from (φ 0).injective ((φ 0).apply_symm_apply x |>.trans (hid x).symm),
        show ⇑(φ 0) = id from funext hid, tangentMap_id]
      rfl
    have hNx := hNc 0 x hx
    rw [hid] at hNx
    rw [hNx]
    refine Bundle.TotalSpace.ext (hN₀p x hx) (heq_of_eq ?_)
    show _ = (1 - μ x) • vV 0 x + μ x • vJ x
    have hvN : vV 0 x = (N₀ x).snd :=
      congrArg (fun z : TangentBundle (𝓡∂ 4) W => (show EuclideanSpace ℝ (Fin 4) from z.snd)) hV0
    by_cases hy : x ∈ H.tubes δ
    · obtain ⟨a, w, -, hw, -, -, he, -⟩ := htube 0 hz x hx (by rwa [hid])
      rw [hid] at he
      have hJN : J x = N₀ x := by
        rw [he, hJ _ _ ⟨hw, mem_ball_zero_iff.2 a.norm_point_lt⟩, ← he]
        exact ((hF.normal_iff a w hw (N₀ x) (by rw [hN₀p x hx, he])).1
          (hN₀n ▸ mem_image_of_mem _ hx)).symm
      have hvJ : vJ x = vV 0 x := congrArg (fun z : TangentBundle (𝓡∂ 4) W =>
        (show EuclideanSpace ℝ (Fin 4) from z.snd)) (hJN.trans hV0.symm)
      rw [hvJ, ← add_smul, sub_add_cancel, one_smul, hvN]
    · rw [hμ0' _ fun h => hy (hLT h), sub_zero, one_smul, zero_smul, add_zero, hvN]
  refine ⟨N, ?_, fun u _ y hy => ?_, fun u hu p hp => ?_, ?_, ?_, fun u _ x hx hy => ?_,
    fun u _ u' _ y hy => ?_⟩
  · refine ContinuousOn.congr (f := uncurry comb) ?_ fun q hq => ?_
    swap
    · obtain ⟨-, x, hx, he⟩ := hq
      show N q.1 q.2 = comb q.1 q.2
      rw [← he]
      exact hNc q.1 x hx
    have hVp' : ∀ q ∈ {q : ℝ × W | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ φ q.1 '' F.surface.carrier},
        (V q.1 q.2).proj = q.2 := fun q hq => by
      obtain ⟨x, hx, he⟩ := hq.2
      rw [← he]
      exact hVp q.1 x hx
    intro q hq
    by_cases hyT : q.2 ∈ H.tubes δ
    · have hnear : H.tubes δ ∈ 𝓝 q.2 := (H.isOpen_tubes hδ).mem_nhds hyT
      have hpre : Prod.snd ⁻¹' H.tubes δ ∈
          𝓝[{q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ φ q.1 '' F.surface.carrier}] q :=
        mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds hnear)
      refine Manifold.continuousWithinAt_smul_add_smul
        (p := fun q : ℝ × W => q.2) (v := fun q => vV q.1 q.2) (w := fun q => vJ q.2) ?_ ?_ ?_ ?_
      · refine (hVc q hq).congr (fun q' hq' => ?_) ?_
        · exact Bundle.TotalSpace.ext (hVp' q' hq').symm HEq.rfl
        · exact Bundle.TotalSpace.ext (hVp' q hq).symm HEq.rfl
      · refine (((hJc.continuousAt hnear).comp continuous_snd.continuousAt).continuousWithinAt
          ).congr_of_eventuallyEq ?_ (Bundle.TotalSpace.ext (hJp _ hyT).symm HEq.rfl)
        filter_upwards [hpre] with q' hq'
        exact Bundle.TotalSpace.ext (hJp _ hq').symm HEq.rfl
      · exact (continuous_const.sub (μ.continuous.comp continuous_snd)).continuousWithinAt
      · exact (μ.continuous.comp continuous_snd).continuousWithinAt
    · have hL : L₀ᶜ ∈ 𝓝 q.2 := hL₀.isClosed.isOpen_compl.mem_nhds fun h => hyT (hLT h)
      have heq : ∀ q' : ℝ × W, q'.2 ∉ L₀ →
          q' ∈ {q : ℝ × W | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ φ q.1 '' F.surface.carrier} →
            uncurry comb q' = uncurry V q' := fun q' hq' hqs => by
        refine Bundle.TotalSpace.ext (hVp' q' hqs).symm (heq_of_eq ?_)
        show (1 - μ q'.2) • vV q'.1 q'.2 + μ q'.2 • vJ q'.2 = _
        rw [hμ0' _ hq', sub_zero, one_smul, zero_smul, add_zero]
        rfl
      refine (hVc q hq).congr_of_eventuallyEq ?_ (heq q (fun h => hyT (hLT h)) hq)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds hL), self_mem_nhdsWithin] with q' h1 h2
      exact heq q' h1 h2
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [hNc u x hx]
  · have hx := (F.surface.proj_mem_carrier_of_mem_frames hp).1
    rw [hNc u _ hx]
    show (1 - μ (φ u p.1.proj)) • vV u (φ u p.1.proj) +
      μ (φ u p.1.proj) • vJ (φ u p.1.proj) ∉ _
    by_cases hy : φ u p.1.proj ∈ H.tubes δ
    · obtain ⟨a, w, ν, hw, hν, hν2, he, hVe⟩ := htube u hu _ hx hy
      obtain ⟨s, t, -, hq⟩ := (hν.frames_iff a w hw (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u)) p) he).1 (mem_image_of_mem _ hp)
      simp only [fderiv_const_apply, zero_apply] at hq
      simp only [vV, vJ]
      rw [hVe, hJt u a w hw _ hx he, show tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u) p.1 = _ from
        congrArg Prod.fst hq, show tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u) p.2 = _ from
        congrArg Prod.snd hq]
      let D : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H a.1) (w, a.point)
      have hD : Injective D :=
        ((H.isLocalDiffeomorphAt' a.1 (w, a.point) (handleTube_subset hδ
          ⟨hw, mem_ball_zero_iff.2 a.norm_point_lt⟩)).mfderivToContinuousLinearEquiv
            (by simp)).injective
      show (1 - μ (φ u p.1.proj)) • D (ν a w) + μ (φ u p.1.proj) • D (0, Complex.I) ∉
        Submodule.span ℝ ({D (s, 0), D (t, 0)} : Set (EuclideanSpace ℝ (Fin 4)))
      intro hm
      obtain ⟨α, β, he'⟩ := Submodule.mem_span_pair.1 hm
      rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add] at he'
      have h2 := congrArg Prod.snd (hD he')
      simp only [Prod.snd_add, Prod.smul_snd, hν2, smul_zero, add_zero, ← add_smul,
        sub_add_cancel, one_smul] at h2
      exact Complex.I_ne_zero h2.symm
    · have hμ : μ (φ u p.1.proj) = 0 := hμ0' _ fun h => hy (hLT h)
      rw [hμ, sub_zero, one_smul, zero_smul, add_zero]
      intro hm
      have hvV : vV u (φ u p.1.proj) =
          (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u) (N₀ p.1.proj)).snd := by
        refine congrArg (fun z : TangentBundle (𝓡∂ 4) W =>
          (show EuclideanSpace ℝ (Fin 4) from z.snd)) (a₁ := V u (φ u p.1.proj)) ?_
        simp only [V, Diffeomorph.symm_apply_apply]
      rw [hvV] at hm
      let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        mfderiv (𝓡∂ 4) (𝓡∂ 4) (φ u) p.1.proj
      have hD : Injective D :=
        (((φ u).isLocalDiffeomorph p.1.proj).mfderivToContinuousLinearEquiv (by simp)).injective
      have hp2 : p.2.proj = p.1.proj := F.surface.proj_eq_of_mem_frames hp
      change ((mfderiv (𝓡∂ 4) (𝓡∂ 4) (φ u) (N₀ p.1.proj).proj) (N₀ p.1.proj).snd :
          EuclideanSpace ℝ (Fin 4)) ∈ Submodule.span ℝ ({D p.1.snd,
            mfderiv (𝓡∂ 4) (𝓡∂ 4) (φ u) p.2.proj p.2.snd} : Set (EuclideanSpace ℝ (Fin 4))) at hm
      rw [hN₀p _ hx, hp2] at hm
      let E4 := EuclideanSpace ℝ (Fin 4)
      obtain ⟨α, β, he'⟩ := (Submodule.mem_span_pair (R := ℝ) (M := E4)).1 hm
      refine hN₀t p hp ((Submodule.mem_span_pair (R := ℝ) (M := E4)).2 ⟨α, β, hD ?_⟩)
      exact ((D.map_add _ _).trans (congrArg₂ (· + ·) (D.map_smul α _) (D.map_smul β _))).trans he'
  · rw [hN₀n]
    exact image_congr hN00
  · have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [← hn, hN₀n, ← hc, image_image, image_image]
    refine image_congr fun x hx => ?_
    rw [hNc 1 x hx]
    have hV1 : V 1 (φ 1 x) = tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ 1) (N₀ x) := by
      simp only [V, Diffeomorph.symm_apply_apply]
    refine Bundle.TotalSpace.ext (by rw [← hV1]; exact hVp 1 x hx) (heq_of_eq ?_)
    show _ = (1 - μ (φ 1 x)) • vV 1 (φ 1 x) + μ (φ 1 x) • vJ (φ 1 x)
    have hvN : vV 1 (φ 1 x) = (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ 1) (N₀ x)).snd :=
      congrArg (fun z : TangentBundle (𝓡∂ 4) W => (show EuclideanSpace ℝ (Fin 4) from z.snd)) hV1
    by_cases hy : φ 1 x ∈ H.tubes δ
    · obtain ⟨a, w, -, hw, -, -, he, -⟩ := htube 1 ho x hx hy
      have hJN : J (φ 1 x) = V 1 (φ 1 x) := by
        rw [he, hJ _ _ ⟨hw, mem_ball_zero_iff.2 a.norm_point_lt⟩, ← he]
        refine ((hG.normal_iff a w hw _ (by rw [hVp 1 x hx, he])).1 ?_).symm
        rw [← hn, hN₀n]
        exact ⟨N₀ x, mem_image_of_mem _ hx, hV1.symm⟩
      have hvJ : vJ (φ 1 x) = vV 1 (φ 1 x) := congrArg (fun z : TangentBundle (𝓡∂ 4) W =>
        (show EuclideanSpace ℝ (Fin 4) from z.snd)) hJN
      rw [hvJ, ← add_smul, sub_add_cancel, one_smul, hvN]
    · rw [hμ0' _ fun h => hy (hLT h), sub_zero, one_smul, zero_smul, add_zero, hvN]
  · rw [hNc u x hx]
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · rw [← hN00 x hx, tangentMap_proj, hN₀p x hx]
    · show (1 - μ (φ u x)) • vV u (φ u x) + μ (φ u x) • vJ (φ u x) = _
      rw [hμ0' _ fun h => hy (hLT h), sub_zero, one_smul, zero_smul, add_zero, ← hN00 x hx]
      exact congrArg (fun z : TangentBundle (𝓡∂ 4) W => (show EuclideanSpace ℝ (Fin 4) from z.snd))
        (show V u (φ u x) = tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u) (N₀ x) by
          simp only [V, Diffeomorph.symm_apply_apply])
  · rw [hNK u y hy, hNK u' y hy]

end HandleChart

end Lasagna

end
