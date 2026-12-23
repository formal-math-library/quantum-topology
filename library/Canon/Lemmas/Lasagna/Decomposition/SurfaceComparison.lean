/-
Images of fundamental cycles of two surfaces which agree off a closed set.
-/
import Canon.Lemmas.Lasagna.Decomposition.ImmersionComparison
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision

/-!
# Surfaces which agree off a closed set

Let two injectively immersed compact oriented manifolds of one dimension in a space `W` agree,
with orientations, off a closed set `C` which contains the images of their boundaries.  Then the
images of their fundamental cycles are homologous relative to every open set containing `C`: the
part of the first manifold over the complement of `C` maps into the second by an
orientation-preserving embedding, and the homology relative to the complement of a compact set of
interior points is detected at its points.

## Main results

* `AlgebraicTopology.HomologousRel.push`: push-forwards of homologous chains.
* `Manifold.homologousRel_push_of_agree`: the statement above.
-/

open scoped Manifold ContDiff
open Set Function Filter Module AlgebraicTopology

noncomputable section

namespace AlgebraicTopology

/-- The push-forwards of chains homologous relative to a set are homologous relative to any set
into which the map carries it. -/
theorem HomologousRel.push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {S : Set X} {T : Set Y} (hST : MapsTo f S T) {n : ℕ} {c c' : singularChain X n}
    (h : HomologousRel S c c') :
    HomologousRel T (singularChainPush n f c) (singularChainPush n f c') := by
  obtain ⟨w, u, hu, hw⟩ := h
  refine ⟨singularChainPush (n + 1) f w, singularChainPush n f u,
    singularChainPush_mem_singularChainsIn n f hST hu, ?_⟩
  rw [singularChainBoundary_singularChainPush, hw, map_sub, map_sub]
  rfl

end AlgebraicTopology

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]
  {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [ChartedSpace H S']
  [IsManifold I ∞ S']
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace H' W]

/-- A linear isomorphism of tangent spaces which carries one positive basis to a positive basis
preserves orientation. -/
theorem orientation_map_eq_of_basis {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (A : V ≃ₗ[ℝ] V') (b : Basis (Fin n) ℝ V)
    (b' : Basis (Fin n) ℝ V') (hA : ∀ k, A (b k) = b' k) :
    _root_.Orientation.map (Fin n) A b.orientation = b'.orientation := by
  rw [← Basis.orientation_map]
  exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun k => by rw [Basis.map_apply, hA])

omit [CompactSpace S] in
/-- Images of fundamental cycles of two manifolds which agree, with orientations, off a closed
set `C` are homologous relative to each open set around `C`. -/
theorem homologousRel_push_of_agree {oS : Orientation I S} {oS' : Orientation I S'} {n : ℕ}
    {z : singularChain S n} {z' : singularChain S' n} (hz : IsFundamentalCycle oS z)
    (hz' : IsFundamentalCycle oS' z') {j : C(S, W)} {j' : C(S', W)}
    (hj : ContMDiff I J ∞ j) (hj' : ContMDiff I J ∞ j') (hinj : Injective j)
    (hinj' : Injective j') (hd' : ∀ s, Injective (mfderiv I J j' s))
    {C U : Set W} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hb : MapsTo j (I.boundary S) C) (hb' : MapsTo j' (I.boundary S') C)
    (hrange : range j \ C = range j' \ C)
    (hor : ∀ s s', j s ∉ C → j s = j' s' →
      ∃ (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I s))
        (b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I s')),
        b.orientation = oS.toFun s ∧ b'.orientation = oS'.toFun s' ∧
        ∀ k, (mfderiv I J j s (b k) : E') = (mfderiv I J j' s' (b' k) : E')) :
    HomologousRel U (singularChainPush n j z) (singularChainPush n j' z') := by
  have hn : finrank ℝ E = n := hz.1
  -- the open part `Ω` over the complement of `C` and its embedding `η` into the second manifold
  let Ω : TopologicalSpace.Opens S := ⟨j ⁻¹' Cᶜ, hC.isOpen_compl.preimage j.continuous⟩
  let val : C(Ω, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hval : Topology.IsOpenEmbedding val := Ω.2.isOpenEmbedding_subtypeVal
  have hex : ∀ v : Ω, ∃ s' : S', j' s' = j (v : S) := fun v =>
    (hrange.subset ⟨mem_range_self (v : S), v.2⟩).1
  choose η₀ hη₀ using hex
  have hη₀c : Continuous η₀ := by
    rw [(j'.continuous.isClosedEmbedding hinj').isEmbedding.continuous_iff,
      show (j' : S' → W) ∘ η₀ = fun v : Ω => j (v : S) from funext hη₀]
    exact j.continuous.comp continuous_subtype_val
  let η : C(Ω, S') := ⟨η₀, hη₀c⟩
  have hη : ∀ v : Ω, j' (η v) = j (v : S) := hη₀
  have hint : ∀ v : Ω, I.IsInteriorPoint (v : S) := fun v =>
    (I.isInteriorPoint_or_isBoundaryPoint (v : S)).resolve_right fun h => v.2 (hb h)
  have hint' : ∀ v : Ω, I.IsInteriorPoint (η v) := fun v =>
    (I.isInteriorPoint_or_isBoundaryPoint (η v)).resolve_right fun h => v.2 (hη v ▸ hb' h)
  have hintΩ : ∀ v : Ω, I.IsInteriorPoint v := fun v =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hint v)
  have hηinj : Injective η := fun v v' h =>
    Subtype.ext (hinj ((hη v).symm.trans ((congrArg j' h).trans (hη v'))))
  -- `η` preserves orientation
  have hpres : ∀ v : Ω, MDifferentiableAt I I η v ∧
      (oS.restrictOpens Ω).PreservesAt oS' η v := fun v => by
    have hval' : MDifferentiableAt I I (Subtype.val : Ω → S) v :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have hjd : MDifferentiableAt I J j (v : S) := (hj (v : S)).mdifferentiableAt (by simp)
    obtain ⟨hd, hchain⟩ := mdifferentiableAt_of_comp_eventuallyEq (Φ := (η : Ω → S'))
      (j' := j') (g := fun w : Ω => j (w : S)) (m := v) η.continuous.continuousAt
      ((hj' (η v)).mdifferentiableAt (by simp)) (hjd.comp v hval') (hd' (η v))
      (Eventually.of_forall hη)
    have hg : mfderiv I J (fun w : Ω => j (w : S)) v = mfderiv I J j (v : S) := by
      refine (mfderiv_comp v hjd hval').trans ?_
      rw [mfderiv_opens_subtype_val]
      exact ContinuousLinearMap.comp_id _
    obtain ⟨b, b', hbo, hbo', hbb⟩ := hor (v : S) (η v) v.2 (hη v).symm
    have hk : ∀ k, mfderiv I I η v (b k) = b' k := fun k => hd' (η v) <| by
      refine (hchain (b k)).trans ?_
      rw [hg]
      exact hbb k
    have hA : ((mfderiv I I η v).toLinearMap) = (b.equiv b' (Equiv.refl _)).toLinearMap :=
      b.ext fun k => (hk k).trans (by simp)
    refine ⟨hd, b.equiv b' (Equiv.refl _), fun x => (LinearMap.congr_fun hA x).symm, ?_⟩
    show _root_.Orientation.reindex ℝ _ (finCongr _) _ = _
    rw [show (oS.restrictOpens Ω).toFun v = b.orientation from hbo.symm]
    erw [orientation_map_eq_of_basis _ b b' (fun k => b.equiv_apply k b' (Equiv.refl _)), hbo']
  -- the compact set `K` of the first manifold over the complement of `U`
  let K : Set Ω := (fun v : Ω => j (v : S)) ⁻¹' Uᶜ
  have hKimg : val '' K = j ⁻¹' Uᶜ := by
    ext s
    refine ⟨?_, fun hs => ⟨⟨s, fun h => hs (hCU h)⟩, hs, rfl⟩⟩
    rintro ⟨v, hv, rfl⟩
    exact hv
  have hKcl : IsClosed (val '' K) := hKimg ▸ hU.isClosed_compl.preimage j.continuous
  have hbd : singularChainBoundary S n z ∈ singularChainsIn S (val '' K)ᶜ (n - 1) :=
    singularChainsIn_mono (fun s hs hsK => (hKimg.subset hsK) (hCU (hb hs))) _ hz.2.1
  obtain ⟨c, hc, hzc⟩ := exists_homologousRel_singularChainPush hval hKcl z hbd
  -- `c` represents the orientation at the points of `K`
  have hcloc : ∀ v ∈ K, IsLocalCycleAt (oS.restrictOpens Ω) c v := fun v hv => by
    obtain ⟨N, hN, -, -, ⟨z₀, hz₀b, hz₀⟩, -⟩ :=
      exists_nhds_isLocalCycleAt (oS.restrictOpens Ω) hn (hintΩ v) univ_mem
    have h0 := hz₀ v (mem_of_mem_nhds hN)
    have hp := IsLocalCycleAt.push (o := oS.restrictOpens Ω) (o' := oS) hn val (hintΩ v) (hint v)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (oS.restrictOpens_preserves Ω v) (fun y hy => Subtype.ext hy) h0
    have h1 : HomologousRel ({(v : S)}ᶜ) (singularChainPush n val z₀)
        (singularChainPush n val c) :=
      (hp.homologousRel hn (hint v) ((isFundamentalCycle_iff.1 hz).2.2 _ (hint v))).trans
        (hzc.mono (compl_subset_compl.2 (singleton_subset_iff.2 (mem_image_of_mem val hv))))
    refine h0.of_homologousRel (HomologousRel.of_sub
      (homologousRel_compl_of_singularChainPush hval (K := {v})
        (by rw [image_singleton]; exact isClosed_singleton) ?_))
    rw [map_sub, image_singleton]
    have h2 := h1.add (HomologousRel.refl ({(v : S)}ᶜ) (-(singularChainPush n val z₀)))
    simp only [← sub_eq_add_neg, sub_self] at h2
    exact h2.symm
  -- the second cycle and the transported chain agree off `U`
  have hKc : IsCompact (j' ⁻¹' Uᶜ) := (hU.isClosed_compl.preimage j'.continuous).isCompact
  have hK'i : ∀ y ∈ j' ⁻¹' Uᶜ, I.IsInteriorPoint y := fun y hy =>
    (I.isInteriorPoint_or_isBoundaryPoint y).resolve_right fun h => hy (hCU (hb' h))
  have hdet := (isLocallyDetected_of_isInteriorPoint hn hKc hK'i).2
    (singularChainPush n η c - z') ?_ fun y hy => ?_
  · have h1 : HomologousRel (j' ⁻¹' Uᶜ)ᶜ z' (singularChainPush n η c) := HomologousRel.of_sub hdet
    have hMT : MapsTo j' (j' ⁻¹' Uᶜ)ᶜ U := fun y hy => not_not.1 hy
    have hMS : MapsTo j (val '' K)ᶜ U := fun s hs => not_not.1 fun h => hs (hKimg.symm.subset h)
    have h2 := h1.push j' hMT
    have h3 := hzc.push j hMS
    rw [← singularChainPush_comp, show j'.comp η = j.comp val from ContinuousMap.ext hη] at h2
    rw [← singularChainPush_comp] at h3
    exact h3.trans h2.symm
  · rw [map_sub, singularChainBoundary_singularChainPush]
    refine Submodule.sub_mem _
      (singularChainPush_mem_singularChainsIn _ η (S := Kᶜ) (T := (j' ⁻¹' Uᶜ)ᶜ) ?_ hc)
      (singularChainsIn_mono (S := I.boundary S') (T := (j' ⁻¹' Uᶜ)ᶜ) ?_ _ hz'.2.1)
    · intro v hv hv'
      have hv'' : j (v : S) ∉ U := hη v ▸ hv'
      exact hv hv''
    · intro y hy hyU
      exact hyU (hCU (hb' hy))
  · have hyC : j' y ∉ C := fun h => hy (hCU h)
    obtain ⟨s, hs⟩ := (hrange.symm.subset ⟨mem_range_self y, hyC⟩).1
    let v : Ω := ⟨s, show j s ∉ C from hs.symm ▸ hyC⟩
    have hvy : η v = y := hinj' ((hη v).trans hs)
    have hvK : v ∈ K := by
      show j s ∉ U
      rw [hs]
      exact hy
    have hp := IsLocalCycleAt.push (o := oS.restrictOpens Ω) (o' := oS') hn η (hintΩ v) (hint' v)
      (hpres v).1 (hpres v).2 (fun w hw => hηinj hw) (hcloc v hvK)
    rw [hvy] at hp
    have h := ((isFundamentalCycle_iff.1 hz').2.2 y (hK'i y hy)).homologousRel hn (hK'i y hy) hp
    have h2 := h.add (HomologousRel.refl ({y}ᶜ) (-z'))
    simp only [← sub_eq_add_neg, sub_self] at h2
    exact h2.symm

end Manifold

end
