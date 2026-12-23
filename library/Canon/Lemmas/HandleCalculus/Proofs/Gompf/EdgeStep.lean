/-
A map of four-manifolds is made standard over an arc.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ArcFibre
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedFibre

/-!
# A map of four-manifolds is made standard over an arc

Let the normal coordinate of a tube about a cell be regular on the part of the source of a map over
the cell.  Let a connected part over the cell contain all that lies over its outer part, and let the
part over its inner part lie in a connected set which is mapped to the tube.  Then the components
over the cell are joined by a change of the normal coordinate.  If the cell is an arc and the map is
standard over its outer part, this makes the map standard over the arc.

## Main results

* `HandleCalculus.Gompf.IsCellTube.exists_change_normal`: a change of the normal coordinate.
* `HandleCalculus.Gompf.IsCellTube.exists_isPreconnected_preimage`: the part over a cell is made
  connected.
* `HandleCalculus.Gompf.IsCellTube.exists_standard_arc`: the map is made standard over an arc.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour)
open Manifold (IsRegularZeroSet zeroSet)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {f : C(M.carrier, N.carrier)}

/-- Over a connected set over which the map is standard the source is connected. -/
theorem IsStandardOver.isPreconnected_preimage {A : Set N.carrier} (h : IsStandardOver f A)
    (hA : IsPreconnected A) : IsPreconnected (f ⁻¹' A) := by
  rcases isEmpty_or_nonempty M.carrier with _ | _
  · exact (Set.eq_empty_of_isEmpty (f ⁻¹' A)) ▸ isPreconnected_empty
  obtain ⟨W, hW, hAW, hfW⟩ := h.exists_isOpen f.continuous
  obtain ⟨g, hg, hgf, hgd⟩ := hfW.exists_inverse hW
  have h1 : f ⁻¹' A = g '' A := Subset.antisymm (fun p hp => ⟨f p, hp, hgf p (hAW hp)⟩) (by
    rintro _ ⟨q, hq, rfl⟩
    exact show f (g q) ∈ A from (hg q (hAW hq)).symm ▸ hq)
  exact h1 ▸ hA.image g fun q hq => (hgd q (hAW hq)).1.contMDiffAt.continuousAt.continuousWithinAt

namespace IsCellTube

section Cell

variable {k l : ℕ} {φ : CellModel k l → N.carrier}

/-- **A change of the normal coordinate.**  On an open set that is mapped to a tube the normal
coordinate of the map is changed in a compact set. -/
theorem exists_change_normal (hφ : IsCellTube N φ)
    {U : TopologicalSpace.Opens M.carrier} (hU : ∀ y ∈ U, f y ∈ range φ)
    {K : Set U} (hK : IsCompact K) {F : U → EuclideanSpace ℝ (Fin l)} (hF : Continuous F)
    (hFK : ∀ y ∉ K, F y = (invFun φ (f y)).2) :
    ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧
      (∀ y : U, g y = φ ((invFun φ (f y)).1, F y)) ∧ ∀ y ∉ Subtype.val '' K, g y = f y := by
  classical
  have hQ : Continuous fun y : U => invFun φ (f y) :=
    continuousOn_iff_continuous_domRestrict.1 hφ.continuousOn_invFun |>.comp
      ((f.continuous.comp continuous_subtype_val).subtype_mk fun y => hU y y.2)
  let G : ℝ × M.carrier → N.carrier := fun p => if h : p.2 ∈ U then
    φ ((invFun φ (f p.2)).1, (invFun φ (f p.2)).2 + p.1 • (F ⟨p.2, h⟩ - (invFun φ (f p.2)).2))
    else f p.2
  have hGU : ∀ t (y : U), G (t, y) = φ ((invFun φ (f y)).1,
      (invFun φ (f y)).2 + t • (F y - (invFun φ (f y)).2)) := fun t y => dif_pos y.2
  have hGK : ∀ t, ∀ y ∉ Subtype.val '' K, G (t, y) = f y := fun t y hy => by
    by_cases h : y ∈ U
    · have h1 : F ⟨y, h⟩ = (invFun φ (f y)).2 := hFK ⟨y, h⟩ fun hK => hy ⟨_, hK, rfl⟩
      rw [hGU t ⟨y, h⟩, h1, sub_self, smul_zero, add_zero]
      exact invFun_eq (hU y h)
    · exact dif_neg h
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun ⟨t, y⟩ => by
    by_cases h : y ∈ U
    · refine ((Topology.IsOpenEmbedding.id.prodMap U.isOpenEmbedding').continuousAt_iff
        (x := (t, ⟨y, h⟩))).1 (Continuous.continuousAt ?_)
      have h1 : G ∘ Prod.map id Subtype.val = fun p : ℝ × U => φ ((invFun φ (f p.2)).1,
        (invFun φ (f p.2)).2 + p.1 • (F p.2 - (invFun φ (f p.2)).2)) := funext fun p => hGU p.1 p.2
      rw [h1]
      have := hφ.isLocalDiffeomorph.contMDiff.continuous
      have := hQ.comp (continuous_snd (X := ℝ))
      fun_prop
    · refine (f.continuous.continuousAt.comp continuousAt_snd).congr ?_
      have h1 : IsClosed (Subtype.val '' K : Set M.carrier) :=
        (hK.image continuous_subtype_val).isClosed
      filter_upwards [continuousAt_snd.eventually_mem (h1.isOpen_compl.mem_nhds
        (show y ∉ _ from fun ⟨z, _, hz⟩ => h (hz ▸ z.2)))] with p hp
      exact (hGK p.1 p.2 hp).symm
  refine ⟨⟨fun y => G (1, y), by fun_prop⟩, ⟨⟨⟨fun p => G (p.1, p.2), by fun_prop⟩, fun y => ?_,
    fun y => by simp⟩⟩, fun y => ?_, hGK 1⟩
  · by_cases h : y ∈ U
    · refine (hGU 0 ⟨y, h⟩).trans ?_
      rw [zero_smul, add_zero]
      exact invFun_eq (hU y h)
    · exact dif_neg h
  · refine (hGU 1 y).trans ?_
    rw [one_smul, add_sub_cancel]

/-- **The part over a cell is made connected.** -/
theorem exists_isPreconnected_preimage (hφ : IsCellTube N φ) (hk : k ≠ 0) (hl : l ≠ 0)
    (hf : ∀ y, f y ∈ range φ → ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y)
    (hr : ∀ y, f y ∈ φ '' {p | p.2 = 0} →
      Surjective (mfderiv (𝓡∂ 4) (𝓡 l) (fun y => (invFun φ (f y)).2) y))
    {A D : Set M.carrier} (hD : IsPreconnected D)
    (hDf : f ⁻¹' (φ '' (Metric.closedBall 0 1 ×ˢ {0})) ⊆ D) (hDφ : MapsTo f D (range φ))
    (hA : IsPreconnected A) (hAf : f ⁻¹' (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}) ⊆ A)
    (hAφ : MapsTo f A (φ '' {p | p.2 = 0})) (hAD : (A ∩ D).Nonempty) :
    ∃ (g : C(M.carrier, N.carrier)) (K : Set N.carrier), IsCompact K ∧ K ⊆ range φ ∧
      f.Homotopic g ∧ (∀ y, g y ≠ f y → f y ∈ K ∧ g y ∈ K) ∧
      (∀ y, f y ∈ range φ → g y ∈ range φ ∧ (invFun φ (g y)).1 = (invFun φ (f y)).1) ∧
      (∀ y, g y ∈ range φ → ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ g y) ∧
      (∀ y, g y ∈ φ '' {p | p.2 = 0} →
        Surjective (mfderiv (𝓡∂ 4) (𝓡 l) (fun y => (invFun φ (g y)).2) y)) ∧
      IsPreconnected (g ⁻¹' (φ '' {p | p.2 = 0})) := by
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M.carrier
  obtain ⟨b, hbA, hbD⟩ := hAD
  -- the component of the part over the tube
  let U : TopologicalSpace.Opens M.carrier := ⟨connectedComponentIn (f ⁻¹' range φ) b,
    (hφ.isOpen_range.preimage f.continuous).connectedComponentIn⟩
  have : ConnectedSpace U :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 (hDφ hbD))
  have hU : ∀ y ∈ U, f y ∈ range φ := fun y hy => connectedComponentIn_subset (f ⁻¹' range φ) _ hy
  have hDU : D ⊆ U := hD.subset_connectedComponentIn hbD hDφ
  have hAU : A ⊆ U := hA.subset_connectedComponentIn hbA fun y hy => image_subset_range _ _ (hAφ hy)
  have hcov : ∀ y, f y ∈ φ '' {p | p.2 = 0} →
      y ∈ A ∨ f y ∈ φ '' (Metric.closedBall 0 1 ×ˢ {0}) := by
    rintro y ⟨p, hp, he⟩
    rcases le_total 1 ‖p.1‖ with h | h
    · exact .inl (hAf ⟨p, ⟨h, hp⟩, he⟩)
    · exact .inr ⟨p, ⟨mem_closedBall_zero_iff.2 h, hp⟩, he⟩
  have hfU : f ⁻¹' (φ '' {p | p.2 = 0}) ⊆ U := fun y hy =>
    (hcov y hy).elim (fun h => hAU h) fun h => hDU (hDf h)
  have hfs : ∀ y ∈ U, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y := fun y hy => hf y (hU y hy)
  have hF₀ := hφ.isRegularZeroSet hU hfs hr
  have hZ := hφ.mem_zeroSet_iff hU
  have hbZ := (hZ ⟨b, hAU hbA⟩).2 (hAφ hbA)
  -- the component that contains the part over the outer part of the cell
  obtain ⟨G, hG, hbG⟩ := exists_isOpen_component hF₀ ⟨b, hAU hbA⟩
  have hAG : ∀ y (hy : y ∈ A), ⟨y, hAU hy⟩ ∈ G := fun y hy => by
    have h1 : IsPreconnected (Subtype.val ⁻¹' A : Set U) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      convert hA using 1
      exact Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz) fun z hz => ⟨⟨z, hAU hz⟩, hz, rfl⟩
    exact (hbG.subset (h1.subset_connectedComponentIn (x := ⟨b, hAU hbA⟩) hbA
      (fun z hz => (hZ z).2 (hAφ hz)) (show (⟨y, hAU hy⟩ : U) ∈ _ from hy))).2
  have hcpt : IsCompact {y : U | f y ∈ φ '' (Metric.closedBall 0 1 ×ˢ {0})} := by
    have h1 : IsCompact (f ⁻¹' (φ '' (Metric.closedBall 0 1 ×ˢ {0}))) :=
      ((((isCompact_closedBall _ _).prod isCompact_singleton).image
        hφ.isLocalDiffeomorph.contMDiff.continuous).isClosed.preimage f.continuous).isCompact
    rw [Subtype.isCompact_iff]
    convert h1 using 1
    exact Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact hy) fun y hy =>
      ⟨⟨y, hDU (hDf hy)⟩, hy, rfl⟩
  obtain ⟨F, K, hF, hFc, hK, hFK⟩ := Manifold.exists_isConnected_zeroSet (by simp) hk hl hF₀ (by
      rw [connectedComponentIn_eq_image hbZ]
      exact hF₀.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent)
    (connectedComponentIn_subset _ _) (isConnected_connectedComponentIn_iff.2 hbZ) (by
      rw [hbG, sdiff_self_inter]
      exact hcpt.of_isClosed_subset (hF₀.isClosed.sdiff hG) fun y hy =>
        ((hcov y ((hZ y).1 hy.1)).resolve_left fun h => hy.2 (hAG y h)))
  -- the new map
  let F' : U → EuclideanSpace ℝ (Fin l) := fun y => WithLp.toLp 2 fun i => F i y
  have hFs : ContMDiff (𝓡∂ 4) (𝓡 l) ∞ F' :=
    (PiLp.contDiff_toLp (p := 2)).contMDiff.comp (contMDiff_pi_space.2 hF.contMDiff)
  obtain ⟨g, hfg, hgU, hgK⟩ := hφ.exists_change_normal hU hK hFs.continuous
    fun y hy => PiLp.ext fun i => hFK y hy i
  have hKc : IsClosed (Subtype.val '' K : Set M.carrier) :=
    (hK.image continuous_subtype_val).isClosed
  have hKU : ∀ y ∉ U, y ∉ Subtype.val '' K := fun y hy ⟨z, _, hz⟩ => hy (hz ▸ z.2)
  have hQ : ∀ y : U, invFun φ (g y) = ((invFun φ (f y)).1, F' y) := fun y => by
    rw [hgU, leftInverse_invFun hφ.injective]
  have hgφ : ∀ y, g y ∈ φ '' {p | p.2 = 0} ↔ ∃ h : y ∈ U, ⟨y, h⟩ ∈ zeroSet F := fun y => by
    constructor
    · intro hy
      have hyU : y ∈ U := by_contra fun h => h (hfU (show f y ∈ _ from hgK y (hKU y h) ▸ hy))
      obtain ⟨p, hp, he⟩ := hy
      have h1 := hQ ⟨y, hyU⟩
      rw [← he, leftInverse_invFun hφ.injective p] at h1
      have h2 : F' ⟨y, hyU⟩ = 0 := (congrArg Prod.snd h1).symm.trans hp
      exact ⟨hyU, fun i => congrArg (fun v : EuclideanSpace ℝ (Fin l) => v i) h2⟩
    · exact fun ⟨h, hy⟩ => ⟨_, show F' ⟨y, h⟩ = 0 from PiLp.ext fun i => hy i, (hgU ⟨y, h⟩).symm⟩
  have hgs : ∀ y, g y ∈ range φ → ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ g y := fun y hy => by
    by_cases hyU : y ∈ U
    · refine (contMDiffAt_subtype_iff (x := (⟨y, hyU⟩ : U))).1 ?_
      rw [show (fun y : U => g y) = _ from funext hgU]
      have h1 := hφ.contMDiffAt_invFun_comp (hfs y hyU) (hU y hyU)
      exact (hφ.isLocalDiffeomorph.contMDiff _).comp (⟨y, hyU⟩ : U) (((contMDiffAt_fst.comp y
        h1).comp (⟨y, hyU⟩ : U) contMDiff_subtype_val.contMDiffAt).prodMk (hFs _))
    · exact (hf y (hgK y (hKU y hyU) ▸ hy)).congr_of_eventuallyEq
        (eventually_of_mem (hKc.isOpen_compl.mem_nhds (hKU y hyU)) hgK)
  refine ⟨g, f '' (Subtype.val '' K) ∪ g '' (Subtype.val '' K),
    (hKc.isCompact.image f.continuous).union (hKc.isCompact.image g.continuous), union_subset ?_ ?_,
    hfg, fun y hy => ?_, fun y hy => ?_, hgs, fun y hy (w : EuclideanSpace ℝ (Fin l)) => ?_, ?_⟩
  · rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
    exact hU y y.2
  · rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
    exact ⟨_, (hgU y).symm⟩
  · have h1 : y ∈ Subtype.val '' K := by_contra fun h => hy (hgK y h)
    exact ⟨.inl ⟨y, h1, rfl⟩, .inr ⟨y, h1, rfl⟩⟩
  · by_cases hyU : y ∈ U
    · exact ⟨⟨_, (hgU ⟨y, hyU⟩).symm⟩, (Prod.ext_iff.1 (hQ ⟨y, hyU⟩)).1⟩
    · rw [hgK y (hKU y hyU)]
      exact ⟨hy, rfl⟩
  · obtain ⟨hyU, hy0⟩ := (hgφ y).1 hy
    have hyφ := image_subset_range _ _ hy
    have h1 : ContMDiffAt (𝓡∂ 4) (𝓡 l) ∞ (fun y => (invFun φ (g y)).2) y :=
      contMDiffAt_snd.comp y (hφ.contMDiffAt_invFun_comp (hgs y hyφ) hyφ)
    obtain ⟨v, hv⟩ := hF.surjective ⟨y, hyU⟩ hy0 fun i => w i
    refine ⟨v, PiLp.ext fun i => ?_⟩
    refine ((contMDiffAt_opens_apply (y := ⟨y, hyU⟩) h1 i).2 v).symm.trans (Eq.trans ?_ (hv i))
    rw [show (fun y : U => (invFun φ (g y)).2 i) = F i from funext fun y => by rw [hQ]]
    rfl
  · convert hFc.isPreconnected.image _ continuous_subtype_val.continuousOn using 1
    ext y
    exact (hgφ y).trans ⟨fun ⟨h, hy⟩ => ⟨_, hy, rfl⟩, fun ⟨z, hz, he⟩ => he ▸ ⟨z.2, hz⟩⟩

end Cell

/-- **A map is made standard over an arc.** -/
theorem exists_standard_arc {φ : CellModel 1 3 → N.carrier} (hφ : IsCellTube N φ)
    (hf : ∀ y, f y ∈ range φ → ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y)
    (hs : IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}))
    (hr : ∀ y, f y ∈ φ '' {p | p.2 = 0} →
      Surjective (mfderiv (𝓡∂ 4) (𝓡 3) (fun y => (invFun φ (f y)).2) y))
    {D : Set M.carrier} (hD : IsPreconnected D)
    (hDf : f ⁻¹' (φ '' (Metric.closedBall 0 1 ×ˢ {0})) ⊆ D) (hDφ : MapsTo f D (range φ)) :
    ∃ (g : C(M.carrier, N.carrier)) (K : Set N.carrier), IsCompact K ∧ K ⊆ range φ ∧
      f.Homotopic g ∧ (∀ y, g y ≠ f y → f y ∈ K ∧ g y ∈ K) ∧
      IsStandardOver g (φ '' {p | p.2 = 0}) := by
  -- the component that reaches one end reaches both
  obtain ⟨b, hb⟩ := hs.subset_range
    ⟨(EuclideanSpace.single 0 (1 : ℝ), 0), ⟨by simp, rfl⟩, rfl⟩
  have hbφ : b ∈ f ⁻¹' (φ '' {p | p.2 = 0}) := ⟨_, rfl, hb.symm⟩
  let U : TopologicalSpace.Opens M.carrier :=
    ⟨f ⁻¹' range φ, hφ.isOpen_range.preimage f.continuous⟩
  have hfU : f ⁻¹' (φ '' {p | p.2 = 0}) ⊆ U := fun y hy => image_subset_range _ _ hy
  have hZ := hφ.mem_zeroSet_iff (U := U) fun y hy => hy
  have hbZ := (hZ ⟨b, hfU hbφ⟩).2 hbφ
  obtain ⟨σ, -, -, -, hσ, R, hR⟩ := (hφ.isRegularZeroSet (U := U) (fun y hy => hy) hf hr).exists_arc
    (M.orientation.restrictOpens U) (hφ.hasRegularEnds (fun y hy => hy) hf hfU hs) one_pos hbZ (by
      rw [hb, leftInverse_invFun hφ.injective, PiLp.single_eq_same, abs_one])
  set C := connectedComponentIn (f ⁻¹' (φ '' {p | p.2 = 0})) b
  have hσC : ∀ t, (σ t : M.carrier) ∈ C := fun t => by
    refine (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
      |>.subset_connectedComponentIn ⟨_, mem_connectedComponentIn hbZ, rfl⟩ ?_
        ⟨_, hσ ▸ mem_range_self t, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hZ y).1 (connectedComponentIn_subset _ _ hy)
  have hray : ∀ ε : ℝ, |ε| = 1 → f ⁻¹' (φ '' {p | 1 ≤ ε * p.1 0 ∧ p.2 = 0}) ⊆ C := fun ε hε => by
    have h0 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
    have h1 : IsPreconnected (f ⁻¹' (φ '' {p | 1 ≤ ε * p.1 0 ∧ p.2 = 0})) := by
      refine (hs.mono (image_mono fun p hp => ⟨?_, hp.2⟩)).isPreconnected_preimage
        ((Convex.isPreconnected ?_).image _
          hφ.isLocalDiffeomorph.contMDiff.continuous.continuousOn)
      · have h2 := hp.1.trans (le_abs_self _)
        rwa [abs_mul, hε, one_mul, ← norm_eq_abs_apply] at h2
      · intro p hp q hq a b ha hb hab
        refine ⟨?_, ?_⟩
        · show 1 ≤ ε * (a * p.1 0 + b * q.1 0)
          nlinarith [mul_le_mul_of_nonneg_left hp.1 ha, mul_le_mul_of_nonneg_left hq.1 hb]
        · show a • p.2 + b • q.2 = 0
          rw [hp.2, hq.2, smul_zero, smul_zero, add_zero]
    have h2 := hR (ε * max R 1) (by
      rw [abs_mul, hε, one_mul]
      exact (le_max_left _ _).trans (le_abs_self _))
    have h3 := hσC (ε * max R 1)
    rw [show C = _ from connectedComponentIn_eq h3]
    refine h1.subset_connectedComponentIn ?_ (preimage_mono (image_mono fun p hp => hp.2))
    obtain ⟨p, hp, he⟩ := connectedComponentIn_subset _ _ h3
    refine ⟨p, ⟨?_, hp⟩, he⟩
    rw [← he, leftInverse_invFun hφ.injective p] at h2
    rw [h2, ← mul_assoc, h0, one_mul]
    exact le_max_right _ _
  have hout : f ⁻¹' (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}) ⊆ C := by
    rintro y ⟨p, hp, he⟩
    rcases le_abs.1 (hp.1.trans_eq (norm_eq_abs_apply _)) with h | h
    · exact hray 1 abs_one ⟨p, ⟨by rwa [one_mul], hp.2⟩, he⟩
    · exact hray (-1) (by simp) ⟨p, ⟨by rwa [neg_one_mul], hp.2⟩, he⟩
  obtain ⟨g, K, hK, hKφ, hfg, hgK, -, hgs, hgr, hgc⟩ := hφ.exists_isPreconnected_preimage
    one_ne_zero (by simp) hf hr hD hDf hDφ isPreconnected_connectedComponentIn hout
    (fun y hy => connectedComponentIn_subset (f ⁻¹' (φ '' {p | p.2 = 0})) _ hy)
    ⟨b, mem_connectedComponentIn hbφ, hDf ⟨_, ⟨by simp, mem_singleton _⟩, hb.symm⟩⟩
  -- the new map is standard further out
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hφ.continuousOn_invFun.mono hKφ).fst.norm
  have hs' : IsStandardOver g (φ '' {p | max 1 (B + 1) ≤ ‖p.1‖ ∧ p.2 = 0}) := by
    refine (isMoveOver_of_homotopic (A := ⟨M, f⟩) hfg hgK).isStandardOver hK.isClosed
      (disjoint_left.2 ?_) (hs.mono (image_mono fun p hp => ⟨(le_max_left _ _).trans hp.1, hp.2⟩))
    rintro _ ⟨p, hp, rfl⟩ hpK
    have h1 := hB ⟨_, hpK, rfl⟩
    simp only [leftInverse_invFun hφ.injective p] at h1
    linarith [(le_max_right _ _).trans hp.1]
  obtain ⟨τ, hτ⟩ := exists_isDiscFibre_arc hφ hs' (fun y hy => ⟨eventually_of_mem
    ((hφ.isOpen_range.preimage g.continuous).mem_nhds (image_subset_range _ _ hy)) hgs,
      hgr y hy⟩) hgc
  obtain ⟨g', K', hK', hKφ', hfg', hgK', hgs'⟩ := hτ.exists_standard hφ one_pos hs'
  refine ⟨g', K ∪ K', hK.union hK', union_subset hKφ hKφ', hfg.trans hfg', fun y hy => ?_, hgs'⟩
  by_cases h1 : g y = f y
  · exact h1 ▸ (hgK' y (h1.symm ▸ hy)).imp .inr .inr
  · refine ⟨.inl (hgK y h1).1, ?_⟩
    by_cases h2 : g' y = g y
    · exact .inl (h2.symm ▸ (hgK y h1).2)
    · exact .inr (hgK' y h2).2

end IsCellTube

end HandleCalculus.Gompf
