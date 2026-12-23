/-
A level of a bordism below which the handles keep the second homology over a field.
-/
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.NoExtremum
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.Handles.BandSelection
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.AdaptedCut
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.MorseSurfaceBottom
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.MorseTwoLevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Assembly
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.LowBand
import Canon.Lemmas.SingularCohomology.InterConnected
import Canon.Lemmas.Topology.SublevelConnected
import Mathlib

/-!
# The cut between the two kinds of handles, over a field

A connected four-dimensional bordism between connected ends, without classes of degree one over a
field `K` and from an end without those of degree two, is cut along a connected level into a bordism
of one- and two-handles and one of two- and three-handles so that the first has no classes of degree
one and the same ones of degree two as the whole.  Over the rational numbers this is
`FloerAnalysis.exists_handle_cut`; modulo two the level is closer to the ends.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_handle_cut_of_field`: the cut.
-/

open scoped Manifold ContDiff Topology
open Set Function Canon
open AlgebraicTopology
open FurtherProofs.DInvariant

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

open FloerAnalysis

variable (K : Type) [Field K]

/-- A space without classes of a degree over a field has no homology in that degree. -/
theorem subsingleton_homology {A : Type} [TopologicalSpace A] (n : ℕ)
    [Subsingleton (singularCohomologyB K A K n)] :
    Subsingleton ((singularChainComplexB K A).homology n) :=
  subsingleton_of_forall_eq 0 fun z => (Module.forall_dual_apply_eq_zero_iff K z).1 fun φ => by
    obtain ⟨a, ha⟩ := singularCohomologyB.kronecker_surjective_of_field K A K n φ
    have h0 : φ = 0 := by rw [← ha, Subsingleton.elim a 0]; exact map_zero _
    rw [h0]; rfl

/-- An inclusion bijective in homology is bijective in cohomology. -/
private theorem bijective_map_of_inclusion {X : Type} [TopologicalSpace X] {A B : Set X}
    (h : B ⊆ A) {n : ℕ} (hb : Bijective (inclusionHomologyMap K A B h n).hom) (i : C(↥B, ↥A))
    (hi : ∀ x, (i x : X) = x) : Bijective (singularCohomologyB.map K K n i) := by
  have hmap : ∀ (a : singularCohomologyB K ↥A K n) (x : (singularChainComplexB K B).homology n),
      singularCohomologyB.kronecker K ↥B K n (singularCohomologyB.map K K n i a) x =
        singularCohomologyB.kronecker K ↥A K n a ((inclusionHomologyMap K A B h n).hom x) :=
    fun a x => by
    obtain rfl : i = restrictPair (ContinuousMap.id X) (fun _ hx => h hx :
        MapsTo (ContinuousMap.id X) B A) := ContinuousMap.ext fun x => Subtype.ext (hi x)
    exact singularCohomologyB.kronecker_map (R := K) (A := K) _ a x
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun b => ?_⟩
  · refine singularCohomologyB.kronecker_injective_of_field K ↥A K n (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := hb.2 y
    refine (hmap a x).symm.trans ?_
    rw [ha, map_zero, map_zero]
    rfl
  · let e := LinearEquiv.ofBijective _ hb
    obtain ⟨a, ha⟩ := singularCohomologyB.kronecker_surjective_of_field K ↥A K n
      ((singularCohomologyB.kronecker K ↥B K n b).comp e.symm.toLinearMap)
    refine ⟨a, singularCohomologyB.kronecker_injective_of_field K ↥B K n
      (LinearMap.ext fun x => ?_)⟩
    refine (hmap a x).trans ?_
    rw [ha]
    exact congrArg _ (e.symm_apply_apply x)

/-- A point of positive index is no local minimum. -/
private theorem not_isLocalMin_of_hasMorseIndex {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] {g : X → ℝ} {p : X} {i : ℕ}
    (hi : HasMorseIndex n g p i) (h1 : 1 ≤ i) : ¬ IsLocalMin g p := by
  obtain ⟨hin, χ, -, hp, hp0, hχ⟩ := hi
  intro hmin
  let l : Fin n := ⟨0, h1.trans hin⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => EuclideanSpace.single l t
  have hγ : Continuous γ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    by_cases hk : k = l
    · subst hk; simpa using continuous_id'
    · simpa [Pi.single_eq_of_ne hk] using continuous_const
  have hγ0 : γ 0 = 0 := by simp [γ]
  have ht : γ 0 ∈ χ.target := hγ0 ▸ hp0 ▸ χ.map_source hp
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ χ.target ∧ g p ≤ g (χ.symm (γ t)) := by
    refine (hγ.continuousAt.eventually_mem (χ.open_target.mem_nhds ht)).and ?_
    have hc : ContinuousAt (fun t => χ.symm (γ t)) 0 :=
      (χ.continuousAt_symm ht).comp hγ.continuousAt
    refine hc.eventually (p := fun y => g p ≤ g y) ?_
    show ∀ᶠ y in 𝓝 (χ.symm (γ 0)), g p ≤ g y
    rw [hγ0, ← hp0, χ.left_inv hp]
    exact hmin
  obtain ⟨t, ⟨htt, hle⟩, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (γ t ∈ χ.target ∧ g p ≤ g (χ.symm (γ t))) ∧ t ≠ 0).exists
  rw [hχ _ (χ.map_target htt), χ.right_inv htt, Finset.sum_eq_single l
    (fun k _ hk => by simp [γ, hk]) (fun h => absurd (Finset.mem_univ l) h)] at hle
  simp only [γ, PiLp.single_apply, if_pos, morseSign, show (l : ℕ) < i from h1] at hle
  nlinarith [sq_pos_of_ne_zero ht0]

variable {S Y : BordismB.ClosedOrientedManifold 3}

/-- **The cut between the two kinds of handles.** -/
theorem exists_handle_cut_of_field (V : BordismB S Y) [ConnectedSpace V.carrier]
    [ConnectedSpace S.carrier] [ConnectedSpace Y.carrier]
    (hS : Subsingleton (singularCohomologyB K S.carrier K 2))
    (hV : Subsingleton (singularCohomologyB K V.carrier K 1)) {P : Set V.carrier} (hP : P.Finite) :
    ∃ (N₀ : BordismB.ClosedOrientedManifold 3) (W₁ : BordismB S N₀) (W₂ : BordismB N₀ Y)
      (k₁ : W₁.carrier → V.carrier) (k₂ : W₂.carrier → V.carrier)
      (hG : BordismB.IsGluing W₁ W₂ V k₁ k₂), ConnectedSpace N₀.carrier ∧
      HasHandlesIn W₁ {1, 2} ∧ HasHandlesIn W₂ {2, 3} ∧ (∀ y, k₁ (W₁.outEnd y) ∉ P) ∧
      Subsingleton (singularCohomologyB K W₁.carrier K 1) ∧
      Bijective (singularCohomologyB.map K K 2 ⟨k₁, hG.continuous_left⟩) := by
  classical
  obtain ⟨f, δ, hfa, hh, hreg⟩ := BordismB.exists_isCollaredHeight V
  have hfs := hfa.isMorse.1
  have hfc : Continuous f := hfs.continuous
  obtain ⟨X, _, _, _, _, _, j, g₃, O, hB⟩ := hh.exists_isBandCopy hfs hfa.isMorse.2 hreg
  have hδ := hh.pos
  have hδ8 := hh.le_eighth
  obtain ⟨b, hb, hbδ, hbB⟩ : ∃ b, 0 < b ∧ b < δ ∧ δ / 2 = b :=
    ⟨_, half_pos hδ, half_lt_self hδ, rfl⟩
  rw [hbB] at hB
  have hO : ∀ {w}, f w ∈ Ioo b (1 - b) → j w ∈ O := fun {w} hw => hB.eq_image ▸ ⟨w, hw, rfl⟩
  have hnO : ∀ {w}, f w ∉ Ioo b (1 - b) → j w ∉ O := fun {w} hw h => by
    obtain ⟨v, hv, e⟩ := hB.eq_image.subset h
    exact hw (hB.injective e ▸ hv)
  have hint : ∀ {w}, f w ∈ Ioo b (1 - b) → (𝓡∂ (3 + 1)).IsInteriorPoint w := fun hw =>
    hh.isInteriorPoint ⟨hb.trans hw.1, by linarith [hw.2]⟩
  have hinj₃ : InjOn g₃ ({z | IsCriticalPoint (𝓡 (3 + 1)) g₃ z} ∩ O) := by
    rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ e
    obtain ⟨u, huw, rfl⟩ := hB.eq_image.subset hu'
    obtain ⟨v, hvw, rfl⟩ := hB.eq_image.subset hv'
    have hu₁ := (hB.isCriticalPoint_iff u huw).1 hu
    have hv₁ := (hB.isCriticalPoint_iff v hvw).1 hv
    rw [hB.apply_eq u hu₁, hB.apply_eq v hv₁] at e
    rw [hfa.injOn_criticalPoints hu₁ hv₁ e]
  obtain ⟨g₄, hg₄, hband₄, hg₄out, hg₄cr, hg₄idx⟩ :=
    hB.isBand.exists_no_extremum (by norm_num) hB.isMorse hinj₃ hB.exists_index
  have hjc : Topology.IsClosedEmbedding j := hB.continuous.isClosedEmbedding hB.injective
  -- just above the lower level there is no second homology
  obtain ⟨s₀, hbs₀, hs₀, ⟨e₀⟩⟩ := exists_homotopyEquiv_low hB hh hfc hb hbδ hg₄.1.continuous hband₄
    hg₄out (c := (b + δ) / 2) (by linarith)
  have hH2 : Subsingleton ((singularChainComplexB K {x | x ∈ O ∧ g₄ x < s₀}).homology 2) := by
    have : Subsingleton (singularCohomologyB K ↥{x | x ∈ O ∧ g₄ x < s₀} K 2) :=
      (singularCohomologyB.equivOfHomotopyEquiv K K 2 e₀).symm.toEquiv.subsingleton
    exact subsingleton_homology K 2
  -- the band has no first homology
  have hjO : O = j '' {w | f w ∈ Ioo b (1 - b)} := hB.eq_image
  let eO : ↥{w | f w ∈ Ioo b (1 - b)} ≃ₜ ↥O :=
    (hjc.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hjO.symm)
  let rV : C(↥{w | f w ∈ Ioo b (1 - b)}, V.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hrV := fun k => hh.bijective_map_band hfc hb hbδ K k rV fun _ => rfl
  have hH1 : Subsingleton ((singularChainComplexB K O).homology 1) := by
    have : Subsingleton (singularCohomologyB K ↥{w | f w ∈ Ioo b (1 - b)} K 1) :=
      (hrV 1).2.subsingleton
    have : Subsingleton (singularCohomologyB K ↥O K 1) :=
      (singularCohomologyB.equivOfHomotopyEquiv K K 1 eO.toHomotopyEquiv).toEquiv.subsingleton
    exact subsingleton_homology K 1
  have hidx₄ : ∀ p, IsCriticalPoint (𝓡 (3 + 1)) g₄ p → ∃ i, HasMorseIndex (3 + 1) g₄ p i :=
    fun p hp => let ⟨i, hi⟩ := hB.exists_index p (hg₄cr p hp).1
      ⟨i, (HandleCalculus.Cerf.hasMorseIndex_congr (hg₄cr p hp).2).2 hi⟩
  obtain ⟨g, l, u, hg, hband, hgout, hginj, hbl, hlu, hu, hall⟩ :=
    exists_selected_level hband₄ hg₄ K (by norm_num) hidx₄
      (fun u hu v hv e => hinj₃ ⟨(hg₄cr _ hu.1).1, hu.2⟩ ⟨(hg₄cr _ hv.1).1, hv.2⟩ (by
        rwa [← (hg₄cr _ hu.1).2.eq_of_nhds, ← (hg₄cr _ hv.1).2.eq_of_nhds]))
      (fun p hp i hpc hi => by
        obtain ⟨i', hi', h1, h3⟩ := hg₄idx p hp hpc
        obtain rfl := hi.unique hi'
        exact ⟨h1, h3⟩) hbs₀
      (fun q hq hqc => lt_of_not_ge fun hle => by
        obtain ⟨w, hw, rfl⟩ := hB.eq_image.subset hq
        have hcw := (hB.isCriticalPoint_iff w hw).1 (hg₄cr _ hqc).1
        have hfw : g₄ (j w) = f w := (hg₄cr _ hqc).2.eq_of_nhds.trans (hB.apply_eq w hcw)
        linarith [(hh.mem_Icc w fun h => hreg w h hcw).1]) hH2 hH1
  obtain ⟨F, hFh, hFin, hFout, hFiff, hFcr⟩ := hB.exists_adapted hh hfs hb hbδ hg hband
    (fun z hz => (hgout z hz).trans (hg₄out z hz)) hginj
  have hFc : Continuous F.toFun := F.contMDiff_toFun.continuous
  -- a level off the punctures
  obtain ⟨c, hclu, hcP⟩ := ((Ioo_infinite hlu).sdiff (hP.image F.toFun)).nonempty
  obtain ⟨hidx, hA1, hA2⟩ := hall c hclu
  have hbc : b < c := hbl.trans hclu.1
  have hcb : c < 1 - b := hclu.2.trans hu
  have hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) F.toFun x → ∃ i,
      Manifold.morseIndexB (𝓡∂ (3 + 1)) F.toFun x = i ∧
      (F.toFun x < c ∧ (i = 1 ∨ i = 2) ∨ c < F.toFun x ∧ (i = 2 ∨ i = 3)) := fun x hx => by
    obtain ⟨hxb, hxg, hxi⟩ := hFcr x hx
    obtain ⟨i, hi, hor⟩ := hidx _ (hO hxb) hxg
    refine ⟨i, hxi i hi, ?_⟩
    rw [(hFin x hxb).eq_of_nhds]
    exact hor
  obtain ⟨L, W₁, W₂, k₁, k₂, F₁, F₂, hG, hr₁, hr₂, hF₁, hi₁, hF₂, hi₂⟩ :=
    F.exists_isGluing_of_regular (hb.trans hbc) (show c < 1 by linarith) fun x hxc hx => by
      obtain ⟨i, -, h⟩ := hcrit x hx
      rw [hxc] at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact lt_irrefl _ h
  have hseam : ∀ y, F.toFun (k₁ (W₁.outEnd y)) = c := fun y =>
    le_antisymm (hr₁.subset ⟨_, rfl⟩)
      (hr₂.subset ⟨_, (DFunLike.congr_fun hG.comp_outEnd_eq_comp_inEnd y).symm⟩)
  -- the interior of the first piece
  have hintW : k₁ '' (𝓡∂ (3 + 1)).interior W₁.carrier = {x | F.toFun x ∈ Ioo 0 c} := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hout' : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun h =>
        ((𝓡∂ (3 + 1)).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw (W₁.boundary_eq.ge (Or.inr h))
      have hi : (𝓡∂ (3 + 1)).IsInteriorPoint (k₁ w) :=
        ((hG.isLocalDiffeomorphAt_left w hout').isInteriorPoint_iff (by simp)).1 hw
      refine ⟨(hFh.interior_eq.subset hi).1, (hr₁.subset ⟨w, rfl⟩).lt_of_ne fun e => ?_⟩
      obtain ⟨v, hv⟩ := hr₂.ge (show c ≤ F.toFun (k₁ w) from e.ge)
      obtain ⟨y, rfl, -⟩ := (hG.eq_iff _ _).1 hv.symm
      exact hout' ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    · intro hx
      obtain ⟨w, rfl⟩ := hr₁.ge hx.2.le
      refine ⟨w, ((𝓡∂ (3 + 1)).isInteriorPoint_iff_not_isBoundaryPoint w).2 fun hw => ?_, rfl⟩
      by_cases hout' : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨p, hp, rfl⟩ := hout'
        have e : W₁.outCollar p = W₁.outEnd p.2 := congrArg (fun t => W₁.outCollar (t, p.2))
          (Manifold.halfLine_ext (hp.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm))
        exact lt_irrefl c (lt_of_eq_of_lt (hseam p.2).symm (e ▸ hx.2))
      · have hb' : k₁ w ∈ (𝓡∂ (3 + 1)).boundary V.carrier :=
          (hG.left_mem_boundary_iff w).2 ⟨hw, hout'⟩
        exact ((𝓡∂ (3 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hFh.isInteriorPoint ⟨hx.1, by linarith [hx.2]⟩) hb'
  -- just above the lower level the new function is the height
  obtain ⟨s₁, hbs₁, hs₁δc, hs₁⟩ := exists_eq_low hB hfc hg.1.continuous hband
    (fun z hz => (hgout z hz).trans (hg₄out z hz)) (lt_min hbδ hbc)
  obtain ⟨hs₁δ, hs₁c⟩ := le_min_iff.1 hs₁δc
  have hFf : ∀ x, F.toFun x < s₁ ∨ f x < s₁ → F.toFun x = f x := fun x hx => by
    by_cases hxb : f x ∈ Ioo b (1 - b)
    · rw [(hFin x hxb).eq_of_nhds] at hx ⊢
      exact hs₁ x hxb hx
    · exact hFout x hxb
  let jc : C(W₁.carrier, V.carrier) := ⟨k₁, hG.continuous_left⟩
  have hsub : ∀ x : ↥{x | F.toFun x ∈ Ioo b c}, x.1 ∈ range jc := fun x => hr₁.ge x.2.2.le
  have hk₁e : Topology.IsEmbedding jc := hG.isEmbedding_left
  let rW : C(↥{x | F.toFun x ∈ Ioo b c}, W₁.carrier) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(_, V.carrier)).liftOfEmbedding hk₁e hsub
  have hrWk : ∀ x, jc (rW x) = x.1 := fun x => ContinuousMap.apply_liftOfEmbedding hk₁e _ _ x
  have hrW : ∀ k, Bijective (singularCohomologyB.map K K k rW) := fun k =>
    BordismB.bijective_map_below K k hFc hb hbs₁
      (fun p hp => by
        have hpf : f (V.inCollar p) = p.1.1 0 := hh.inCollar p (hp.trans_le hs₁δ)
        rw [hFf _ (Or.inr (hpf.symm ▸ hp)), hpf])
      (fun x hx => by
        have e := hFf x (Or.inl hx)
        rw [e] at hx ⊢
        exact hh.exists_inCollar (hx.trans_le hs₁δ))
      hs₁c jc hG.injective_left hintW rW hrWk
  -- that part in the double
  have hband' : ∀ x, F.toFun x ∈ Ioo b c → f x ∈ Ioo b (1 - b) := fun x hx =>
    (hFiff x).1 ⟨hx.1, hx.2.trans hcb⟩
  have hAimage : {x | x ∈ O ∧ g x < c} = j '' {x | F.toFun x ∈ Ioo b c} := by
    ext x
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨w, hw, rfl⟩ := hB.eq_image.subset hx
      refine ⟨w, ⟨((hFiff w).2 hw).1, ?_⟩, rfl⟩
      rw [(hFin w hw).eq_of_nhds]; exact hlt
    · rintro ⟨w, hw, rfl⟩
      refine ⟨hO (hband' w hw), ?_⟩
      have := hw.2
      rwa [(hFin w (hband' w hw)).eq_of_nhds] at this
  let eA : ↥{x | F.toFun x ∈ Ioo b c} ≃ₜ ↥{x | x ∈ O ∧ g x < c} :=
    (hjc.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hAimage.symm)
  let iA : C(↥{x | x ∈ O ∧ g x < c}, ↥O) := ⟨Set.inclusion (fun _ hx => hx.1),
    continuous_inclusion _⟩
  let i : C(↥{x | F.toFun x ∈ Ioo b c}, ↥{w | f w ∈ Ioo b (1 - b)}) :=
    ⟨Set.inclusion hband', continuous_inclusion _⟩
  have hmapA : ∀ k, Bijective (singularCohomologyB.map K K k eA.toHomotopyEquiv.toFun) := fun k =>
    singularCohomologyB.bijective_map_of_homotopyEquiv _ _ rfl k
  have hWb : Bijective (singularCohomologyB.map K K 2 jc) := by
    refine (Bijective.of_comp_iff' (hrW 2) _).1 ?_
    rw [← LinearMap.coe_comp, ← singularCohomologyB.map_comp,
      show jc.comp rW = rV.comp i from ContinuousMap.ext hrWk, singularCohomologyB.map_comp,
      LinearMap.coe_comp]
    refine Bijective.comp ?_ (hrV 2)
    have e : i = (eO.symm : C(↥O, _)).comp (iA.comp eA.toHomotopyEquiv.toFun) :=
      ContinuousMap.ext fun x => by
        refine eO.injective ?_
        refine Eq.trans ?_ (eO.apply_symm_apply _).symm
        exact Subtype.ext rfl
    rw [e, singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.coe_comp,
      LinearMap.coe_comp]
    exact ((hmapA 2).comp (bijective_map_of_inclusion K _ hA2 iA fun _ => rfl)).comp
      (singularCohomologyB.bijective_map_of_homotopyEquiv eO.symm.toHomotopyEquiv _ rfl 2)
  have hW1 : Subsingleton (singularCohomologyB K W₁.carrier K 1) := by
    have h0 : Subsingleton (singularCohomologyB K ↥{x | x ∈ O ∧ g x < c} K 1) :=
      subsingleton_of_forall_eq 0 fun a =>
        singularCohomologyB.kronecker_injective_of_field K _ K 1 <| LinearMap.ext fun z =>
          (congrArg _ (@Subsingleton.elim _ hA1 z 0)).trans
            ((LinearMap.map_zero _).trans (by rw [map_zero]; rfl))
    have h1 : Subsingleton (singularCohomologyB K ↥{x | F.toFun x ∈ Ioo b c} K 1) :=
      (hmapA 1).2.subsingleton
    exact (hrW 1).1.subsingleton
  -- connectedness of the level
  have hmin : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ x, F.toFun x ∈ Ioo (0 : ℝ) 1 →
      ¬ IsLocalMin (fun z => σ * F.toFun z) x := fun σ hσ x hx hmin => by
    have hxi := hFh.isInteriorPoint hx
    have hc := Manifold.isCriticalPoint_of_isLocalMin hxi
      ((contMDiff_const.mul F.contMDiff_toFun).mdifferentiable (by simp) x) hmin
    have hFx : Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) F.toFun x := by
      refine (Manifold.isCriticalPoint_const_smul_iff (c := σ) ?_).1 hc
      rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨hxb, hxg, -⟩ := hFcr x hFx
    obtain ⟨i, hi, hor⟩ := hidx _ (hO hxb) hxg
    have hl := hB.isLocalDiffeomorphAt x (hint hxb)
    have hmin' : IsLocalMin (fun z => σ * g z) (j x) := by
      refine (Manifold.isLocalMin_comp_iff_of_isLocalDiffeomorphAt hl).1 ?_
      exact hmin.congr ((hFin x hxb).fun_comp (σ * ·))
    have hi13 : 1 ≤ i ∧ i ≤ 3 := by rcases hor with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    rcases hσ with rfl | rfl
    · simp only [one_mul] at hmin'
      exact not_isLocalMin_of_hasMorseIndex hi hi13.1 hmin'
    · simp only [neg_one_mul] at hmin'
      exact not_isLocalMin_of_hasMorseIndex hi.neg (by omega) hmin'
  have hinEnd : ∀ x, F.toFun x = 0 ↔ x ∈ range V.inEnd := fun x => by
    rw [show range V.inEnd = V.inCollar '' {p | p.1.1 0 = 0} from V.image_inCollar_zero.symm,
      ← F.preimage_zero]
    rfl
  have houtEnd : ∀ x, F.toFun x = 1 ↔ x ∈ range V.outEnd := fun x => by
    rw [show range V.outEnd = V.outCollar '' {p | p.1.1 0 = 0} from V.image_outCollar_zero.symm,
      ← F.preimage_one]
    rfl
  have hlev : IsPreconnected {x | F.toFun x = c} := by
    have : LocallyPathConnectedSpace {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 0} :=
      (convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap.isLinear
        0).locallyPathConnectedSpace
    have : LocallyPathConnectedSpace (EuclideanHalfSpace 4) :=
      inferInstanceAs (LocallyPathConnectedSpace {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 0})
    have : LocallyPathConnectedSpace V.carrier :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) V.carrier
    refine isPreconnected_level_of_forall_slab hFc (lt_min (hb.trans hbc) (by linarith : 0 < 1 - c))
      fun ε hε hεc => ?_
    have hεc' := lt_min_iff.1 hεc
    have : Subsingleton (singularCohomologyB K V.carrier K (0 + 1)) := hV
    refine isPreconnected_inter_of_subsingleton K (isOpen_lt hFc continuous_const)
      (isOpen_lt continuous_const hFc) (eq_univ_of_forall fun x => ?_) ?_ ?_
    · rcases lt_or_ge (F.toFun x) (c + ε) with h | h
      exacts [Or.inl h, Or.inr (show c - ε < F.toFun x by linarith)]
    · refine (isOpen_lt hFc continuous_const).isConnected_iff_isPathConnected.1
        ⟨⟨_, show F.toFun (V.inEnd (Classical.arbitrary _)) < c + ε by
          rw [(hinEnd _).2 ⟨_, rfl⟩]; linarith⟩, ?_⟩
      refine isPreconnected_lt_of_forall_not_isLocalMin hFc
        (isPreconnected_range V.inEnd.continuous) (range_nonempty _) (fun x hx => ?_)
        (isCompact_range V.inEnd.continuous) fun x hx hxc hm => ?_
      · rw [(hinEnd x).2 hx]; linarith
      · refine hmin 1 (Or.inl rfl) x
          ⟨(F.mem_Icc x).1.lt_of_ne fun e => hx ((hinEnd x).1 e.symm), by linarith⟩ ?_
        simpa only [one_mul] using hm
    · refine (isOpen_lt continuous_const hFc).isConnected_iff_isPathConnected.1
        ⟨⟨_, show c - ε < F.toFun (V.outEnd (Classical.arbitrary _)) by
          rw [(houtEnd _).2 ⟨_, rfl⟩]; linarith⟩, ?_⟩
      have h := isPreconnected_lt_of_forall_not_isLocalMin (F := fun x => -1 * F.toFun x)
        (c := -(c - ε)) (continuous_const.mul hFc)
        (isPreconnected_range V.outEnd.continuous) (range_nonempty _) (fun x hx => by
          rw [(houtEnd x).2 hx]; linarith)
        (isCompact_range V.outEnd.continuous) fun x hx hxc hm =>
          hmin (-1) (Or.inr rfl) x
            ⟨by linarith, (F.mem_Icc x).2.lt_of_ne fun e => hx ((houtEnd x).1 e)⟩ hm
      simpa only [neg_one_mul, neg_lt_neg_iff] using h
  have hlevr : range (k₁ ∘ W₁.outEnd) = {x | F.toFun x = c} := by
    refine subset_antisymm (range_subset_iff.2 hseam) fun x hx => ?_
    obtain ⟨w, rfl⟩ := hr₁.ge (le_of_eq hx : F.toFun x ≤ c)
    obtain ⟨v, hv⟩ := hr₂.ge (le_of_eq hx.symm : c ≤ F.toFun (k₁ w))
    obtain ⟨y, rfl, -⟩ := (hG.eq_iff _ _).1 hv.symm
    exact ⟨y, rfl⟩
  have hseamE : Topology.IsEmbedding (k₁ ∘ W₁.outEnd) :=
    hG.isEmbedding_left.comp W₁.isClosedEmbedding_outCollar_zero.isEmbedding
  have hne : {x | F.toFun x = c}.Nonempty := by
    obtain ⟨x, hx⟩ := intermediate_value_univ (V.inEnd (Classical.arbitrary _))
      (V.outEnd (Classical.arbitrary _)) hFc (show c ∈ Icc (F.toFun _) (F.toFun _) by
        rw [(hinEnd _).2 ⟨_, rfl⟩, (houtEnd _).2 ⟨_, rfl⟩]
        exact ⟨(hb.trans hbc).le, by linarith⟩)
    exact ⟨x, hx⟩
  have hNc : ConnectedSpace L.carrier := by
    have : ConnectedSpace ↥(range (k₁ ∘ W₁.outEnd)) :=
      isConnected_iff_connectedSpace.1 (hlevr ▸ ⟨hne, hlev⟩)
    exact hseamE.toHomeomorph.symm.surjective.connectedSpace hseamE.toHomeomorph.symm.continuous
  refine ⟨L, W₁, W₂, k₁, k₂, hG, hNc, ⟨F₁, fun x hx => ?_⟩, ⟨F₂, fun x hx => ?_⟩,
    fun y hy => hcP ⟨_, hy, hseam y⟩, hW1, hWb⟩
  · obtain ⟨hx', -, hlt⟩ := hF₁.subset hx
    have hix := hi₁ x hx
    obtain ⟨i, hi, h⟩ := hcrit _ hx'
    rw [hix, hi]
    rcases h with ⟨-, h⟩ | ⟨hgt, -⟩
    · exact h
    · exact absurd hlt hgt.not_gt
  · obtain ⟨hx', hgt, -⟩ := hF₂.subset hx
    have hix := hi₂ x hx
    obtain ⟨i, hi, h⟩ := hcrit _ hx'
    rw [hix, hi]
    rcases h with ⟨hlt, -⟩ | ⟨-, h⟩
    · exact absurd hlt hgt.not_gt
    · exact h

end FurtherProofs.InvolutiveCobordism

end
