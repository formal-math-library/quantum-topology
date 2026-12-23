/-
A fork disc in a planar handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkArc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.InnerPart
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarRim
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CutOff
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimArc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimParam
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.StripEnds

/-!
# Fork discs exist

Two edges of a lollipop tree run from a trivalent vertex to univalent ones.  An arc through them
cuts off a disc from the planar surface round the tree: the rest of the tree lies on one side.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsGraphRegion.exists_isForkDisc`: in a surface drawn in the plane.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_isForkDisc`: in a planar handlebody.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Jordan

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
  {h₁ h₂ h₃ : Fin nE × Bool}

variable {ρ : F → ℝ} {e : F → ℂ} {𝒞 : Set (Set ℂ)}

/-- **A fork disc** in a surface drawn in the plane. -/
theorem IsGraphRegion.exists_isForkDisc [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (hρ : IsGraphRegion G ρ) (h : IsPlanarRim ρ e 𝒞) (he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (hsm : ∀ J ∈ 𝒞, ∀ z ∈ J, PlaneCurve.IsCurveAt J z) (hf : IsFork G h₁ h₂ h₃)
    (hr : Topology.IsDeformationRetract G.support)
    (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) :
    ∃ c B, IsForkDisc G h₁ h₂ h₃ ρ c B := by
  have hF : PreconnectedSpace F := ⟨h.isPreconnected ⟨ContinuousMap.id F, fun _ => mem_univ _,
    .refl _⟩⟩
  obtain ⟨A, T, p, q, hA, hAY, hAp, hAq, hA₃, hT, hTY, hTd, hvT, hYT⟩ := hf.exists_crosscut
  set v := G.ends h₃.1 h₃.2 with hv
  set Y := G.disc v ∪ (edgeStrip G h₁.1 ∪ edgeStrip G h₂.1) with hY
  set K := partSupport G {u | (G.halfEdges u).card ≠ 1 ∧ u ≠ v}
    {e | e ≠ h₃.1 ∧ ∀ b, (G.halfEdges (G.ends e b)).card ≠ 1} with hKdef
  have hKr : Topology.IsDeformationRetract K := hf.isDeformationRetract_inner hr hw
  have hKc : IsCompact K := (toFinite _).isCompact_biUnion (fun u _ => isCompact_disc G u) |>.union
    ((toFinite _).isCompact_biUnion fun e _ => isCompact_strip G e)
  -- incidences at the fork
  have hv3 : (G.halfEdges v).card ≠ 1 := by rw [hf.card]; norm_num
  have hve : ∀ e b, G.ends e b = v → (e, b) = h₁ ∨ (e, b) = h₂ ∨ (e, b) = h₃ := fun e b heb => by
    have : (e, b) ∈ G.halfEdges v := Finset.mem_filter.2 ⟨Finset.mem_univ _, heb⟩
    rw [hv, hf.eq] at this
    simpa using this
  have h12 := hf.fst_ne.1
  have h13 := hf.fst_ne.2.1
  have h23 := hf.symm.fst_ne.2.1
  have hl : G.ends h₁.1 h₁.2 = v := hf.ends_left
  have hr' : G.ends h₂.1 h₂.2 = v := hf.ends_right
  have hp₁ : (h₁.1, !h₁.2) ∈ G.pointEnds := Finset.mem_filter.2 ⟨Finset.mem_univ _, hf.left⟩
  have hp₂ : (h₂.1, !h₂.2) ∈ G.pointEnds := Finset.mem_filter.2 ⟨Finset.mem_univ _, hf.right⟩
  have hYe : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 → e ≠ h₃.1 → Disjoint Y (edgeStrip G e) := fun e h1 h2 h3 =>
    disjoint_left.2 fun x hx hxe => by
      rcases hx with hx | hx | hx
      · obtain ⟨b, hb, -⟩ := mem_stripEnd_of_mem_disc hxe hx
        rcases hve e b hb with h' | h' | h'
        exacts [h1 (congrArg Prod.fst h'), h2 (congrArg Prod.fst h'), h3 (congrArg Prod.fst h')]
      · exact h1 (eq_of_mem_edgeStrip hxe hx)
      · exact h2 (eq_of_mem_edgeStrip hxe hx)
  have hYu : ∀ u, (G.halfEdges u).card ≠ 1 → u ≠ v → Disjoint Y (G.disc u) := fun u hu huv =>
    disjoint_left.2 fun x hx hxu => by
      have key : ∀ {h : Fin nE × Bool}, G.ends h.1 h.2 = v →
          (G.halfEdges (G.ends h.1 !h.2)).card = 1 → x ∉ edgeStrip G h.1 := fun {h} hh hh' hxe => by
        obtain ⟨b, hb, -⟩ := mem_stripEnd_of_mem_disc hxe hxu
        rcases Bool.eq_or_eq_not b h.2 with rfl | rfl
        exacts [huv (hb.symm.trans hh), hu (hb ▸ hh')]
      rcases hx with hx | hx | hx
      exacts [disjoint_left.1 (G.disjoint_disc v u huv.symm) hx hxu, key hl hf.left hx,
        key hr' hf.right hx]
  have hY₃ : Y ∩ edgeStrip G h₃.1 ⊆ stripEnd G h₃ := by
    rintro x ⟨hx | hx | hx, hxe⟩
    · obtain ⟨b, hb, hxb⟩ := mem_stripEnd_of_mem_disc hxe hx
      rcases hve _ b hb with h' | h' | h'
      exacts [(h13 (congrArg Prod.fst h').symm).elim, (h23 (congrArg Prod.fst h').symm).elim,
        h' ▸ hxb]
    · exact (h13 (eq_of_mem_edgeStrip hx hxe)).elim
    · exact (h23 (eq_of_mem_edgeStrip hx hxe)).elim
  have hYK : Disjoint Y K := disjoint_right.2 fun x hx hxY => by
    rcases hx with hx | hx
    · obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
      exact disjoint_left.1 (hYu u hu.1 hu.2) hxY hxu
    · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
      refine disjoint_left.1 (hYe e ?_ ?_ he.1) hxY hxe
      · rintro rfl
        exact he.2 _ hf.left
      · rintro rfl
        exact he.2 _ hf.right
  -- the rim
  have hpe : ∀ h ∈ G.pointEnds, (G.halfEdges (G.ends h.1 h.2)).card = 1 := fun h hh =>
    (Finset.mem_filter.1 hh).2
  have hdpos : ∀ u, (G.halfEdges u).card ≠ 1 → ∀ x ∈ G.disc u, 0 < ρ x := fun u hu x hx => by
    refine (hρ.pos_or x (Or.inl (mem_iUnion₂.2 ⟨u, hu, hx⟩))).resolve_right ?_
    rintro ⟨h, hh, hxh⟩
    obtain ⟨b, hb, hxb⟩ := mem_stripEnd_of_mem_disc (stripEnd_subset G h hxh) hx
    obtain rfl : h.2 = b := congrArg Prod.snd (eq_of_mem_stripEnd hxh hxb)
    exact hu (hb ▸ hpe h hh)
  have hepos : ∀ e, ∀ x ∈ edgeStrip G e, (∀ b, (e, b) ∈ G.pointEnds → x ∉ stripEnd G (e, b)) →
      0 < ρ x := fun e x hx hxe => by
    refine (hρ.pos_or x (Or.inr (mem_iUnion.2 ⟨e, hx⟩))).resolve_right ?_
    rintro ⟨h, hh, hxh⟩
    obtain rfl : h.1 = e := eq_of_mem_edgeStrip (stripEnd_subset G h hxh) hx
    exact hxe h.2 hh hxh
  have hps : ∀ x ∈ G.pointSurface, 0 ≤ ρ x := fun x hx => by
    rcases hρ.pos_or x hx with h' | ⟨h, hh, t, ht, rfl⟩
    exacts [h'.le, (hρ.eq_zero h hh t ht).ge]
  have hYps : ∀ x ∈ Y, 0 ≤ ρ x := fun x hx => hps x <| by
    rcases hx with hx | hx | hx
    exacts [Or.inl (mem_iUnion₂.2 ⟨v, hv3, hx⟩), Or.inr (mem_iUnion.2 ⟨_, hx⟩),
      Or.inr (mem_iUnion.2 ⟨_, hx⟩)]
  have hYpos : ∀ x ∈ Y, x ∉ stripEnd G (h₁.1, !h₁.2) → x ∉ stripEnd G (h₂.1, !h₂.2) →
      0 < ρ x := fun x hx hx₁ hx₂ => by
    have key : ∀ {h : Fin nE × Bool}, G.ends h.1 h.2 = v → x ∉ stripEnd G (h.1, !h.2) →
        x ∈ edgeStrip G h.1 → 0 < ρ x := fun {h} hh hxh hxe => hepos _ x hxe fun b hb => by
      rcases Bool.eq_or_eq_not b h.2 with rfl | rfl
      exacts [(hv3 (hh ▸ hpe _ hb)).elim, hxh]
    rcases hx with hx | hx | hx
    exacts [hdpos v hv3 x hx, key hl hx₁ hx, key hr' hx₂ hx]
  have h₃pos : ∀ x ∈ edgeStrip G h₃.1, 0 < ρ x := fun x hx => hepos _ x hx fun b hb => by
    rcases Bool.eq_or_eq_not b h₃.2 with rfl | rfl
    exacts [(hv3 (hpe _ hb)).elim, (hw (hpe _ hb)).elim]
  have hKpos : ∀ x ∈ K, 0 < ρ x := fun x hx => by
    rcases hx with hx | hx
    · obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
      exact hdpos u hu.1 x hxu
    · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
      exact hepos e x hxe fun b hb => (he.2 b (hpe _ hb)).elim
  have hp0 : ρ p = 0 := by
    obtain ⟨t, ht, htp⟩ := (hAp.superset rfl).2
    exact htp ▸ hρ.eq_zero _ hp₁ t ht
  have hq0 : ρ q = 0 := by
    obtain ⟨t, ht, htq⟩ := (hAq.superset rfl).2
    exact htq ▸ hρ.eq_zero _ hp₂ t ht
  have hApos : ∀ x ∈ A \ {p, q}, 0 < ρ x := fun x hx => hYpos x (hAY hx.1)
    (fun h' => hx.2 (Or.inl (hAp.subset ⟨hx.1, h'⟩)))
    fun h' => hx.2 (Or.inr (hAq.subset ⟨hx.1, h'⟩))
  -- the other end of the third edge
  have hwv : G.ends h₃.1 (!h₃.2) ≠ v := fun h' => by
    rcases hve _ _ h' with h' | h' | h'
    exacts [h13 (congrArg Prod.fst h').symm, h23 (congrArg Prod.fst h').symm,
      by simpa using congrArg Prod.snd h']
  obtain ⟨y, hy⟩ := (isCompact_stripEnd (G := G) (h₃.1, !h₃.2)).2.2.nonempty
  have hyK : y ∈ K := Or.inl (mem_iUnion₂.2 ⟨_, ⟨hw, hwv⟩, stripEnd_subset_disc G _ hy⟩)
  obtain ⟨z, hz₃, hzn⟩ := exists_disc_union_strip_mem_nhds (G := G) h₃
  have hzA : z ∈ A \ {p, q} := by
    refine ⟨hA₃ hz₃, fun h' => (h₃pos z (stripEnd_subset G h₃ hz₃)).ne' ?_⟩
    rcases h' with rfl | rfl
    exacts [hp0, hq0]
  obtain ⟨B, hB, hBK, J, hJ, hBJ⟩ := h.exists_isCutOff hKc hKr hA hp0 hq0 (hYK.mono_left hAY)
    (M := K ∪ edgeStrip G h₃.1 ∪ A \ {p, q})
    (IsPreconnected.union z (Or.inr (stripEnd_subset G h₃ hz₃)) hzA
      (IsPreconnected.union y hyK (stripEnd_subset G (h₃.1, !h₃.2) hy) (h.isPreconnected hKr)
        (isPreconnected_edgeStrip _)) hA.subset_closure.1)
    (fun x hx => hx.elim (fun hx => hx.elim (hKpos x) (h₃pos x)) (hApos x))
    (subset_union_left.trans subset_union_left) subset_union_right
  have hBc : IsClosed B := hB.isCompact.isClosed
  -- what is cut off
  have hoff : ∀ S : Set F, IsPreconnected S → (∀ x ∈ S, 0 ≤ ρ x) → Disjoint S A →
      (S ∩ K).Nonempty → Disjoint S B := fun S hS hSρ hSA ⟨x, hxS, hxK⟩ =>
    (hB.subset_or_disjoint hS hSρ hSA).resolve_left fun hSB =>
      disjoint_left.1 hBK (hSB hxS) hxK
  have h₃B : Disjoint (edgeStrip G h₃.1 \ stripEnd G h₃) B := by
    refine hoff _ (isPreconnected_edgeStrip_sdiff h₃).1 (fun x hx => (h₃pos x hx.1).le)
      (disjoint_left.2 fun x hx hxA => hx.2 (hY₃ ⟨hAY hxA, hx.1⟩))
      ⟨y, ⟨stripEnd_subset G (h₃.1, !h₃.2) hy, fun h' => ?_⟩, hyK⟩
    simpa using congrArg Prod.snd (eq_of_mem_stripEnd hy h')
  have hTB : T ⊆ B := by
    refine (hB.subset_or_disjoint hT (fun x hx => hYps x (hTY hx)) (hTd.mono_right
      (subset_union_left.trans subset_union_left))).resolve_right fun hd => ?_
    obtain ⟨x, hx | hx, hxB, hxA⟩ := mem_closure_iff_nhds.1 (hB.subset_closure hzA.1) _ hzn
    · exact disjoint_left.1 hd (hvT ⟨hx, hxA⟩) hxB
    · exact disjoint_left.1 h₃B ⟨hx, fun h' => hxA (hA₃ h')⟩ hxB
  have hYB : Y ⊆ B := hYT.trans (closure_minimal hTB hBc)
  have hstrips : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 → e ≠ h₃.1 → Disjoint B (edgeStrip G e) := by
    intro e he₁ he₂ he₃
    have hn : ∀ b, G.ends e b ≠ v := fun b hb => by
      rcases hve e b hb with h' | h' | h'
      exacts [he₁ (congrArg Prod.fst h'), he₂ (congrArg Prod.fst h'), he₃ (congrArg Prod.fst h')]
    obtain ⟨b, hb⟩ := hf.exists_card_ne_one hr e
    by_cases hb' : (G.halfEdges (G.ends e !b)).card = 1
    · obtain ⟨x, hx⟩ := (isCompact_stripEnd (G := G) (e, b)).2.2.nonempty
      have hd : Disjoint (edgeStrip G e \ stripEnd G (e, !b)) B := by
        refine hoff _ (isPreconnected_edgeStrip_sdiff (e, !b)).1
          (fun x hx => hps x (Or.inr (mem_iUnion.2 ⟨e, hx.1⟩)))
          (disjoint_left.2 fun x hx hxA => disjoint_left.1 (hYe e he₁ he₂ he₃) (hAY hxA) hx.1)
          ⟨x, ⟨stripEnd_subset G _ hx, fun h' => ?_⟩,
            Or.inl (mem_iUnion₂.2 ⟨_, ⟨hb, hn b⟩, stripEnd_subset_disc G _ hx⟩)⟩
        simpa using congrArg Prod.snd (eq_of_mem_stripEnd hx h')
      refine disjoint_left.2 fun x hxB hxe => ?_
      by_cases hx' : x ∈ stripEnd G (e, !b)
      · have hxA : x ∉ A := fun hxA => disjoint_left.1 (hYe e he₁ he₂ he₃) (hAY hxA) hxe
        obtain ⟨U, hU, hxU, hUB⟩ := _root_.mem_nhdsWithin.1 (hB.mem_nhdsWithin x ⟨hxB, hxA⟩)
        obtain ⟨w, hwU, hw⟩ := mem_closure_iff.1 ((isPreconnected_edgeStrip_sdiff (e, !b)).2 hx')
          U hU hxU
        exact disjoint_left.1 hd hw (hUB ⟨hwU, hps w (Or.inr (mem_iUnion.2 ⟨e, hw.1⟩))⟩).1
      · exact disjoint_left.1 hd ⟨hxe, hx'⟩ hxB
    · refine hBK.mono_right fun x hx => Or.inr (mem_iUnion₂.2 ⟨e, ⟨he₃, fun b' => ?_⟩, hx⟩)
      rcases Bool.eq_or_eq_not b' b with rfl | rfl
      exacts [hb, hb']
  -- the rim arc
  set N : Set F := ⋃ h ∈ {h | h ∈ G.pointEnds ∧ h.1 ≠ h₁.1 ∧ h.1 ≠ h₂.1}, stripEnd G h with hN
  have hNc : IsClosed N := (toFinite _).isClosed_biUnion fun h _ =>
    (isCompact_stripEnd h).1.isClosed
  have hBN : Disjoint (B ∩ {x | ρ x = 0}) N := disjoint_left.2 fun x hx hxN => by
    obtain ⟨h', hh', hxh⟩ := mem_iUnion₂.1 hxN
    refine disjoint_left.1 (hstrips h'.1 hh'.2.1 hh'.2.2 fun h3 => ?_) hx.1
      (stripEnd_subset G h' hxh)
    exact (h₃pos x (h3 ▸ stripEnd_subset G h' hxh)).ne' hx.2
  obtain ⟨c, hc, hcC, hcp, hcq, hcN⟩ := exists_isRimArc he h.isOpenEmbedding.injective
    (h.isJordanCurve J hJ) (hsm J hJ) (h.subset_range hJ) (fun x hx => h.eq_zero hJ hx) hB.isArc
    hBJ hNc hBN
  have hi : InjOn c (Icc (-1) 1) := hc.injOn.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  have hcc : ContinuousOn c (Icc (-1) 1) := hc.contMDiff.continuous.continuousOn
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hsub : ∀ h' ∈ G.pointEnds, edgeStrip G h'.1 ⊆ Y → stripEnd G h' ⊆ c '' Icc (-1) 1 :=
    fun h' hh' hY' x hx => by
      rw [hcC]
      refine ⟨hYB (hY' (stripEnd_subset G h' hx)), ?_⟩
      obtain ⟨t, ht, rfl⟩ := hx
      exact hρ.eq_zero h' hh' t ht
  obtain ⟨a₁, b₁, hab₁, hI₁, ha₁, hb₁⟩ := exists_image_Icc hcc hi (isCompact_stripEnd _).1
    (isCompact_stripEnd _).2.1 (isCompact_stripEnd _).2.2
    (hsub _ hp₁ (subset_union_left.trans subset_union_right))
  obtain ⟨a₂, b₂, hab₂, hI₂, ha₂, hb₂⟩ := exists_image_Icc hcc hi (isCompact_stripEnd _).1
    (isCompact_stripEnd _).2.1 (isCompact_stripEnd _).2.2
    (hsub _ hp₂ (subset_union_right.trans subset_union_right))
  have hmem : ∀ {a b t : ℝ}, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 →
      c t ∈ c '' Icc a b → t ∈ Icc a b := fun {a b t} ha hb ht ⟨s, hs, hst⟩ =>
    hi ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩ ht hst ▸ hs
  obtain rfl : a₁ = -1 := le_antisymm
    (hmem ha₁ hb₁ hm1 (hI₁ ▸ hcp ▸ (hAp.superset rfl).2)).1 ha₁.1
  obtain rfl : b₂ = 1 := le_antisymm hb₂.2
    (hmem ha₂ hb₂ hp1 (hI₂ ▸ hcq ▸ (hAq.superset rfl).2)).2
  refine ⟨c, B, ?_, hB.nonneg, subset_union_left.trans hYB,
    (subset_union_left.trans subset_union_right).trans hYB,
    (subset_union_right.trans subset_union_right).trans hYB, ?_, hstrips, fun u hu huv =>
      hBK.mono_right fun x hx => Or.inl (mem_iUnion₂.2 ⟨u, ⟨hu, huv⟩, hx⟩), hc, hcC.symm,
    ⟨b₁, a₂, hab₁, ?_, hab₂, hI₁, hI₂⟩, ?_, ?_⟩
  · obtain ⟨φ⟩ := hB.homeomorph
    exact ⟨φ.trans (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp)⟩
  · refine Subset.antisymm (fun x hx => ?_) fun x hx => ⟨hB.subset (hA₃ hx), stripEnd_subset G _ hx⟩
    by_contra hx'
    exact disjoint_left.1 h₃B ⟨hx.2, hx'⟩ hx.1
  · by_contra! hle
    have h1 : c a₂ ∈ stripEnd G (h₁.1, !h₁.2) := hI₁ ▸ mem_image_of_mem c ⟨ha₂.1, hle⟩
    have h2 : c a₂ ∈ stripEnd G (h₂.1, !h₂.2) := hI₂ ▸ mem_image_of_mem c ⟨le_rfl, hab₂.le⟩
    exact h12 (Prod.mk.inj (eq_of_mem_stripEnd (h := (h₁.1, !h₁.2)) (h' := (h₂.1, !h₂.2)) h1 h2)).1
  · exact fun h' hh' h1 h2 => hcN.mono_right fun x hx => mem_iUnion₂.2 ⟨h', ⟨hh', h1, h2⟩, hx⟩
  · intro t ht
    have htI := Ioo_subset_Icc_self ht
    have htC : c t ∈ B ∩ {x | ρ x = 0} := hcC ▸ mem_image_of_mem c htI
    refine mem_of_superset (hB.mem_nhdsWithin (c t) ⟨htC.1, fun htA => ?_⟩) sdiff_subset
    have h1 : c t = p ∨ c t = q := by
      by_contra h1
      exact (hApos (c t) ⟨htA, h1⟩).ne' htC.2
    rcases h1 with h1 | h1
    · exact ht.1.ne (hi hm1 htI (hcp.trans h1.symm))
    · exact ht.2.ne (hi htI hp1 (h1.trans hcq.symm))

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] {S E : BordismB.ExtendedSurface}
  {P : WRT.BandedPoints S} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
  {H : BordismB.ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}

/-- **A fork of a planar handlebody has a fork disc.** -/
theorem IsFlatPresentation.exists_isForkDisc (hκ : IsFlatPresentation G o point P H κ)
    (hG : IsGraphLikeTree G loop) (hf : IsFork G h₁ h₂ h₃)
    (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (hc : IsCompact {x | 0 ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) : ∃ c B, IsForkDisc G h₁ h₂ h₃ ρ c B := by
  obtain ⟨hF, hret⟩ : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) ∧
      Topology.IsDeformationRetract G.support := by
    rcases hG with h | ⟨rfl, h1, h2, -⟩
    exacts [⟨h.1, h.2.1⟩, ⟨h1, h2⟩]
  obtain ⟨e, 𝒞, h, he, hsm⟩ := exists_isPlanarRim hF o hρ hc h0
  exact (hκ.isGraphRegion hρ hr h0).exists_isForkDisc h he hsm hf hret hw

end FurtherTheorems.GraphLikeBasis
