/-
The page of an open book without the middles of its strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.GraphCut
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Thin
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.OffStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.DiscCut
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# The page without the middles of its strips

The strips of an open book cut its page into a disc.  So the page stays connected when closed middle
parts of the strips are taken out.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.isPreconnected_sdiff_middles`: the connected part.
-/

open Set Function Topology FarFloer.Contact FloerAnalysis.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}

/-- **The page without the middles of the strips** is connected. -/
theorem IsStripBook.isPreconnected_sdiff_middles (h : IsStripBook o T ρ δ F) {r : ℝ} (hr1 : r < 1) :
    IsPreconnected (openPage L ρ \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-r) r)) := by
  have hF := h.isStripSystem
  let P : Set M := (⋃ i, range (L i)) ∪ {q | ρ q = -1}
  let c : ℂ → ℝ × ℝ := fun z => (projIcc 0 1 zero_le_one z.re, projIcc (-1) 1 (by norm_num) z.im)
  have hcm : ∀ z, c z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun z =>
    ⟨(projIcc 0 1 zero_le_one z.re).2, (projIcc (-1) 1 (by norm_num) z.im).2⟩
  have hce : ∀ z ∈ closedStrip, c z = (z.re, z.im) := fun z hz => by
    simp only [c, projIcc_of_mem _ hz.1, projIcc_of_mem _ hz.2]
  have hcc : Continuous c := (continuous_subtype_val.comp
    (continuous_projIcc.comp Complex.continuous_re)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp Complex.continuous_im))
  let G : Fin d → ℂ → P := fun i z => ⟨F i (c z), hF.mem_closedPage i (hcm z)⟩
  have hG : ∀ i, Continuous (G i) := fun i =>
    ((hF.continuousOn i).comp_continuous hcc hcm).subtype_mk _
  have hGe : ∀ i, ∀ z ∈ closedStrip, (G i z : M) = F i (z.re, z.im) := fun i z hz =>
    congrArg (F i) (hce z hz)
  have hGi : ∀ {i j z w}, z ∈ closedStrip → w ∈ closedStrip → G i z = G j w → i = j ∧ z = w :=
    fun {i j z w} hz hw he => by
      obtain ⟨h1, h2⟩ := hF.eq_of_apply_eq (hcm z) (hcm w) (congrArg Subtype.val he)
      rw [hce z hz, hce w hw] at h2
      exact ⟨h1, Complex.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)⟩
  have hB : ∀ i, ∀ z ∈ closedStrip, (G i z : M) ∈ openPage L ρ ↔ z.re ∈ Ioo (0 : ℝ) 1 :=
    fun i z hz => by
      rw [hGe i z hz]
      refine ⟨fun hp => ?_, fun hp => hF.mem_page i _ ⟨hp, hz.2⟩⟩
      have h1 := hp.2
      rw [strip_mem_binding_iff hF i (p := (z.re, z.im)) ⟨hz.1, hz.2⟩, not_or] at h1
      exact ⟨lt_of_le_of_ne hz.1.1 (Ne.symm h1.1), lt_of_le_of_ne hz.1.2 h1.2⟩
  -- parts of the strips in the closed page and in the manifold
  have himg : ∀ A : Set ℂ, A ⊆ closedStrip →
      Subtype.val '' ((Subtype.val ⁻¹' openPage L ρ : Set P) \ ⋃ i, G i '' A) =
        openPage L ρ \ ⋃ i, (fun z : ℂ => F i (z.re, z.im)) '' A := fun A hA => by
    have h1 : ∀ x : P, x ∈ ⋃ i, G i '' A ↔ (x : M) ∈ ⋃ i, (fun z : ℂ => F i (z.re, z.im)) '' A :=
      fun x => by
        simp only [mem_iUnion, mem_image]
        refine exists_congr fun i => exists_congr fun z => and_congr_right fun hz => ?_
        rw [← hGe i z (hA hz), Subtype.ext_iff]
    refine Subset.antisymm ?_ fun x hx => ⟨⟨x, Or.inr hx.1.1⟩, ⟨hx.1, mt (h1 _).1 hx.2⟩, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.1, mt (h1 x).2 hx.2⟩
  have hconn : IsPreconnected ((Subtype.val ⁻¹' openPage L ρ : Set P) \ ⋃ i, G i '' midLine) := by
    obtain ⟨Q, a, hQ⟩ := h.exists_isPageCut
    obtain ⟨e⟩ := nonempty_homeomorph_ball hQ
    have := Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected
    have h1 := isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
    have h2 : ∀ i, (fun z : ℂ => F i (z.re, z.im)) '' midLine =
        (fun s => F i ((s + 1) / 2, 0)) '' Icc (-1) 1 := fun i => by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨2 * z.re - 1, ⟨by linarith [hz.1.1.1], by linarith [hz.1.1.2]⟩, by simp [hz.2]⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨⟨(s + 1) / 2, 0⟩, ⟨⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp⟩, rfl⟩, rfl⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, himg _ fun z hz => hz.1, iUnion_congr h2]
    exact h1
  have key := isPreconnected_sdiff_strips (fun i => (hG i).continuousOn)
    (fun i z hz w hw he => (hGi hz hw he).2) (fun i j hij => Set.disjoint_left.2 (by
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
      exact hij (hGi hz hw he.symm).1)) (fun i => ?_) hB hconn
    (c := fun _ => {z ∈ closedStrip | |z.im| ≤ r}) (fun _ z hz => hz.1)
    (fun _ z hz hre => ⟨hre, abs_lt.1 (hz.2.trans_lt hr1)⟩) fun _ z hz hzr => ?_
  · have h2 : ∀ i, (fun z : ℂ => F i (z.re, z.im)) '' {z ∈ closedStrip | |z.im| ≤ r} =
        F i '' (Icc 0 1 ×ˢ Icc (-r) r) := fun i => by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨(z.re, z.im), ⟨hz.1.1, abs_le.1 hz.2⟩, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨⟨p.1, p.2⟩, ⟨⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩, abs_le.2 hp.2⟩, rfl⟩
    rwa [← IsInducing.subtypeVal.isPreconnected_image, himg _ fun z hz => hz.1,
      iUnion_congr h2] at key
  · obtain ⟨O, hO, hOF⟩ := exists_isOpen_strip_of_isStripSystem o h.isOpenBook.1 h.apply_tube hF i
    convert (hO.sdiff L.isClosed_carrier).preimage (continuous_subtype_val (p := (· ∈ P))) using 1
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hzc := openStrip_subset_closedStrip hz
      refine ⟨?_, ((hB i z hzc).2 hz.1).2⟩
      rw [hGe i z hzc]
      exact (hOF.ge ⟨(z.re, z.im), ⟨Ioo_subset_Icc_self hz.1, hz.2⟩, rfl⟩).1
    · obtain ⟨p, hp, hpx⟩ := hOF.le ⟨hx.1, x.2⟩
      have hpc : (⟨p.1, p.2⟩ : ℂ) ∈ closedStrip := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
      have hGx : G i ⟨p.1, p.2⟩ = x := Subtype.ext ((hGe i _ hpc).trans hpx)
      refine ⟨⟨p.1, p.2⟩, ⟨(hB i _ hpc).1 ?_, hp.2⟩, hGx⟩
      rw [hGx]
      exact ⟨x.2.resolve_left hx.2, hx.2⟩
  · rcases lt_or_ge r z.im with h1 | h1
    · exact Or.inl fun t ht h2 => (h1.trans_le ht.1).not_ge (abs_le.1 h2.2).2
    · refine Or.inr fun t ht h2 => hzr ⟨openStrip_subset_closedStrip hz, abs_le.2 ⟨?_, h1⟩⟩
      exact (abs_le.1 h2.2).1.trans ht.2

end FurtherProofs.ContactClass
