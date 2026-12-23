/-
A family of rectangles of the surface at a coloured point.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.GateChart
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Piece
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Side
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.StripInverse

/-!
# Families of rectangles at the coloured points

Near an end at a univalent vertex the pointed surface is the strip of the edge alone.  Two
rectangles with the same end there are joined near it, full width, by linear interpolation in the
coordinates of the strip, and the family consists of immersed rectangles with that end.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_endFamily`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein

noncomputable section

namespace FurtherTheory.ColouredRelUnique

section Linear

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A map composed with an immersion is immersed exactly when it is. -/
theorem injective_comp_iff {h : ℝ × ℝ → F} {g : ℝ × ℝ → ℝ × ℝ} {R S : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hh : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) h R (g q))
    (hg : DifferentiableWithinAt ℝ g S q) (hS : UniqueDiffWithinAt ℝ S q) (hm : MapsTo g S R)
    (hi : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) h R (g q))) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun x => h (g x)) S q) ↔
      Function.Injective (fderivWithin ℝ g S q) := by
  have hc : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun x => h (g x)) S q =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) h R (g q)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g S q) :=
    mfderivWithin_comp q hh (mdifferentiableWithinAt_iff_differentiableWithinAt.2 hg) hm
      hS.uniqueMDiffWithinAt
  rw [hc, mfderivWithin_eq_fderivWithin]
  exact hi.of_comp_iff _

end Linear

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {e : Fin nE} {b : Bool}

/-- The coordinate along a strip, counted from the end `b`. -/
def endCoord (b : Bool) (x : ℝ) : ℝ := if b then 1 - x else x

@[simp] theorem endCoord_endCoord (b : Bool) (x : ℝ) : endCoord b (endCoord b x) = x := by
  cases b <;> simp [endCoord]

/-- An end at a univalent vertex is in the frontier of the pointed surface. -/
theorem end_notMem_interior (hcard : (G.halfEdges (G.ends e b)).card = 1) {y : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1) :
    G.strip e (endCoord b 0, y) ∉ interior G.pointSurface := by
  intro hi
  obtain ⟨φ, hφ, hinj, him, hd⟩ := G.exists_disc_param (G.ends e b)
  obtain ⟨E, -, -, h0, hp, hside⟩ := G.exists_endChart e b hφ hinj him hd hy
  have hx : (endCoord b 0) = if b then (1 : ℝ) else 0 := by cases b <;> simp [endCoord]
  rw [hx, ← hp] at hi
  have hc : ContinuousAt (fun s : ℝ => E.symm (s : ℂ)) 0 :=
    ContinuousAt.comp (by simpa using E.continuousAt_symm h0) Complex.continuous_ofReal.continuousAt
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, E.symm (s : ℂ) ∈ G.pointSurface ∧ (s : ℂ) ∈ E.target ∧ 0 < s :=
    (((hc.tendsto.eventually (by
        simpa using eventually_of_mem (isOpen_interior.mem_nhds hi) fun x hx => interior_subset hx)
      ).and (Complex.continuous_ofReal.continuousAt.eventually
        (E.open_target.mem_nhds (by simpa using h0)))).filter_mono nhdsWithin_le_nhds).mp
      (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) h => ⟨h.1, h.2, hs⟩)
  obtain ⟨s, hs, hst, hspos⟩ := hev.exists
  obtain ⟨z, hz, hze⟩ := (hside _ hst).2.2 (by simpa using hspos)
  rcases hs with hs | hs
  · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hs
    have hne : G.ends e b ≠ v := fun h => hv (h ▸ hcard)
    exact Set.disjoint_left.1 (G.disjoint_disc _ _ hne)
      (him ▸ ⟨z, Metric.ball_subset_closedBall hz, hze⟩) hxv
  · obtain ⟨e', he'⟩ := mem_iUnion.1 hs
    exact Set.disjoint_left.1 (hd e') ⟨z, hz, hze⟩ he'

omit [IsManifold (𝓡 2) ∞ F] in
/-- Near an inner point of an end at a univalent vertex the pointed surface is the strip. -/
theorem eventually_mem_strip (hcard : (G.halfEdges (G.ends e b)).card = 1) {y : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ x in 𝓝 (G.strip e (endCoord b 0, y)), x ∈ G.pointSurface →
      x ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  set p := G.strip e (endCoord b 0, y)
  have hpR : ((endCoord b 0, y) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨by cases b <;> simp [endCoord], Ioo_subset_Icc_self hy⟩
  have hdisc : ∀ v, (G.halfEdges v).card ≠ 1 → p ∉ G.disc v := fun v hv hp => by
    obtain ⟨b', hb', hq⟩ := G.exists_end_of_strip_mem_disc hpR hp
    have hbb : b' = b := by
      revert hq; cases b <;> cases b' <;> simp [endCoord]
    exact hv (hb' ▸ hbb.symm ▸ hcard)
  have hcl : IsClosed ((⋃ v, ⋃ (_ : (G.halfEdges v).card ≠ 1), G.disc v) ∪
      ⋃ e' : {e' // e' ≠ e}, G.strip e'.1 '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    refine (isClosed_iUnion_of_finite fun v => isClosed_iUnion_of_finite fun _ => ?_).union
      (isClosed_iUnion_of_finite fun e' => ?_)
    · obtain ⟨h⟩ := G.disc_homeomorph v
      have : CompactSpace (G.disc v) := h.symm.compactSpace
      exact (isCompact_iff_compactSpace.2 this).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (G.contMDiffOn_strip e'.1).continuousOn).isClosed
  have hp : p ∉ (⋃ v, ⋃ (_ : (G.halfEdges v).card ≠ 1), G.disc v) ∪
      ⋃ e' : {e' // e' ≠ e}, G.strip e'.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro (h | h)
    · obtain ⟨v, hv, hx⟩ := mem_iUnion₂.1 h
      exact hdisc v hv hx
    · obtain ⟨e', q, hq, hqe⟩ := mem_iUnion.1 h
      exact e'.2 (G.strip_injective e'.1 e q hq _ hpR hqe).1
  filter_upwards [hcl.isOpen_compl.mem_nhds hp] with x hx hxP
  rcases hxP with h | h
  · exact absurd (.inl h) hx
  · obtain ⟨e', he'⟩ := mem_iUnion.1 h
    rcases eq_or_ne e' e with rfl | hne
    · exact he'
    · exact absurd (.inr (mem_iUnion.2 ⟨⟨e', hne⟩, he'⟩)) hx

/-- **A family of rectangles at a coloured point.** -/
theorem exists_endFamily (hcard : (G.halfEdges (G.ends e b)).card = 1) {δ : ℝ} (hδ : 0 < δ)
    {α : ℝ → ℝ × ℝ → F} {y : ℝ → ℝ} (hy : ∀ t ∈ Icc (-1 : ℝ) 1, y t ∈ Ioo (-1 : ℝ) 1)
    (hα : ∀ j ∈ ({0, 1} : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (α j)
      (Icc 0 δ ×ˢ Icc (-1) 1))
    (hend : ∀ j ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1,
      α j (0, t) = G.strip e (endCoord b 0, y t))
    (hint : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ioc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      α j (s, t) ∈ interior G.pointSurface)
    (hi : ∀ j ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (α j) (Icc 0 δ ×ˢ Icc (-1) 1) (0, t))) :
    ∃ (δ' : ℝ) (H : ℝ × ℝ × ℝ → F), 0 < δ' ∧ δ' ≤ δ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ H (Icc 0 1 ×ˢ (Icc 0 δ' ×ˢ Icc (-1) 1)) ∧
      (∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ Icc 0 δ' ×ˢ Icc (-1 : ℝ) 1, H (j, q) = α j q) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, H (u, 0, t) = α 0 (0, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc 0 δ', ∀ t ∈ Icc (-1 : ℝ) 1,
        H (u, s, t) ∈ openCell G (.inr e)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => H (u, s, 0)) (Icc 0 δ')) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 δ', ∀ t ∈ Icc (-1 : ℝ) 1, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => H (u, q)) (Icc 0 δ' ×ˢ Icc (-1) 1) (s, t))) ∧
      0 < coreDet (α 0) (Icc 0 δ) 0 * coreDet (α 1) (Icc 0 δ) 0 := by
  let T : Set ℝ := Icc (-1) 1
  let R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
  let σ : F → ℝ × ℝ := Function.invFunOn (G.strip e) R
  have h0T : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have hinj : InjOn (G.strip e) R := fun q hq q' hq' h => (G.strip_injective e e q hq q' hq' h).2
  have hx0 : endCoord b 0 ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endCoord]
  have hpR : ∀ t ∈ T, ((endCoord b 0, y t) : ℝ × ℝ) ∈ R := fun t ht =>
    ⟨hx0, Ioo_subset_Icc_self (hy t ht)⟩
  have hσ0 : ∀ t ∈ T, σ (G.strip e (endCoord b 0, y t)) = (endCoord b 0, y t) := fun t ht =>
    hinj.leftInvOn_invFunOn (hpR t ht)
  have hσc : ContinuousOn σ (G.strip e '' R) :=
    Jordan.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
      (G.contMDiffOn_strip e).continuousOn hinj
  -- near the end the rectangles are in the strip, away from the long edges and the other end
  let good : Set (ℝ × ℝ) := {q | -1 < q.2 ∧ q.2 < 1 ∧ endCoord b q.1 < 1}
  have hgood : IsOpen good := by
    have hc : Continuous fun q : ℝ × ℝ => endCoord b q.1 := by
      unfold endCoord
      split_ifs <;> fun_prop
    exact (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter (isOpen_lt hc continuous_const))
  have hnear : ∀ j ∈ ({0, 1} : Set ℝ), ∃ δj > 0, δj ≤ δ ∧ ∀ q ∈ Icc 0 δj ×ˢ T,
      α j q ∈ G.strip e '' R ∧ σ (α j q) ∈ good := by
    intro j hj
    have hev : ∀ t ∈ T, ∀ᶠ q in 𝓝[Icc 0 δ ×ˢ T] ((0, t) : ℝ × ℝ),
        α j q ∈ G.strip e '' R ∧ σ (α j q) ∈ good := by
      intro t ht
      have hmem : ∀ q ∈ Icc 0 δ ×ˢ T, α j q ∈ G.pointSurface := by
        rintro ⟨s, r⟩ ⟨hs, hr⟩
        rcases eq_or_lt_of_le hs.1 with (rfl : 0 = s) | h
        · rw [hend j hj r hr]
          exact .inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ (hpR r hr)⟩)
        · exact interior_subset (hint j hj s ⟨h, hs.2⟩ r hr)
      have hc := (hα j hj).continuousOn (0, t) ⟨⟨le_rfl, hδ.le⟩, ht⟩
      have hin : ∀ᶠ q in 𝓝[Icc 0 δ ×ˢ T] ((0, t) : ℝ × ℝ), α j q ∈ G.strip e '' R := by
        filter_upwards [hc.tendsto.eventually (by
          rw [hend j hj t ht]; exact eventually_mem_strip hcard (hy t ht)), self_mem_nhdsWithin]
          with q hq hqm
        exact hq (hmem q hqm)
      refine hin.and ?_
      have hmt : Tendsto (α j) (𝓝[Icc 0 δ ×ˢ T] (0, t)) (𝓝[G.strip e '' R] (α j (0, t))) :=
        tendsto_nhdsWithin_iff.2 ⟨hc.tendsto, hin⟩
      refine ((hσc _ (hend j hj t ht ▸ mem_image_of_mem _ (hpR t ht))).tendsto.comp hmt).eventually
        (hgood.mem_nhds ?_)
      rw [hend j hj t ht, hσ0 t ht]
      exact ⟨(hy t ht).1, (hy t ht).2, by simp⟩
    let O : Set (ℝ × ℝ) := interior {q | q ∈ Icc 0 δ ×ˢ T → α j q ∈ G.strip e '' R ∧ σ (α j q) ∈ good}
    obtain ⟨η, hη, hη'⟩ := exists_pos_forall_mem
      ((isCompact_Icc (a := (0 : ℝ)) (b := δ)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      (isOpen_interior : IsOpen O) (g := fun q : ℝ × ℝ => q.1) continuous_fst.continuousOn
      (fun q hq => hq.1.1) fun q hq hq0 => by
        have hq' : q = (0, q.2) := Prod.ext hq0 rfl
        rw [hq']
        exact mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 (hev q.2 hq.2))
    exact ⟨min δ η, lt_min hδ hη, min_le_left _ _, fun q hq => interior_subset
      (hη' q ⟨⟨hq.1.1, hq.1.2.trans (min_le_left _ _)⟩, hq.2⟩ (hq.1.2.trans (min_le_right _ _)))
      ⟨⟨hq.1.1, hq.1.2.trans (min_le_left _ _)⟩, hq.2⟩⟩
  obtain ⟨δ₀, hδ₀, hδ₀δ, h0good⟩ := hnear 0 (by simp)
  obtain ⟨δ₁, hδ₁, hδ₁δ, h1good⟩ := hnear 1 (by simp)
  let d := min δ₀ δ₁
  have hd : 0 < d := lt_min hδ₀ hδ₁
  have hdδ : d ≤ δ := (min_le_left _ _).trans hδ₀δ
  have hgoodj : ∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ Icc 0 d ×ˢ T,
      α j q ∈ G.strip e '' R ∧ σ (α j q) ∈ good := by
    rintro j (rfl | rfl) q hq
    · exact h0good q ⟨⟨hq.1.1, hq.1.2.trans (min_le_left _ _)⟩, hq.2⟩
    · exact h1good q ⟨⟨hq.1.1, hq.1.2.trans (min_le_right _ _)⟩, hq.2⟩
  -- the rectangles in coordinates
  let ζ : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I
  have hζ : ∀ q : ℝ × ℝ, (ζ q).re = q.1 ∧ (ζ q).im = q.2 := fun q => by simp [ζ]
  let L : ℝ × ℝ → ℝ × ℝ := fun q => (endCoord b q.1, q.2)
  have hL : ContDiff ℝ ∞ L := by
    refine ContDiff.prodMk ?_ contDiff_snd
    unfold endCoord
    split_ifs <;> fun_prop
  let Z : ℂ → ℝ × ℝ := fun z => (endCoord b z.re, z.im)
  have hZ : ContDiff ℝ ∞ Z := hL.comp
    (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff : ContDiff ℝ ∞ fun z : ℂ => (z.re, z.im))
  have hZL : ∀ q : ℝ × ℝ, Z (ζ (L q)) = q := fun q => by simp [Z, L, hζ]
  let a : ℝ → ℝ × ℝ → ℂ := fun j q => ζ (L (σ (α j q)))
  have hσα : ∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ Icc 0 d ×ˢ T,
      G.strip e (σ (α j q)) = α j q ∧ σ (α j q) ∈ R :=
    fun j hj q hq => ⟨Function.invFunOn_eq (hgoodj j hj q hq).1,
      Function.invFunOn_mem (hgoodj j hj q hq).1⟩
  have hsmσ : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (fun q => σ (α j q)) (Icc 0 d ×ˢ T) :=
    fun j hj => contDiffOn_stripInverse G e
      ((hα j hj).mono (prod_mono_left (Icc_subset_Icc_right hdδ))) fun q hq =>
        ⟨σ (α j q), ⟨(hσα j hj q hq).2.1, (hgoodj j hj q hq).2.1, (hgoodj j hj q hq).2.2.1⟩,
          (hσα j hj q hq).1⟩
  have ha : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (a j) (Icc (0 : ℝ) (0 + d) ×ˢ T) := fun j hj => by
    rw [zero_add]
    exact ζ.contDiff.comp_contDiffOn (hL.comp_contDiffOn (hsmσ j hj))
  have ha0 : ∀ j ∈ ({0, 1} : Set ℝ), ∀ t ∈ T, a j (0, t) = ζ (0, y t) := fun j hj t ht => by
    simp only [a, L, hend j hj t ht, hσ0 t ht, endCoord_endCoord]
  have hside : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ioc 0 (0 + d), ∀ t ∈ T, 0 < (a j (s, t)).re := by
    intro j hj s hs t ht
    rw [zero_add] at hs
    obtain ⟨hσe, hσR⟩ := hσα j hj (s, t) ⟨⟨hs.1.le, hs.2⟩, ht⟩
    simp only [a, L, hζ]
    have hge : 0 ≤ endCoord b (σ (α j (s, t))).1 := by
      unfold endCoord; split_ifs <;> linarith [hσR.1.1, hσR.1.2]
    refine lt_of_le_of_ne hge fun h => ?_
    have hg := (hgoodj j hj (s, t) ⟨⟨hs.1.le, hs.2⟩, ht⟩).2
    have : σ (α j (s, t)) = (endCoord b 0, (σ (α j (s, t))).2) :=
      Prod.ext (by rw [h, endCoord_endCoord]) rfl
    exact end_notMem_interior hcard ⟨hg.1, hg.2.1⟩
      (this ▸ hσe.symm ▸ hint j hj s ⟨hs.1, hs.2.trans hdδ⟩ t ht : G.strip e _ ∈ _)
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) (0 + d)) := uniqueDiffOn_Icc (by linarith)
  have hstrip : ∀ q ∈ R, MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (G.strip e) R q :=
    fun q hq => (G.contMDiffOn_strip e).mdifferentiableOn (by simp) q hq
  -- immersion in coordinates
  have hZinj : ∀ z, Function.Injective (fderiv ℝ Z z) := fun z v w hvw => by
    have h1 : HasFDerivAt (fun x => ζ (L (Z x))) (ContinuousLinearMap.id ℝ ℂ) z := by
      have : (fun x => ζ (L (Z x))) = id := funext fun x => by
        apply Complex.ext <;> simp [L, Z, hζ]
      rw [this]
      exact hasFDerivAt_id z
    have h2 := ((ζ.contDiff.comp hL).differentiable (by simp) (Z z)).hasFDerivAt.comp z
      (hZ.differentiable (by simp) z).hasFDerivAt
    have e3 := h2.unique h1
    simpa [hvw] using (DFunLike.congr_fun e3 v).symm.trans
      ((congrArg (fderiv ℝ (fun x => ζ (L x)) (Z z)) hvw).trans (DFunLike.congr_fun e3 w))
  have himm : ∀ j ∈ ({0, 1} : Set ℝ), ∀ t ∈ T,
      (derivWithin (fun r => a j (0, r)) T t /
        derivWithin (fun r => a j (r, t)) (Icc 0 (0 + d)) 0).im ≠ 0 := by
    intro j hj t ht
    have hS : ((0, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) (0 + d) ×ˢ T := ⟨⟨le_rfl, by linarith⟩, ht⟩
    have hsub : Icc (0 : ℝ) (0 + d) ⊆ Icc 0 δ := Icc_subset_Icc_right (by linarith)
    have hu := (hud.prod hT) _ hS
    have had := ((ha j hj).differentiableOn (by simp)) _ hS
    have h := hi j hj t ht
    rw [← mfderivWithin_subset (prod_mono_left hsub) hu.uniqueMDiffWithinAt
      ((hα j hj).mdifferentiableOn (by simp) _ ⟨⟨le_rfl, hδ.le⟩, ht⟩)] at h
    have heq : ∀ q ∈ Icc (0 : ℝ) (0 + d) ×ˢ T, α j q = G.strip e (Z (a j q)) := fun q hq => by
      rw [zero_add] at hq
      simp only [a, hZL]
      exact (hσα j hj q hq).1.symm
    have hzm : MapsTo (fun q => Z (a j q)) (Icc (0 : ℝ) (0 + d) ×ˢ T) R := fun q hq => by
      rw [zero_add] at hq
      simp only [a, hZL]
      exact (hσα j hj q hq).2
    rw [mfderivWithin_congr heq (heq _ hS)] at h
    replace h := (injective_comp_iff (g := fun q => Z (a j q)) (hstrip _ (hzm hS))
      ((hZ.differentiable (by simp) _).comp_differentiableWithinAt _ had) hu hzm
      (G.mfderivWithin_strip_injective e _ (hzm hS))).1 h
    rw [show (fun q => Z (a j q)) = Z ∘ a j from rfl,
      fderiv_comp_fderivWithin _ (hZ.differentiable (by simp) _) had hu] at h
    have hAi : Function.Injective (fderivWithin ℝ (a j) (Icc (0 : ℝ) (0 + d) ×ˢ T) (0, t)) :=
      fun v w hvw => h (congrArg (fderiv ℝ Z (a j (0, t))) hvw)
    have hml : MapsTo (fun r : ℝ => (r, t)) (Icc (0 : ℝ) (0 + d)) (Icc (0 : ℝ) (0 + d) ×ˢ T) :=
      fun r hr => ⟨hr, ht⟩
    have hmr : MapsTo (fun r : ℝ => ((0 : ℝ), r)) T (Icc (0 : ℝ) (0 + d) ×ˢ T) :=
      fun r hr => ⟨⟨le_rfl, by linarith⟩, hr⟩
    have e1 := (HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x := (0 : ℝ))
      had.hasFDerivWithinAt (HasDerivWithinAt.prodMk (hasDerivWithinAt_id (0 : ℝ) _)
        (hasDerivWithinAt_const (0 : ℝ) _ t)) hml rfl).derivWithin (hud 0 hS.1)
    have e2 := (HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x := t)
      had.hasFDerivWithinAt (HasDerivWithinAt.prodMk (hasDerivWithinAt_const t T (0 : ℝ))
        (hasDerivWithinAt_id t T)) hmr rfl).derivWithin (hT t ht)
    simp only [Function.comp_def, id_eq] at e1 e2
    rw [e1, e2]
    exact (injective_iff_im_div_ne_zero _).1 hAi
  obtain ⟨δ', K, hδ', hδ'd, hK, hKe, hK0, hKs, hKinj, hKimm⟩ := exists_endZone (e := a) hd ha
    (fun t ht => ⟨(ha0 0 (by simp) t ht).trans (ha0 1 (by simp) t ht).symm, by
      rw [ha0 0 (by simp) t ht, (hζ _).1]⟩)
    hside himm
  rw [zero_add] at hK hKe hKs hKinj hKimm
  let S : Set (ℝ × ℝ) := Icc 0 δ' ×ˢ T
  -- keep the interpolation inside the strip
  have hr0 : ∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ S, (a j q).re < 1 ∧ -1 < (a j q).im ∧ (a j q).im < 1 :=
    fun j hj q hq => by
      have h := (hgoodj j hj q ⟨⟨hq.1.1, hq.1.2.trans hδ'd⟩, hq.2⟩).2
      simp only [a, L, hζ]
      exact ⟨h.2.2, h.1, h.2.1⟩
  obtain ⟨ε, hε, hKε⟩ : ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ S, q.1 ≤ ε →
      (K (u, q)).re < 1 ∧ -1 < (K (u, q)).im ∧ (K (u, q)).im < 1 := by
    let O' : Set ℂ := {z | z.re < 1 ∧ -1 < z.im ∧ z.im < 1}
    have hO' : IsOpen O' := (isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
    obtain ⟨O, hO, hKO⟩ := (continuousOn_iff'.1 hK.continuousOn) O' hO'
    obtain ⟨ε, hε, hε'⟩ := exists_pos_forall_mem ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := δ')).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))) hO
      (g := fun x : ℝ × ℝ × ℝ => x.2.1) (by fun_prop) (fun x hx => hx.2.1.1) fun x hx hx0 => by
        have hm : x ∈ K ⁻¹' O' ∩ Icc 0 1 ×ˢ (Icc 0 δ' ×ˢ Icc (-1) 1) := by
          refine ⟨?_, hx⟩
          show K (x.1, x.2.1, x.2.2) ∈ O'
          rw [hx0, hK0 x.1 hx.1 x.2.2 hx.2.2]
          exact hr0 0 (by simp) (0, x.2.2) ⟨⟨le_rfl, hδ'.le⟩, hx.2.2⟩
        exact (hKO ▸ hm : x ∈ O ∩ _).1
    exact ⟨ε, hε, fun u hu q hq hqε =>
      ((Set.ext_iff.1 hKO (u, q)).2 ⟨hε' (u, q) ⟨hu, hq⟩ hqε, hu, hq⟩).1⟩
  let δ'' := min δ' ε
  have hδ'' : 0 < δ'' := lt_min hδ' hε
  have hsub : Icc 0 δ'' ×ˢ T ⊆ S := prod_mono_left (Icc_subset_Icc_right (min_le_left _ _))
  have hZm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc 0 δ'' ×ˢ T,
      Z (K (u, q)) ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧
        (0 < q.1 → Z (K (u, q)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
    intro u hu q hq
    obtain ⟨h1, h2, h3⟩ := hKε u hu q (hsub hq) (hq.1.2.trans (min_le_right _ _))
    have h0 : 0 ≤ (K (u, q)).re ∧ (0 < q.1 → 0 < (K (u, q)).re) := by
      rcases eq_or_lt_of_le hq.1.1 with h | h
      · refine ⟨le_of_eq ?_, fun h' => absurd h' (by rw [← h]; exact lt_irrefl 0)⟩
        rw [show q = (0, q.2) from Prod.ext h.symm rfl, hK0 u hu q.2 hq.2, ha0 0 (by simp) q.2 hq.2,
          (hζ _).1]
      · have := hKs u hu q.1 ⟨h, (hsub hq).1.2⟩ q.2 hq.2
        exact ⟨this.le, fun _ => this⟩
    refine ⟨⟨?_, h2, h3⟩, fun h => ⟨?_, h2, h3⟩⟩
    · cases b <;> simp [Z, endCoord] <;> constructor <;> linarith [h0.1]
    · cases b <;> simp [Z, endCoord] <;> constructor <;> linarith [h0.2 h]
  have hH : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun x => G.strip e (Z (K x)))
      (Icc 0 1 ×ˢ (Icc 0 δ'' ×ˢ T)) :=
    (G.contMDiffOn_strip e).comp (hZ.comp_contDiffOn (hK.mono (prod_mono_right hsub))).contMDiffOn
      fun x hx => prod_mono_right Ioo_subset_Icc_self (hZm x.1 hx.1 x.2 hx.2).1
  refine ⟨δ'', fun x => G.strip e (Z (K x)), hδ'', (min_le_left _ _).trans (hδ'd.trans hdδ), hH,
    fun j hj q hq => ?_, fun u hu t ht => ?_, fun u hu s hs t ht => ?_, fun u hu x hx x' hx' hxx => ?_,
    fun u hu s hs t ht => ?_, ?_⟩
  · show G.strip e (Z (K (j, q))) = _
    rw [hKe j hj q (hsub hq)]
    simp only [a, hZL]
    exact (hσα j hj q ⟨⟨hq.1.1, hq.1.2.trans ((min_le_left _ _).trans hδ'd)⟩, hq.2⟩).1
  · show G.strip e (Z (K (u, 0, t))) = _
    rw [hK0 u hu t ht]
    simp only [a, hZL]
    exact (hσα 0 (by simp) (0, t) ⟨⟨le_rfl, hd.le⟩, ht⟩).1
  · rw [openCell_strip]
    exact ⟨_, (hZm u hu (s, t) ⟨⟨hs.1.le, hs.2⟩, ht⟩).2 hs.1, rfl⟩
  · have h := hinj (prod_mono_right Ioo_subset_Icc_self (hZm u hu (x, 0) ⟨hx, h0T⟩).1)
      (prod_mono_right Ioo_subset_Icc_self (hZm u hu (x', 0) ⟨hx', h0T⟩).1) hxx
    refine hKinj u hu ⟨hx.1, hx.2.trans (min_le_left _ _)⟩ ⟨hx'.1, hx'.2.trans (min_le_left _ _)⟩ ?_
    have h1 := congrArg Prod.fst h
    exact Complex.ext (by simpa [Z] using congrArg (endCoord b) h1) (congrArg Prod.snd h)
  · have hS : ((s, t) : ℝ × ℝ) ∈ Icc 0 δ'' ×ˢ T := ⟨hs, ht⟩
    have hu2 := ((uniqueDiffOn_Icc hδ'').prod hT) _ hS
    have hKd : ContDiffOn ℝ ∞ (fun q => K (u, q)) S :=
      hK.comp (contDiff_prodMk_right u).contDiffOn fun q hq => ⟨hu, hq⟩
    have hKd' : DifferentiableWithinAt ℝ (fun q => K (u, q)) (Icc 0 δ'' ×ˢ T) (s, t) :=
      (((hKd.mono hsub)).differentiableOn (by simp)) _ hS
    have hmm : MapsTo (fun q => Z (K (u, q))) (Icc 0 δ'' ×ˢ T) R := fun q hq =>
      prod_mono_right Ioo_subset_Icc_self (hZm u hu q hq).1
    refine (injective_comp_iff (g := fun q => Z (K (u, q))) (hstrip _ (hmm hS))
      ((hZ.differentiable (by simp) _).comp_differentiableWithinAt _ hKd') hu2 hmm
      (G.mfderivWithin_strip_injective e _ (hmm hS))).2 ?_
    rw [show (fun q => Z (K (u, q))) = Z ∘ fun q => K (u, q) from rfl,
      fderiv_comp_fderivWithin _ (hZ.differentiable (by simp) _) hKd' hu2,
      fderivWithin_subset hsub hu2 ((hKd.differentiableOn (by simp)) _ (hsub hS))]
    refine (hZinj _).comp ((injective_iff_im_div_ne_zero _).2 ?_)
    have hKd0 := ((hKd.differentiableOn (by simp)) _ (hsub hS)).hasFDerivWithinAt
    have hml : MapsTo (fun r : ℝ => (r, t)) (Icc 0 δ') S := fun r hr => ⟨hr, ht⟩
    have hmr : MapsTo (fun r : ℝ => (s, r)) T S := fun r hr => ⟨(hsub hS).1, hr⟩
    have e1 := (HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x := s) hKd0
      (HasDerivWithinAt.prodMk (hasDerivWithinAt_id s (Icc 0 δ')) (hasDerivWithinAt_const s _ t))
      hml rfl).derivWithin (uniqueDiffOn_Icc hδ' s (hsub hS).1)
    have e2 := (HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x := t) hKd0
      (HasDerivWithinAt.prodMk (hasDerivWithinAt_const t T s) (hasDerivWithinAt_id t T))
      hmr rfl).derivWithin (hT t ht)
    simp only [Function.comp_def, id_eq] at e1 e2
    rw [← e1, ← e2]
    exact hKimm u hu s (hsub hS).1 t ht
  · -- the two frames at the end lie on one side
    have h00 : ((0, 0) : ℝ × ℝ) ∈ Icc 0 δ'' ×ˢ T := ⟨⟨le_rfl, hδ''.le⟩, h0T⟩
    have hS0 := hsub h00
    have hu0 := ((uniqueDiffOn_Icc hδ'').prod hT) _ h00
    have hKj : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (fun q => K (u, q)) S := fun u hu =>
      hK.comp (contDiff_prodMk_right u).contDiffOn fun q hq => ⟨hu, hq⟩
    let DK : ℝ → ℝ × ℝ →L[ℝ] ℂ := fun u => fderivWithin ℝ (fun q => K (u, q)) S (0, 0)
    let cr : ℝ → ℝ := fun u =>
      (DK u (1, 0)).re * (DK u (0, 1)).im - (DK u (1, 0)).im * (DK u (0, 1)).re
    have hDK : ∀ v : ℝ × ℝ, ContinuousOn (fun u => DK u v) (Icc 0 1) := by
      intro v
      have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hδ').prod hT
      have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
      have h := ((hK.fderivWithin (hI.prod hSu) le_rfl : ContDiffOn ℝ ∞ _ _).clm_apply
        (contDiffOn_const (c := ((0, v) : ℝ × ℝ × ℝ)))).continuousOn.comp
        (f := fun u : ℝ => (u, ((0 : ℝ), (0 : ℝ)))) (by fun_prop) fun u hu => ⟨hu, hS0⟩
      refine h.congr fun u hu => ?_
      have hd := ((hK.differentiableOn (by simp)) (u, (0, 0)) ⟨hu, hS0⟩).hasFDerivWithinAt.comp
        ((0, 0) : ℝ × ℝ) (hasFDerivAt_prodMk_right u ((0, 0) : ℝ × ℝ)).hasFDerivWithinAt
        (fun q hq => ⟨hu, hq⟩ : MapsTo (fun q : ℝ × ℝ => (u, q)) S (Icc 0 1 ×ˢ S))
      exact DFunLike.congr_fun (hd.fderivWithin (hSu _ hS0)) v
    have hcr : ∀ u ∈ Icc (0 : ℝ) 1, cr u ≠ 0 := fun u hu h => by
      have hd := (((hKj u hu).differentiableOn (by simp)) _ hS0).hasFDerivWithinAt
      have hml : MapsTo (fun r : ℝ => (r, (0 : ℝ))) (Icc 0 δ') S := fun r hr => ⟨hr, h0T⟩
      have hmr : MapsTo (fun r : ℝ => ((0 : ℝ), r)) T S := fun r hr => ⟨hS0.1, hr⟩
      have e1 := (HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x := (0 : ℝ)) hd
        (HasDerivWithinAt.prodMk (hasDerivWithinAt_id (0 : ℝ) (Icc 0 δ'))
          (hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ))) hml rfl).derivWithin
        (uniqueDiffOn_Icc hδ' 0 hS0.1)
      have e2 := (HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x := (0 : ℝ)) hd
        (HasDerivWithinAt.prodMk (hasDerivWithinAt_const (0 : ℝ) T (0 : ℝ))
          (hasDerivWithinAt_id (0 : ℝ) T)) hmr rfl).derivWithin (hT 0 h0T)
      simp only [Function.comp_def, id_eq] at e1 e2
      have := hKimm u hu 0 hS0.1 0 h0T
      rw [e1, e2, im_div_eq, show (DK u (1, 0)).re * (DK u (0, 1)).im -
        (DK u (1, 0)).im * (DK u (0, 1)).re = 0 from h, zero_div] at this
      exact this rfl
    have hpos := mul_pos_of_preconnected isPreconnected_Icc
      (((Complex.continuous_re.comp_continuousOn (hDK (1, 0))).mul
        (Complex.continuous_im.comp_continuousOn (hDK (0, 1)))).sub
        ((Complex.continuous_im.comp_continuousOn (hDK (1, 0))).mul
        (Complex.continuous_re.comp_continuousOn (hDK (0, 1))))) hcr
      (x := (0 : ℝ)) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv : _ →L[ℝ] ℂ)
    let ι' : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.symm : ℂ →L[ℝ] _)
    let z₀ : ℂ := a 0 (0, 0)
    have hz₀ : ∀ j ∈ ({0, 1} : Set ℝ), K (j, (0, 0)) = z₀ := fun j hj =>
      hK0 j (by rcases hj with rfl | rfl <;> simp) 0 h0T
    let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (G.strip e) R (Z z₀) :
        ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp (fderiv ℝ Z z₀)
    have hB : Function.Injective B := by
      have hm : Z z₀ ∈ R := by
        rw [← hz₀ 0 (by simp)]
        exact prod_mono_right Ioo_subset_Icc_self (hZm 0 ⟨le_rfl, zero_le_one⟩ _ h00).1
      exact (G.mfderivWithin_strip_injective e _ hm).comp (hZinj _)
    have hdet : ∀ j ∈ ({0, 1} : Set ℝ), coreDet (α j) (Icc 0 δ) 0 = (B.comp ι).det * cr j := by
      intro j hj
      have hjI : j ∈ Icc (0 : ℝ) 1 := by rcases hj with rfl | rfl <;> simp
      have hsubδ : Icc 0 δ'' ⊆ Icc 0 δ :=
        Icc_subset_Icc_right ((min_le_left _ _).trans (hδ'd.trans hdδ))
      have heq : ∀ q ∈ Icc 0 δ'' ×ˢ T, α j q = G.strip e (Z (K (j, q))) := fun q hq => by
        rw [hKe j hj q (hsub hq)]
        simp only [a, hZL]
        exact ((hσα j hj q ⟨⟨hq.1.1, hq.1.2.trans ((min_le_left _ _).trans hδ'd)⟩, hq.2⟩).1).symm
      have hmm : MapsTo (fun q => Z (K (j, q))) (Icc 0 δ'' ×ˢ T) R := fun q hq =>
        prod_mono_right Ioo_subset_Icc_self (hZm j hjI q hq).1
      have hKd := (hKj j hjI).differentiableOn (by simp) _ hS0
      have hgd : DifferentiableWithinAt ℝ (fun q => Z (K (j, q))) (Icc 0 δ'' ×ˢ T) (0, 0) :=
        (hZ.differentiable (by simp) _).comp_differentiableWithinAt _ (hKd.mono hsub)
      rw [coreDet, ← mfderivWithin_subset (prod_mono_left hsubδ) hu0.uniqueMDiffWithinAt
        ((hα j hj).mdifferentiableOn (by simp) _ ⟨hsubδ h00.1, h0T⟩),
        mfderivWithin_congr heq (heq _ h00)]
      have hc : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => G.strip e (Z (K (j, q))))
          (Icc 0 δ'' ×ˢ T) (0, 0) =
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (G.strip e) R (Z (K (j, (0, 0))))).comp
            (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q => Z (K (j, q)))
              (Icc 0 δ'' ×ˢ T) (0, 0)) :=
        mfderivWithin_comp ((0, 0) : ℝ × ℝ) (hstrip _ (hmm h00))
          (mdifferentiableWithinAt_iff_differentiableWithinAt.2 hgd) hmm hu0.uniqueMDiffWithinAt
      rw [mfderivWithin_eq_fderivWithin,
        show (fun q => Z (K (j, q))) = Z ∘ fun q => K (j, q) from rfl,
        fderiv_comp_fderivWithin _ (hZ.differentiable (by simp) _) (hKd.mono hsub) hu0,
        fderivWithin_subset hsub hu0 hKd] at hc
      change frameDet (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => G.strip e (Z (K (j, q))))
        (Icc 0 δ'' ×ˢ T) (0, 0)) = _
      rw [hc, hz₀ j hj]
      have hι : ∀ w : ℂ, ι (ι' w) = w := fun w =>
        Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.apply_symm_apply w
      show frameDet (B.comp (DK j)) = _
      rw [show B.comp (DK j) = (B.comp ι).comp (ι'.comp (DK j)) from
        ContinuousLinearMap.ext fun v => by simp [hι], frameDet_comp]
      congr 1
    have hne : (B.comp ι).det ≠ 0 := fun h =>
      (LinearMap.bot_lt_ker_of_det_eq_zero (f := (B.comp ι : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)).toLinearMap) h).ne' (LinearMap.ker_eq_bot.2
          (hB.comp Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.injective))
    rw [hdet 0 (by simp), hdet 1 (by simp), mul_mul_mul_comm]
    exact mul_pos (mul_self_pos.2 hne) hpos

end FurtherTheory.ColouredRelUnique
