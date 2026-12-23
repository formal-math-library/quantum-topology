/-
Punctures of a surface as the ends of maps of a half plane.
-/
import Canon.Lemmas.Surface.FlatCover.SphereDevelopment
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.Punctured
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Punctures as ends

Let `S` be a closed surface without finitely many points. A map of a left half plane to `S` that
leaves every compact set at its end converges there to a puncture. If such maps are open and
periodic and, with a compact set, cover the surface, then every puncture is the end of one, which
fills out a punctured neighbourhood.

## Main results

* `Published2.Links.HalfTranslation.exists_tendsto_puncture`: the end is a puncture.
* `Published2.Links.HalfTranslation.exists_map_eq_nhdsNE`: every puncture is an end.
-/

open Complex Filter Set Topology

namespace Published2.Links.HalfTranslation

/-- A preconnected set in the union of open sets, any two of which are disjoint or equal, lies in
one of them. -/
theorem exists_subset_of_isPreconnected {κ Y : Type*} [TopologicalSpace Y] {U : κ → Set Y}
    {s : Set Y} (hs : IsPreconnected s) (hne : s.Nonempty) (hU : ∀ i, IsOpen (U i))
    (hd : ∀ i j, (U i ∩ U j).Nonempty → U i = U j) (hsub : s ⊆ ⋃ i, U i) : ∃ i, s ⊆ U i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨i, hs.subset_left_of_subset_union (hU i) (v := ⋃ j : {j // U j ≠ U i}, U j)
    (isOpen_iUnion fun j => hU j) (disjoint_left.2 fun y hy hy' => ?_) (fun y hy => ?_) ⟨x, hx, hi⟩⟩
  · obtain ⟨⟨j, hj⟩, hyj⟩ := mem_iUnion.1 hy'
    exact hj (hd j i ⟨y, hyj, hy⟩)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
    by_cases h : U j = U i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {R : ℝ}

/-- **The end is a puncture.** A map of a left half plane to the surface that leaves every compact
set at its end converges to a puncture. -/
theorem exists_tendsto_puncture [CompactSpace Sbar] [T2Space Sbar] (hι : IsOpenEmbedding ι)
    (hfin : (range ι)ᶜ.Finite) {P : ℂ → S} (hP : ContinuousOn P {ζ | ζ.re < R})
    (hK : ∀ K : Set S, IsCompact K → ∀ᶠ ζ in comap re atBot, P ζ ∉ K) :
    ∃ y ∉ range ι, Tendsto (ι ∘ P) (comap re atBot) (𝓝 y) := by
  -- far out the map lies in any given neighbourhood of the punctures
  have key : ∀ W : Set Sbar, IsOpen W → (range ι)ᶜ ⊆ W → ∀ᶠ ζ in comap re atBot, ι (P ζ) ∈ W :=
    fun W hW hsub => (hK _ (hι.isInducing.isCompact_preimage' hW.isClosed_compl.isCompact
      (compl_subset_comm.1 hsub))).mono fun ζ hζ => by simpa using hζ
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  obtain ⟨r, hr⟩ : ∃ r < R, ∀ ζ : ℂ, ζ.re < r → ι (P ζ) ∈ ⋃ y : ↥(range ι)ᶜ, U y := by
    obtain ⟨t, ht, hsub⟩ := key (⋃ y : ↥(range ι)ᶜ, U y) (isOpen_iUnion fun y => (hU y).2)
      fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, (hU y).1⟩
    obtain ⟨r, hr⟩ := mem_atBot_sets.1 ht
    exact ⟨min r (R - 1), (min_le_right _ _).trans_lt (by linarith), fun ζ hζ =>
      hsub (hr _ (hζ.le.trans (min_le_left _ _)))⟩
  obtain ⟨hrR, hr⟩ := hr
  -- the map is connected, so it lies near one puncture
  obtain ⟨y, hy⟩ := exists_subset_of_isPreconnected (s := (ι ∘ P) '' {ζ : ℂ | ζ.re < r})
    (U := fun y : ↥(range ι)ᶜ => U y)
    ((convex_halfSpace_re_lt r).isPreconnected.image _ (hι.continuous.comp_continuousOn
      (hP.mono fun ζ (hζ : ζ.re < r) => hζ.trans hrR)))
    ⟨_, mem_image_of_mem _ (show ((r - 1 : ℝ) : ℂ).re < r by simp)⟩ (fun y => (hU y).2)
    (fun y y' ⟨z, hz, hz'⟩ => by
      rw [show y = y' from Subtype.ext (by_contra fun h =>
        disjoint_left.1 (hUd y.2 y'.2 h) hz hz')]) (image_subset_iff.2 hr)
  refine ⟨y, y.2, fun N hN => ?_⟩
  obtain ⟨N', hN', hN'o, hyN'⟩ := mem_nhds_iff.1 hN
  have h2 := key (N' ∪ ⋃ y' ∈ (range ι)ᶜ \ {(y : Sbar)}, U y')
    (hN'o.union (isOpen_biUnion fun y' _ => (hU y').2)) fun y' hy' => by
      rcases eq_or_ne y' y with rfl | hne
      · exact Or.inl hyN'
      · exact Or.inr (mem_biUnion (⟨hy', hne⟩ : y' ∈ (range ι)ᶜ \ {(y : Sbar)}) (hU y').1)
  rw [mem_map]
  filter_upwards [h2, preimage_mem_comap (Iio_mem_atBot r)] with ζ h hζ
  refine h.elim (fun h => hN' h) fun h => ?_
  obtain ⟨y', hy', h'⟩ := mem_iUnion₂.1 h
  exact absurd (hy (mem_image_of_mem _ hζ)) (disjoint_left.1 (hUd hy'.1 y.2 hy'.2) h')

/-- Every point of the closed surface is the centre of a chart. -/
theorem exists_chart_eq_zero {g p : ℕ} (hS : Surface.IsPuncturedSurface ι g p) (y : Sbar) :
    ∃ e : OpenPartialHomeomorph Sbar ℂ, y ∈ e.source ∧ e y = 0 := by
  obtain ⟨D, Q, -, -, -, hQ, ⟨f⟩⟩ := hS.1
  have hs : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪ (Q : Set (Surface.standard g)))ᶜ = univ := by
    simp [Finset.card_eq_zero.1 hQ]
  let f' : Sbar ≃ₜ Surface.standard g :=
    f.trans ((Homeomorph.setCongr hs).trans (Homeomorph.Set.univ _))
  obtain ⟨e, he⟩ := Surface.StandardModel.exists_chart g (f' y)
  let k := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  exact ⟨f'.toOpenPartialHomeomorph.trans
    (e.transHomeomorph (k.trans (Homeomorph.subRight (k (e (f' y)))))), ⟨mem_univ _, he⟩,
    sub_self _⟩

/-- Every point of the closed surface has small punctured neighbourhoods that are connected. -/
theorem exists_isPreconnected_nhdsNE {g p : ℕ} (hS : Surface.IsPuncturedSurface ι g p) {y : Sbar}
    {V : Set Sbar} (hV : V ∈ 𝓝 y) :
    ∃ W ∈ 𝓝[≠] y, W ⊆ V \ {y} ∧ IsPreconnected W ∧ W.Nonempty := by
  obtain ⟨e, hy, h0⟩ := exists_chart_eq_zero hS y
  have ht : (0 : ℂ) ∈ e.target := h0 ▸ e.map_source hy
  have hy0 : e.symm 0 = y := h0 ▸ e.left_inv hy
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds ht)
    ((e.continuousAt_symm ht).preimage_mem_nhds (hy0.symm ▸ hV)))
  refine ⟨e.symm '' (Metric.ball 0 r \ {0}), ?_, ?_, (isPreconnected_ball_diff_center hr).image _
    (e.continuousOn_symm.mono fun u hu => (hsub hu.1).1), ?_⟩
  · refine insert_mem_nhds_iff.1 (mem_of_superset (hy0 ▸ e.symm.image_mem_nhds ht
      (Metric.ball_mem_nhds 0 hr)) ?_)
    rintro _ ⟨u, hu, rfl⟩
    by_cases h : u = 0
    · exact Or.inl (h ▸ hy0)
    · exact Or.inr (mem_image_of_mem _ ⟨hu, h⟩)
  · rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
    exact ⟨(hsub hu).2, fun h => hu0 (by rw [← e.right_inv (hsub hu).1, h, h0]; rfl)⟩
  · exact ⟨_, mem_image_of_mem _ (show ((r / 2 : ℝ) : ℂ) ∈ Metric.ball 0 r \ {0} from
      ⟨by simpa [abs_of_pos hr] using half_lt_self hr, by simp [hr.ne']⟩)⟩

/-- **Every puncture is an end.** Let open periodic maps `P i` of the half plane `re ζ < R` to the
surface leave every compact set at their ends, have equal or disjoint images of `re ζ < r`, and
cover the surface by these images and a compact set. Then every puncture `y` is the end of one of
them, which fills out a punctured neighbourhood of `y`. -/
theorem exists_map_eq_nhdsNE {g p : ℕ} (hS : Surface.IsPuncturedSurface ι g p) {κ : Type*}
    {P : κ → ℂ → S} (hP : ∀ i ζ, ζ.re < R → map (P i) (𝓝 ζ) = 𝓝 (P i ζ))
    (hK : ∀ i, ∀ K : Set S, IsCompact K → ∀ᶠ ζ in comap re atBot, P i ζ ∉ K)
    (hper : ∀ i, ∃ T : ℝ, 0 < T ∧ ∀ ζ, ζ.re < R → P i (ζ + T * I) = P i ζ) {r : ℝ} (hr : r < R)
    (hd : ∀ i j ζ ζ', ζ.re < r → ζ'.re < r → P i ζ = P j ζ' →
      P i '' {ζ | ζ.re < r} = P j '' {ζ | ζ.re < r})
    (hcov : ∃ K : Set S, IsCompact K ∧ ∀ x ∉ K, ∃ i ζ, ζ.re < r ∧ P i ζ = x) {y : Sbar}
    (hy : y ∉ range ι) : ∃ i, map (ι ∘ P i) (comap re atBot) = 𝓝[≠] y := by
  obtain ⟨hT, hι, hfin, -⟩ := id hS
  have := hT.compactSpace
  have := hT.t2Space
  obtain ⟨K, hKc, hcov⟩ := hcov
  have hPc : ∀ i, ContinuousOn (P i) {ζ | ζ.re < R} := fun i ζ hζ =>
    ContinuousAt.continuousWithinAt (hP i ζ hζ).le
  -- a connected punctured neighbourhood lies in one image
  obtain ⟨W, hW, hWsub, hWc, hWne⟩ := exists_isPreconnected_nhdsNE hS (y := y)
    (V := (ι '' K)ᶜ ∩ ((range ι)ᶜ \ {y})ᶜ) (inter_mem
      ((hKc.image hι.continuous).isClosed.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩)
      ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  have hopen : ∀ i, IsOpen (P i '' {ζ | ζ.re < r}) := fun i => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hP i ζ (lt_trans hζ hr) ▸ image_mem_map ((isOpen_Iio.preimage continuous_re).mem_nhds hζ)
  obtain ⟨i, hi⟩ : ∃ i, W ⊆ ι '' (P i '' {ζ | ζ.re < r}) := by
    refine exists_subset_of_isPreconnected hWc hWne (fun i => hι.isOpenMap _ (hopen i)) ?_
      fun w hw => ?_
    · rintro i j ⟨_, ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩, ⟨_, ⟨ζ', hζ', rfl⟩, h⟩⟩
      exact congrArg _ (hd i j ζ ζ' hζ hζ' (hι.injective h.symm))
    · obtain ⟨⟨hwK, hwι⟩, hwy⟩ := hWsub hw
      obtain ⟨x, rfl⟩ : w ∈ range ι := by_contra fun h => hwι ⟨h, hwy⟩
      obtain ⟨i, ζ, hζ, rfl⟩ := hcov x fun hx => hwK (mem_image_of_mem _ hx)
      exact mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_image_of_mem _ hζ)⟩
  have hge : 𝓝[≠] y ≤ map (ι ∘ P i) (comap re atBot) := fun T hT => by
    obtain ⟨t, ht, hsub⟩ := mem_map.1 hT
    obtain ⟨b, hb⟩ := mem_atBot_sets.1 ht
    obtain ⟨T₀, hT₀, hper⟩ := hper i
    have hB : IsCompact (P i '' (Icc (min b r) r ×ℂ Icc 0 T₀)) :=
      (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
        ((hPc i).mono fun ζ hζ => lt_of_le_of_lt hζ.1.2 hr)
    filter_upwards [hW, nhdsWithin_le_nhds ((hB.image hι.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩)] with w hw hwB
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩ := hi hw
    by_cases h : ζ.re < min b r
    · exact hsub (hb _ (h.le.trans (min_le_left _ _)))
    have hp : Function.Periodic (fun t : ℝ => P i (ζ.re + t * I)) T₀ := fun t => by
      simpa [add_mul, add_assoc] using hper (ζ.re + t * I) (by simpa using lt_trans hζ hr)
    obtain ⟨t, ht, hte⟩ := hp.exists_mem_Ico₀ hT₀ ζ.im
    simp only [re_add_im] at hte
    have hmem : (ζ.re + t * I : ℂ) ∈ Icc (min b r) r ×ℂ Icc 0 T₀ := by
      rw [mem_reProdIm, show (ζ.re + t * I : ℂ).re = ζ.re by simp,
        show (ζ.re + t * I : ℂ).im = t by simp]
      exact ⟨⟨not_lt.1 h, le_of_lt hζ⟩, ht.1, ht.2.le⟩
    exact absurd ⟨_, ⟨_, hmem, hte.symm⟩, rfl⟩ hwB
  obtain ⟨y', -, hlim⟩ := exists_tendsto_puncture hι hfin (hPc i) (hK i)
  have : (𝓝[≠] y).NeBot := neBot_iff.2 fun h => by
    obtain ⟨W, -, hW, -, w, hw⟩ := exists_isPreconnected_nhdsNE hS (y := y)
      (V := {y}) (by rw [← insert_empty_eq, insert_mem_nhds_iff, h]; exact mem_bot)
    exact (hW hw).2 (hW hw).1
  obtain rfl : y = y' :=
    tendsto_nhds_unique (f := id) (l := 𝓝[≠] y) nhdsWithin_le_nhds (hge.trans hlim)
  exact ⟨i, le_antisymm (tendsto_nhdsWithin_iff.2
    ⟨hlim, Eventually.of_forall fun ζ h => hy ⟨_, h⟩⟩) hge⟩

end Published2.Links.HalfTranslation
