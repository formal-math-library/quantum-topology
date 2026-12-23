/-
The differential of the pair of the cores and the slid family vanishes.
-/
import Canon.Lemmas.FloerAnalysis.HS.ModelCycle
import Canon.Lemmas.FloerAnalysis.HS.PairedGenerators
import Canon.Lemmas.FloerAnalysis.HS.Proofs.NiceInputs
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleData
import Canon.Lemmas.FloerAnalysis.HS.SlideNiceModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.HS.NiceModelAdmissible

/-!
# The top generator of a slide is a cycle

Each core crosses the slid circle of its place twice and no other.  The cores
and the family of the nice model, isotopic to the slid one, realise the model, so invariance under
isotopy and the counts in nice diagrams give that the differential of the cores and the slid
family is zero.

## Main results

* `FloerAnalysis.HS.SlideBase.ncard_core_inter_slidFamily`: two crossings in every place.
* `FloerAnalysis.HS.SlideBase.holdsForGenericPath_hatDifferential_eq_zero`: the differential.
-/

noncomputable section

open Set Function Filter Topology
open FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.HS.SlideBase

open _root_.FloerAnalysis _root_.FloerAnalysis.HS _root_.FloerAnalysis.HS.SlideBase
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- A core on the pants is a round circle. -/
theorem range_coreCurve_kept : range (B.coreCurve B.kept) =
    B.chart '' roundCircle B.shape.keptLeft B.shape.keptRight := by
  rw [B.range_coreCurve, B.shell_kept, range_roundBand_core _ B.shape.kept_lt B.δ_pos]

/-- The core of the old hole is a round circle. -/
theorem range_coreCurve_slid : range (B.coreCurve B.slid) =
    B.chart '' roundCircle B.shape.oldLeft B.shape.oldRight := by
  rw [B.range_coreCurve, B.shell_slid, range_roundBand_core _ B.shape.old_lt B.δ_pos]

/-- A slid circle off the pants is the graph of a sine. -/
private theorem slidFamily_band {l : Fin D.d} (hl : ¬(l = B.kept ∨ l = B.slid)) :
    B.slidFamily l = bandCurve B.band (1 / 8, 0) l := by
  rw [slidFamily, movingFamily, if_neg hl, Real.smoothTransition.one, one_mul]

/-- A slid circle on the pants is round. -/
private theorem range_slidFamily_pants {l : Fin D.d} (hl : l = B.kept ∨ l = B.slid) :
    range (B.slidFamily l) =
      B.chart '' roundCircle (B.movingLeft 1 l) (B.movingRight 1 l) := by
  rw [slidFamily, movingFamily, if_pos hl, range_comp, range_roundCurve (B.movingLeft_spec 1 l).1]

/-- Round circles of the window with ends in order meet as their diameters say. -/
private theorem ncard_image_inter {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hsub : roundCircle a b ⊆ B.window) (hsub' : roundCircle c d ⊆ B.window) (h1 : a < c)
    (h2 : c < b) (h3 : b < d) :
    (B.chart '' roundCircle a b ∩ B.chart '' roundCircle c d).ncard = 2 := by
  rw [← range_roundCurve hab, ← range_roundCurve hcd, ← range_comp, ← range_comp]
  obtain ⟨x, y, hy, hx, hx', he⟩ := exists_comp_roundCurve_meet B.isDisc.injOn h1 h2 h3
    (by rw [range_roundCurve hab]; exact hsub.trans B.window_subset)
    (by rw [range_roundCurve hcd]; exact hsub'.trans B.window_subset)
  rw [he, ncard_pair fun h => ?_]
  have := congrArg Complex.im (B.isDisc.injOn hx hx' h)
  simp only at this
  linarith

/-- Round circles of the window which are disjoint have disjoint images. -/
private theorem disjoint_image {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hsub : roundCircle a b ⊆ B.window) (hsub' : roundCircle c d ⊆ B.window)
    (h : Disjoint (range (roundCurve a b)) (range (roundCurve c d))) :
    Disjoint (B.chart '' roundCircle a b) (B.chart '' roundCircle c d) := by
  rw [range_roundCurve hab, range_roundCurve hcd] at h
  exact disjoint_image_image fun z hz w hw he => disjoint_left.1 h hz
    (B.isDisc.injOn (B.window_subset (hsub hz)) (B.window_subset (hsub' hw)) he ▸ hw)

/-- **A core crosses the slid circle of its place twice and no other.** -/
theorem ncard_core_inter_slidFamily (i j : Fin D.d) :
    (i ≠ j → Disjoint (range (B.coreCurve i)) (range (B.slidFamily j))) ∧
      (i = j → (range (B.coreCurve i) ∩ range (B.slidFamily j)).ncard = 2) := by
  have h0v : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hv : |((1 : ℝ) / 8, (0 : ℝ)).1| + |((1 : ℝ) / 8, (0 : ℝ)).2| < 1 := by norm_num
  have hcore : ∀ l, (l = B.kept ∨ l = B.slid) → range (B.coreCurve l) ⊆ B.chart '' B.window := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
    have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
    rintro l (rfl | rfl)
    · rw [B.range_coreCurve_kept, ← range_roundCurve B.shape.kept_lt]
      exact image_mono (B.range_roundCurve_subset_window B.shape.kept_lt
        (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩))
    · rw [B.range_coreCurve_slid, ← range_roundCurve B.shape.old_lt]
      exact image_mono (B.range_roundCurve_subset_window B.shape.old_lt
        (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inl (Or.inr ⟨by linarith, by linarith⟩)))
  by_cases hi : i = B.kept ∨ i = B.slid <;> by_cases hj : j = B.kept ∨ j = B.slid
  · obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
    have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
    have hT := Real.smoothTransition.one
    have hwin : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
        roundCircle a b ⊆ B.window := fun hab ha hb => by
      rw [← range_roundCurve hab]; exact B.range_roundCurve_subset_window hab ha hb
    have hk := hwin B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩)
    have ho := hwin B.shape.old_lt (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    have hs := fun l => hwin (B.movingLeft_spec 1 l).1 (B.movingLeft_spec 1 l).2.1
      (B.movingLeft_spec 1 l).2.2
    have ek : B.movingLeft 1 B.kept = B.shape.keptLeft + B.δ / 8 ∧
        B.movingRight 1 B.kept = B.shape.keptRight + B.δ / 8 := by
      simp [movingLeft, movingRight, hT]
    have es : B.movingLeft 1 B.slid = B.shape.oldLeft + B.δ / 8 ∧
        B.movingRight 1 B.slid = B.shape.outRight - B.δ / 8 := by
      simp [movingLeft, movingRight, hT, B.kept_ne.symm]
    have hne := B.kept_ne
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp only [ne_eq, not_true_eq_false, hne, hne.symm, not_false_eq_true, IsEmpty.forall_iff,
        forall_const, true_and, and_true] <;>
      rw [B.range_slidFamily_pants (by simp)] <;>
      simp only [B.range_coreCurve_kept, B.range_coreCurve_slid]
    · exact B.ncard_image_inter B.shape.kept_lt (B.movingLeft_spec 1 _).1 hk (hs _)
        (by rw [ek.1]; linarith) (by rw [ek.1]; linarith) (by rw [ek.2]; linarith)
    · exact B.disjoint_image B.shape.kept_lt (B.movingLeft_spec 1 _).1 hk (hs _)
        (disjoint_roundCurve (by rw [es.1]; linarith) B.shape.kept_lt (by rw [es.2]; linarith))
    · exact B.disjoint_image B.shape.old_lt (B.movingLeft_spec 1 _).1 ho (hs _)
        (disjoint_roundCurve_of_lt B.shape.old_lt (by rw [ek.1]; linarith)
          (B.movingLeft_spec 1 _).1)
    · exact B.ncard_image_inter B.shape.old_lt (B.movingLeft_spec 1 _).1 ho (hs _)
        (by rw [es.1]; linarith) (by rw [es.1]; linarith) (by rw [es.2]; linarith)
  · refine ⟨fun _ => ?_, fun h => absurd (h ▸ hi) hj⟩
    rw [B.slidFamily_band hj]
    exact ((B.disjoint_bandCurve_window hv (not_or.1 hj).1 (not_or.1 hj).2).mono_right
      (hcore i hi)).symm
  · refine ⟨fun _ => ?_, fun h => absurd (h ▸ hj) hi⟩
    refine Disjoint.mono_right ?_ (B.disjoint_bandCurve_window h0v (not_or.1 hi).1 (not_or.1 hi).2)
    rw [slidFamily, movingFamily, if_pos hj, range_comp]
    exact image_mono (B.range_moving_subset 1 j)
  · rw [B.slidFamily_band hj, coreCurve]
    refine ⟨fun hij => disjoint_left.2 fun x hx hx' => ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := (B.isBandFamily.range_bandCurve _ _).subset hx
      exact hij ((B.band_mem_bandCurve hv (by simp [wave])).1 hx').1.symm
    · rintro rfl
      have hband := B.isBandFamily.isBand i
      have hset : range (bandCurve B.band 0 i) ∩ range (bandCurve B.band (1 / 8, 0) i) =
          {B.band i (0, 0), B.band i (π, 0)} := by
        ext x
        constructor
        · rintro ⟨hx, hx'⟩
          obtain ⟨t, rfl⟩ := (B.isBandFamily.range_bandCurve _ _).subset hx
          have hw := ((B.band_mem_bandCurve hv (by simp [wave])).1 hx').2
          simp only [wave, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at hw ⊢
          obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (show Real.sin t = 0 by linarith)
          have hper : Periodic (fun s => B.band i (s, (0 : ℝ))) (2 * π) := fun s =>
            hband.periodic s 0
          rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
          · refine Or.inl ?_
            have := hper.int_mul m 0
            simp only [zero_add] at this
            rw [← this, ← hk]
            push_cast
            ring_nf
          · refine Or.inr ?_
            have := hper.int_mul m π
            show _ = B.band i (π, 0)
            rw [← this, ← hk]
            push_cast
            ring_nf
        · rintro (rfl | rfl) <;>
            refine ⟨(B.band_mem_bandCurve h0v (by simp)).2 ⟨rfl, by simp [wave]⟩,
              (B.band_mem_bandCurve hv (by simp)).2 ⟨rfl, by simp [wave]⟩⟩
      rw [hset, ncard_pair fun h => ?_]
      obtain ⟨-, k, hk⟩ := hband.injective (0, 0) (π, 0) (by simp) (by simp) h
      simp only [zero_sub] at hk
      have hk' : ((2 * k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
        push_cast
        exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have := Int.cast_inj.1 hk'
      omega

/-- **The differential of the cores and the slid family is zero** for generic paths, given
invariance under isotopy and the counts in nice diagrams. -/
theorem holdsForGenericPath_hatDifferential_eq_zero
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hnice : ∀ (N : PointedDiagram) (A : AnalyticData N),
      Manifold3.IsNiceDiagram (univ : Set N.Surface) N.lower N.upper (range N.w) →
      A.HoldsForGenericPath fun J => ∀ (x y : N.Generator)
        (φ : WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper)) x.1 y.1),
      IsWFree (range ∘ N.lower) (range ∘ N.upper) N.w φ →
      IsMaslovIndex (range ∘ N.lower) (range ∘ N.upper) φ 1 →
        (∀ f, FloerAnalysis.IsDomain (range ∘ N.lower) (range ∘ N.upper) φ f →
            (IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 2 x.1 y.1 f) →
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper)) x.1 y.1)
              (_ : FloerAnalysis.IsDomain (range ∘ N.lower) (range ∘ N.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.lower))
              (torus (range ∘ N.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, FloerAnalysis.IsDomain (range ∘ N.lower) (range ∘ N.upper) φ f ∧
            (IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.lower))
            (torus (range ∘ N.upper)) x.1 y.1 φ = ∅))
    {c : Fin 4 → Fin D.d → Circle → D.Surface} {hc : ∀ a, IsDiagramFamily D (c a)}
    {hx : ∀ a b, a ≠ b → CurveFamily.Crosses (c a) (c b)}
    {h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
      range (c i m) ∩ range (c j m') ∩ range (c l m'') = ∅}
    (h1 : c 1 = B.coreCurve) (h2 : c 2 = B.slidFamily) (hw : range D.w ⊆ K)
    (hadm : (familiesQuadruple D c hc hx h3).IsAdmissible)
    (data : AnalyticData ((familiesQuadruple D c hc hx h3).pair 1 2 (by decide))) :
    data.HoldsForGenericPath fun J =>
      ((familiesQuadruple D c hc hx h3).pair 1 2 (by decide)).hatDifferential J = 0 := by
  classical
  obtain ⟨e, he⟩ := B.eventually_isPictureSmall.exists
  have hcore : IsDiagramFamily D B.coreCurve := h1 ▸ hc 1
  have hslid : IsDiagramFamily D B.slidFamily := h2 ▸ hc 2
  obtain ⟨R⟩ := B.nonempty_realisation he hw hcore hslid
  set N := withCircles hcore (B.isDiagramFamily_niceFamily he hw hslid)
    (B.crosses_core_niceFamily he)
  obtain ⟨dataN⟩ := Diag.nonempty_analyticData N
  refine R.holdsForGenericPath_eq_zero (fun x y φ f hf hw hμ hpos =>
      isEmptyPolygon_of_class R.isNiceDiagram x y φ f hf hw hμ hpos)
    (hnice N dataN R.isNiceDiagram) (z := (∅ : Finset D.Surface)) (z' := (∅ : Finset D.Surface))
    (hiso _ N ∅ ∅ (by simp) (hadm.pair _) R.isAdmissible ?_ data dataN) ?_
  · refine ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, by simp, ?_, ?_⟩
    · exact ⟨fun i p => c 1 i p.2, fun i => ((hc 1).isSmoothEmbedding i).contMDiff.comp
        contMDiff_snd, rfl, congrArg (fun a => range (range ∘ a)) h1,
        fun _ _ => ⟨fun i => ⟨(hc 1).isSmoothEmbedding i, by
          simp only [Finset.coe_empty, union_empty]
          exact disjoint_left.2 fun x hx hx' => by
            obtain ⟨k, rfl⟩ := hx'
            exact (hc 1).w_notMem k (mem_iUnion.2 ⟨i, hx⟩)⟩, (hc 1).disjoint⟩⟩
    · simpa [h2] using isSmoothCircleIsotopy_mono (B.isSmoothCircleIsotopy_niceFamily he) hw
  · have hd : D.d = Fintype.card {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} + 2 := by
      have := Fintype.card_congr R.idx
      simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at this
      have : N.d = D.d := rfl
      omega
    rw [← hd]
    refine natCard_generator_of_paired (fun i j hij => ?_) fun i => ?_
    · show Disjoint (range (c 1 i)) (range (c 2 j))
      rw [h1, h2]
      exact (B.ncard_core_inter_slidFamily i j).1 hij
    · show (range (c 1 i) ∩ range (c 2 i)).ncard = 2
      rw [h1, h2]
      exact (B.ncard_core_inter_slidFamily i i).2 rfl

end FurtherProofs.RationalSurgery.FloerAnalysis.HS.SlideBase

end
