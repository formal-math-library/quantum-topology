import Canon.Bridge.Proofs.CassonGordon.Discs
import Canon.Bridge.Proofs.Waldhausen.Sweep.Labels
import Canon.Bridge.Proofs.Waldhausen.Sweep.LevelBand
import Canon.Lemmas.Skein.ChartFamily
import Canon.Published2.SweepoutLabel

/-!
# Labels of a sweep

In the proof of Waldhausen's theorem on splittings of the three-sphere the levels of a height on a
surface in space, the zero set of a function `G`, are labelled by the sides of the surface: a
regular level has the label of a side when it contains a loop that spans a singular disc in the side
and none in the surface.  In the official definition the level contains a curve that bounds a smooth
embedded disc in the side and no disc in the surface.  By Dehn's lemma the labels are the same.

## Main results

* `Published2.Links.Waldhausen.hasLabelAt_nonneg_iff`, `hasLabelAt_nonpos_iff`: for one level.
* `Published2.Links.Waldhausen.hasLabel_nonneg_iff`, `hasLabel_nonpos_iff`: for a height.
-/

open Canon Canon.Chartwise Function Manifold3.Sweep Metric Set Topology WaldhausenSphere
  WaldhausenSphere.Sweep
open scoped ContDiff Manifold

noncomputable section

namespace Published2.Links.Waldhausen

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- The core of a band that is null in the part where the function is nonnegative bounds a smooth
disc there. -/
theorem boundsDiscIn_core (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hS : IsCompact {x | h x = 0})
    (a : Band h) (hn : a.IsNullIn {x | 0 ≤ h x}) :
    BoundingDiscs.BoundsDiscIn {x | 0 < h x} a.core := by
  obtain ⟨F, hF, hF0, hF1⟩ := hn
  obtain ⟨e, he, he', hsrc, hsign, hrim⟩ := exists_meridianChart_of_isCompact_zeros hh hreg
    hS (r := 1 / 2) (R := 2) (by norm_num)
    (by norm_num) one_lt_two a.contMDiffOn a.injOn a.exists_leftInverse a.map_eq_zero hF
    (fun z hz => hF0 hz) fun z hz => hF1 (mem_sphere_zero_iff_norm.2 hz)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ e.source := fun z hz => hsrc ⟨hz, rfl⟩
  have hincl : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ fun z : ℂ => (z, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  let f (z : ℂ) : N := e (z, 0)
  refine ⟨f '' closedBall 0 1, ⟨f, ⟨{z | (z, (0 : ℝ)) ∈ e.source},
    e.open_source.preimage hincl.continuous, hmem, he.comp hincl.contMDiffOn fun z hz => hz⟩,
    fun z hz w hw hzw => congrArg Prod.fst (e.injOn (hmem z hz) (hmem w hw) hzw),
    fun z hz => ?_, rfl, hrim⟩, ?_⟩
  · refine Skein.injective_mfderiv_of_eventually_leftInverse (g := fun x => (e.symm x).1)
      (((he.contMDiffAt (e.open_source.mem_nhds (hmem z hz))).comp z
        hincl.contMDiffAt).mdifferentiableAt (by simp))
      ((contDiff_fst.contMDiff.contMDiffAt.comp _ (he'.contMDiffAt
        (e.open_target.mem_nhds (e.map_source (hmem z hz))))).mdifferentiableAt (by simp)) ?_
    filter_upwards [hincl.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (hmem z hz))] with w hw
    exact congrArg Prod.fst (e.left_inv hw)
  · rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
    refine (hsign _ (hmem z hz)).1.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 => hn ?_)
    exact hrim.subset ⟨z, mem_sphere_zero_iff_norm.2 h1, rfl⟩

variable {G : RegularFunction} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {a : ℝ}

/-- Where two functions in space are transverse to their levels. -/
private theorem isRegularValueOn_iff (hg : ContDiff ℝ ∞ g) :
    Manifold.IsRegularValueOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (G.toFun x, g x)) (0, a) univ ↔
      ∀ x, G.toFun x = 0 → g x = a →
        Surjective ((fderiv ℝ G.toFun x).prod (fderiv ℝ g x)) := by
  have hd (x) := (G.contDiff.differentiable (by simp) x).prodMk (hg.differentiable (by simp) x)
  have hf (x) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (G.toFun x, g x)) x =
      (fderiv ℝ G.toFun x).prod (fderiv ℝ g x) := by
    rw [mfderiv_eq_fderiv]
    exact (G.contDiff.differentiable (by simp) x).fderiv_prodMk (hg.differentiable (by simp) x)
  constructor
  · intro h x hx hxa
    exact hf x ▸ (h x trivial (Prod.ext hx hxa)).2
  · intro h x _ hx
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    exact ⟨(hd x).mdifferentiableAt, (hf x).symm ▸ h x h1 h2⟩

/-- The labels for a side `0 < H` of the zero set of `G`. -/
private theorem hasLabelAt_iff_of_zeros (hY : IsCompact {x | G.toFun x = 0}) (hg : ContDiff ℝ ∞ g)
    (H : RegularFunction) (hH : ∀ x, H.toFun x = 0 ↔ G.toFun x = 0) :
    HasLabelAt G g a {x | 0 ≤ H.toFun x} ↔
      HasSweepoutLabel G.toFun g 0 a {x | 0 < H.toFun x} := by
  have hHs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H.toFun := H.contDiff.contMDiff
  have hHr (x) (hx : H.toFun x = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H.toFun x ≠ 0 := by
    rw [mfderiv_eq_fderiv]
    exact H.fderiv_ne_zero x hx
  have hset : {x | H.toFun x = 0} = {x | G.toFun x = 0} := Set.ext hH
  constructor
  · rintro ⟨hreg, u, hu, hi, hua, hn, hs⟩
    obtain ⟨b, hb⟩ := exists_band_of_level G hY hg hreg hu hi hua
    let b' : Band H.toFun := { b with map_eq_zero := fun z hz => (hH _).2 (b.map_eq_zero z hz) }
    have hnull : b'.IsNullIn {x | 0 ≤ H.toFun x} :=
      hs.of_image_subset hu hi (b.contMDiffOn.continuousOn.mono fun z hz =>
        Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)) hb.subset
    refine ⟨(isRegularValueOn_iff hg).2 hreg, u '' sphere 0 1, ?_, ?_, fun hbd => hn ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hua z hz
    · exact hb ▸ boundsDiscIn_core hHs hHr (hset ▸ hY) b' hnull
    · exact CassonGordon.exists_disc_of_boundsDisk hbd hu (mapsTo_image _ _)
        fun z hz => (hua z hz).1
  · rintro ⟨hreg, C, hC, ⟨D, ⟨f, ⟨U, -, hU, hf⟩, hi, -, rfl, rfl⟩, hDU⟩, hbd⟩
    have hfc : ContinuousOn f (closedBall 0 1) := hf.continuousOn.mono hU
    refine ⟨(isRegularValueOn_iff hg).1 hreg, f, hfc.mono sphere_subset_closedBall,
      hi.mono sphere_subset_closedBall, fun z hz => hC (mem_image_of_mem f hz), ?_, f, hfc,
      fun z hz => ?_, fun _ _ => rfl⟩
    · rintro ⟨F, hF, hFS, hFf⟩
      have := CassonGordon.boundsDisk_of_disc (h := G.toFun) G.contDiff.contMDiff (fun x hx => by
        rw [mfderiv_eq_fderiv]
        exact G.fderiv_ne_zero x hx) hF hFS
        ((hi.mono sphere_subset_closedBall).congr hFf.symm)
      rw [hFf.image_eq] at this
      exact hbd this
    · by_cases h : f z ∈ f '' sphere 0 1
      · exact ((hH _).2 (hC h).1).ge
      · exact le_of_lt (α := ℝ) (hDU ⟨mem_image_of_mem f hz, h⟩)

/-- **Labels of the level `a` by the closed side `0 ≤ G`** are the official labels of the pair of
levels `(0, a)` of `G` and `g` by the open side `0 < G`, for every smooth height `g` and every `G`
with compact regular zero set. -/
theorem hasLabelAt_nonneg_iff (hY : IsCompact {x | G.toFun x = 0}) (hg : ContDiff ℝ ∞ g) :
    HasLabelAt G g a {x | 0 ≤ G.toFun x} ↔
      HasSweepoutLabel G.toFun g 0 a {x | 0 < G.toFun x} :=
  hasLabelAt_iff_of_zeros hY hg G fun _ => Iff.rfl

/-- **Labels of the level `a` by the closed side `G ≤ 0`** are the official labels of the pair of
levels `(0, a)` of `G` and `g` by the open side `G < 0`. -/
theorem hasLabelAt_nonpos_iff (hY : IsCompact {x | G.toFun x = 0}) (hg : ContDiff ℝ ∞ g) :
    HasLabelAt G g a {x | G.toFun x ≤ 0} ↔
      HasSweepoutLabel G.toFun g 0 a {x | G.toFun x < 0} := by
  have h := hasLabelAt_iff_of_zeros (a := a) hY hg ⟨fun x => -G.toFun x, G.contDiff.neg,
    fun x hx => by simpa using G.fderiv_ne_zero x (neg_eq_zero.1 hx)⟩ fun _ => neg_eq_zero
  simpa only [Left.nonneg_neg_iff, Left.neg_pos_iff] using h

/-- A height has the label of a side when some pair of levels has it officially. -/
theorem hasLabel_nonneg_iff (hY : IsCompact {x | G.toFun x = 0}) (hg : ContDiff ℝ ∞ g) :
    HasLabel G g {x | 0 ≤ G.toFun x} ↔
      ∃ a, HasSweepoutLabel G.toFun g 0 a {x | 0 < G.toFun x} :=
  exists_congr fun _ => hasLabelAt_nonneg_iff hY hg

/-- A height has the label of the other side when some pair of levels has it officially. -/
theorem hasLabel_nonpos_iff (hY : IsCompact {x | G.toFun x = 0}) (hg : ContDiff ℝ ∞ g) :
    HasLabel G g {x | G.toFun x ≤ 0} ↔
      ∃ a, HasSweepoutLabel G.toFun g 0 a {x | G.toFun x < 0} :=
  exists_congr fun _ => hasLabelAt_nonpos_iff hY hg

end Published2.Links.Waldhausen
