/-
Small circles beside isotopic links give one isotopy class in a connected three-manifold.
-/
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.Skein.CoreComplement.Connected
import Canon.Lemmas.Skein.LinkingSign.Spectator0
import Canon.Lemmas.Skein.OrientedBandIsotopy
import Canon.Lemmas.Skein.Relative.BallSqueeze
import Canon.Lemmas.Skein.StripLoop
import Canon.Lemmas.Skein.TwistSurgery

/-!
# A small circle beside a link

Let `M` be a connected oriented three-manifold without boundary.  A link in `M` together with a
small flat circle in a coordinate ball which misses it gives an isotopy class which depends on the
isotopy class of the link alone: the ball is moved through the complement of the link, which is
connected, and along with an isotopy of the link.

Within one chart the ball is moved by the disc theorem.  From chart to chart the link is first made
thin, since only its centre lines are known to have a connected complement.

## Main results

* `FurtherTheory.SplitCircle.mk_append_eq`: all balls beside one link give the same class.
* `FurtherTheory.SplitCircle.SameBeside.of_isotopic`: so do balls beside isotopic links.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open Skein Homfly

noncomputable section

namespace FurtherTheory.SplitCircle

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
  {φ φ' : E3 → M}

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
/-- The parameters of the small circle lie in the standard ball. -/
theorem flatRing_mem_standardBall {s t : ℝ} (ht : |t| ≤ 1) :
    flatRing (2 * Real.pi * s, t) ∈ standardBall := by
  have h := tiltedBand_mem_standardBall 0 (s := s) ht
  simpa [tiltedBand, flatRing] using h

/-- A link and a small circle in a ball which misses it form a link. -/
theorem isBandFamily_append (hb : IsBandFamily I b) (hφ : IsOrientedBall o φ)
    (hd : Disjoint (φ '' standardBall) (bandSet b)) :
    IsBandFamily I (Fin.append b (circleBand φ)) := by
  have h : circleBand φ = fun _ q => φ (tiltedBand 0 q) := by
    funext i q
    simp [circleBand, tiltedBand, flatRing]
  refine hb.append (h ▸ SkeinModule.isBandFamily_comp_tiltedBand hφ 0) (hd.symm.mono_right ?_)
  rintro x ⟨i, s, t, ht, rfl⟩
  exact mem_image_of_mem φ (flatRing_mem_standardBall ht)

/-- A ball which moves without meeting a link carries its small circle along. -/
theorem mk_append_eq_of_family (hb : IsBandFamily I b) {G : ℝ → E3 → M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × E3) I ∞ fun p : ℝ × E3 => G p.1 p.2)
    (hball : ∀ u ∈ Icc (0 : ℝ) 1, IsOrientedBall o (G u))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (G u '' standardBall) (bandSet b))
    (h₀ : IsBandFamily I (Fin.append b (circleBand (G 0))))
    (h₁ : IsBandFamily I (Fin.append b (circleBand (G 1)))) :
    OrientedLinkClass.mk _ h₀ = OrientedLinkClass.mk _ h₁ := by
  refine Quotient.sound (OrientedFramedLink.isotopic_of_family _ _
    (F := fun u => Fin.append b (circleBand (G u)))
    (contMDiff_append_family (G := fun _ => b) (G' := fun u => circleBand (G u))
      (fun i => contMDiff_const_family (hb.1 i)) fun _ => ?_)
    (fun u hu => isBandFamily_append hb (hball u hu) (hd u hu)) rfl rfl)
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (p.1, flatRing (2 * Real.pi * p.2.1, p.2.2)) := by
    refine contDiff_fst.prodMk ?_
    unfold flatRing
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  exact hG.comp h.contMDiff

omit [IsManifold I ∞ M] in
/-- The class depends only on the values of the coordinate map on the standard ball. -/
theorem mk_append_congr (h : ∀ x ∈ standardBall, φ' x = φ x)
    (h₀ : IsBandFamily I (Fin.append b (circleBand φ)))
    (h₁ : IsBandFamily I (Fin.append b (circleBand φ'))) :
    OrientedLinkClass.mk _ h₀ = OrientedLinkClass.mk _ h₁ := by
  refine Quotient.sound (OrientedFramedLink.isotopic_of_eqOn_strip _ _ fun i s t ht => ?_)
  induction i using Fin.addCases with
  | left i => simp
  | right i =>
    simp only [Fin.append_right]
    exact h _ (flatRing_mem_standardBall ht)

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
/-- A homothety with factor at most one keeps the standard ball. -/
theorem smul_mem_standardBall {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {x : E3}
    (hx : x ∈ standardBall) : c • x ∈ standardBall := fun k => by
  show |c * x k| ≤ 3
  rw [abs_mul, abs_of_pos hc]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans (hx k)

/-- A shrunk coordinate ball is a coordinate ball. -/
theorem isOrientedBall_smul (hφ : IsOrientedBall o φ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    IsOrientedBall o fun x => φ (c • x) := by
  have h : IsOrientedBall (Manifold.Orientation.euclidean 3) fun x : E3 => c • x := by
    have h' := StripSurgery.isOrientedBall_loopChart 0 hc
    have e : StripSurgery.loopChart 0 c = fun x : E3 => c • x := by
      funext x; simp [StripSurgery.loopChart]
    rwa [e] at h'
  refine hφ.comp_euclidean h ?_
  rintro _ ⟨x, hx, rfl⟩
  exact smul_mem_standardBall hc hc1 hx

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
/-- The shrunk ball lies in the ball. -/
theorem disjoint_smul {K : Set M} (hd : Disjoint (φ '' standardBall) K) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) : Disjoint ((fun x => φ (c • x)) '' standardBall) K := by
  refine hd.mono_left ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_image_of_mem φ (smul_mem_standardBall hc hc1 hx)

/-- Shrinking the ball does not change the class. -/
theorem mk_append_smul (hb : IsBandFamily I b) (hφ : IsOrientedBall o φ)
    (hd : Disjoint (φ '' standardBall) (bandSet b)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    OrientedLinkClass.mk _ (isBandFamily_append hb hφ hd) =
      OrientedLinkClass.mk _ (isBandFamily_append hb (isOrientedBall_smul hφ hr hr1)
        (disjoint_smul hd hr hr1)) := by
  have h0 : (fun x => φ (((1 - (0 : ℝ)) + 0 * r) • x)) = φ := by funext x; simp
  have h1 : (fun x => φ (((1 - (1 : ℝ)) + 1 * r) • x)) = fun x => φ (r • x) := by funext x; simp
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) + u * r ∧ (1 - u) + u * r ≤ 1 := fun u hu => by
    refine ⟨?_, by linarith [mul_le_mul_of_nonneg_left hr1 hu.1]⟩
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · linarith [mul_pos h hr, hu.2]
  have key := mk_append_eq_of_family (o := o) hb (G := fun u x => φ (((1 - u) + u * r) • x))
    (hφ.1.comp (g := φ) (f := fun p : ℝ × E3 => ((1 - p.1) + p.1 * r) • p.2)
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × E3 => ((1 - p.1) + p.1 * r) • p.2).contMDiff)
    (fun u hu => isOrientedBall_smul hφ (hc u hu).1 (hc u hu).2)
    (fun u hu => disjoint_smul hd (hc u hu).1 (hc u hu).2)
    (by simpa only [h0] using isBandFamily_append hb hφ hd)
    (by simpa only [h1] using (isBandFamily_append hb (isOrientedBall_smul hφ hr hr1)
        (disjoint_smul hd hr hr1)))
  simpa only [h0, h1] using key

/-- A ball in the image of a chart, in the coordinates of the chart. -/
theorem exists_coordinates [T2Space M] {ψ : E3 → M} (hψ : IsOrientedBall o ψ)
    (hinj : Injective ψ) (hφ : IsOrientedBall o φ) (h : φ '' standardBall ⊆ range ψ) :
    ∃ f : E3 → E3, IsOrientedBall (Manifold.Orientation.euclidean 3) f ∧
      ∀ x ∈ standardBall, ψ (f x) = φ x := by
  have hloc := isLocalDiffeomorph_of_preserves hψ.1 hψ.2.1
  obtain ⟨φ₁, hφ₁, hφi, heq, hr⟩ :=
    hφ.exists_injective_range_subset hloc.isLocalHomeomorph.isOpenMap.isOpen_range h
  have hc : ∀ x, ψ (invFun ψ (φ₁ x)) = φ₁ x := fun x => invFun_eq (hr (mem_range_self x))
  have hs : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ fun x => invFun ψ (φ₁ x) := fun x =>
    (Manifold.contMDiffAt_invFun_of_isLocalDiffeomorph hloc hinj (hr (mem_range_self x))).comp x
      (hφ₁.1 x)
  refine ⟨fun x => invFun ψ (φ₁ x), ⟨hs, fun x => ?_, fun x _ y _ hxy => hφi ?_⟩,
    fun x hx => (hc x).trans (heq x hx)⟩
  · refine (hψ.2.1 _).of_comp_left (o'' := o) (g := ψ) ?_ (hψ.1.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    rw [show ψ ∘ (fun x => invFun ψ (φ₁ x)) = φ₁ from funext hc]
    exact hφ₁.2.1 x
  · rw [← hc x, ← hc y]
    exact congrArg ψ hxy

/-- Within the image of a chart which misses the link all balls give the same class. -/
theorem mk_append_eq_of_chart [T2Space M] (hb : IsBandFamily I b) {ψ : E3 → M}
    (hψ : IsOrientedBall o ψ) (hinj : Injective ψ) (hψb : Disjoint (range ψ) (bandSet b))
    (hφ : IsOrientedBall o φ) (hφ' : IsOrientedBall o φ') (h : φ '' standardBall ⊆ range ψ)
    (h' : φ' '' standardBall ⊆ range ψ) (h₀ : IsBandFamily I (Fin.append b (circleBand φ)))
    (h₁ : IsBandFamily I (Fin.append b (circleBand φ'))) :
    OrientedLinkClass.mk _ h₀ = OrientedLinkClass.mk _ h₁ := by
  obtain ⟨f, hf, hfe⟩ := exists_coordinates hψ hinj hφ h
  obtain ⟨g, hg, hge⟩ := exists_coordinates hψ hinj hφ' h'
  obtain ⟨Φ, ⟨Ψ, hΨ, -, hΨo, hΨ0, hΨ1, -⟩, hΦ⟩ := Manifold.exists_isPush_comp_eventuallyEq
    (o := Manifold.Orientation.euclidean 3) isOpen_univ isPreconnected_univ hf.1 hg.1 (hf.2.1 0)
    (hg.2.1 0) (mem_univ _) (mem_univ _)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hΦ
  have hdis : ∀ F : E3 → E3, Disjoint ((fun x => ψ (F x)) '' standardBall) (bandSet b) :=
    fun F => hψb.mono_left (by rintro _ ⟨x, -, rfl⟩; exact mem_range_self _)
  have hball' : ∀ {F : E3 → E3}, IsOrientedBall (Manifold.Orientation.euclidean 3) F →
      IsOrientedBall o fun x => ψ (F x) := fun hF => hF.comp hψ.1 hinj hψ.2.1
  obtain ⟨r, hr, hr1, hrε⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * 6 < ε :=
    ⟨min 1 (ε / 7), by positivity, min_le_left _ _, by
      nlinarith [min_le_right 1 (ε / 7)]⟩
  have hsmall : ∀ x ∈ standardBall, Φ (f (r • x)) = g (r • x) := fun x hx => by
    refine hball ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (norm_le_six_of_mem_standardBall hx) hr.le).trans_lt hrε
  have hfr := isOrientedBall_smul hf hr hr1
  have hΨs : ContMDiff 𝓘(ℝ, ℝ × E3) 𝓘(ℝ, E3) ∞ fun p : ℝ × E3 => Ψ p.1 (f (r • p.2)) :=
    hΨ.comp (f := fun p : ℝ × E3 => (p.1, f (r • p.2))) (contDiff_fst.contMDiff.prodMk
      (hf.1.comp (contDiff_snd.const_smul r).contMDiff))
  have hG : ∀ u, IsOrientedBall (Manifold.Orientation.euclidean 3) fun x => Ψ u (f (r • x)) :=
    fun u => hfr.comp (Ψ u).contMDiff (Ψ u).injective (hΨo u)
  calc OrientedLinkClass.mk _ h₀
      = OrientedLinkClass.mk _ (isBandFamily_append hb (hball' hf) (hdis f)) :=
        mk_append_congr hfe _ _
    _ = OrientedLinkClass.mk _ (isBandFamily_append hb (hball' hfr) (hdis _)) :=
        mk_append_smul hb (hball' hf) (hdis f) hr hr1
    _ = OrientedLinkClass.mk _ (isBandFamily_append hb (hball' (hG 0)) (hdis _)) :=
        mk_append_congr (fun x _ => congrArg ψ (hΨ0 _)) _ _
    _ = OrientedLinkClass.mk _ (isBandFamily_append hb (hball' (hG 1)) (hdis _)) :=
        mk_append_eq_of_family hb (G := fun u x => ψ (Ψ u (f (r • x)))) (hψ.1.comp hΨs)
          (fun u _ => hball' (hG u)) (fun u _ => hdis _) _ _
    _ = OrientedLinkClass.mk _ (isBandFamily_append hb
          (hball' (isOrientedBall_smul hg hr hr1)) (hdis _)) :=
        mk_append_congr (fun x hx => congrArg ψ ((hsmall x hx).symm.trans (hΨ1 _).symm)) _ _
    _ = OrientedLinkClass.mk _ (isBandFamily_append hb (hball' hg) (hdis g)) :=
        (mk_append_smul hb (hball' hg) (hdis g) hr hr1).symm
    _ = OrientedLinkClass.mk _ h₁ := (mk_append_congr hge _ _).symm

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
/-- A thinner band lies in the band. -/
theorem bandSet_thinBand_mono {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) :
    bandSet (thinBand v b) ⊆ bandSet (thinBand w b) := by
  rintro x ⟨i, s, t, ht, rfl⟩
  have hw : 0 < w := hv.trans_le hvw
  refine ⟨i, s, v / w * t, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (div_pos hv hw)]
    exact mul_le_one₀ ((div_le_one hw).2 hvw) (abs_nonneg _) ht
  · rw [thinBand_apply, thinBand_apply, ← mul_assoc, mul_div_cancel₀ _ hw.ne']

/-- The width of the link does not matter while the ball misses it. -/
theorem mk_append_thinBand (hb : IsBandFamily I b) (hφ : IsOrientedBall o φ) {v w : ℝ}
    (hv : 0 < v) (hvw : v ≤ w) (hw : w ≤ 1)
    (hd : Disjoint (φ '' standardBall) (bandSet (thinBand w b)))
    (h₀ : IsBandFamily I (Fin.append (thinBand w b) (circleBand φ)))
    (h₁ : IsBandFamily I (Fin.append (thinBand v b) (circleBand φ))) :
    OrientedLinkClass.mk _ h₀ = OrientedLinkClass.mk _ h₁ := by
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, v ≤ (1 - u) * w + u * v ∧ (1 - u) * w + u * v ≤ w := fun u hu =>
    ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  refine Quotient.sound (OrientedFramedLink.isotopic_of_family _ _
    (F := fun u => Fin.append (thinBand ((1 - u) * w + u * v) b) (circleBand φ))
    (contMDiff_append_family (G := fun u => thinBand ((1 - u) * w + u * v) b)
      (G' := fun _ => circleBand φ) (fun i => ?_) fun i => contMDiff_const_family ?_)
    (fun u hu => isBandFamily_append (hb.thinBand (hv.trans_le (hc u hu).1)
      ((hc u hu).2.trans hw)) hφ (hd.mono_right
        (bandSet_thinBand_mono (hv.trans_le (hc u hu).1) (hc u hu).2))) (by simp) (by simp))
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (p.2.1, ((1 - p.1) * w + p.1 * v) * p.2.2) := by fun_prop
    have h2 : (fun p : ℝ × ℝ × ℝ => thinBand ((1 - p.1) * w + p.1 * v) b i p.2) =
        b i ∘ fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) * w + p.1 * v) * p.2.2) := by
      funext p
      exact thinBand_apply ..
    rw [h2]
    exact (hb.1 i).comp h1.contMDiff
  · simpa using h₁.1 (Fin.natAdd n i)

/-- A ball shrinks into every open set about its centre. -/
theorem exists_smul_image_subset (hφ : IsOrientedBall o φ) {V : Set M} (hV : IsOpen V)
    (h0 : φ 0 ∈ V) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (fun x => φ (r • x)) '' standardBall ⊆ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hV.preimage hφ.1.continuous) 0 h0
  refine ⟨min 1 (ε / 7), by positivity, min_le_left _ _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine hball ?_
  have hr : 0 < min 1 (ε / 7) := by positivity
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
  have := mul_le_mul_of_nonneg_left (norm_le_six_of_mem_standardBall hx) hr.le
  nlinarith [min_le_right 1 (ε / 7)]

/-- Around a point off the cores of a link there is a chart which misses thin bands. -/
theorem exists_chart_disjoint [T2Space M] [BoundarylessManifold I M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) {x : M}
    (hx : ∀ i s, b i (s, 0) ≠ x) :
    ∃ (w : ℝ) (ψ : E3 → M), 0 < w ∧ w ≤ 1 ∧ IsOrientedBall o ψ ∧ Injective ψ ∧ ψ 0 = x ∧
      Disjoint (range ψ) (bandSet (thinBand w b)) := by
  obtain ⟨w, h0, h1, hd⟩ := exists_pos_forall_disjoint_thinBand hb (K := {x})
    isClosed_singleton hx
  have hcl : IsClosed (bandSet (thinBand w b)) :=
    FramedLink.isClosed_coe (⟨_, n, _, hb.thinBand h0 h1, rfl⟩ : FramedLink I M)
  obtain ⟨ψ, hψ, hinj, hψo, hψ0, hr⟩ := exists_contMDiff_injective_preserves o hE
    (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
    (hcl.isOpen_compl.mem_nhds (disjoint_singleton_left.1 (hd w h0 le_rfl)))
  exact ⟨w, ψ, h0, h1, ⟨hψ, hψo, hinj.injOn⟩, hinj, hψ0, disjoint_left.2 fun y hy => hr hy⟩

/-- A link may be made thinner and the ball be taken inside an open set about its centre, without
a change of the class. -/
theorem exists_mk_append_eq_of_mem [T2Space M] (hb : IsBandFamily I b)
    (hφ : IsOrientedBall o φ) {w v : ℝ} (hv : 0 < v) (hvw : v ≤ w) (hw : w ≤ 1)
    (hd : Disjoint (φ '' standardBall) (bandSet (thinBand w b))) {V : Set M} (hV : IsOpen V)
    (h0 : φ 0 ∈ V) (h₀ : IsBandFamily I (Fin.append (thinBand w b) (circleBand φ))) :
    ∃ (φ₁ : E3 → M) (h₁ : IsBandFamily I (Fin.append (thinBand v b) (circleBand φ₁))),
      IsOrientedBall o φ₁ ∧ φ₁ '' standardBall ⊆ V ∧
      OrientedLinkClass.mk _ h₀ = OrientedLinkClass.mk _ h₁ := by
  obtain ⟨r, hr, hr1, hrV⟩ := exists_smul_image_subset hφ hV h0
  have hdv := hd.mono_right (bandSet_thinBand_mono (b := b) hv hvw)
  have hbv := hb.thinBand hv (hvw.trans hw)
  exact ⟨_, isBandFamily_append hbv (isOrientedBall_smul hφ hr hr1) (disjoint_smul hdv hr hr1),
    isOrientedBall_smul hφ hr hr1, hrV,
    (mk_append_thinBand hb hφ hv hvw hw hd h₀ (isBandFamily_append hbv hφ hdv)).trans
      (mk_append_smul hbv hφ hdv hr hr1)⟩

/-- **In a connected three-manifold all balls beside a link give the same class.** -/
theorem mk_append_eq [T2Space M] [BoundarylessManifold I M] [PreconnectedSpace M]
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (hφ : IsOrientedBall o φ)
    (hφ' : IsOrientedBall o φ') (hd : Disjoint (φ '' standardBall) (bandSet b))
    (hd' : Disjoint (φ' '' standardBall) (bandSet b)) :
    OrientedLinkClass.mk _ (isBandFamily_append hb hφ hd) =
      OrientedLinkClass.mk _ (isBandFamily_append hb hφ' hd') := by
  let P : M → M → Prop := fun x y => ∀ (φ φ' : E3 → M) (w w' : ℝ)
    (h₀ : IsBandFamily I (Fin.append (thinBand w b) (circleBand φ)))
    (h₁ : IsBandFamily I (Fin.append (thinBand w' b) (circleBand φ'))),
    IsOrientedBall o φ → IsOrientedBall o φ' → 0 < w → w ≤ 1 → 0 < w' → w' ≤ 1 →
    Disjoint (φ '' standardBall) (bandSet (thinBand w b)) →
    Disjoint (φ' '' standardBall) (bandSet (thinBand w' b)) → φ 0 = x → φ' 0 = y →
    OrientedLinkClass.mk _ h₀ = OrientedLinkClass.mk _ h₁
  have hoff : ∀ {x : M}, x ∈ (⋃ i, range fun s : ℝ => b i (s, 0))ᶜ ↔ ∀ i s, b i (s, 0) ≠ x := by
    simp
  have h0 : (0 : E3) ∈ standardBall := fun k => by simp
  have hmem : ∀ {φ : E3 → M}, Disjoint (φ '' standardBall) (bandSet b) →
      φ 0 ∈ (⋃ i, range fun s : ℝ => b i (s, 0))ᶜ := fun h => hoff.2 fun i s e =>
    disjoint_left.1 h (mem_image_of_mem _ h0) ⟨i, s, 0, by simp, e⟩
  have key : ∀ {x y : M}, x ∈ (⋃ i, range fun s : ℝ => b i (s, 0))ᶜ →
      y ∈ (⋃ i, range fun s : ℝ => b i (s, 0))ᶜ → P x y := by
    refine fun hx hy => (hb.isPreconnected_compl_cores o hE).induction₂ P (fun x hx => ?_)
      (fun x y z hx hy hz hxy hyz => ?_) (fun x y _ _ h => ?_) hx hy
    · obtain ⟨v, ψ, hv, hv1, hψ, hinj, rfl, hψv⟩ := exists_chart_disjoint o hE hb (hoff.1 hx)
      have hV : IsOpen (range ψ) :=
        (isLocalDiffeomorph_of_preserves hψ.1 hψ.2.1).isLocalHomeomorph.isOpenMap.isOpen_range
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (mem_range_self 0))] with y hy
      rintro φ φ' w w' h₀ h₁ hφ hφ' hw hw1 hw' hw1' hd hd' hx rfl
      obtain ⟨φ₁, h₂, hφ₁, hr₁, e₁⟩ := exists_mk_append_eq_of_mem (v := min v (min w w')) hb
        hφ (by positivity) ((min_le_right _ _).trans (min_le_left _ _)) hw1 hd hV
        (hx ▸ mem_range_self 0) h₀
      obtain ⟨φ₂, h₃, hφ₂, hr₂, e₂⟩ := exists_mk_append_eq_of_mem (v := min v (min w w')) hb
        hφ' (by positivity) ((min_le_right _ _).trans (min_le_right _ _)) hw1' hd' hV hy h₁
      exact e₁.trans ((mk_append_eq_of_chart (hb.thinBand (by positivity)
        ((min_le_left _ _).trans hv1)) hψ hinj (hψv.mono_right (bandSet_thinBand_mono
          (by positivity) (min_le_left _ _))) hφ₁ hφ₂ hr₁ hr₂ h₂ h₃).trans e₂.symm)
    · intro φ φ' w w' h₀ h₁ hφ hφ' hw hw1 hw' hw1' hd hd' hx hz
      obtain ⟨v, ψ, hv, hv1, hψ, -, hψ0, hψv⟩ := exists_chart_disjoint o hE hb (hoff.1 hy)
      have hdv := hψv.mono_left (image_subset_range ψ standardBall)
      have h₂ := isBandFamily_append (hb.thinBand hv hv1) hψ hdv
      exact (hxy φ ψ w v h₀ h₂ hφ hψ hw hw1 hv hv1 hd hdv hx hψ0).trans
        (hyz ψ φ' v w' h₂ h₁ hψ hφ' hv hv1 hw' hw1' hdv hd' hψ0 hz)
    · intro φ φ' w w' h₀ h₁ hφ hφ' hw hw1 hw' hw1' hd hd' hx hy
      exact (h φ' φ w' w h₁ h₀ hφ' hφ hw' hw1' hw hw1 hd' hd hy hx).symm
  have e : thinBand 1 b = b := thinBand_one b
  simpa only [e] using key (hmem hd) (hmem hd') φ φ' 1 1
    (by rw [e]; exact isBandFamily_append hb hφ hd)
    (by rw [e]; exact isBandFamily_append hb hφ' hd') hφ hφ' one_pos le_rfl one_pos le_rfl
    (by rwa [e]) (by rwa [e]) rfl rfl

/-- Small circles beside two links give one class, whichever balls are taken. -/
def SameBeside (o : Manifold.Orientation I M) {n n' : ℕ} (b : Fin n → ℝ × ℝ → M)
    (b' : Fin n' → ℝ × ℝ → M) : Prop :=
  ∀ (φ φ' : E3 → M) (h₀ : IsBandFamily I (Fin.append b (circleBand φ)))
    (h₁ : IsBandFamily I (Fin.append b' (circleBand φ'))), IsOrientedBall o φ →
    IsOrientedBall o φ' → Disjoint (φ '' standardBall) (bandSet b) →
    Disjoint (φ' '' standardBall) (bandSet b') →
    OrientedLinkClass.mk _ h₀ = OrientedLinkClass.mk _ h₁

variable {n' n'' : ℕ} {b' : Fin n' → ℝ × ℝ → M} {b'' : Fin n'' → ℝ × ℝ → M}

/-- The relation is symmetric. -/
theorem SameBeside.symm (h : SameBeside o b b') : SameBeside o b' b :=
  fun φ φ' h₀ h₁ hφ hφ' hd hd' => (h φ' φ h₁ h₀ hφ' hφ hd' hd).symm

/-- The relation is transitive on links. -/
theorem SameBeside.trans [T2Space M] [BoundarylessManifold I M] (hE : Module.finrank ℝ E = 3)
    (hb' : IsBandFamily I b') (h : SameBeside o b b') (h' : SameBeside o b' b'') :
    SameBeside o b b'' := fun φ φ' h₀ h₁ hφ hφ' hd hd' => by
  obtain ⟨ψ, hψ, -, hψd⟩ := exists_isOrientedBall_disjoint o hE
    (⟨_, n', b', hb', rfl⟩ : FramedLink I M)
    (BoundarylessManifold.isInteriorPoint (I := I) (x := φ 0)) univ_mem
  have hd'' : Disjoint (ψ '' standardBall) (bandSet b') := hψd.mono_left (image_subset_range _ _)
  have h₂ := isBandFamily_append hb' hψ hd''
  exact (h φ ψ h₀ h₂ hφ hψ hd hd'').trans (h' ψ φ' h₂ h₁ hψ hφ' hd'' hd')

/-- The relation holds between a link and itself, in a connected three-manifold. -/
theorem SameBeside.refl [T2Space M] [BoundarylessManifold I M] [PreconnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) :
    SameBeside o b b := fun _ _ _ _ hφ hφ' hd hd' => mk_append_eq hE hb hφ hφ' hd hd'

/-- The relation does not see the numbering of the components nor the exchange of the edges of
the bands. -/
theorem SameBeside.of_renumbering [T2Space M] [BoundarylessManifold I M] [PreconnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b)
    (σ : Fin n ≃ Fin n') {e : Fin n → ℝ} (he : ∀ i, |e i| = 1)
    (h : ∀ i s t, b i (s, t) = b' (σ i) (s, e i * t)) : SameBeside o b b' := by
  have hset : bandSet b ⊆ bandSet b' := by
    rintro x ⟨i, s, t, ht, rfl⟩
    exact ⟨σ i, s, e i * t, by rwa [abs_mul, he, one_mul], (h i s t).symm⟩
  intro φ φ' h₀ h₁ hφ hφ' hd hd'
  refine (mk_append_eq hE hb hφ hφ' hd (hd'.mono_right hset)).trans (Quotient.sound
    (Relation.EqvGen.rel _ _ ⟨fun _ => Fin.append b (circleBand φ'),
      finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin 1))).trans finSumFinEquiv),
      Fin.append e fun _ => 1, fun i => contMDiff_const_family (?_ : ContMDiff _ I ∞ _),
      fun _ _ => isBandFamily_append hb hφ' (hd'.mono_right hset), fun i => ?_, rfl,
      fun i s t => ?_⟩))
  · exact (isBandFamily_append hb hφ' (hd'.mono_right hset)).1 i
  · induction i using Fin.addCases <;> simp [he]
  · induction i using Fin.addCases with
    | left i => simp [h]
    | right i => simp

omit [IsManifold I ∞ M] in
/-- A closed set which misses a link misses the links of an isotopy near it. -/
theorem eventually_disjoint_bandSet {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) {K : Set M} (hK : IsClosed K) {u : ℝ}
    (hd : Disjoint K (bandSet (F u))) :
    ∀ᶠ v in 𝓝 u, v ∈ Icc (0 : ℝ) 1 → Disjoint K (bandSet (F v)) := by
  have h : ∀ᶠ v in 𝓝 u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ i, F v i q ∉ K :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq =>
      eventually_all.2 fun i => (hF i).continuousAt.eventually_mem
        (hK.isOpen_compl.mem_nhds fun hx => disjoint_left.1 hd hx ⟨i, q.1, q.2, abs_le.2 hq.2, rfl⟩)
  filter_upwards [h] with v hv hv01
  rw [disjoint_right]
  rintro x ⟨i, s, t, ht, rfl⟩ hx
  refine hv (Int.fract s, t) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩ i ?_
  have hper : Function.Periodic (fun s => F v i (s, t)) 1 := fun s => (hfam v hv01).2.1 i s t
  have h1 := hper.sub_int_mul_eq ⌊s⌋ (x := s)
  rw [mul_one] at h1
  exact h1 ▸ hx

/-- The relation holds along an isotopy of bands. -/
theorem SameBeside.of_family [T2Space M] [BoundarylessManifold I M] [PreconnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) : SameBeside o (F 0) (F 1) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact fun φ => isEmptyElim (φ 0)
  refine isPreconnected_Icc.induction₂ (fun u v => SameBeside o (F u) (F v)) (fun u hu => ?_)
    (fun u v w _ hv _ => SameBeside.trans hE (hfam v hv)) (fun u v _ _ => SameBeside.symm)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  obtain ⟨ψ, hψ, -, hψd⟩ := exists_isOrientedBall_disjoint o hE
    (⟨_, n, F u, hfam u hu, rfl⟩ : FramedLink I M)
    (BoundarylessManifold.isInteriorPoint (I := I) (x := x₀)) univ_mem
  have hψu : Disjoint (ψ '' standardBall) (bandSet (F u)) :=
    hψd.mono_left (image_subset_range _ _)
  have hcl : IsClosed (ψ '' standardBall) :=
    (isCompact_standardBall.image hψ.1.continuous).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_disjoint_bandSet (fun i => (hF i).continuous) hfam hcl hψu)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u hε)]
    with v hv hvε φ φ' h₀ h₁ hφ hφ' hd hd'
  have hseg : ∀ x ∈ Icc (0 : ℝ) 1, u + x * (v - u) ∈ Icc (0 : ℝ) 1 ∧
      dist (u + x * (v - u)) u < ε := fun x hx => by
    refine ⟨⟨by nlinarith [hx.1, hx.2, hu.1, hv.1], by nlinarith [hx.1, hx.2, hu.2, hv.2]⟩, ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans_lt hvε
  have hψv : Disjoint (ψ '' standardBall) (bandSet (F v)) := hball hvε hv
  refine (mk_append_eq hE (hfam u hu) hφ hψ hd hψu).trans
    ((Quotient.sound (OrientedFramedLink.isotopic_of_family _ _
      (F := fun x => Fin.append (F (u + x * (v - u))) (circleBand ψ))
      (contMDiff_append_family (G := fun x => F (u + x * (v - u))) (G' := fun _ => circleBand ψ)
        (fun i => ?_) fun i => contMDiff_const_family ?_)
      (fun x hx => isBandFamily_append (hfam _ (hseg x hx).1) hψ
        (hball (hseg x hx).2 (hseg x hx).1)) (by simp) (by simp))).trans
    (mk_append_eq hE (hfam v hv) hψ hφ' hψv hd'))
  · exact (hF i).comp (f := fun p : ℝ × ℝ × ℝ => (u + p.1 * (v - u), p.2))
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (u + p.1 * (v - u), p.2)).contMDiff
  · simpa using (isBandFamily_append (hfam u hu) hψ hψu).1 (Fin.natAdd n i)

/-- **Small circles beside isotopic links give one class**, in a connected three-manifold. -/
theorem SameBeside.of_isotopic [T2Space M] [BoundarylessManifold I M] [PreconnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {L L' : OrientedFramedLink I M}
    (h : L.Isotopic L') : SameBeside o L.2.1 L'.2.1 := by
  induction h with
  | rel L L' h =>
    obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := h
    exact h0 ▸ (SameBeside.of_family o hE hF hfam).trans hE (hfam 1 (right_mem_Icc.2 zero_le_one))
      (SameBeside.of_renumbering o hE (hfam 1 (right_mem_Icc.2 zero_le_one)) σ he h1)
  | refl L => exact SameBeside.refl o hE L.2.2
  | symm L L' _ h => exact h.symm
  | trans L L' L'' _ _ h h' => exact h.trans hE L'.2.2 h'

end FurtherTheory.SplitCircle
