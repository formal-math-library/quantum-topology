/-
The two halves of a band that joins the ends of two bands through a ball.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Planar
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.FurtherTheory.ClasperFusion.HalfBand
import Canon.Lemmas.FurtherTheory.ClasperFusion.JoinedArcs
import Canon.Lemmas.FurtherTheory.ClasperFusion.LinkedCores

/-!
# Joining two bands

Two bands of a surface in an oriented three-manifold are prolonged by narrow strips inside their
leaves, and a diffeomorphism with support off the bands carries the strip of the second band to the
end of that of the first.  The two prolonged bands are then the halves of one band.

## Main results

* `FurtherTheory.ClasperFusion.exists_joined_halves`: the diffeomorphism.
* `FurtherTheory.ClasperFusion.exists_joinedBand`: the band that joins two bands of Hopf-linked
  leaves, with its full width outside the ball of the link.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFusion

/-- The open box around a band and the strip beyond its end, up to the hole of the leaf. -/
def longBox : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧ 17 / 10 < p.2.re ∧ p.2.re < 24 / 5 ∧ |p.2.im| < 11 / 5}

theorem isOpen_longBox : IsOpen longBox := by
  have h1 : Continuous fun p : ℝ × ℂ => |p.1| := continuous_fst.abs
  have h2 : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have h3 : Continuous fun p : ℝ × ℂ => |p.2.im| :=
    (Complex.continuous_im.comp continuous_snd).abs
  exact (isOpen_lt h1 continuous_const).and ((isOpen_lt continuous_const h2).and
    ((isOpen_lt h2 continuous_const).and (isOpen_lt h3 continuous_const)))

theorem stdBand_subset_longBox : Clasper.stdBand ⊆ longBox := fun p ⟨h1, h2, h3, h4⟩ =>
  ⟨by rw [h1]; norm_num, by linarith, by linarith, by linarith⟩

/-- The rectangle in which the strip beyond the end of a band runs. -/
def stripBox : Set (ℝ × ℂ) :=
  {p | p.1 = 0 ∧ 16 / 5 ≤ p.2.re ∧ p.2.re ≤ 21 / 5 ∧ |p.2.im| ≤ 21 / 10}

theorem stripBox_subset_longBox : stripBox ⊆ longBox := fun p ⟨h1, h2, h3, h4⟩ =>
  ⟨by rw [h1]; norm_num, by linarith, by linarith, by linarith⟩

theorem isCompact_stripBox : IsCompact stripBox := by
  have h2 : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have h3 : Continuous fun p : ℝ × ℂ => |p.2.im| :=
    (Complex.continuous_im.comp continuous_snd).abs
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq continuous_fst continuous_const).inter
      ((isClosed_le continuous_const h2).inter
        ((isClosed_le h2 continuous_const).inter (isClosed_le h3 continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℂ)) (r := 8)).subset fun p hp => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, h1, norm_zero]
    refine max_le (by norm_num) ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    rw [abs_of_nonneg (by linarith : 0 ≤ p.2.re)]
    linarith

theorem prolong_mem_longBox {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {p : ℝ × ℂ} (hp : p ∈ halfBand) :
    prolong η p ∈ longBox :=
  (prolong_mem hη hη1 hp).elim (fun h => stdBand_subset_longBox h) fun h =>
    stripBox_subset_longBox ⟨h.1, h.2.1.le, h.2.2.1, h.2.2.2.1⟩

/-- The strip beyond the end of a band lies in the annulus of the leaf. -/
theorem stdFlip_mem_stdAnnulus {p : ℝ × ℂ} (hp : p ∈ stripBox) :
    Clasper.stdFlip false p ∈ Clasper.stdAnnulus := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have e1 : (Clasper.stdFlip false p).2.re = 26 / 5 - p.2.re := by simp [Clasper.stdFlip]
  have e2 : |(Clasper.stdFlip false p).2.im| = |p.2.im| := by simp [Clasper.stdFlip]
  have e3 : (Clasper.stdFlip false p).1 = 0 := by simp [Clasper.stdFlip, h1]
  generalize Clasper.stdFlip false p = q at e1 e2 e3
  have h0 : Clasper.slotRotInv 0 q = q := by
    refine Prod.ext rfl ?_
    simp [Clasper.slotRotInv, Clasper.slotDir]
  refine ⟨⟨e3, ?_, fun k => ?_⟩, ?_⟩
  · rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_abs q.2.im, abs_nonneg p.2.im]
  · show (Clasper.slotRotInv k q).2.re ≤ 2
    rcases eq_or_ne k 0 with rfl | hk
    · rw [h0]
      linarith
    · have h5 := Clasper.re_slotRotInv_le hk q
      have h6 : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [h0, e2] at h5
      nlinarith [abs_nonneg p.2.im]
  · refine le_trans ?_ (Complex.re_le_norm q.2)
    linarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Joining two bands.** -/
theorem exists_joined_halves {f g : ℝ × ℂ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f longBox)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g longBox)
    (hfo : ∀ p ∈ longBox, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o f p)
    (hgo : ∀ p ∈ longBox, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o g p)
    (hfi : InjOn f longBox) (hgi : InjOn g longBox)
    (hfg : ∀ p ∈ longBox, ∀ q ∈ longBox, f p ≠ g q)
    {W : Set M} (hW : IsOpen W) (hWc : IsPreconnected W) (hfW : f (0, 21 / 5) ∈ W)
    (hgW : g (0, 21 / 5) ∈ W) (hWf : ∀ p ∈ Clasper.stdBand, f p ∉ W)
    (hWg : ∀ p ∈ Clasper.stdBand, g p ∉ W) :
    ∃ (η : ℝ) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M), 0 < η ∧ η ≤ 1 / 2 ∧ o.Preserves o Φ ∧
      (∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ x ∉ K, Φ x = x) ∧
      (∃ r > 0, ∀ q : ℝ × ℂ, |q.1| < r → |q.2.re - 13 / 5| < r → |q.2.im| < 11 / 5 →
        f (prolong η q) = Φ (g (prolong η (Clasper.stdFlip false q)))) ∧
      ∀ q ∈ halfBand, ∀ q' ∈ halfBand, f (prolong η q) = Φ (g (prolong η q')) →
        q.2.re = 13 / 5 ∧ q' = Clasper.stdFlip false q := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 21 / 5 := ⟨_, rfl⟩
  have hcc : ((c : ℝ) : ℂ) = 21 / 5 := by rw [hc]; push_cast; rfl
  obtain ⟨Φ, hΦ, ⟨K, hK, hKW, hΦK⟩, hgerm, hcore⟩ := exists_joining isOpen_longBox (a := 2) (c := c)
    (fun t ht => ⟨by norm_num, by
      simp only [Complex.ofReal_re]
      linarith [ht.1], by
      simp only [Complex.ofReal_re]
      linarith [ht.2, hc.le], by norm_num⟩) (by norm_num [hc]) hf hg hfo hgo hfi hgi hfg hW hWc
    (by rwa [hcc]) (by rwa [hcc])
  have hΦW : ∀ x ∉ W, Φ x = x := fun x hx => hΦK x fun h => hx (hKW h)
  obtain ⟨ρ, hρ, hρ1, hger⟩ : ∃ ρ > 0, ρ ≤ 1 / 2 ∧ ∀ z : ℝ × ℂ, ‖z‖ < ρ →
      Φ (g (z.1, c - z.2)) = f (z.1, c + z.2) := by
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 hgerm
    exact ⟨min ρ (1 / 2), lt_min hρ (by norm_num), min_le_right _ _, fun z hz =>
      h (by simpa using hz.trans_le (min_le_left _ _))⟩
  -- no point of a band lies on the other prolonged band
  have hbf : ∀ p ∈ Clasper.stdBand, ∀ q ∈ longBox, f p ≠ Φ (g q) := fun p hp q hq h =>
    hfg p (stdBand_subset_longBox hp) q hq
      (Φ.injective ((hΦW _ (hWf p hp)).trans h))
  have hbg : ∀ p ∈ longBox, ∀ q ∈ Clasper.stdBand, f p ≠ Φ (g q) := fun p hp q hq h =>
    hfg p hp q (stdBand_subset_longBox hq) (by rw [h, hΦW _ (hWg q hq)])
  -- the strips are so narrow that they meet only near their ends
  let m : ℝ × ℂ → ℝ := fun p => min (p.2.re - 16 / 5) |p.2.im|
  have hm : Continuous m := ((Complex.continuous_re.comp continuous_snd).sub continuous_const).min
    (Complex.continuous_im.comp continuous_snd).abs
  let far : ℝ × ℂ → ℝ := fun p => ‖p - (0, (c : ℂ))‖
  have hfar : Continuous far := by fun_prop
  obtain ⟨δ, hδ, hδm⟩ : ∃ δ > 0, ∀ p ∈ stripBox, ∀ q ∈ stripBox, f p = Φ (g q) →
      m p < δ → m q < δ → far p < ρ ∧ far q < ρ := by
    let F : (ℝ × ℂ) × ℝ × ℂ → M × M := fun z => (f z.1, Φ (g z.2))
    have hF : ContinuousOn F (stripBox ×ˢ stripBox) :=
      ((hf.continuousOn.mono stripBox_subset_longBox).comp continuousOn_fst fun z hz => hz.1).prodMk
        (Φ.continuous.comp_continuousOn ((hg.continuousOn.mono stripBox_subset_longBox).comp
          continuousOn_snd fun z hz => hz.2))
    have hZ : IsCompact ((stripBox ×ˢ stripBox) ∩ F ⁻¹' diagonal M ∩
        {z | ρ ≤ max (far z.1) (far z.2)}) :=
      (isCompact_stripBox.prod isCompact_stripBox).of_isClosed_subset
        ((hF.preimage_isClosed_of_isClosed (isCompact_stripBox.prod isCompact_stripBox).isClosed
          isClosed_diagonal).inter (isClosed_le continuous_const (by fun_prop)))
        (inter_subset_left.trans inter_subset_left)
    obtain ⟨δ, hδ, h⟩ := hZ.exists_forall_le' (f := fun z => max (m z.1) (m z.2)) (a := 0)
      (by fun_prop) (by
        rintro ⟨p, q⟩ ⟨⟨⟨hp, hq⟩, hpq⟩, hfar'⟩
        by_contra! hneg
        have hpq' : f p = Φ (g q) := hpq
        have hcase : ∀ z ∈ stripBox, m z ≤ 0 →
            z ∈ Clasper.stdBand ∨ z = (0, ((z.2.re : ℝ) : ℂ)) := by
          rintro z ⟨h1, h2, h3, h4⟩ hz
          rcases min_le_iff.1 hz with h | h
          · exact .inl ⟨h1, by linarith, by linarith, h4⟩
          · exact .inr (Prod.ext h1 (Complex.ext (by simp) (by simpa using h)))
        rcases hcase p hp ((le_max_left _ _).trans hneg) with h | h
        · exact hbf p h q (stripBox_subset_longBox hq) hpq'
        rcases hcase q hq ((le_max_right _ _).trans hneg) with h' | h'
        · exact hbg p (stripBox_subset_longBox hp) q h' hpq'
        rw [h, h'] at hpq'
        obtain ⟨e1, e2⟩ := hcore _ ⟨by linarith [hp.2.1], by linarith [hp.2.2.1]⟩ _
          ⟨by linarith [hq.2.1], by linarith [hq.2.2.1]⟩ hpq'.symm
        rw [e1] at h
        rw [e2] at h'
        rw [mem_ofPred_eq, h, h'] at hfar'
        simp only [far, sub_self, norm_zero, max_self] at hfar'
        linarith)
    refine ⟨δ, hδ, fun p hp q hq hpq hmp hmq => ?_⟩
    by_contra hcon
    exact (max_lt hmp hmq).not_ge (h (p, q) ⟨⟨⟨hp, hq⟩, hpq⟩, by
      by_contra! hlt
      exact hcon (max_lt_iff.1 (not_le.1 hlt))⟩)
  obtain ⟨η, hη, hη1, hηδ, hηρ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 3 * η < δ ∧ 8 * η ≤ ρ :=
    ⟨min (1 / 2) (min (δ / 4) (ρ / 8)), by positivity, min_le_left _ _, by
      linarith [(min_le_right (1 / 2 : ℝ) (min (δ / 4) (ρ / 8))).trans (min_le_left _ _)], by
      linarith [(min_le_right (1 / 2 : ℝ) (min (δ / 4) (ρ / 8))).trans (min_le_right _ _)]⟩
  refine ⟨η, Φ, hη, hη1, hΦ, ⟨K, hK, hKW, hΦK⟩, ⟨ρ / 4, by positivity, fun q h1 h2 h3 => ?_⟩,
    fun q hq q' hq' h => ?_⟩
  · rw [abs_lt] at h2
    have e1 : (Clasper.stdFlip false q).2.re = 26 / 5 - q.2.re := by simp [Clasper.stdFlip]
    have e2 : (Clasper.stdFlip false q).2.im = -q.2.im := by simp [Clasper.stdFlip]
    rw [prolong_of_ge hη hη1 (by linarith), prolong_of_ge hη hη1 (by rw [e1]; linarith), e1, e2]
    have h4 := hger (q.1, ((q.2.re - 13 / 5 : ℝ) : ℂ) + ((η * q.2.im : ℝ) : ℂ) * Complex.I) (by
      rw [Prod.norm_def]
      refine max_lt (by rw [Real.norm_eq_abs]; linarith) ((norm_add_le _ _).trans_lt ?_)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_of_pos hη]
      have h5 : |q.2.re - 13 / 5| < ρ / 4 := abs_lt.2 h2
      nlinarith [abs_nonneg q.2.im])
    convert h4.symm using 3
    · dsimp only
      rw [hc]
      push_cast
      ring
    · refine Prod.ext (by simp [Clasper.stdFlip]) ?_
      rw [hc]
      push_cast
      ring
  · have hbox : ∀ z ∈ halfBand, prolong η z ∈ Clasper.stdBand ∨ prolong η z ∈ stripBox ∧
        m (prolong η z) < δ := fun z hz => by
      refine (prolong_mem hη (by linarith) hz).imp_right ?_
      rintro ⟨a1, a2, a3, a4, a5⟩
      refine ⟨⟨a1, a2.le, a3, a4⟩, min_lt_iff.2 (a5.imp (fun a => ?_) fun a => ?_)⟩ <;> linarith
    have hlong : ∀ z ∈ halfBand, prolong η z ∈ longBox := fun z =>
      prolong_mem_longBox hη (by linarith)
    rcases hbox q hq with a | ⟨a, am⟩
    · exact absurd h (hbf _ a _ (hlong q' hq'))
    rcases hbox q' hq' with b | ⟨b, bm⟩
    · exact absurd h (hbg _ (hlong q hq) _ b)
    obtain ⟨-, hfar'⟩ := hδm _ a _ b h am bm
    have h4 := hger ((prolong η q').1, c - (prolong η q').2) (by
      refine lt_of_eq_of_lt ?_ hfar'
      simp only [far, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero]
      rw [norm_sub_rev (c : ℂ)])
    dsimp only at h4
    rw [sub_sub_cancel, Prod.mk.eta, ← h] at h4
    have h5 : |(prolong η q').2.re - c| < ρ := by
      refine ((Complex.abs_re_le_norm ((prolong η q').2 - c)).trans ?_).trans_lt hfar'
      exact (le_max_right _ _)
    rw [abs_lt] at h5
    have r1 : ((c : ℂ) + (c - (prolong η q').2)).re = 2 * c - (prolong η q').2.re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      ring
    have i1 : ((c : ℂ) + (c - (prolong η q').2)).im = -(prolong η q').2.im := by simp
    have h6 := hfi (hlong q hq) ⟨by rw [b.1]; norm_num, by
      rw [r1]
      linarith, by
      rw [r1]
      linarith, by
      rw [i1, abs_neg]
      linarith [b.2.2.2]⟩ h4
    have r2 : (prolong η q).2.re = 2 * c - (prolong η q').2.re := by rw [h6, r1]
    have i2 : (prolong η q).2.im = -(prolong η q').2.im := by rw [h6, i1]
    have hend : ∀ z : ℝ × ℂ, (prolong η z).2.re = c → z.2.re = 13 / 5 ∧
        (prolong η z).2.im = η * z.2.im := fun z hz => by
      have e : z.2.re = 13 / 5 := strictMono_stretch.injective (by
        rw [← prolong_re (η := η), hz, stretch_of_ge (by norm_num), hc]
        norm_num)
      rw [prolong_of_ge hη hη1 (by linarith)]
      simp [e]
    obtain ⟨e1, e2⟩ := hend q (by linarith [a.2.2.1, b.2.2.1])
    obtain ⟨e3, e4⟩ := hend q' (by linarith [a.2.2.1, b.2.2.1])
    rw [e2, e4] at i2
    refine ⟨e1, Prod.ext ?_ (Complex.ext ?_ ?_)⟩
    · simp [Clasper.stdFlip, hq.1, hq'.1]
    · simp only [Clasper.stdFlip, Bool.false_eq_true, if_false, Complex.sub_re]
      rw [e3, e1]
      norm_num
    · have e5 : q.2.im = -q'.2.im := mul_left_cancel₀ hη.ne' (by linarith)
      simp [Clasper.stdFlip, e5]

/-- The flip carries the long box into the domain of the chart of a leaf. -/
theorem stdFlip_mem_leafDomain {p : ℝ × ℂ} (hp : p ∈ longBox) :
    Clasper.stdFlip false p ∈ Clasper.leafDomain := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have e1 : (Clasper.stdFlip false p).2.re = 26 / 5 - p.2.re := by simp [Clasper.stdFlip]
  have e2 : (Clasper.stdFlip false p).2.im = -p.2.im := by simp [Clasper.stdFlip]
  refine ⟨.inr ⟨by simpa [Clasper.stdFlip] using h1, by rw [e1]; linarith, by rw [e1]; linarith,
    by rwa [e2, abs_neg]⟩, lt_of_lt_of_le (b := (Clasper.stdFlip false p).2.re) ?_
      (Complex.re_le_norm _)⟩
  rw [e1]
  linarith

/-- The band `E` joins the bands of two leaves with star charts `f` and `g`, in an open set `U`: it
begins and ends as they do, contains them and runs in `U` elsewhere. -/
structure IsJoinedBand (o : Manifold.Orientation (𝓡 3) M) (f g : ℝ × ℂ → M) (U : Set M)
    (E : ℝ × ℂ → M) : Prop where
  posAt : ∀ q ∈ Clasper.stdBand, ∀ᶠ p in 𝓝 q, PosAt o E p
  left : ∀ q : ℝ × ℂ, q.2.re < 41 / 20 → E q = f (Clasper.stdFlip false q)
  right : ∀ q : ℝ × ℂ, 63 / 20 < q.2.re → E q = g q
  injOn : InjOn E Clasper.stdBand
  image_subset : E '' Clasper.stdBand ⊆ f '' Clasper.stdBand ∪ g '' Clasper.stdBand ∪ U
  subset_image : f '' Clasper.stdBand ∪ g '' Clasper.stdBand ⊆ E '' Clasper.stdBand

/-- **The joined band.**  Let two leaves lie in a ball, their cores being the standard Hopf link.
Their bands are joined in the ball. -/
theorem exists_joinedBand {f g : ℝ × ℂ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f Clasper.leafDomain)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g Clasper.leafDomain)
    (hfo : ∀ p ∈ Clasper.leafDomain, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o f p)
    (hgo : ∀ p ∈ Clasper.leafDomain, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o g p)
    (hfi : InjOn f Clasper.leafDomain) (hgi : InjOn g Clasper.leafDomain)
    (hfg : ∀ p ∈ Clasper.leafDomain, ∀ q ∈ Clasper.leafDomain, f p ≠ g q)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hφi : Function.Injective φ)
    (hfφ : f '' Clasper.stdAnnulus ⊆ range φ) (hgφ : g '' Clasper.stdAnnulus ⊆ range φ)
    (hfc : ∀ t : ℝ, f (0, Complex.exp (t * Complex.I)) = φ (Clasper.hopfCircle false 1 t))
    (hgc : ∀ t : ℝ, g (0, Complex.exp (t * Complex.I)) = φ (Clasper.hopfCircle true 1 t)) :
    ∃ E : ℝ × ℂ → M, IsJoinedBand o f g (range φ) E := by
  set σ : ℝ × ℂ → ℝ × ℂ := Clasper.stdFlip false with hσ
  have hσσ : ∀ p, σ (σ p) = p := Clasper.stdFlip_stdFlip false
  have hσi : Function.Injective σ := Function.LeftInverse.injective hσσ
  have hσb : ∀ p ∈ Clasper.stdBand, σ p ∈ Clasper.stdBand := fun p =>
    Clasper.stdFlip_mem_stdBand false
  have hσre : ∀ p, (σ p).2.re = 26 / 5 - p.2.re := fun p => by simp [hσ, Clasper.stdFlip]
  have hbl : ∀ p ∈ Clasper.stdBand, p ∈ Clasper.leafDomain := fun p hp => by
    rw [← hσσ p]
    exact stdFlip_mem_leafDomain (stdBand_subset_longBox (hσb p hp))
  have hexp : ∀ t : ℝ, ((0 : ℝ), Complex.exp (t * Complex.I)) ∈ Clasper.leafDomain ∧
      ((0 : ℝ), Complex.exp (t * Complex.I)) ∉ Clasper.stdBand := fun t => by
    have h1 := Complex.norm_exp_ofReal_mul_I t
    refine ⟨⟨.inl ⟨by norm_num, by rw [h1]; norm_num⟩, by rw [h1]; norm_num⟩, fun h => ?_⟩
    have h2 := Complex.re_le_norm (Complex.exp (t * Complex.I))
    linarith [h.2.1]
  have hφo : IsOpenEmbedding φ := .of_continuous_injective_isOpenMap hφ.contMDiff.continuous hφi
    hφ.isOpenMap
  -- the part of the ball off the bands in which the cores lie
  obtain ⟨W, hW, hWc, hWφ, hWf, hWg⟩ := exists_linked_component_of_discs hφo Clasper.convex_stdBand
    Clasper.isCompact_stdBand (hf.continuousOn.mono hbl) (hg.continuousOn.mono hbl)
    (hfi.mono hbl) (hgi.mono hbl) (by
      rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
      exact hfg p (hbl p hp) q (hbl q hq) h.symm)
    (fun t => by
      rw [← hfc]
      rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
      · exact (hexp t).2 (hfi (hbl p hp) (hexp t).1 h ▸ hp)
      · exact hfg _ (hexp t).1 p (hbl p hp) h.symm)
    (fun t => by
      rw [← hgc]
      rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
      · exact hfg p (hbl p hp) _ (hexp t).1 h
      · exact (hexp t).2 (hgi (hbl p hp) (hexp t).1 h ▸ hp))
  have hone : σ (0, 21 / 5) = (0, Complex.exp ((0 : ℝ) * Complex.I)) := by
    refine Prod.ext (by simp [hσ, Clasper.stdFlip]) ?_
    simp only [hσ, Clasper.stdFlip, Bool.false_eq_true, if_false, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero]
    norm_num
  have hoffW : ∀ p ∈ Clasper.stdBand, f p ∉ W ∧ g p ∉ W := fun p hp =>
    ⟨fun h => (hWφ h).2 (.inl ⟨p, hp, rfl⟩), fun h => (hWφ h).2 (.inr ⟨p, hp, rfl⟩)⟩
  have hσs : ∀ {h : ℝ × ℂ → M}, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h Clasper.leafDomain →
      (∀ p ∈ Clasper.leafDomain, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o h p) →
      ∀ p ∈ longBox, PosAt o (h ∘ σ) p := fun h1 h2 p hp =>
    (posAt_of_mem Clasper.isOpen_leafDomain h1 h2 (stdFlip_mem_leafDomain hp)).comp
      (Clasper.smoothPosAt_stdFlip p)
  obtain ⟨η, Φ, hη, hη1, hΦ, ⟨K, hK, hKW, hΦK⟩, ⟨r, hr, hmid⟩, hglue⟩ :=
    exists_joined_halves (o := o) (f := f ∘ σ) (g := g ∘ σ)
      (fun p hp => (hσs hf hfo p hp).1.contMDiffWithinAt)
      (fun p hp => (hσs hg hgo p hp).1.contMDiffWithinAt)
      (fun p hp => (hσs hf hfo p hp).2) (fun p hp => (hσs hg hgo p hp).2)
      (fun p hp q hq h => hσi (hfi (stdFlip_mem_leafDomain hp) (stdFlip_mem_leafDomain hq) h))
      (fun p hp q hq h => hσi (hgi (stdFlip_mem_leafDomain hp) (stdFlip_mem_leafDomain hq) h))
      (fun p hp q hq => hfg _ (stdFlip_mem_leafDomain hp) _ (stdFlip_mem_leafDomain hq)) hW hWc
      (by rw [Function.comp_apply, hone, hfc]; exact hWf 0)
      (by rw [Function.comp_apply, hone, hgc]; exact hWg 0)
      (fun p hp => (hoffW _ (hσb p hp)).1) (fun p hp => (hoffW _ (hσb p hp)).2)
  have hΦW : ∀ x ∉ W, Φ x = x := fun x hx => hΦK x fun h => hx (hKW h)
  set E₁ : ℝ × ℂ → M := fun q => f (σ (prolong η q)) with hE₁
  set E₂ : ℝ × ℂ → M := fun q => Φ (g (σ (prolong η (σ q)))) with hE₂
  set E : ℝ × ℂ → M := fun q => if q.2.re ≤ 13 / 5 then E₁ q else if q.2.re ≤ 63 / 20 then E₂ q
    else g q with hE
  have hhalf : ∀ p ∈ Clasper.stdBand, p.2.re ≤ 13 / 5 → p ∈ halfBand := fun p hp h =>
    ⟨hp.1, hp.2.1, h, hp.2.2.2⟩
  have hhalf' : ∀ p ∈ Clasper.stdBand, 13 / 5 ≤ p.2.re → σ p ∈ halfBand := fun p hp h =>
    hhalf _ (hσb p hp) (by rw [hσre]; linarith)
  have hE₂g : ∀ p, 3 ≤ p.2.re → E₂ p = Φ (g p) := fun p hp => by
    rw [hE₂]
    simp only
    rw [prolong_of_le hη (by rw [hσre]; linarith), hσσ]
  have hEl : ∀ p ∈ Clasper.stdBand, p.2.re ≤ 13 / 5 → E p = E₁ p := fun p _ h => if_pos h
  have hEr : ∀ p ∈ Clasper.stdBand, 13 / 5 < p.2.re → E p = E₂ p := fun p hp h => by
    rw [hE]
    simp only
    rw [if_neg h.not_ge]
    split_ifs with h'
    · rfl
    · rw [hE₂g p (by linarith), hΦW _ (hoffW p hp).2]
  have hsm₁ : ∀ p, prolong η p ∈ longBox → PosAt o E₁ p := fun p hp =>
    (hσs hf hfo _ hp).comp (smoothPosAt_prolong hη (by linarith) p)
  have hsm₂ : ∀ p, prolong η (σ p) ∈ longBox → PosAt o E₂ p := fun p hp => by
    obtain ⟨h1, h2⟩ := ((hσs hg hgo _ hp).comp (smoothPosAt_prolong hη (by linarith) (σ p))).comp
      (Clasper.smoothPosAt_stdFlip p)
    exact ⟨Φ.contMDiff.contMDiffAt.comp p h1, (hΦ _).comp h2
      (Φ.contMDiff.mdifferentiable (by simp) _) (h1.mdifferentiableAt (by simp))⟩
  have hre : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have him : Continuous fun p : ℝ × ℂ => |p.2.im| := (Complex.continuous_im.comp continuous_snd).abs
  refine ⟨E, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_, ?_⟩
  · have hpro : ∀ p ∈ halfBand, ∀ᶠ z in 𝓝 p, prolong η z ∈ longBox := fun p hp =>
      (smoothPosAt_prolong hη (by linarith) p).continuousAt.eventually
        (isOpen_longBox.mem_nhds (prolong_mem_longBox hη (by linarith) hp))
    rcases le_or_gt q.2.re (13 / 5) with h | h
    · have hev : ∀ᶠ p in 𝓝 q, E₁ p = E p := by
        rcases h.lt_or_eq with h | h
        · filter_upwards [hre.continuousAt.eventually_lt_const h] with p hp
          exact (if_pos (le_of_lt hp)).symm
        · filter_upwards [continuous_fst.abs.continuousAt.eventually_lt_const
              (show |q.1| < r by rwa [hq.1, abs_zero]),
            (hre.sub continuous_const).abs.continuousAt.eventually_lt_const
              (show |q.2.re - 13 / 5| < r by rwa [h, sub_self, abs_zero]),
            him.continuousAt.eventually_lt_const
              (show |q.2.im| < 11 / 5 by linarith [hq.2.2.2]),
            hre.continuousAt.eventually_lt_const (show q.2.re < 63 / 20 by linarith)]
            with p h1 h2 h3 h4
          rw [hE]
          simp only
          split_ifs with h5 h6
          · rfl
          · exact hmid p h1 h2 h3
          · exact absurd h4.le h6
      filter_upwards [hev.eventually_nhds, hpro q (hhalf q hq h)] with p h1 h2
      exact (hsm₁ p h2).congr h1
    · have hev : ∀ᶠ p in 𝓝 q, E₂ p = E p := by
        rcases lt_or_ge q.2.re (63 / 20) with h' | h'
        · filter_upwards [hre.continuousAt.eventually_lt_const h',
            hre.continuousAt.eventually_const_lt h] with p h1 h2
          rw [hE]
          simp only
          rw [if_neg (not_le.2 h2), if_pos (le_of_lt h1)]
        · have hgc' : ContinuousAt g q :=
            hg.continuousOn.continuousAt (Clasper.isOpen_leafDomain.mem_nhds (hbl q hq))
          filter_upwards [hre.continuousAt.eventually_const_lt (show 3 < q.2.re by linarith),
            hgc'.eventually (hK.isClosed.isOpen_compl.mem_nhds fun hqK =>
              (hoffW q hq).2 (hKW hqK))] with p h1 h2
          rw [hE]
          simp only
          rw [if_neg (by linarith)]
          split_ifs with h3
          · rfl
          · rw [hE₂g p h1.le, hΦK _ h2]
      filter_upwards [hev.eventually_nhds, (Clasper.smoothPosAt_stdFlip q).continuousAt.eventually
        (hpro _ (hhalf' q hq h.le))] with p h1 h2
      exact (hsm₂ p h2).congr h1
  · rw [hE]
    simp only
    rw [if_pos (by linarith), hE₁]
    simp only
    rw [prolong_of_le hη (by linarith)]
  · rw [hE]
    simp only
    rw [if_neg (by linarith), if_neg (by linarith)]
  · have hi₁ : ∀ p ∈ halfBand, ∀ q ∈ halfBand, E₁ p = E₁ q → p = q := fun p hp q hq h =>
      prolong_injective hη (by linarith) (hσi (hfi (stdFlip_mem_leafDomain
        (prolong_mem_longBox hη (by linarith) hp)) (stdFlip_mem_leafDomain
          (prolong_mem_longBox hη (by linarith) hq)) h))
    have hi₂ : ∀ p, σ p ∈ halfBand → ∀ q, σ q ∈ halfBand → E₂ p = E₂ q → p = q :=
      fun p hp q hq h => hσi (prolong_injective hη (by linarith) (hσi (hgi (stdFlip_mem_leafDomain
        (prolong_mem_longBox hη (by linarith) hp)) (stdFlip_mem_leafDomain
          (prolong_mem_longBox hη (by linarith) hq)) (Φ.injective h))))
    have hmix : ∀ p ∈ Clasper.stdBand, ∀ q ∈ Clasper.stdBand, p.2.re ≤ 13 / 5 →
        13 / 5 < q.2.re → E₁ p ≠ E₂ q := fun p hp q hq h1 h2 h => by
      obtain ⟨e1, e2⟩ := hglue p (hhalf p hp h1) (σ q) (hhalf' q hq h2.le) h
      rw [hσi e2, e1] at h2
      exact lt_irrefl _ h2
    intro p hp q hq h
    rcases le_or_gt p.2.re (13 / 5) with h1 | h1 <;> rcases le_or_gt q.2.re (13 / 5) with h2 | h2
    · rw [hEl p hp h1, hEl q hq h2] at h
      exact hi₁ p (hhalf p hp h1) q (hhalf q hq h2) h
    · rw [hEl p hp h1, hEr q hq h2] at h
      exact absurd h (hmix p hp q hq h1 h2)
    · rw [hEr p hp h1, hEl q hq h2] at h
      exact absurd h.symm (hmix q hq p hp h2 h1)
    · rw [hEr p hp h1, hEr q hq h2] at h
      exact hi₂ p (hhalf' p hp h1.le) q (hhalf' q hq h2.le) h
  · have hpiece : ∀ p ∈ halfBand, σ (prolong η p) ∈ Clasper.stdBand ∨
        σ (prolong η p) ∈ Clasper.stdAnnulus := fun p hp =>
      (prolong_mem hη (by linarith) hp).imp (fun h => hσb _ h) fun h =>
        stdFlip_mem_stdAnnulus ⟨h.1, h.2.1.le, h.2.2.1, h.2.2.2.1⟩
    rintro _ ⟨p, hp, rfl⟩
    rcases le_or_gt p.2.re (13 / 5) with h | h
    · rw [hEl p hp h]
      exact (hpiece p (hhalf p hp h)).elim (fun h1 => .inl (.inl ⟨_, h1, rfl⟩))
        fun h1 => .inr (hfφ ⟨_, h1, rfl⟩)
    · rw [hEr p hp h]
      rcases hpiece _ (hhalf' p hp h.le) with h1 | h1
      · refine .inl (.inr ⟨_, h1, ?_⟩)
        exact (hΦW _ (hoffW _ h1).2).symm
      · refine .inr ?_
        by_cases h2 : g (σ (prolong η (σ p))) ∈ W
        · refine (hWφ (?_ : Φ _ ∈ W)).1
          by_contra h3
          have h4 : Φ (g (σ (prolong η (σ p)))) = g (σ (prolong η (σ p))) :=
            Φ.injective (hΦW _ h3)
          exact h3 (h4.symm ▸ h2)
        · rw [hE₂]
          simp only
          rw [hΦW _ h2]
          exact hgφ ⟨_, h1, rfl⟩
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;>
      obtain ⟨z, hz, hzp⟩ := stdBand_subset_prolong hη (hσb p hp)
    · have hzb : z ∈ Clasper.stdBand := ⟨hz.1, hz.2.1, by linarith [hz.2.2.1], hz.2.2.2⟩
      refine ⟨z, hzb, ?_⟩
      rw [hEl z hzb hz.2.2.1, hE₁]
      simp only
      rw [hzp, hσσ]
    · have hzb : z ∈ Clasper.stdBand := ⟨hz.1, hz.2.1, by linarith [hz.2.2.1], hz.2.2.2⟩
      have hz' : z.2.re < 13 / 5 := by
        refine lt_of_le_of_ne hz.2.2.1 fun h => ?_
        have h1 := (hσb p hp).2.2.1
        rw [← hzp, prolong_re, h, stretch_of_ge (by norm_num)] at h1
        norm_num at h1
      refine ⟨σ z, hσb z hzb, ?_⟩
      rw [hEr _ (hσb z hzb) (by rw [hσre]; linarith), hE₂]
      simp only
      rw [hσσ, hzp, hσσ, hΦW _ (hoffW p hp).2]

end FurtherTheory.ClasperFusion
