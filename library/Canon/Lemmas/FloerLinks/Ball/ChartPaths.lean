/-
Paths of charts of the boundary of a linked ball.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartStandard
import Canon.Lemmas.Manifold.ComplementImage
import Canon.Lemmas.Manifold.SmoothLoopRepresentative

/-!
# Any two charts are joined by a path of charts

A link does not disconnect the 3-sphere, so the point left out moves to any other off the link.
Along such a path the rotated projections are charts, and at either end a positive diffeomorphism
of space is moved to the identity.

## Main results

* `FloerLinks.Ball.exists_path_off_curves`: finitely many closed curves do not separate the
  3-sphere.
* `FloerLinks.Ball.exists_chartPath`: any two charts are joined by a path of charts.
-/

open scoped Manifold ContDiff Topology
open Module Metric Set Manifold Function

noncomputable section

namespace FloerLinks.Ball

open FoamCat

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- The range of a periodic smooth curve in the sphere is closed. -/
theorem isClosed_range_of_periodic {γ : ℝ → S₃} (hγ : Continuous γ) {c : ℝ} (hc : 0 < c)
    (hp : Function.Periodic γ c) : IsClosed (range γ) := by
  rw [← hp.image_Icc hc 0]
  exact (isCompact_Icc.image hγ).isClosed

/-- Finitely many closed curves leave the sphere connected. -/
theorem isPreconnected_compl_curves {n : ℕ} (γ : Fin n → ℝ → S₃)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ i)) {c : ℝ} (hc : 0 < c)
    (hp : ∀ i, Function.Periodic (γ i) c) :
    IsOpen (⋃ i, range (γ i))ᶜ ∧ IsPreconnected (⋃ i, range (γ i))ᶜ := by
  induction n with
  | zero =>
    rw [iUnion_of_empty, compl_empty]
    refine ⟨isOpen_univ, ?_⟩
    have h : 1 < Module.rank ℝ E₄ := by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by norm_num : 1 < 4)
    have : PreconnectedSpace S₃ :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere h 0 1)
    exact isPreconnected_univ
  | succ n ih =>
    obtain ⟨hUo, hU⟩ := ih (fun i => γ i.succ) (fun i => hγ i.succ) fun i => hp i.succ
    set U := (⋃ i : Fin n, range (γ i.succ))ᶜ
    have e : (⋃ i, range (γ i))ᶜ = U \ range (γ 0) := by
      ext y
      simp [U, Fin.forall_fin_succ, and_comm]
    rw [e]
    exact ⟨hUo.sdiff (isClosed_range_of_periodic (hγ 0).continuous hc (hp 0)),
      (Manifold.isPreconnected_sdiff_of_image (J := 𝓘(ℝ)) (I := 𝓡 3) (by simp) hUo hU
        (fun x _ => BoundarylessManifold.isInteriorPoint) ((hγ 0).of_le (by simp))
        fun y hy => hy.1).1⟩

/-- Two points off finitely many closed curves are joined by a smooth path off them, resting
outside the unit interval. -/
theorem exists_path_off_curves {n : ℕ} (γ : Fin n → ℝ → S₃)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ i)) {c : ℝ} (hc : 0 < c)
    (hp : ∀ i, Function.Periodic (γ i) c) {a b : S₃} (ha : ∀ i s, γ i s ≠ a)
    (hb : ∀ i s, γ i s ≠ b) :
    ∃ v : ℝ → S₃, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ v ∧ (∀ t ≤ 0, v t = a) ∧
      (∀ t, 1 ≤ t → v t = b) ∧ ∀ t i s, γ i s ≠ v t := by
  obtain ⟨ho, hpre⟩ := isPreconnected_compl_curves γ hγ hc hp
  let U : TopologicalSpace.Opens S₃ := ⟨_, ho⟩
  have mem : ∀ w : S₃, (∀ i s, γ i s ≠ w) → w ∈ U := fun w hw hm => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
    exact hw i s hs
  have : LocallyPathConnectedSpace U := ChartedSpace.locallyPathConnectedSpace E₃ U
  have : PathConnectedSpace U := pathConnectedSpace_iff_connectedSpace.2
    { toPreconnectedSpace := isPreconnected_iff_preconnectedSpace.1 hpre
      toNonempty := ⟨⟨a, mem a ha⟩⟩ }
  obtain ⟨v, -, hv, ⟨ε, hε, h0, h1⟩, -⟩ := Manifold.exists_contMDiff_path_homotopic (I := 𝓡 3)
    (PathConnectedSpace.somePath (⟨a, mem a ha⟩ : U) ⟨b, mem b hb⟩)
  exact ⟨fun t => v t, contMDiff_subtype_val.comp hv,
    fun t ht => congrArg Subtype.val (h0 t (ht.trans hε.le)),
    fun t ht => congrArg Subtype.val (h1 t (by linarith)),
    fun t i s e => (v t).2 (mem_iUnion.2 ⟨i, s, e⟩)⟩

/-- Two motions from the identity, the first run backwards and the second forwards, make one
motion, resting near both ends. -/
theorem exists_motion_between {H H' : ℝ → E₃ → E₃} {g g' : E₃ → E₃}
    (hH : ContDiff ℝ ∞ fun q : ℝ × E₃ => H q.1 q.2) (hHd : ∀ t, IsPositiveDiffeo (H t))
    (hH0 : ∀ t ≤ 1 / 6, H t = id) (hH1 : ∀ t, 5 / 6 ≤ t → H t = g)
    (hH' : ContDiff ℝ ∞ fun q : ℝ × E₃ => H' q.1 q.2) (hHd' : ∀ t, IsPositiveDiffeo (H' t))
    (hH0' : ∀ t ≤ 1 / 6, H' t = id) (hH1' : ∀ t, 5 / 6 ≤ t → H' t = g') :
    ∃ G : ℝ → E₃ → E₃, ContDiff ℝ ∞ (fun q : ℝ × E₃ => G q.1 q.2) ∧
      (∀ t, IsPositiveDiffeo (G t)) ∧ (∀ t ≤ 1 / 18, G t = g) ∧
      ∀ t, 17 / 18 ≤ t → G t = g' := by
  let G : ℝ → E₃ → E₃ := fun t => if t ≤ 1 / 2 then H (1 - 3 * t) else H' (3 * t - 2)
  refine ⟨G, contDiff_iff_contDiffAt.2 fun x => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hl : ContDiff ℝ ∞ fun x : ℝ × E₃ => H (1 - 3 * x.1) x.2 :=
      hH.comp ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
    have hr : ContDiff ℝ ∞ fun x : ℝ × E₃ => H' (3 * x.1 - 2) x.2 :=
      hH'.comp (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk contDiff_snd)
    rcases lt_trichotomy x.1 (1 / 2) with hx | hx | hx
    · refine hl.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const hx] with y hy
      simp only [G, if_pos hy.le]
    · have hn : ∀ᶠ y : ℝ × E₃ in 𝓝 x, y.1 ∈ Ioo (1 / 3 : ℝ) (2 / 3) :=
        (continuous_fst.tendsto x).eventually (Ioo_mem_nhds (by linarith) (by linarith))
      refine contDiffAt_snd.congr_of_eventuallyEq (hn.mono fun y hy => ?_)
      show (if y.1 ≤ 1 / 2 then H (1 - 3 * y.1) else H' (3 * y.1 - 2)) y.2 = y.2
      split_ifs
      · rw [hH0 _ (by linarith [hy.1])]; rfl
      · rw [hH0' _ (by linarith [hy.2])]; rfl
    · refine hr.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hx] with y hy
      simp only [G, if_neg (not_le.2 hy)]
  · show IsPositiveDiffeo (if t ≤ 1 / 2 then H (1 - 3 * t) else H' (3 * t - 2))
    split_ifs
    exacts [hHd _, hHd' _]
  · exact (if_pos (by linarith)).trans (hH1 _ (by linarith))
  · exact (if_neg (by linarith)).trans (hH1' _ (by linarith))

/-- **Any two charts are joined by a path of charts.** -/
theorem exists_chartPath {X : BallLink} (c c' : LinkChart X) :
    ∃ q χ, BallLink.IsChartPath c c' q χ := by
  obtain ⟨φ, h⟩ := X.exists_parametrization'
  obtain ⟨a, ha⟩ := exists_sphere_eq h c.isChart'.1
  obtain ⟨b, hb⟩ := exists_sphere_eq h c'.isChart'.1
  have hlink : ∀ i, ∀ t, X.link i t ∈ (𝓡∂ 4).boundary X.space := fun i t =>
    X.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)
  choose γ hγ hγe using fun i => exists_lift h (X.link.contMDiff i) (hlink i)
  have hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi) := fun i t =>
    (sphereEmbedding h).2.1.injective (by
      show φ (γ i (t + 2 * Real.pi) : E₄) = φ (γ i t : E₄)
      rw [hγe, hγe, X.link.periodic i t])
  obtain ⟨v, hv, hv0, hv1, hvoff⟩ := exists_path_off_curves γ hγ Real.two_pi_pos hper
    (a := a) (b := b)
    (fun i s e => c.isChart'.2.1 (mem_iUnion.2 ⟨i, s, by rw [← hγe, e, ha]⟩))
    (fun i s e => c'.isChart'.2.1 (mem_iUnion.2 ⟨i, s, by rw [← hγe, e, hb]⟩))
  let w : ℝ → S₃ := fun t => v (12 * t - 5)
  have hw : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ w :=
    hv.comp ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
  have hoff : ∀ t, φ (poleRot (w t) (EuclideanSpace.single 3 1)) ∉ X.link.carrier := fun t hm => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
    exact hvoff _ i s ((sphereEmbedding h).2.1.injective (by
      show φ (γ i s : E₄) = φ (w t : E₄)
      rw [hγe, hs, poleRot_pole]))
  obtain ⟨g, hg, hge⟩ := exists_transition h (det_poleRot a)
    (R := poleRot a) (ψ := c.toFun) (by rw [poleRot_pole, ha]; exact c.isChart')
  obtain ⟨g', hg', hge'⟩ := exists_transition h (det_poleRot b)
    (R := poleRot b) (ψ := c'.toFun) (by rw [poleRot_pole, hb]; exact c'.isChart')
  obtain ⟨H, hH, hHd, hH0, hH1⟩ := exists_motion_to_id hg
  obtain ⟨H', hH', hHd', hH0', hH1'⟩ := exists_motion_to_id hg'
  obtain ⟨G, hGs, hGd, hG0, hG1⟩ := exists_motion_between hH hHd hH0 hH1 hH' hHd' hH0' hH1'
  have hrot : ContDiff ℝ ∞ fun p : E₄ × E₃ =>
      Lasagna.Pole.mulConj (Lasagna.Pole.conj p.1) (Knot.stereoInv p.2 : E₄) := by
    have hc : ContDiff ℝ ∞ Lasagna.Pole.conj := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i <;> simp [Lasagna.Pole.conj] <;> fun_prop
    exact Lasagna.Pole.contDiff_mulConj.comp
      ((hc.comp contDiff_fst).prodMk (Knot.contDiff_coe_stereoInv.comp contDiff_snd))
  refine ⟨fun t => φ (w t), fun t => rotatedChart φ (poleRot (w t)) ∘ G t, ?_, ?_, fun t => ?_,
    ⟨1 / 20, by norm_num, fun t ht => ?_⟩, 1 / 20, by norm_num, fun t ht => ?_⟩
  · exact h.1.comp_contMDiff ((contMDiff_coe_sphere (n := 3) (m := ∞)).comp hw)
      fun t => sphere_subset_closedBall (w t).2
  · refine h.1.comp_contMDiff (f := fun p : ℝ × E₃ =>
        poleRot (w p.1) (Knot.stereoInv (G p.1 p.2) : E₄)) ?_
      fun p => rotated_mem_ball (poleRot (w p.1)) (G p.1 p.2)
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E₄ × E₃) ∞
        fun p : ℝ × E₃ => ((w p.1 : E₄), G p.1 p.2) :=
      (((contMDiff_coe_sphere (n := 3) (m := ∞)).comp hw).comp contMDiff_fst).prodMk_space
        (hGs.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    refine (hrot.contMDiff.comp h1).congr fun p => ?_
    simp only [Function.comp_apply, poleRot, Lasagna.Pole.turn_symm_apply]
  · have := (isChart_rotatedChart h (det_poleRot (w t)) (hoff t)).comp_diffeo (hGd t)
    rwa [poleRot_pole] at this
  · have e : w t = a := hv0 _ (by linarith)
    refine ⟨(congrArg (fun u : S₃ => φ u) e).trans ha, funext fun x => ?_⟩
    show rotatedChart φ (poleRot (w t)) (G t x) = c.toFun x
    rw [e, hG0 t (by linarith)]
    exact hge x
  · have e : w t = b := hv1 _ (by linarith)
    refine ⟨(congrArg (fun u : S₃ => φ u) e).trans hb, funext fun x => ?_⟩
    show rotatedChart φ (poleRot (w t)) (G t x) = c'.toFun x
    rw [e, hG1 t (by linarith)]
    exact hge' x

end FloerLinks.Ball
