import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Diagram
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FamilyComplement
import Canon.Lemmas.FloerAnalysis.SURG.BandShiftIsotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.HomotopicRealisation

/-!
# One manifold for all windings of a set

For a fixed set `A` the turns of a winding and the translates are homotopic to none, so the
diagrams of all windings of `A` by small translates, at any point off the circles, are diagrams of
one closed connected oriented manifold.  For all indices it is the manifold presented by the
frame.

See more: Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_homotopy_family`: the
  homotopy.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_isRealisedBy_family`:
  one manifold from one diagram.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_realisation_family`:
  the manifold of a set. -/

open scoped Manifold ContDiff Topology Real ComplexConjugate

open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery _root_.FloerTheory.GradingAgreement
  FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open FloerAnalysis.Isotopy (IsBand bandDeriv)

/-- Transversality in the two senses. -/
theorem isTransversePair_of_crosses {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d : ℕ}
    {a b : Fin d → Circle → X}
    (hab : CurveFamily.Crosses a b) : IsTransversePair a b := fun i j s t e h0 => by
  rcases lt_or_gt_of_ne (hab i j s t e) with h' | h'
  · rw [crossingSign, sign_neg h'] at h0
    simp at h0
  · rw [crossingSign, sign_pos h'] at h0
    simp at h0

namespace WindFrame

open _root_.FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k) {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ} {ε : ℝ}

omit [RiemannSurface X] in
/-- A circle that is not wound has the same band for every number of turns. -/
theorem windBand_eq_zero_of_forall_ne {j : Fin d} (hj : ∀ i ∈ A, F.idx i ≠ j) :
    F.windBand A n j = F.windBand A 0 j := by
  by_cases hr : ∃ i, F.idx i = j
  · obtain ⟨i, rfl⟩ := hr
    have hi : i ∉ A := fun hi => hj i hi rfl
    rw [F.windBand_of_notMem n hi, F.windBand_of_notMem 0 hi]
  · rw [F.windBand_of_notMem_range A n hr, F.windBand_of_notMem_range A 0 hr]

omit [RiemannSurface X] in
/-- The graphs of the multiples of a height are continuous together. -/
theorem continuous_graphCircle_mul {G : ℝ × ℝ → X} (hG : IsBand G) {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Periodic f (2 * π)) :
    Continuous fun p : ℝ × Circle => graphCircle G (fun s => p.1 * f s) p.2 := by
  have hq : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  refine (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.1 ?_
  refine (hG.contMDiff.continuous.comp (continuous_snd.prodMk
    (continuous_fst.mul (hf.comp continuous_snd)))).congr fun x => ?_
  exact (Manifold.circleDescent_exp
    (hG.periodic_graph (h := fun s => x.1 * f s) fun s => by simp only [hper s]) x.2).symm

/-- **The turns and the translates are homotopic to none.** -/
theorem exists_homotopy_family (A : Finset (Fin k)) (n : ℤ) (hh : ∀ j, Continuous (h j))
    (hper : ∀ j, Periodic (h j) (2 * π)) (j : Fin d) :
    ∃ H : ℝ × Circle → X, Continuous H ∧ (∀ u, H (0, u) = F.family A 0 0 j u) ∧
      ∀ u, H (1, u) = F.family A n h j u := by
  have := F.isOfType.t2Space
  by_cases hj : ∃ i ∈ A, F.idx i = j
  · obtain ⟨i, hi, rfl⟩ := hj
    have hd := F.isBand_dual i
    have hσ : ∀ t : ℝ, IsShift (19 / 20) fun s => t * turnShift n s := fun t =>
      ⟨by norm_num, contDiff_const.mul (isShift_turnShift n).contDiff, fun s hs => ⟨0, by
        rcases le_abs'.1 hs with h' | h'
        · simp [turnShift, turns_of_le (n := n) (by linarith : s ≤ -19 / 20)]
        · simp [turnShift, turns_of_ge (n := n) (by linarith : (17 : ℝ) / 20 ≤ s)]⟩⟩
    have hb : Continuous fun p : ℝ × X =>
        bandShift (F.dual i) (fun s => p.1 * turnShift n s) p.2 :=
      (hd.contMDiff_bandShift_prod (σ := fun t s => t * turnShift n s)
        (contDiff_fst.mul ((isShift_turnShift n).contDiff.comp contDiff_snd)) hσ).continuous
    refine ⟨fun p => bandShift (F.dual i) (fun s => p.1 * turnShift n s)
        (graphCircle (F.band (F.idx i)) (fun s => p.1 * h (F.idx i) s) p.2),
      hb.comp (continuous_fst.prodMk
        (continuous_graphCircle_mul (F.isBand_band _) (hh _) (hper _))), fun u => ?_, fun u => ?_⟩
    · simp only [zero_mul]
      rw [F.family_idx_of_mem hi, twist, show turnShift 0 = 0 from funext fun t => by
        simp [turnShift]]
      rfl
    · simp only [one_mul]
      exact (F.family_idx_of_mem hi u).symm
  · push Not at hj
    refine ⟨fun p => graphCircle (F.windBand A 0 j) (fun s => p.1 * h j s) p.2,
      continuous_graphCircle_mul (F.isBand_windBand A 0 j) (hh j) (hper j),
      fun u => by simp only [zero_mul]; rfl, fun u => ?_⟩
    simp only [one_mul]
    rw [family, F.windBand_eq_zero_of_forall_ne (n := n) hj]

/-- The lower circles are attaching circles at every point off them. -/
theorem isAttachingFamily_lower {p : X} (hp : p ∉ circleSet F.lower) :
    IsAttachingFamily F.lower p :=
  ⟨F.lower_isSmoothEmbedding, F.lower_disjoint, F.lower_isPreconnected, hp⟩

/-- Without turns and translates the lower circles are transverse to the circles of a set. -/
theorem crosses_lower_family_zero (A : Finset (Fin k)) :
    CurveFamily.Crosses F.lower (F.family A 0 0) := by
  intro a j u v he
  have key : ∀ (G : ℝ × ℝ → X) (L : Fin d → Set ℝ), IsBand G → IsRadialFamily G F.lower L →
      F.family A 0 0 j = graphCircle G 0 →
      (conj (velocity (F.lower a) u) * velocity (F.family A 0 0 j) v).im ≠ 0 := by
    intro G L hG hrad e
    rw [e] at he ⊢
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    have hs : graphCircle G 0 (Circle.exp s) = G (s, 0) :=
      Manifold.circleDescent_exp (hG.periodic_graph (h := 0) fun _ => rfl) s
    obtain ⟨c, hc0, hc⟩ := hrad.exists_velocity_eq hG F.isCurveFamily_lower.velocity_ne_zero
      (p := (s, 0)) (by simp) (he.trans hs)
    rw [hc, hG.velocity_eq (((hG.isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl)
        (fun _ => abs_zero.trans_lt one_pos)).contMDiff.comp contMDiff_circleExp).of_le (by simp))
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
      (Eventually.of_forall fun r =>
        Manifold.circleDescent_exp (hG.periodic_graph (h := 0) fun _ => rfl) r)]
    exact hG.im_conj_mul_ne_zero (by simp) (by simpa using hc0)
  by_cases hj : ∃ i ∈ A, F.idx i = j
  · obtain ⟨i, hi, rfl⟩ := hj
    refine key (F.band (F.idx i)) (F.level (F.idx i)) (F.isBand_band _) (F.isRadial_band _)
      (funext fun v => ?_)
    rw [F.family_idx_of_mem hi, twist,
      show turnShift 0 = 0 from funext fun t => by simp [turnShift],
      bandShift_zero]
    rfl
  · push Not at hj
    exact key _ _ (F.isBand_windBand A 0 j) (F.isRadialFamily_windBand 0 hj) rfl

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **All windings of a set present one manifold.**  A manifold with a diagram of the circles of
`A` without turns has one of each winding of `A` by a translate, at every point off the circles. -/
theorem exists_isRealisedBy_family (hd : 0 < d) {q : X} {D : AnalyticDiagram o}
    (hD : IsRealisedBy F.lower (F.family A 0 0) q ε D) (hh : ∀ j, ContDiff ℝ ∞ (h j))
    (hper : ∀ j, Periodic (h j) (2 * π)) (hsmall : ∀ j s, |h j s| < 1)
    (hcross : CurveFamily.Crosses F.lower (F.family A n h)) {p : X}
    (hp : p ∉ circleSet F.lower ∪ circleSet (F.family A n h)) :
    ∃ D' : AnalyticDiagram o, IsRealisedBy F.lower (F.family A n h) p ε D' :=
  exists_isRealisedBy_of_homotopic hd hD (F.isAttachingFamily_lower fun hl => hp (.inl hl))
    (F.isAttachingFamily_family A n hh hper hsmall fun hl => hp (.inr hl))
    (isTransversePair_of_crosses hcross)
    fun j => ⟨j, F.exists_homotopy_family A n (fun l => (hh l).continuous) hper j⟩

/-- **The manifold of a set.**  For each set there is one closed connected oriented manifold of
which every winding of the set by a translate is a diagram, at every point off the circles. -/
theorem exists_realisation_family (hd : 0 < d) (A : Finset (Fin k)) (hε : ε = 1 ∨ ε = -1) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (o : Manifold.Orientation (𝓡 3) Y),
      ∀ (n : ℤ) (h : Fin d → ℝ → ℝ), (∀ j, ContDiff ℝ ∞ (h j)) →
        (∀ j, Periodic (h j) (2 * π)) → (∀ j s, |h j s| < 1) →
        CurveFamily.Crosses F.lower (F.family A n h) →
        ∀ p ∉ circleSet F.lower ∪ circleSet (F.family A n h),
          ∃ D : AnalyticDiagram o, IsRealisedBy F.lower (F.family A n h) p ε D := by
  have hz : F.z ∉ circleSet (F.family A 0 0) :=
    F.z_notMem_family fun _ _ => abs_zero.trans_lt one_pos
  obtain ⟨Y, _, _, _, _, _, _, o, D, hD, -⟩ := exists_realisation F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower)
    (F.isAttachingFamily_family A 0 (fun _ => contDiff_const) (fun _ _ => rfl)
      (fun _ _ => abs_zero.trans_lt one_pos) hz)
    (isTransversePair_of_crosses (F.crosses_lower_family_zero A)) hε
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o, fun n h hh hper hsmall hcross p hp =>
      F.exists_isRealisedBy_family hd hD hh hper hsmall hcross hp⟩

/-- **Windings of all indices present the manifold of the frame**, given by any diagram of the
lower circles and the same upper circles. -/
theorem exists_isRealisedBy_family_univ (hd : 0 < d) {b : Fin d → Circle → X} {q : X}
    {D : AnalyticDiagram o} (hb : ∀ j, range (F.core j) = range (b j))
    (hD : IsRealisedBy F.lower b q ε D) (hh : ∀ j, ContDiff ℝ ∞ (h j))
    (hper : ∀ j, Periodic (h j) (2 * π)) (hsmall : ∀ j s, |h j s| < 1)
    (hcross : CurveFamily.Crosses F.lower (F.family Finset.univ n h)) {p : X}
    (hp : p ∉ circleSet F.lower ∪ circleSet (F.family Finset.univ n h)) :
    ∃ D' : AnalyticDiagram o, IsRealisedBy F.lower (F.family Finset.univ n h) p ε D' :=
  have hD' : IsRealisedBy F.lower (F.family Finset.univ 0 0) q ε D := by
    obtain ⟨hg, e, he, hl, hu, hq⟩ := hD
    refine ⟨hg, e, he, hl, ?_, hq⟩
    rw [F.family_univ_zero, ← hu]
    simp only [range_comp, hb]
  F.exists_isRealisedBy_family hd hD' hh hper hsmall hcross hp

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
