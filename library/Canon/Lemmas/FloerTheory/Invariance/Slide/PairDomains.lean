/-
The periodic domains of the circles before a slide and a thin family.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTests

/-!
# The periodic domains of the pair of a thin slide

When every component of the surface without the circles before a slide holds a basepoint of the
avoided set, a periodic domain of these circles and the thin family is, off both and up to a
positive factor, a combination of the thin domains.  Read near the falling zeros, where these are
independent, it tells that a triangle domain is the only one of its class above it, as in Ozsváth
and Szabó's count of the small triangles of a handleslide.

## Main results

* `FloerTheory.Slide.exists_mul_eq_sum_thinDomain`: the combination.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Isotopy FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K} {ν η : ℝ}

/-- **A periodic domain of the pair is a combination of the thin domains** up to a positive
factor, at every point off both families. -/
theorem exists_mul_eq_sum_thinDomain (P : IsThinParam B ν η)
    (hb : IsCurveFamily B.coreCurve) {W : Set S} (hWK : W ⊆ K)
    (hcomp : ∀ p ∉ circleSet B.coreCurve,
      ∃ w ∈ W, w ∈ connectedComponentIn (circleSet B.coreCurve)ᶜ p)
    {φ : S → ℤ}
    (hφ : IsPeriodicDomain univ (circleSet B.coreCurve) (circleSet (thinFamily B ν η)) W φ) :
    ∃ (μ : ℤ) (n : Fin d → ℤ), 0 < μ ∧
      ∀ p ∉ circleSet B.coreCurve ∪ circleSet (thinFamily B ν η),
        μ * φ p = ∑ l, n l * thinDomain B ν η l p := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨hc, hdK⟩ := thinFamily_spec P
  have hcs := thinFamilyAt_spec P (s := 1) ⟨zero_le_one, le_rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : CutFamily S (Fin d), ∀ i, G.curve i = range (B.coreCurve i) :=
    exists_cutFamily_of_circles B.isSmoothEmbedding_coreCurve fun _ _ h => hb.disjoint h
  obtain ⟨H, hH⟩ : ∃ H : CutFamily S (Fin d), ∀ i, H.curve i = range (thinFamily B ν η i) :=
    exists_cutFamily_of_circles (fun l => (hcs.1 l).1) hcs.2
  have hG' : range G.curve = range (range ∘ B.coreCurve) := congrArg range (funext hG)
  have hGu : G.union = circleSet B.coreCurve := union_eq_circleSet hG'
  have hHu : H.union = circleSet (thinFamily B ν η) :=
    union_eq_circleSet (congrArg range (funext hH))
  set E : Set S := (G.union ∪ H.union)ᶜ with hE
  have hKE : K ⊆ E := fun q hq h => by
    rw [hGu, hHu] at h
    rcases h with h | h
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      obtain ⟨θ, rfl⟩ := (B.range_coreCurve l).subset hl
      exact B.isBandFamily_shell.notMem l (θ, 0) (by simp) hq
    · exact disjoint_left.1 hdK hq h
  have hX : ∀ q ∈ G.union ∩ H.union, ∃ ch, IsCrossingChart univ G.union H.union q ch := by
    rw [hGu, hHu]
    exact fun q hq => MOV.exists_isCrossingChart_of_crosses hb hc (crosses_core_thinFamily P) hq
  rw [← hGu, ← hHu] at hφ
  obtain ⟨N, M, L, hL, hv⟩ :=
    exists_periodicLift_of_isPeriodicDomain (hWK.trans hKE) hφ hX
  choose k m L' hm hL' using fun l => exists_thinLift P hb hG' hH l
  set c : Fin d → ℤ := fun l => m l l
  set μ : ℤ := ∏ l, c l * c l with hμ
  have hμ0 : 0 < μ := Finset.prod_pos fun l _ => mul_self_pos.2 fun h => (hm l l).1 h rfl
  set n : Fin d → ℤ := fun l => M l * c l * ∏ u ∈ Finset.univ.erase l, c u * c u with hn
  have hncoeff : ∀ l, n l * c l = μ * M l := fun l => by
    rw [hn, hμ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    ring
  set nG : Fin d → ℤ := fun i => μ * N i - ∑ l, n l * k l i with hnG
  set Λ : S → ℝ := fun x => (μ : ℝ) * L x - ∑ l, (n l : ℝ) * L' l x - G.combo nG x with hΛ
  set ψ : S → ℤ := fun x => μ * φ x - ∑ l, n l * thinDomain B ν η l x with hψ
  -- off both families the lift without the thin cuts is the difference
  have hval : ∀ x ∈ E, Λ x = (ψ x : ℝ) := fun x hx => by
    have hx' : x ∉ circleSet B.coreCurve ∪ circleSet (thinFamily B ν η) := by
      rwa [← hGu, ← hHu]
    have hLx : L x = φ x + (G.combo N x + H.combo M x) := by
      have h := hv x hx
      simp only [liftValue] at h
      linarith
    have hB : G.combo nG x = μ * G.combo N x - ∑ l, (n l : ℝ) * G.combo (k l) x := by
      simp only [CutFamily.combo, hnG, Int.cast_sub, Int.cast_mul, Int.cast_sum, sub_mul,
        Finset.sum_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    have hC : ∑ l, (n l : ℝ) * H.combo (m l) x = μ * H.combo M x := by
      simp only [CutFamily.combo, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [(hm l i).2 (Ne.symm hl)]; simp)
        fun h => absurd (Finset.mem_univ i) h, ← mul_assoc, ← mul_assoc, ← Int.cast_mul,
        ← Int.cast_mul]
      congr 2
      exact hncoeff i
    simp only [hΛ, hψ]
    rw [hLx, hB, Finset.sum_congr rfl fun l _ => by rw [hL' l x hx']]
    simp only [mul_add, Finset.sum_add_distrib, Int.cast_sub, Int.cast_mul, Int.cast_sum]
    linarith
  -- so it is an integer everywhere off the circles before the slide, and constant there
  have hcont : ∀ x ∉ G.union, ContinuousAt Λ x := fun x hx =>
    ((continuous_const.mul L.continuous).sub
      (continuous_finsetSum _ fun l _ => continuous_const.mul (L' l).continuous)).continuousAt.sub
        (G.continuousAt_combo_of_notMem nG hx)
  have hdense : Dense E := by
    rw [hE]
    exact dense_compl_unions
  have hint : ∀ x ∉ G.union, ∃ j : ℤ, Λ x = j := fun x hx => by
    have hcl : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
    have := (hcont x hx).continuousWithinAt.mem_closure_image (hdense x)
    have hsub : Λ '' E ⊆ range ((↑) : ℤ → ℝ) := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨ψ y, (hval y hy).symm⟩
    obtain ⟨j, hj⟩ := closure_minimal hsub hcl this
    exact ⟨j, hj.symm⟩
  refine ⟨μ, n, hμ0, fun p hp => ?_⟩
  rw [← hGu, ← hHu] at hp
  obtain ⟨w, hw, hwp⟩ := hcomp p (hGu ▸ fun h => hp (Or.inl h))
  rw [← hGu] at hwp
  have hpG : p ∉ G.union := fun h => hp (Or.inl h)
  have : PreconnectedSpace (connectedComponentIn G.unionᶜ p) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have heq : Λ p = Λ w := eq_of_forall_exists_int
    (v := fun x : connectedComponentIn G.unionᶜ p => Λ x)
    (continuous_iff_continuousAt.2 fun x =>
      (hcont x (connectedComponentIn_subset _ _ x.2)).comp continuous_subtype_val.continuousAt)
    (fun x => hint x (connectedComponentIn_subset _ _ x.2))
    ⟨p, mem_connectedComponentIn hpG⟩ ⟨w, hwp⟩
  rw [hval p hp, hval w (hKE (hWK hw)), Int.cast_inj] at heq
  simp only [hψ, hφ.2.1 w hw, thinDomain_eq_zero_of_mem _ (hWK hw), mul_zero,
    Finset.sum_const_zero, sub_zero] at heq
  exact sub_eq_zero.1 heq

end FloerTheory.Slide

end
