/-
Lemmas only: the antichain of triangle domains to a thin slide from a guard of the loops.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.MoveTriple
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinUniqueness
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.LoopGuard
import Canon.Lemmas.FloerTheory.Invariance.Slide.Index.Loops
import Canon.Lemmas.FloerTheory.Invariance.Slide.Index.Zone
import Canon.Lemmas.FloerTheory.Invariance.Slide.PairDomains
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.AntichainEnds

/-!
# Antichains at a thin slide from guards

In the triple of a thin slide take two triangle classes into a generator with a guard of loops,
with one index and one multiplicity and comparable off a closed set that misses the guard and the
falling zeros.  Spliced with a loop at the third corner that has their difference of jumps and
vanishes at the guard they differ by a loop, which the guard kills, so their domains differ by a
periodic domain of the circles before the slide and the thin family.  Up to a positive factor this
is a combination of the thin domains that is not negative near the falling zeros, so it is zero
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 9.2, with a guard in place of admissibility of the triple).

## Main results

* `FloerTheory.Slide.eventually_hasTriangleAntichain`: the antichain.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsDiagramFamily)
open FarFloer.Signs (SlideFrame IsThinParam thinFamily thinBottom thinDomain moveTriple)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Slide

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {x : D.Generator i j} {θ : D.Generator j l} {y : D.Generator i l} {W Q E : Set D.Surface}
  {G : Set (D.pair i l hil).Generator}

include hij hjl in
/-- **An antichain from a guard and loops.**  It is enough that the loops at `θ` take all jumps
with index zero and values zero at the guard and the basepoints, and that of their domains only
zero is nowhere positive off `E`. -/
theorem hasTriangleAntichain_of_loops (hguard : HasLoopGuard (D.pair i l hil) W Q G)
    (hy : y ∈ G) (hW : W ⊆ range D.w) (hQ : ∀ q ∈ Q, q ∉ ⋃ a, familySet D.curve a)
    (hQE : ∀ q ∈ Q, q ∉ E)
    (hfree : ∀ n : Fin D.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) θ.1 θ.1) (e : D.Surface → ℤ),
        IsDomain (range ∘ D.curve j) (range ∘ D.curve l) φ e ∧
        IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 0 ∧
        (∀ q ∈ range D.w ∪ Q, e q = 0) ∧
        ∀ k t, (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve l m)) →
          HasJump e (D.curve j k) t (n k))
    (hnull : ∀ (φ : WhitneyClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) θ.1 θ.1)
      (e : D.Surface → ℤ), IsDomain (range ∘ D.curve j) (range ∘ D.curve l) φ e →
      (∀ m, e (D.w m) = 0) → (∀ q ∉ ⋃ a, familySet D.curve a, q ∉ E → e q ≤ 0) →
      ∀ q ∉ ⋃ a, familySet D.curve a, e q = 0) :
    TriangleLevels.HasTriangleAntichain E x θ y := by
  intro ψ ψ' μ hμ hμ' hw' hle p hp n hn
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab := D.transverse i j hij
  have hbc := D.transverse j l hjl
  have hac := D.transverse i l hil
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities ψ'
  choose t hta htc using fun k => HS.exists_angle_notMem_two ha hb hc
    (Isotopy.crosses_swap hab) hbc k
  choose j₁ hj₁ using fun k => HS.exists_hasJump_second ha hb hc hf (hta k) (htc k)
  choose j₂ hj₂ using fun k => HS.exists_hasJump_second ha hb hc hf' (hta k) (htc k)
  obtain ⟨c, e, he, hμe, heO, hje⟩ := hfree fun k => j₁ k - j₂ k
  have hsum : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l)
      (spliceSecond c ψ') (e + f') := fun q h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceSecond (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) h₁ h₂ h₃ ((he q (mem_offCurves_of_notMem h₂ h₃) _).2 rfl)
      (hf' q h₁ h₂ h₃)
  obtain ⟨φ, hφ, hmult⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac
    x.2.1 x.2.2 θ.2.1 θ.2.2 y.2.1 y.2.2 y.2.1 y.2.2 hμ
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμe hμ') hf hsum fun k =>
      ⟨t k, j₁ k, hta k, htc k, by
        have h := (hje k (t k) (htc k)).add (hj₂ k)
        rwa [sub_add_cancel] at h, hj₁ k⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hcirc : ∀ {q}, q ∉ ⋃ a, familySet D.curve a → ∀ a k, q ∉ range (D.curve a k) :=
    fun hq a k hk => hq (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, hk⟩⟩)
  have hgval : ∀ q ∉ ⋃ a, familySet D.curve a, g q = e q + f' q - f q := fun q hq =>
    ((hg q (mem_offCurves_of_notMem (hcirc hq i) (hcirc hq l)) _).1
      (hmult q (hcirc hq i) (hcirc hq j) (hcirc hq l))).symm
  have hat : ∀ q ∉ ⋃ a, familySet D.curve a,
      IsTriangleMultiplicity q ψ (f q) ∧ IsTriangleMultiplicity q ψ' (f' q) := fun q hq =>
    ⟨hf q (hcirc hq i) (hcirc hq j) (hcirc hq l), hf' q (hcirc hq i) (hcirc hq j) (hcirc hq l)⟩
  have hval : ∀ q ∉ ⋃ a, familySet D.curve a, ∀ {k}, IsTriangleMultiplicity q ψ' k → k = f' q :=
    fun q hq k hk => (existsUnique_isTriangleMultiplicity (hcirc hq i) (hcirc hq j) (hcirc hq l)
      ψ').unique hk (hat q hq).2
  have hg0 : ∀ q ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve l), g q = 0 := by
    refine hguard y hy φ g (by simpa using hφ) hg (fun q hq => ?_) fun q hq => ?_
    · obtain ⟨m, rfl⟩ := hW hq
      have hm := D.w_notMem_familySet m
      rw [hgval _ hm, heO _ (Or.inl ⟨m, rfl⟩), ← hval _ hm (hw' m _ (hat _ hm).1)]
      ring
    · have hm := hQ q hq
      rw [hgval _ hm, heO _ (Or.inr hq)]
      linarith [hle q hm (hQE q hq) _ _ (hat _ hm).1 (hat _ hm).2]
  have hdiff : ∀ q ∉ ⋃ a, familySet D.curve a, f' q - f q = -e q := fun q hq => by
    have := (hg0 q (mem_offCurves_of_notMem (hcirc hq i) (hcirc hq l))).symm.trans (hgval q hq)
    linarith
  have he0 : e p = 0 := hnull c e he (fun m => heO _ (Or.inl ⟨m, rfl⟩))
    (fun q hq hqE => by linarith [hle q hq hqE _ _ (hat q hq).1 (hat q hq).2, hdiff q hq]) p hp
  obtain rfl : n = f p := (existsUnique_isTriangleMultiplicity (hcirc hp i) (hcirc hp j)
    (hcirc hp l) ψ).unique hn (hat p hp).1
  rw [show f p = f' p by linarith [hdiff p hp]]
  exact (hat p hp).2

section Thin

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K}

/-- **The antichain from a guard.**  For small parameters two triangle classes into a guarded
generator with one index and one multiplicity, comparable off a closed set that misses the guard
and the falling zeros, have one domain; no admissibility of the triple is used. -/
theorem eventually_hasTriangleAntichain {a : Fin D.d → Circle → D.Surface}
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (ha : IsDiagramFamily D a) {Q : Set D.Surface} (hQ : Q.Finite)
    (hQc : ∀ y ∈ Q, ∀ l, y ∉ range (B.coreCurve l))
    (hQarc : Disjoint Q (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft))
    (hQa : Disjoint Q (circleSet a)) (hwK : range D.w ⊆ K) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
      ∀ (hcore : IsDiagramFamily D B.coreCurve) (hc : IsDiagramFamily D (thinFamily B ν η))
        (hab : Crosses a B.coreCurve) (hbc : Crosses B.coreCurve (thinFamily B ν η))
        (hac : Crosses a (thinFamily B ν η))
        (h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅)
        (W : Set D.Surface) (Gac : Set ((moveTriple ha hcore hc hab hbc hac h3).pair 0 2
          (by decide)).Generator),
        W ⊆ range D.w →
        HasLoopGuard ((moveTriple ha hcore hc hab hbc hac h3).pair 0 2 (by decide)) W Q Gac →
        ∀ (E : Set D.Surface), IsClosed E → (∀ l, thinBottom B ν η l ∉ E) → Disjoint E Q →
        ∀ (x : (moveTriple ha hcore hc hab hbc hac h3).Generator 0 1)
          (θ : (moveTriple ha hcore hc hab hbc hac h3).Generator 1 2),
        ∀ y ∈ Gac, TriangleLevels.HasTriangleAntichain E x θ y := by
  classical
  have hwcore : ∀ q ∈ range D.w, ∀ l, q ∉ range (B.coreCurve l) := fun q hq l hl => by
    obtain ⟨t, rfl⟩ := (B.range_coreCurve l).subset hl
    exact B.isBandFamily_shell.notMem l _ (by simp) (hwK hq)
  have hwarc : Disjoint (range D.w)
      (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) :=
    disjoint_left.2 fun q hq ⟨z, hz, e⟩ => disjoint_left.1 B.disjoint_avoid
      (mem_image_of_mem _ (FarFloer.Signs.segment_subset_window B hz)) (e ▸ hwK hq)
  obtain ⟨ν₀, hν₀, hzone⟩ := exists_offZone (B := B) ((finite_range D.w).union hQ)
    (fun q hq => hq.elim (hwcore q) (hQc q)) (hwarc.union_left hQarc)
  filter_upwards [FarFloer.Signs.eventually_eq_zero_of_nonneg_near_bottom
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint) haA,
    Ioo_mem_nhdsGT hν₀] with ν h1 hνI
  filter_upwards [h1, hzone ν hνI] with η ⟨P, htest⟩ hz
  refine ⟨P, fun hcore hc hab hbc hac h3 W Gac hW hguard E hE hEbot hEQ x θ y hy => ?_⟩
  obtain ⟨hO, hpants, hband⟩ := hz P
  have hb' : IsCurveFamily B.coreCurve :=
    Diag.isCurveFamily_of_isSmoothEmbedding hcore.isSmoothEmbedding hcore.disjoint
  have hc' : IsCurveFamily (thinFamily B ν η) :=
    Diag.isCurveFamily_of_isSmoothEmbedding hc.isSmoothEmbedding hc.disjoint
  refine hasTriangleAntichain_of_loops (D := moveTriple ha hcore hc hab hbc hac h3) (by decide)
    (by decide) (by decide) hguard hy hW (fun q hq hm => ?_)
    (fun q hq h => disjoint_left.1 hEQ h hq)
    (fun n => (exists_loop_thin P hcore hc (θ := θ.1) θ.2.1 θ.2.2 hO hpants hband n).1)
    fun φ e he hew hle q hq => ?_
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain ⟨k, hk⟩ := mem_iUnion.1 hi
    fin_cases i
    · exact disjoint_left.1 hQa hq (mem_iUnion.2 ⟨k, hk⟩)
    · exact hQc q hq k hk
    · exact hO (Or.inr hq) (Or.inr (mem_iUnion.2 ⟨k, hk⟩))
  -- the loop is a combination of the thin domains
  obtain ⟨M, N, hM, hcomb⟩ := exists_mul_eq_sum_thinDomain P hb' hwK
    (fun q hq => by
      obtain ⟨k, hk, -⟩ := hcore.component q hq
      exact ⟨_, mem_range_self k, hk⟩)
    (he.isPeriodicDomain hb'.isClosed_range hc'.isClosed_range
      fun q ⟨m, hm⟩ => hm ▸ hew m)
  have hoff : ∀ q ∉ ⋃ i, familySet (moveTriple ha hcore hc hab hbc hac h3).curve i,
      q ∉ circleSet B.coreCurve ∪ circleSet (thinFamily B ν η) := fun q hq h =>
    hq (h.elim (fun h => mem_iUnion.2 ⟨1, h⟩) fun h => mem_iUnion.2 ⟨2, h⟩)
  -- which is not positive near the falling zeros, hence trivial
  have hN : -N = 0 := htest (-N) _
      (moveTriple ha hcore hc hab hbc hac h3).dense_compl_curves fun l => by
    filter_upwards [hE.isOpen_compl.mem_nhds (hEbot l)] with u huE hu
    have hs : ∑ k, (-N) k * thinDomain B ν η k u = M * -e u := by
      rw [mul_neg, hcomb u (hoff u hu)]
      simp [Finset.sum_neg_distrib]
    rw [hs]
    exact mul_nonneg hM.le (neg_nonneg.2 (hle u hu huE))
  have h := hcomb q (hoff q hq)
  rw [neg_eq_zero.1 hN] at h
  simpa [hM.ne'] using h

end Thin

end FloerTheory.Slide

end
