/-
The winding of the self-incidence of a simple twisted curve in terms of the domain and the chords.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.CircleIdentity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.AngularField
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.LevelSheets

/-!
# The boundary part of the adjunction for twisted curves

The winding of the self-incidence of a simple twisted curve on circles close to the unit circle is
determined by the generators, the quadrant sums and the sequence of chords, as for curves that are
not twisted.

## Main results

* `BorderedFloer.Isotopy.Adjunction.winding_identity`: the identity.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField BorderedFloer.IndexAdditivity

noncomputable section

namespace BorderedFloer.Isotopy.Adjunction

open Strips Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {V : H.Surface → ℂ} {n m : H.Surface → ℤ}

/-- Over the circle the puncture is reached only at the heights of the chords. -/
theorem puncture_notMem (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) {z : ℂ} (hz : ‖z‖ = 1)
    (hne : ∀ q ∈ E, z ≠ circlePoint (edgeAngle (v q).im)) :
    H.puncture ∉ points (diskExtension w z) := by
  intro hp
  rcases eq_or_ne z.re 0 with hre | hre
  · obtain ⟨⟨-, hx⟩, -, hy⟩ := h.points_end hw
    have him : z.im = 1 ∨ z.im = -1 := by
      have e := Complex.sq_norm z
      rw [hz, Complex.normSq_apply, hre] at e
      exact (mul_self_eq_one_iff).1 (by linarith)
    obtain ⟨G, hG⟩ : ∃ G : H.Generator, H.puncture ∈ G.1 := by
      rcases him with hi | hi
      · exact ⟨y, (hy _).1 (by rwa [show z = Complex.I from Complex.ext (by simp [hre])
          (by simp [hi])] at hp)⟩
      · exact ⟨x, (hx _).1 (by rwa [show z = -Complex.I from Complex.ext (by simp [hre])
          (by simp [hi])] at hp)⟩
    obtain ⟨j, hj⟩ : ∃ j, H.puncture ∈ range (H.beta j) := by
      simpa [AnalyticBorderedDiagram.betaSet] using (G.2.1 hG).2
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj H.endChart_spec.1
  · obtain ⟨c, s, hside, hc, hs, hsw⟩ := h.exists_fibre hw hz hre
    rw [hsw, Multiset.mem_map] at hp
    obtain ⟨q, hq, hqp⟩ := hp
    have hqE := (h.eq_puncture_iff q).1 hqp
    have hvq := ((hs q).1 hq).2
    have hre1 := h.re_east hqE
    refine hne q hqE ?_
    rw [(edgeAngle_spec _).2, ← hc, ← hvq]
    congr 1
    exact Complex.ext (by simp [hre1]) (by simp)

/-- **The boundary part of the adjunction.** -/
theorem winding_identity (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) (hV : Strips.IsAngularField H.1 V) {N : Set H.Surface}
    (hN : N ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ N, ∀ b : ℂ, (J s a b : ℂ) = Complex.I * b)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, HasWindingAt a w (n a))
    (hconst : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hjump : HasCornerJumps n x y) (hm : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a))
    {FR : ℂ → ℂ} (hFR : IsGlued (closedBall 0 1) (diskExtension w) (diskExtension w)
      (fun φ z => selfIncidence V φ.1 (diskExtension w z)) FR)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ < 1)
    (hzero : ∀ z : ℂ, ρ₀ ≤ ‖z‖ → ‖z‖ ≤ 1 → FR z = 0 →
      ‖z‖ = 1 ∧ H.puncture ∈ points (diskExtension w z))
    {W : ℤ} (hW : ∀ ρ ∈ Ico ρ₀ 1, HasWinding (fun z => FR (ρ * z)) W) :
    4 * W + 2 * (turnSum H.1 V y - turnSum H.1 V x) =
      (∑ᶠ a ∈ x.1, m a) + (∑ᶠ a ∈ y.1, m a) + 2 * twiceIotaSequence ρs +
        ∑ l : Fin ρs.length, ∑ a ∈ ρs[(l : ℕ)], (endSign Z a.2 - endSign Z a.1) := by
  classical
  obtain ⟨t, lab, ht, hbij, hl⟩ := h.chords
  obtain ⟨Φ⟩ := exists_rotatingPush H.1 hV
  suffices key : ∃ (M : ℕ) (t : Fin M → ℝ) (ρ : Fin M → Finset (Fin (4 * k) × Fin (4 * k)))
      (R : Fin M → ℝ) (P : Fin M → Fin H.genus → ℂ → H.Surface)
      (C : Fin M → Finset (Fin H.genus)) (ch : Fin M → Fin H.genus → Fin (4 * k) × Fin (4 * k))
      (g : Fin M → Fin H.genus → ℂ → ℂ), StrictMono t ∧
      (∀ l, IsLevel H.1 (diskExtension w) (t l) (R l) (P l) (C l) (ch l) (g l)) ∧
      (∀ l, BijOn (ch l) ↑(C l) ↑(ρ l)) ∧
      (∀ q ∈ E, ∃ l, t l = (v q).im) ∧ twiceIotaSequence ρs = twiceIotaSequence (List.ofFn ρ) ∧
      ∑ l : Fin ρs.length, ∑ a ∈ ρs[(l : ℕ)], (endSign Z a.2 - endSign Z a.1) =
        ∑ l, ∑ a ∈ ρ l, (endSign Z a.2 - endSign Z a.1) by
    obtain ⟨M, t, ρ, R, P, C, ch, g, ht, hlev, hbij, hcover, hseq, hside⟩ := key
    have hev := eventually_winding_levels Φ hV (fun z hz => h.points_mem hw hz) (h.points_end hw).1
      (h.points_end hw).2 hn ht hlev (fun z hz hne => puncture_notMem h hw hz fun q hq => by
        obtain ⟨l, hl⟩ := hcover q hq
        exact hl ▸ hne l) hFR hρ₀ hzero hW
    have hneg : Tendsto (fun e : ℝ => -e) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with e (he : (0 : ℝ) < e)
        exact neg_ne_zero.2 he.ne'
    have hpos : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝[≠] 0) :=
      nhdsWithin_mono _ fun e (he : (0 : ℝ) < e) => he.ne'
    obtain ⟨e, hp, hq, hsh, hs⟩ := ((hpos.eventually hev).and ((hneg.eventually hev).and
      ((hpos.eventually (eventually_isSmallShift H.angle_spec.1 (endSign_eq (Z := Z))
        H.angle_spec.2)).and
        (eventually_sum_push hV Φ.isPush hconst hjump hm)))).exists
    have hd := level_defects hlev hbij hsh.1
    rw [finsum_mem_add_distrib (CurvePunctures.finite_generator x),
      finsum_mem_add_distrib (CurvePunctures.finite_generator y)] at hs
    simp only [neg_neg] at hq
    rw [hseq, hside]
    linarith
  rcases isEmpty_or_nonempty (Fin (4 * k) × Fin (4 * k)) with hE | hE
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0,
      fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
      fun q hq => (hE.false (lab ⟨q, hq⟩).2).elim, ?_, by simp [Finset.eq_empty_of_isEmpty]⟩
    rw [← List.ofFn_getElem (xs := ρs), twiceIotaSequence_ofFn, List.ofFn_zero, twiceIotaSequence]
    simp [Finset.eq_empty_of_isEmpty, twiceIota, twiceLink]
  · set lab' : X → Fin (4 * k) × Fin (4 * k) := fun q =>
      if hq : q ∈ E then (lab ⟨q, hq⟩).2 else Classical.arbitrary _ with hlab'
    have hlev : ∀ l : Fin ρs.length, ∃ R P C ch g,
        IsLevel H.1 (diskExtension w) (t l) R P C ch g ∧ BijOn ch ↑C ↑(ρs[(l : ℕ)]) := by
      intro l
      have hheight : ∀ {q} (hq : q ∈ E), v q = 1 + t l * Complex.I ↔ (lab ⟨q, hq⟩).1 = l :=
        fun {q} hq => by
          rw [(hl ⟨q, hq⟩).1]
          refine ⟨fun e => ht.injective ?_, fun e => by rw [e]⟩
          simpa using congrArg Complex.im e
      refine exists_isLevel h hw hN hJ (t l) (lab := lab') ⟨fun q hq => ?_, fun q hq q' hq' e => ?_,
        fun a ha => ?_⟩ fun q hq _ => by rw [hlab']; simp only [dif_pos hq]; exact (hl ⟨q, hq⟩).2
      · simp only [hlab', dif_pos hq.1]
        have key : ∀ z : Fin ρs.length × (Fin (4 * k) × Fin (4 * k)),
            z.2 ∈ ρs[(z.1 : ℕ)] → z.1 = l → z.2 ∈ ρs[(l : ℕ)] := fun z hz e => by subst e; exact hz
        exact key _ (hbij.mapsTo (mem_univ _)) ((hheight hq.1).1 hq.2)
      · simp only [hlab', dif_pos hq.1, dif_pos hq'.1] at e
        exact congrArg Subtype.val (hbij.injOn (mem_univ ⟨q, hq.1⟩) (mem_univ ⟨q', hq'.1⟩)
          (Prod.ext (((hheight hq.1).1 hq.2).trans ((hheight hq'.1).1 hq'.2).symm) e))
      · obtain ⟨⟨q, hq⟩, -, e⟩ := hbij.surjOn (show ((l, a) : Fin ρs.length × _) ∈
          {l : Fin ρs.length × (Fin (4 * k) × Fin (4 * k)) | l.2 ∈ ρs[(l.1 : ℕ)]} from ha)
        exact ⟨q, ⟨hq, (hheight hq).2 (by rw [e])⟩, by simp [hlab', dif_pos hq, e]⟩
    choose R P C ch g hlev hch using hlev
    refine ⟨_, t, fun l => ρs[(l : ℕ)], R, P, C, ch, g, ht, hlev, hch,
      fun q hq => ⟨(lab ⟨q, hq⟩).1, by rw [(hl ⟨q, hq⟩).1]; simp⟩, by rw [List.ofFn_getElem], rfl⟩

end BorderedFloer.Isotopy.Adjunction
