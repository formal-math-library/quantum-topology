/-
Generic movies of the discs on the faces together with chains.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.DiscChain
import Canon.Lemmas.Knot.AlexanderOne.Chain.System
import Canon.Lemmas.Knot.AlexanderOne.Proofs.ChainInput
import Canon.Lemmas.Knot.AlexanderOne.Proofs.CurveDisc

/-!
# Face movies together with chains

Over the offsets of the curves of compression data any steps have movies whose systems are
generic together with disc movies from the ovals, of the same base and slope.  The crossings
of the disc movie of an oval with a branch add up to the entry of the linking matrix in the order
of their offsets, the oval having offset zero.

## Main results

* `Knot.AlexanderOne.CutData.OffsetData.exists_faceMovies`
* `Knot.AlexanderOne.CutData.OffsetData.linking_movie_zero`
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Real Function Filter

noncomputable section

namespace Knot.AlexanderOne.CutData.OffsetData

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : CutData K}
  (O : D.OffsetData)

/-- The oval is the curve of the band. -/
theorem curve_inr_eq (k : Fin D.genus) : O.curve (some (.inr k)) = D.bandCore k :=
  funext fun t => (O.curve_some _ t).trans (D.bandCore_eq k t).symm

/-- The centres of the circles of the disc movies. -/
def discCentre (k : ℕ) : EuclideanSpace ℝ (Fin 3) := !₂[0, 3 * ((k : ℝ) + 1), 0]

/-- They are far from the axes of the chains. -/
theorem two_lt_norm_discCentre_sub (k i : ℕ) :
    2 < ‖Chain.flatPart (discCentre k - Chain.WalkSteps.axisFoot i)‖ := by
  have h := PiLp.norm_apply_le (Chain.flatPart (discCentre k - Chain.WalkSteps.axisFoot i)) 1
  simp [Chain.flatPart_apply, discCentre, Chain.WalkSteps.axisFoot] at h ⊢
  rw [abs_of_pos (by positivity)] at h
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- **Face movies with chains.**  Any steps over the offsets have movies with shifts below any
bound, and there are disc movies of any small base and slope on the ovals, such that the systems of
that base and slope are generic without triple points, the discs fit to them and all their
crossings with each other and with branches are regular; the ovals miss all proper offsets at the
starts. -/
theorem exists_faceMovies (P : Chain.WalkSteps (Option (Fin D.genus ⊕ Fin D.genus))) {δ : ℝ}
    (hδ : 0 < δ) {m A : ℝ} (hA : 0 < A) (hAm : A ≤ m) (hmR : m ≤ D.faceRadius) :
    ∃ (M : P.Movies O.curve (fun y t => D.normal (O.curve y t)) O.width)
      (E : Fin D.genus → Chain.DiscMovie),
      (∀ z, M.shift z < δ) ∧ (∀ k, D.IsFaceMovie k (E k)) ∧
      (∀ k, (E k).base = m ∧ (E k).slope = A) ∧
      (∀ i j, ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
        (i ≠ j ∨ (x.2.1 : Real.Angle) ≠ x.2.2) →
        (E i).movie x.1 x.2.1 = (E j).movie x.1 x.2.2 →
        Chain.crossingDet (E i).movie (E j).movie x ≠ 0) ∧
      ∀ (T : ℝ) (hT : 0 ≤ T),
        (M.system O.angle_eq_of_curve_eq O.offset_inj m hA hT).IsGeneric ∧
        (M.system O.angle_eq_of_curve_eq O.offset_inj m hA hT).HasNoTriple ∧
        ∀ k, (E k).FitsSystem (M.system O.angle_eq_of_curve_eq O.offset_inj m hA hT) ∧
          (∀ i (p : Fin ((M.system O.angle_eq_of_curve_eq O.offset_inj m hA hT).chain i).pieces)
              (a s t : ℝ), a ≠ 0 → |a| ≤ 1 →
            (E k).curve 0 s ≠
              ((M.system O.angle_eq_of_curve_eq O.offset_inj m hA hT).chain i).curve p 0 t +
              a • ((M.system O.angle_eq_of_curve_eq O.offset_inj m hA hT).chain i).field p 0 t) ∧
          ∀ B (x : ℝ × ℝ × ℝ), x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
            (E k).movie x.1 x.2.1 =
              (M.system O.angle_eq_of_curve_eq O.offset_inj m hA hT).movie B x.1 x.2.2 →
            Chain.crossingDet (E k).movie
              ((M.system O.angle_eq_of_curve_eq O.offset_inj m hA hT).movie B) x ≠ 0 := by
  have hA1 : A < 1 := by
    have : D.rimScale ≤ 1 - D.level := min_le_right _ _
    unfold faceRadius at hmR
    linarith [D.level_pos, D.rimScale_pos]
  classical
  have hev := eventually_all.2 fun k : Fin D.genus =>
    Chain.eventually_exists_thickFamily (O.homotopic (some (.inr k)))
  obtain ⟨e, hsub, he : 0 < e⟩ := (hev.and self_mem_nhdsWithin).exists
  choose Γ W hthick h0 hW0 h1 hW1 using fun k : Fin D.genus => hsub k (discCentre k)
  obtain ⟨M, τ, hshift, hgen, hcross, hdisc, htri, hchain⟩ :=
    P.exists_movies (b := O.curve) (n := (fun y t => D.normal (O.curve y t))) O.homotopic O.homotopic_neg O.width_pos
      hδ hthick
  have hside : ∀ k t, ⟪cross (deriv (Γ k 0) t) (W k 0 t), D.bandField k t⟫_ℝ ≠ 0 := fun k t h => by
    refine Vassiliev.tripleProduct_ne_zero_of_linearIndependent
      (D.linearIndependent_bandField k t) ?_
    rw [h0, hW0, O.curve_inr_eq] at h
    rw [tripleProduct_eq_inner_cross, ← neg_eq_zero]
    refine (mul_eq_zero.1 (?_ : e * _ = 0)).resolve_left he.ne'
    rw [← h]
    simp only [inner_eq_three, cross]
    simp
    ring
  choose σ hσ hσpos using fun k : Fin D.genus => Chain.exists_side
    (((contDiff_cross ((Chain.contDiff_deriv_slice (hthick k).contDiff_curve).comp
        (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id))
      ((hthick k).contDiff_field.comp (contDiff_const.prodMk contDiff_id))).inner ℝ
        (D.contDiff_bandField k)).continuous) (hside k)
  let E : Fin D.genus → Chain.DiscMovie := fun k =>
    { curve := Γ k, field := W k, perturb := τ k, centre := discCentre k
      second := D.bandField k, side := σ k, base := m, slope := A
      slope_pos := hA, slope_le := hAm, slope_lt_one := hA1, thick := hthick k
      cross_ne := hcross k, curve_one := h1 k, field_one := hW1 k
      contDiff_second := D.contDiff_bandField k, periodic_second := D.periodic_bandField k
      sq_side := hσ k, inner_side_pos := hσpos k }
  have hoffs : ∀ k (i : Fin P.count) (p : Fin (P.length i)) (a s t : ℝ), a ≠ 0 → |a| ≤ 1 →
      Γ k 0 s ≠ M.curve ⟨i, p⟩ 0 t + a • M.field ⟨i, p⟩ 0 t := fun k i p a s t ha ha' heq => by
    simp only [h0, M.curve_zero, M.field_zero, smul_smul] at heq
    have hsgn : |(P.sign i p : ℝ)| = 1 := by rcases P.sign_eq i p with h | h <;> simp [h]
    have habs : |a * ((P.sign i p : ℝ) * M.shift ⟨i, p⟩)| = |a| * M.shift ⟨i, p⟩ := by
      rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos (M.shift_pos _)]
    have := (O.offset_inj (some (.inr k)) (P.label i p) s t 0 _ (by simp [O.width_pos.le])
      (habs.trans_le ((mul_le_of_le_one_left (M.shift_pos _).le ha').trans (M.shift_lt _).le))
      (by rw [zero_smul, add_zero]; exact heq)).1
    rw [← this, abs_zero] at habs
    exact (mul_pos (abs_pos.2 ha) (M.shift_pos ⟨i, p⟩)).ne habs
  refine ⟨M, E, hshift, fun k => ⟨hmR, (h0 k).trans (O.curve_inr_eq k), rfl, ⟨e, he.ne', ?_⟩,
    fun c s t hc hst => hdisc k k (c, s, t) hc (.inr hst), htri k⟩, fun k => ⟨rfl, rfl⟩, hdisc,
    fun T hT => ⟨(hgen _ _ _ A hA T hT).1, (hgen _ _ _ A hA T hT).2,
      fun k => ⟨⟨fun i => rfl, fun i => rfl, fun i => two_lt_norm_discCentre_sub k i,
        fun i p a s t ha => hoffs k i p a s t (fun h => by norm_num [h] at ha)⟩, hoffs k, ?_⟩⟩⟩
  · show W k 0 = _
    rw [hW0, O.curve_inr_eq]
    rfl
  · rintro ⟨z, d⟩ x hx heq
    exact hchain k z d x hx heq

/-- **The linking of an oval with the start of a branch**: the entry in the order of the offsets,
the oval having offset zero. -/
theorem linking_movie_zero {P : Chain.WalkSteps (Option (Fin D.genus ⊕ Fin D.genus))}
    (M : P.Movies O.curve (fun y t => D.normal (O.curve y t)) O.width) (m : ℝ) {A : ℝ}
    (hA : 0 < A) {T : ℝ} (hT : 0 ≤ T) (k : Fin D.genus) (z : P.Step) (d : Bool) :
    curveLinkingNumber (D.bandCore k)
        ((M.system O.angle_eq_of_curve_eq O.offset_inj m hA hT).movie (z, d) 0) =
      Chain.orderedEntry (Chain.dummyExtend D.linking) 0
        (Chain.branchShift (P.sign z.1) (fun p => M.shift ⟨z.1, p⟩ / 2) (z.2, d))
        (some (.inr k)) (P.label z.1 z.2) := by
  set s := Chain.branchShift (P.sign z.1) (fun p => M.shift ⟨z.1, p⟩ / 2) (z.2, d) with hs
  have hmov : (M.system O.angle_eq_of_curve_eq O.offset_inj m hA hT).movie (z, d) 0 = fun t =>
      O.curve (P.label z.1 z.2) t + s • D.normal (O.curve (P.label z.1 z.2) t) := funext fun t => by
    rw [M.movie_zero]
    simp only [hs, Chain.branchShift, Chain.branchSign]
    cases d <;> simp <;> module
  have habs : |s| = M.shift z / 2 := by
    rcases P.sign_eq z.1 z.2 with h | h <;> cases d <;>
      simp [hs, Chain.branchShift, Chain.branchSign, h, (half_pos (M.shift_pos z)).le]
  have hne : (0 : ℝ) ≠ s := fun h => by rw [← h, abs_zero] at habs; linarith [M.shift_pos z]
  rw [hmov, ← O.linking_orderedEntry (some (.inr k)) (P.label z.1 z.2) 0 s
    (by rw [abs_zero]; exact O.width_pos.le) (by linarith [M.shift_lt z, M.shift_pos z]) hne]
  simp [← O.curve_inr_eq k]

end Knot.AlexanderOne.CutData.OffsetData
