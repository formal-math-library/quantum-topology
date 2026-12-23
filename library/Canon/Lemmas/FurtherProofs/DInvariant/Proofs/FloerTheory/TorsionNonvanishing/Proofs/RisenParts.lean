import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.StraightHeights
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RiseIndex
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.ArcLifts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.PartClasses

/-!
# Parts of risen generators

Between a straight crossing of the dual circle of `j` and the crossing to which it rises runs a
segment of a lower circle.  With the winding it carries the turns of the wound circle to those of
the dual circle, and a whole turn of the wound circle is, by the periodic domain of `j`, one of
the other circles.  So when two risen generators are in one part, so are the two they rise from
(Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Sections 9 and 10).

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.mem_part_of_isRiseOf`:
  one part below. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing _root_.FloerTheory.TorsionNonvanishing.WindFrame

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ} {j : Fin k}

/-- The height of the translate of the dual circle at an angle. -/
def dualHeight (F : WindFrame X d k) (h : Fin d → ℝ → ℝ) (j : Fin k) (s : ℝ) : ℝ :=
  1 / 4 * h (F.idx j) s + -3 / 4

omit [RiemannSurface X] in
/-- The segment of a radius of the near part between two of its heights is on its lower circle. -/
theorem exists_radius_angle (F : WindFrame X d k) {x t t' : ℝ} {a : Fin d}
    (hx : x ∈ F.nearLevel j a)
    (ht : t ∈ Ioo (-1 : ℝ) (-1 / 2)) (ht' : t' ∈ Ioo (-1 : ℝ) (-1 / 2)) {θ : ℝ}
    (hθ : F.lower a (Circle.exp θ) = F.dual j (x, t)) :
    ∃ θ', F.lower a (Circle.exp θ') = F.dual j (x, t') ∧
      ∀ (u : C(X, Circle)) (H : ℝ → ℝ) (Φ : ℝ × ℝ → ℝ), IsCircleLift u (F.lower a) H →
        Continuous Φ → (∀ p, Circle.exp (Φ p) = u (F.dual j p)) →
        H θ' - H θ = Φ (x, t') - Φ (x, t) := by
  refine exists_angle_of_segment (F.lower_isSmoothEmbedding a).isEmbedding
    (F.isBand_dual j).contMDiff.continuous (fun r hr => ?_) hθ
  have hr' : r ∈ Ioo (-1 : ℝ) (-1 / 2) := ordConnected_Ioo.uIcc_subset ht ht' hr
  have hu : |4 * r + 3| < 1 := _root_.abs_lt.2 ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
  have := ((F.isRadial_near j).mem_iff a (x, 4 * r + 3) hu).2 hx
  rwa [subBand, show (1 / 4 : ℝ) * (4 * r + 3) + -3 / 4 = r by ring] at this

namespace IsSmallTranslate

variable (hh : F.IsSmallTranslate n h)

include hh

/-- The translate of the dual circle in its band. -/
theorem family_erase_exp (A : Finset (Fin k)) (s : ℝ) :
    F.family (A.erase j) n h (F.idx j) (Circle.exp s) = F.dual j (s, F.dualHeight h j s) := by
  rw [F.family_exp _ n (hh.periodic _), F.windBand_of_notMem n (Finset.notMem_erase j A)]
  rfl

omit [RiemannSurface X] in
/-- Its heights are in the near part. -/
theorem dualHeight_mem (s : ℝ) : F.dualHeight h j s ∈ Ioo (-1 : ℝ) (-1 / 2) := by
  have := _root_.abs_lt.1 (hh.abs_lt (F.idx j) s)
  unfold dualHeight
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- **The rise in lifts**: up to a constant, the lift along the wound circle at a crossing of the
rising piece less the lift along the dual circle below it is the increase along the radius. -/
theorem exists_rise_const {u : C(X, Circle)} {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ)
    (hΦu : ∀ p, Circle.exp (Φ p) = u (F.dual j p)) {ρ : ℝ → ℝ}
    (hρ : F.IsWoundArc (F.family A n h) n j (F.windAngle n h j) ρ) {H H' : ℝ → ℝ}
    (hH : IsCircleLift u (F.family A n h (F.idx j)) H)
    (hH' : IsCircleLift u (F.family (A.erase j) n h (F.idx j)) H') :
    ∃ K : ℝ, ∀ (x t : ℝ) (l : ℤ), t ∈ outerHeights →
      F.windAngle n h j t = x + l * (2 * π) →
      H (ρ t) - H' (x + l * (2 * π)) = Φ (x, t) - Φ (x, F.dualHeight h j x) + K := by
  have ht₀ : (-3 / 4 : ℝ) ∈ outerHeights := ⟨by norm_num, by norm_num⟩
  refine ⟨H (ρ (-3 / 4)) - Φ (F.windAngle n h j (-3 / 4), -3 / 4) -
    (H' 0 - Φ (0, F.dualHeight h j 0)), fun x t l ht hσ => ?_⟩
  have hcd : Continuous (F.dualHeight h j) :=
    (continuous_const.mul (hh.contDiff _).continuous).add continuous_const
  have hσc : ContinuousOn (fun t => Φ (F.windAngle n h j t, t)) outerHeights :=
    hΦ.comp_continuousOn (ContinuousOn.prodMk
      (fun r hr => (hρ.differentiableAt_σ r hr).continuousAt.continuousWithinAt) continuousOn_id)
  have hρc : ContinuousOn (fun t => H (ρ t)) outerHeights :=
    hH.1.comp_continuousOn fun r hr => (hρ.differentiableAt_ρ r hr).continuousAt.continuousWithinAt
  have e₁ := sub_eq_sub_of_exp_eq (P := fun t => H (ρ t))
    (Q := fun t => Φ (F.windAngle n h j t, t)) isPreconnected_Ioo hρc hσc
    (fun r hr => by rw [hH.2, hρ.apply_exp r hr, hΦu]) ht₀ ht
  have e₂ := sub_eq_sub_of_exp_eq (P := H') (Q := fun s => Φ (s, F.dualHeight h j s))
    isPreconnected_univ hH'.1.continuousOn (hΦ.comp (continuous_id.prodMk hcd)).continuousOn
    (fun s _ => by rw [hH'.2, hh.family_erase_exp A, hΦu]) (mem_univ 0)
    (mem_univ (x + l * (2 * π)))
  have e₃ := sub_eq_sub_of_exp_eq (P := fun r => Φ (x + l * (2 * π), r))
    (Q := fun r => Φ (x, r)) isPreconnected_univ
    (hΦ.comp (continuous_const.prodMk continuous_id)).continuousOn
    (hΦ.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun r _ => by rw [hΦu, hΦu, (F.isBand_dual j).periodic_int])
    (mem_univ (F.dualHeight h j x)) (mem_univ t)
  simp only [hσ] at e₁ e₂ e₃
  rw [show F.dualHeight h j (x + l * (2 * π)) = F.dualHeight h j x by
    simp only [dualHeight, (hh.periodic (F.idx j)).int_mul l x]] at e₂
  linarith

end IsSmallTranslate

namespace IsWinding

variable (hw : F.IsWinding n h)

include hw

/-- The part of a generator by angles on the circles. -/
theorem mem_part_iff_angles (hd : 0 < d) (c e : F.GeneratorIndex A n) :
    hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) e ∈
      part _ (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
        c) ↔
    ∃ sa ea sb eb : Fin d → ℝ,
      (∀ q, F.lower (c.1.1 q) (Circle.exp (sa (c.1.1 q))) = F.crossingPoint A n h q (c.1.2 q)) ∧
      (∀ q, F.lower (e.1.1 q) (Circle.exp (ea (e.1.1 q))) = F.crossingPoint A n h q (e.1.2 q)) ∧
      (∀ q, F.family A n h q (Circle.exp (sb q)) = F.crossingPoint A n h q (e.1.2 q)) ∧
      (∀ q, F.family A n h q (Circle.exp (eb q)) = F.crossingPoint A n h q (c.1.2 q)) ∧
      ∀ (u : C(X, Circle)) (Ha Hb : Fin d → ℝ → ℝ),
        (∀ q, IsCircleLift u (F.lower q) (Ha q)) →
        (∀ q, IsCircleLift u (F.family A n h q) (Hb q)) →
        ∑ q, (Ha q (ea q) - Ha q (sa q)) + ∑ q, (Hb q (eb q) - Hb q (sb q)) = 0 := by
  have hh := hw.isSmallTranslate
  have : Nonempty X := ⟨F.z⟩
  have hdd : 2 ≤ d ∨ (d = 1 ∧ d ≤ 1) := by omega
  have hlow : ∀ (c : F.GeneratorIndex A n) (s : Fin d → ℝ),
      SymmetricProductSpace.mk (fun q => F.lower q (Circle.exp (s q))) =
          SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) ↔
        ∀ q, F.lower (c.1.1 q) (Circle.exp (s (c.1.1 q))) =
          F.crossingPoint A n h q (c.1.2 q) := fun c s => by
    constructor
    · intro e q
      have hperm : SymmetricProductSpace.mk (fun a =>
          F.crossingPoint A n h (c.1.1.symm a) (c.1.2 (c.1.1.symm a))) =
          SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) :=
        (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨c.1.1, funext fun q => by simp⟩
      have := congrFun (eq_of_mk_eq (C := range ∘ F.lower) F.lower_disjoint
        (p := fun q => F.lower q (Circle.exp (s q)))
        (q := fun a => F.crossingPoint A n h (c.1.1.symm a) (c.1.2 (c.1.1.symm a)))
        (fun a => mem_range_self _)
        (fun a => by simpa using ((hh.bijOn_crossingPoint A _ _).mapsTo (c.2 (c.1.1.symm a))).2)
        (e.trans hperm.symm)) (c.1.1 q)
      simpa using this
    · intro e
      exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨c.1.1, funext fun q => (e q).symm⟩
  have hup : ∀ (c : F.GeneratorIndex A n) (s : Fin d → ℝ),
      SymmetricProductSpace.mk (fun q => F.family A n h q (Circle.exp (s q))) =
          SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) ↔
        ∀ q, F.family A n h q (Circle.exp (s q)) = F.crossingPoint A n h q (c.1.2 q) :=
    fun c s => ⟨fun e q => congrFun (eq_of_mk_eq (C := range ∘ F.family A n h)
      (F.disjoint_family A n hh.abs_lt) (fun q => mem_range_self _)
      (fun q => ((hh.bijOn_crossingPoint A _ _).mapsTo (c.2 q)).1) e) q,
      fun e => congrArg _ (funext e)⟩
  refine (mem_part_iff (D := hh.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) rfl).trans
    ((nonempty_whitneyClass_iff_angles F.isOfType hdd F.isCurveFamily_lower
      (hh.isCurveFamily A)).trans ?_)
  refine exists_congr fun sa => exists_congr fun ea => exists_congr fun sb =>
    exists_congr fun eb => ?_
  rw [hh.generatorEquiv_apply hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c,
    hh.generatorEquiv_apply hd A (hw.isPreconnected A) F.z (hw.z_notMem A) e]
  rw [hlow c, hlow e, hup e, hup c]

/-- The core of `j` turns as a combination of the lower circles and the other circles. -/
theorem exists_degree_combination (hj : j ∈ A) : ∃ x y : Fin d → ℤ, y (F.idx j) = 0 ∧
    ∀ u : C(X, Circle),
      Circle.degree (u.comp
          ⟨F.family A n h (F.idx j), (hw.isAttachingFamily A).isCurveFamily.continuous _⟩) =
        ∑ i, x i * Circle.degree (u.comp
            ⟨F.lower i, (F.isCurveFamily_lower).continuous i⟩) +
          ∑ q, y q * Circle.degree (u.comp
            ⟨F.family A n h q, (hw.isAttachingFamily A).isCurveFamily.continuous q⟩) := by
  classical
  have := F.isOfType.compactSpace
  obtain ⟨x, y, hxy, -, -, hyidx⟩ := F.exists_frame_jumps
  refine ⟨x j, fun q => if q = F.idx j then 0 else y j q, if_pos rfl, fun u => ?_⟩
  have h0 := hxy j u
  rw [← hw.sum_degree_family (F.isAttachingFamily_core).1 (y j)
    (fun i hi => by rw [hyidx, if_neg fun (e : i = j) => hi (e ▸ hj)]) u,
    Finset.sum_congr rfl fun q _ => (congrArg (· * _) (show y j q =
      (if q = F.idx j then (0 : ℤ) else y j q) + (if q = F.idx j then -1 else 0) by
        split_ifs with hq
        · rw [hq, hyidx, if_pos rfl, zero_add]
        · rw [add_zero]))] at h0
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, neg_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0 ⊢
  linarith

/-- **When two risen generators are in one part, so are those they rise from.** -/
theorem mem_part_of_isRiseOf (hd : 0 < d) (hj : j ∈ A) {c e : F.GeneratorIndex A n}
    {c' e' : F.GeneratorIndex (A.erase j) n} {x y : ℝ} {l m : ℤ}
    (hc : F.IsRiseOf j c c' x l) (he : F.IsRiseOf j e e' y m)
    (hpart : hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) e ∈
      part _ (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
        c)) :
    hw.isSmallTranslate.generatorEquiv hd (A.erase j) (hw.isPreconnected _) F.z (hw.z_notMem _)
        e' ∈
      part _ (hw.isSmallTranslate.generatorEquiv hd (A.erase j) (hw.isPreconnected _) F.z
        (hw.z_notMem _) c') := by
  classical
  have hh := hw.isSmallTranslate
  obtain ⟨ρ, hρ⟩ := hw.exists_isWoundArc A j hj
  obtain ⟨hx, hxa, hl⟩ := IsRiseOf.mem F hc
  obtain ⟨hy, hya, hm⟩ := IsRiseOf.mem F he
  obtain ⟨hc₁, hc₂, hc₃, hc₄⟩ := hc
  obtain ⟨he₁, he₂, he₃, he₄⟩ := he
  obtain ⟨sa, ea, sb, eb, hsa, hea, hsb, heb, hsum⟩ := (hw.mem_part_iff_angles hd c e).1 hpart
  -- the two risen crossings
  obtain ⟨ht, hσt⟩ := hh.crossingHeight_spec (P := .rise) hx
    (by simpa [pieceLevel] using hxa) hl
  obtain ⟨hs, hσs⟩ := hh.crossingHeight_spec (P := .rise) hy
    (by simpa [pieceLevel] using hya) hm
  set t := F.crossingHeight n h j .rise x l with ht_def
  set s := F.crossingHeight n h j .rise y m with hs_def
  have hout : ∀ r ∈ Piece.rise.heights, r ∈ outerHeights ∧ r ∈ Ioo (-1 : ℝ) (-1 / 2) :=
    fun r hr => by
      obtain ⟨h₁, h₂⟩ := hr
      simp only [Piece.lo, Piece.hi] at h₁ h₂
      exact ⟨mem_outerHeights ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hpt : F.crossingPoint A n h (F.idx j) (c.1.2 (F.idx j)) = F.dual j (x, t) := by
    rw [hc₃]; rfl
  have hps : F.crossingPoint A n h (F.idx j) (e.1.2 (F.idx j)) = F.dual j (y, s) := by
    rw [he₃]; rfl
  have hρexp : ∀ {r : ℝ} {z : ℝ} {p : ℤ}, r ∈ outerHeights →
      F.windAngle n h j r = z + p * (2 * π) →
      F.family A n h (F.idx j) (Circle.exp (ρ r)) = F.dual j (z, r) := fun {r z p} hr hσ => by
    rw [hρ.apply_exp r hr, hσ, (F.isBand_dual j).periodic_int]
  have hinj := (hh.isCurveFamily A).injective (F.idx j)
  obtain ⟨p, hp⟩ := Circle.exp_eq_exp.1 (hinj ((heb (F.idx j)).trans
    (hpt.trans (hρexp (hout _ ht).1 hσt).symm)))
  obtain ⟨p', hp'⟩ := Circle.exp_eq_exp.1 (hinj ((hsb (F.idx j)).trans
    (hps.trans (hρexp (hout _ hs).1 hσs).symm)))
  -- the straight crossings below
  obtain ⟨θ, hθ, hθΦ⟩ := F.exists_radius_angle hxa (hout _ ht).2
    (hh.dualHeight_mem (j := j) x) ((hsa (F.idx j)).trans hpt)
  obtain ⟨φ, hφ, hφΦ⟩ := F.exists_radius_angle hya (hout _ hs).2
    (hh.dualHeight_mem (j := j) y) ((hea (F.idx j)).trans hps)
  -- the whole turns of the wound circle
  obtain ⟨X₀, Y₀, hY₀, hXY⟩ := hw.exists_degree_combination hj
  have hstr : ∀ (z : ℝ) (q : ℤ),
      F.family (A.erase j) n h (F.idx j) (Circle.exp (z + q * (2 * π))) =
        F.crossingPoint (A.erase j) n h (F.idx j) (.straight z) := fun z q => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, F.family_exp _ n (hh.periodic _)]
    rfl
  have hrep : ∀ (q : ℤ) (v : ℝ), Circle.exp (v + q * (2 * π)) = Circle.exp v := fun q v => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  refine (hw.mem_part_iff_angles hd c' e').2
    ⟨update sa (c.1.1 (F.idx j)) θ,
      fun a => update ea (e.1.1 (F.idx j)) φ a + ((p - p') * X₀ a : ℤ) * (2 * π),
      update sb (F.idx j) (y + m * (2 * π)),
      fun q => update eb (F.idx j) (x + l * (2 * π)) q + ((p - p') * Y₀ q : ℤ) * (2 * π),
      fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun u Ha Hb hHa hHb => ?_⟩
  · rw [← hc₁]
    rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [update_self, hθ, hc₄, crossingPoint, F.windBand_of_notMem n (Finset.notMem_erase j A)]
      rfl
    · rw [update_of_ne fun e => hq (c.1.1.injective e), hsa, hc₂ q hq, F.crossingPoint_erase hq]
  · rw [← he₁, hrep]
    rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [update_self, hφ, he₄, crossingPoint, F.windBand_of_notMem n (Finset.notMem_erase j A)]
      rfl
    · rw [update_of_ne fun e' => hq (e.1.1.injective e'), hea, he₂ q hq,
        F.crossingPoint_erase hq]
  · rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [update_self, hstr, he₄]
    · rw [update_of_ne hq, F.family_erase hq, hsb, he₂ q hq, F.crossingPoint_erase hq]
  · rw [hrep]
    rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [update_self, hstr, hc₄]
    · rw [update_of_ne hq, F.family_erase hq, heb, hc₂ q hq, F.crossingPoint_erase hq]
  · -- the total increase
    obtain ⟨G, hG⟩ := exists_isCircleLift u ((hh.isCurveFamily A).continuous (F.idx j))
    have hHb' : ∀ q, IsCircleLift u (F.family A n h q) (update Hb (F.idx j) G q) := fun q => by
      rcases eq_or_ne q (F.idx j) with rfl | hq
      · rwa [update_self]
      · rw [update_of_ne hq, ← F.family_erase hq]
        exact hHb q
    obtain ⟨Φ₀, hΦ₀⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (u.comp ⟨F.dual j, (F.isBand_dual j).contMDiff.continuous⟩) 0
      (Complex.arg (u (F.dual j 0) : ℂ)) (Circle.exp_arg _)).exists
    have hΦu : ∀ r, Circle.exp (Φ₀ r) = u (F.dual j r) := fun r => congrFun hΦ₀.2 r
    obtain ⟨K, hK⟩ := hh.exists_rise_const Φ₀.continuous hΦu hρ hG (hHb (F.idx j))
    have k₁ := hK x t l (hout _ ht).1 hσt
    have k₂ := hK y s m (hout _ hs).1 hσs
    have k₃ := hθΦ u _ _ (hHa (c.1.1 (F.idx j))) Φ₀.continuous hΦu
    have k₄ := hφΦ u _ _ (hHa (e.1.1 (F.idx j))) Φ₀.continuous hΦu
    have hold := hsum u Ha (update Hb (F.idx j) G) hHa hHb'
    let δ : Fin d → ℤ := fun q => Circle.degree (u.comp
      ⟨F.family A n h q, (hw.isAttachingFamily A).isCurveFamily.continuous q⟩)
    let δ' : Fin d → ℤ := fun i => Circle.degree (u.comp
      ⟨F.lower i, (F.isCurveFamily_lower).continuous i⟩)
    have hla : ∀ (a : Fin d) (v : ℝ) (r : ℤ),
        Ha a (v + r * (2 * π)) = Ha a v + r * δ' a * (2 * π) := fun a v r =>
      Circle.lift_add_int_mul (f := u.comp ⟨F.lower a, _⟩) (hHa a).1 (hHa a).2 v r
    have hlb : ∀ q (v : ℝ) (r : ℤ), update Hb (F.idx j) G q (v + r * (2 * π)) =
        update Hb (F.idx j) G q v + r * δ q * (2 * π) := fun q v r =>
      Circle.lift_add_int_mul (f := u.comp ⟨F.family A n h q, _⟩) (hHb' q).1 (hHb' q).2 v r
    have hlow : ∀ a, Ha a (update ea (e.1.1 (F.idx j)) φ a + ((p - p') * X₀ a : ℤ) * (2 * π)) -
          Ha a (update sa (c.1.1 (F.idx j)) θ a) =
        (Ha a (ea a) - Ha a (sa a)) + ((p : ℝ) - p') * (2 * π) * (X₀ a * δ' a) +
          ((if a = e.1.1 (F.idx j) then Ha a φ - Ha a (ea a) else 0) -
            if a = c.1.1 (F.idx j) then Ha a θ - Ha a (sa a) else 0) := fun a => by
      rw [hla]
      simp only [update_apply]
      split_ifs <;> (push_cast; ring)
    have hupp : ∀ q, Hb q (update eb (F.idx j) (x + l * (2 * π)) q +
            ((p - p') * Y₀ q : ℤ) * (2 * π)) - Hb q (update sb (F.idx j) (y + m * (2 * π)) q) =
        (update Hb (F.idx j) G q (eb q) - update Hb (F.idx j) G q (sb q)) +
          ((p : ℝ) - p') * (2 * π) * (Y₀ q * δ q) +
          if q = F.idx j then Hb q (x + l * (2 * π)) - Hb q (y + m * (2 * π)) -
            (G (eb q) - G (sb q)) else 0 := fun q => by
      rcases eq_or_ne q (F.idx j) with rfl | hq
      · simp only [update_self, ite_true, hY₀, mul_zero, Int.cast_zero, zero_mul, add_zero]
        ring
      · have := hlb q (eb q) ((p - p') * Y₀ q)
        simp only [update_of_ne hq] at this ⊢
        rw [if_neg hq, this]
        push_cast
        ring
    rw [Finset.sum_congr rfl fun a _ => hlow a, Finset.sum_congr rfl fun q _ => hupp q]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Finset.sum_sub_distrib] at hold
    have hGp : ∀ (v : ℝ) (r : ℤ), G (v + r * (2 * π)) = G v + r * δ (F.idx j) * (2 * π) :=
      fun v r => by simpa only [update_self] using hlb (F.idx j) v r
    rw [hp, hp', hGp, hGp]
    have hdegR : (δ (F.idx j) : ℝ) = ∑ i, (X₀ i : ℝ) * δ' i + ∑ q, (Y₀ q : ℝ) * δ q := by
      exact_mod_cast (hXY u : δ (F.idx j) = ∑ i, X₀ i * δ' i + ∑ q, Y₀ q * δ q)
    linear_combination hold + k₄ - k₃ - k₁ + k₂ - ((p : ℝ) - p') * (2 * π) * hdegR

end IsWinding

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
