import Canon.Lemmas.FloerTheory.AbsoluteGrading.Degree.Proofs.Position
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.FieldIndependence
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CyclePairing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.CircleForm

/-!
# Uniqueness of the value

A crossing value does not depend on the index data.  Whole turns of the angles change the class of
a generator by whole circles and its number by the growth `chainShift`, which the centred value
absorbs.  So a generator has one value.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.crossingValue_pair_congr`: the
  index data.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.crossingValue_turned`: the
  angles.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.HasValue.unique`: uniqueness.
  -/

open Set Function Filter Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  FiniteTypeFoundations.MoritaCore Module

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {g : Fin n → Circle → S}

/-- Two angle tuples of one point of a family differ by whole turns. -/
theorem exists_turns_of_mk_eq (hg : IsCurveFamily g) {θ θ' : Fin n → ℝ}
    (h : SymmetricProductSpace.mk (fun k => g k (Circle.exp (θ' k))) =
      SymmetricProductSpace.mk fun k => g k (Circle.exp (θ k))) :
    ∃ m : Fin n → ℤ, θ' = fun k => θ k + m k * (2 * π) := by
  have key : ∀ k, ∃ m : ℤ, θ' k = θ k + m * (2 * π) := fun k => by
    have hk : g k (Circle.exp (θ k)) ∈ range fun j => g j (Circle.exp (θ' j)) := by
      obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1
        (h.symm ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩ :
          g k (Circle.exp (θ k)) ∈ SymmetricProductSpace.points
            (SymmetricProductSpace.mk fun j => g j (Circle.exp (θ' j))))
      exact ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hk
    obtain rfl : j = k := by
      by_contra hjk
      exact disjoint_left.1 (hg.disjoint hjk) (mem_range_self (Circle.exp (θ' j)))
        ⟨Circle.exp (θ k), hj.symm⟩
    exact Circle.exp_eq_exp.1 (hg.injective _ hj)
  choose m hm using key
  exact ⟨m, funext hm⟩

namespace GradingModel

variable {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {x : SymmetricProductSpace M.Surface n} {θ θ' : Fin n → ℝ} {ε ε' : Fin n → Bool}
  {I J : IndexData M.Surface}

/-- The points of a generator are corners. -/
theorem orient_mem_cornerSet {g : Fin n → Circle → M.Surface}
    (hx : SymmetricProductSpace.mk (fun k => g k (Circle.exp (θ k))) = x) (δ : Fin n → Bool)
    (k : Fin n) : orient δ g k (Circle.exp (signAngle δ θ k)) ∈ M.cornerSet s x := by
  rw [orient_exp_signAngle]
  exact Or.inr (Or.inr (hx ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩))

/-- The oriented generators agree. -/
theorem mk_orient (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x) :
    SymmetricProductSpace.mk (fun k => orient ε M.circle k (Circle.exp (signAngle ε θ k))) =
      SymmetricProductSpace.mk fun k =>
        orient ε' (M.movedCircle s) k (Circle.exp (signAngle ε' θ' k)) := by
  simp only [orient_exp_signAngle, hx, hx']

/-- **The crossing value does not depend on the index data.** -/
theorem crossingValue_pair_congr (hs : M.IsGeneral s)
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x)
    (hI : M.IsPairData s x ε ε' I) (hJ : M.IsPairData s x ε ε' J) :
    crossingValue J (M.tether ε) (M.movedTether s ε') (orient ε M.circle)
        (orient ε' (M.movedCircle s)) (signAngle ε θ) (signAngle ε' θ') =
      crossingValue I (M.tether ε) (M.movedTether s ε') (orient ε M.circle)
        (orient ε' (M.movedCircle s)) (signAngle ε θ) (signAngle ε' θ') := by
  classical
  set U := (⋃ k, range (M.circle k) ∪ range (M.stem k)) ∪
    ⋃ k, range (M.movedCircle s k) ∪ range (s ∘ M.stem k) with hU
  have hev := eventually_pushApartTwo_pair hs hx hx' hI hJ hU
  have hI0 := hI.index.ne_zero
  have hJ0 := hJ.index.ne_zero
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set t := min (ρ / 2) (min |I.time| |J.time|)
  have ht : 0 < t := lt_min (by linarith) (lt_min (abs_pos.2 hI0) (abs_pos.2 hJ0))
  obtain ⟨hWU, hUW⟩ := hball (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith))
  have hsub : ∀ (f : Fin n → ℝ → M.Surface), ∀ γ ∈ (∑ k, Finsupp.single (f k) (1 : ℚ)).support,
      ∃ k, γ = f k := fun f γ hγ => by
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
    exact ⟨k, Finset.mem_singleton.1 (Finsupp.support_single_subset hk)⟩
  refine crossingValue_congr hI.index hJ.index (hJ.sect_eq.trans hI.sect_eq.symm) hI.standard
    hI.moved hJ.standard hJ.moved hI.tether hI.moved_tether hJ.tether hJ.moved_tether
    (orient_mem_cornerSet hx ε) (orient_mem_cornerSet hx' ε') (mk_orient hx hx') ht.ne'
    ((abs_of_pos ht).le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((abs_of_pos ht).le.trans ((min_le_right _ _).trans (min_le_right _ _))) ?_ ?_ ?_ hWU hUW
  · simp only [range_orient]
    exact union_subset_union (iUnion_mono fun k => subset_union_left)
      (iUnion_mono fun k => subset_union_left)
  · intro γ hγ
    obtain ⟨k, rfl⟩ := hsub M.stem γ hγ
    exact fun p hp => Or.inl (mem_iUnion.2 ⟨k, Or.inr hp⟩)
  · intro γ hγ
    obtain ⟨k, rfl⟩ := hsub (fun k => s ∘ M.stem k) γ hγ
    exact fun p hp => Or.inr (mem_iUnion.2 ⟨k, Or.inr hp⟩)

/-- The class of a combination of the standard circles. -/
def standardSum (M : GradingModel n) (m : Fin n → ℤ) : H1 M.Surface →ₗ[ℤ] ℚ :=
  ∑ k, (m k : ℚ) • circleClass ℚ (M.generatorMap (.inl k))

/-- The class of a combination of the moved circles. -/
def movedSum (M : GradingModel n) (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface)
    (m : Fin n → ℤ) : H1 M.Surface →ₗ[ℤ] ℚ :=
  ∑ k, (m k : ℚ) •
    circleClass ℚ ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp (M.generatorMap (.inl k)))

/-- **Whole turns of the angles** grow the crossing value by the growth of whole circles. -/
theorem crossingValue_turned (hs : M.IsGeneral s)
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x)
    (hI : M.IsPairData s x ε ε' I) (m m' : Fin n → ℤ) :
    crossingValue I (M.tether ε) (M.movedTether s ε') (orient ε M.circle)
        (orient ε' (M.movedCircle s)) (signAngle ε fun k => θ k + m k * (2 * π))
        (signAngle ε' fun k => θ' k + m' k * (2 * π)) =
      crossingValue I (M.tether ε) (M.movedTether s ε') (orient ε M.circle)
          (orient ε' (M.movedCircle s)) (signAngle ε θ) (signAngle ε' θ') +
        chainShift M.form (M.classMap ℚ (frameWinding 1))
          (M.classMap ℚ (frameWinding (M.reading s))) (M.positionClass s θ θ')
          (M.standardSum m) (M.movedSum s m') := by
  classical
  obtain ⟨hQ, -, -, hfd, hrk⟩ := (exists_intersectionForm ℚ M.isOfType M.isDualPair
    M.circle_attaching M.dual_attaching).choose_spec
  set p := fun k => signOf (ε k) * m k
  set p' := fun k => signOf (ε' k) * m' k
  have hp : ∀ k, signOf (ε k) * p k = m k := fun k => by
    simp only [p, ← mul_assoc, signOf_mul_self, one_mul]
  have hp' : ∀ k, signOf (ε' k) * p' k = m' k := fun k => by
    simp only [p', ← mul_assoc, signOf_mul_self, one_mul]
  have hW := orient_mem_cornerSet (s := s) hx ε
  have hW' := orient_mem_cornerSet (s := s) hx' ε'
  have hA : chainClass (circleChain (M.tether ε) (orient ε M.circle) p) = M.standardSum m := by
    refine (chainClass_circleChain_orient
      (fun k => M.circle_attaching.isCurveFamily.continuous k) _ _ ε p).trans ?_
    simp only [hp]
    rfl
  have hB : chainClass (circleChain (M.movedTether s ε') (orient ε' (M.movedCircle s)) p') =
      M.movedSum s m' := by
    refine (chainClass_circleChain_orient
      (fun k => (M.isCurveFamily_movedCircle s).continuous k) _ _ ε' p').trans ?_
    simp only [hp']
    rfl
  have hD : position (M.tether ε) (orient ε M.circle) (signAngle ε θ) -
      position (M.movedTether s ε') (orient ε' (M.movedCircle s)) (signAngle ε' θ') =
      position (M.tether fun _ => true) M.circle θ -
        position (M.movedTether s fun _ => true) (M.movedCircle s) θ' := by
    have e : signAngle (fun _ => true) M.baseAngle = M.baseAngle := funext fun k => rfl
    simp only [tether, movedTether, position_orient, e]
  have hA' := isPushable_circleChain hI.standard hI.tether p
  have hB' := isPushable_circleChain hI.moved hI.moved_tether p'
  have hl' := (hI.tether.isPushable_position hI.standard.family.continuous hI.standard.points
    hW).sub (hI.moved_tether.isPushable_position hI.moved.family.continuous hI.moved.points hW')
  have hlb : ∀ f, chainBoundary f (position (M.tether ε) (orient ε M.circle) (signAngle ε θ) -
      position (M.movedTether s ε') (orient ε' (M.movedCircle s)) (signAngle ε' θ')) = 0 :=
    fun f => by
      rw [map_sub, hI.tether.chainBoundary_position, hI.moved_tether.chainBoundary_position]
      linarith [sum_eq_of_mk_eq f (mk_orient (ε := ε) (ε' := ε') hx hx')]
  have hpair : ∀ {P R : Chain M.Surface}, IsPushable I.push I.time (M.cornerSet s x) P →
      IsPushable I.push I.time (M.cornerSet s x) R → (∀ f, chainBoundary f P = 0) →
      (∀ f, chainBoundary f R = 0) →
      pairing I.push I.time P R = -M.form (chainClass P) (chainClass R) :=
    pairing_eq_neg_form M.isDualPair M.circle_attaching M.dual_attaching hrk hQ hI.index.push
      hI.index.ne_zero
  have hl : chainClass (position (M.tether ε) (orient ε M.circle) (signAngle ε θ) -
      position (M.movedTether s ε') (orient ε' (M.movedCircle s)) (signAngle ε' θ')) =
        M.positionClass s θ θ' := congrArg chainClass hD
  rw [signAngle_add_turns, signAngle_add_turns,
    crossingValue_add_turns hI.index hI.standard hI.moved hI.tether hI.moved_tether hW hW'
      (mk_orient hx hx') p p',
    circleForm_standard hI, circleForm_moved hs.mem hI,
    hpair hA' hl' (chainBoundary_circleChain · _ _ p) hlb,
    hpair hl' hB' hlb (chainBoundary_circleChain · _ _ p'),
    hpair hA' hB' (chainBoundary_circleChain · _ _ p) (chainBoundary_circleChain · _ _ p'),
    hA, hB, hl]
  simp only [hp, hp', chainShift, standardSum, movedSum, map_add, map_sub]
  linear_combination
    M.form_spec.2.1.neg_eq (M.positionClass s θ θ')
      (∑ k, (m' k : ℚ) •
        circleClass ℚ ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp (M.generatorMap (.inl k))))

/-- Whole turns change the class by whole circles. -/
theorem positionClass_turned
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x)
    (hI : M.IsPairData s x (fun _ => true) (fun _ => true) I) (m m' : Fin n → ℤ) :
    M.positionClass s (fun k => θ k + m k * (2 * π)) (fun k => θ' k + m' k * (2 * π)) =
      M.positionClass s θ θ' + M.standardSum m - M.movedSum s m' := by
  have ht : ∀ g : Fin n → Circle → M.Surface, orient (fun _ => true) g = g := fun g =>
    funext fun k => funext fun t => by simp [orient]
  have hc := M.circle_attaching.isCurveFamily
  have hc' := M.isCurveFamily_movedCircle s
  have hb := hI.tether.boundary
  have hb' := hI.moved_tether.boundary
  rw [ht] at hb hb'
  rw [positionClass, chainClass_position_add_turns hc.continuous hc'.continuous
    (fun γ hγ => (hI.tether.pushable γ hγ).continuous)
    (fun γ hγ => (hI.moved_tether.pushable γ hγ).continuous) hb hb' (hx.trans hx'.symm) m m',
    positionClass]
  have e := chainClass_circleChain_orient hc.continuous (M.tether fun _ => true).base
    (M.tether fun _ => true).chain (fun _ => true) m
  have e' := chainClass_circleChain_orient hc'.continuous (M.movedTether s fun _ => true).base
    (M.movedTether s fun _ => true).chain (fun _ => true) m'
  simp only [ht, signOf, if_true, one_mul] at e e'
  rw [show (circleChain (M.tether fun _ => true) M.circle m) = circleChain
    ⟨(M.tether fun _ => true).base, (M.tether fun _ => true).chain⟩ M.circle m from rfl, e, e']
  rfl

/-- **A generator has one value.** -/
theorem HasValue.unique (hs : M.IsGeneral s) {q q' : ℚ} (h : M.HasValue s x q)
    (h' : M.HasValue s x q') : q' = q := by
  obtain ⟨θ, θ', I, hx, hx', hI, rfl⟩ := h
  obtain ⟨φ, φ', J, hy, hy', hJ, rfl⟩ := h'
  obtain ⟨m, rfl⟩ :=
    exists_turns_of_mk_eq M.circle_attaching.isCurveFamily (hy.trans hx.symm)
  obtain ⟨m', rfl⟩ := exists_turns_of_mk_eq (M.isCurveFamily_movedCircle s) (hy'.trans hx'.symm)
  set A := M.standardSum m
  set B := M.movedSum s m'
  have hA : A ∈ M.standardSpan ℚ :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hB : B ∈ M.movedSpan s ℚ :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  set l := M.positionClass s θ θ' with hl
  set ka := M.classMap ℚ (frameWinding 1)
  set kb := M.classMap ℚ (frameWinding (M.reading s))
  have hnum : M.meanNumber s J (fun k => θ k + m k * (2 * π)) (fun k => θ' k + m' k * (2 * π)) =
      M.meanNumber s I θ θ' + chainShift M.form ka kb l A B := by
    simp only [meanNumber]
    rw [Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun ε' _ => by
      rw [crossingValue_pair_congr hs hy hy' (hI ε ε') (hJ ε ε'),
        crossingValue_turned hs hx hx' (hI ε ε') m m']]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN : (Fintype.card (Fin n → Bool) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
    ring
  have hw := M.form_spec.2.1
  rw [degreeOf, degreeOf, hnum, positionClass_turned hx hx' (hI _ _), ← hl]
  by_cases hc : IsCentred (M.standardSpan ℚ) (M.movedSpan s ℚ) ka kb l
  · rw [pairValue_chainShift hw M.standardSpan_isotropic (M.movedSpan_isotropic hs.mem) hA hB hc]
  · have hc' : ¬ IsCentred (M.standardSpan ℚ) (M.movedSpan s ℚ) ka kb (l + A - B) := by
      rintro ⟨A', hA', B', hB', e⟩
      exact hc ⟨A + A', add_mem hA hA', B + B', add_mem hB hB', by rw [← e]; abel⟩
    rw [pairValue, pairValue, dif_neg hc, dif_neg hc']

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
