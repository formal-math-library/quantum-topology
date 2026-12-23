import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.SelfPush
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Data
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.MovedSide
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.SidePairing

/-!
# The change of tether of a pure symmetry

When a symmetry keeps each standard circle with its direction, the number of its change of tether
is, besides the turns at the base angles, minus the windings of the drawn loops of moved stems,
arcs and stems about the centres of the left sides, for every choice of orientations.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.isPushedLoop_stem`:
  the loops.
*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.changePair_add_baseTurns`:
  the number. -/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.Increment FloerAnalysis.TransverseField

open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

namespace Symmetry

variable {n : ℕ} {M : GradingModel n} {σ : M.Surface → ℂ}
  {C : CutDrawing M.base M.disc M.circle σ M.stem M.baseAngle} {s : Symmetry M}
  {ε : Fin n → Bool} {Y : Set (Symmetry M)} {I : IndexData M.Surface} {u₀ : Fin n → ℝ}

/-- A moved stem is among the paths of the moved tether. -/
theorem map_stem_mem_support (ε : Fin n → Bool) (a : Symmetry M) (k : Fin n) :
    a.map ∘ M.stem k ∈ (orientTether ε a).chain.support := by
  classical
  simp only [orientTether, tether, Finsupp.mem_support_iff, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply]
  refine (Finset.sum_pos' (fun j _ => by positivity) ⟨k, Finset.mem_univ k, ?_⟩).ne'
  simp

/-- A circle keeps its sign against the field of the data. -/
theorem signOf_mul_im_pos (hI : IsChangeData ε Y I) (k : Fin n) (t : Circle) :
    0 < (signOf (ε k) : ℝ) *
      (conj (velocity (M.circle k) t) * I.field (M.circle k t)).im := by
  obtain ⟨u, hu⟩ : ∃ u, (if ε k then u else u⁻¹) = t :=
    ⟨if ε k then t else t⁻¹, by cases ε k <;> simp⟩
  have h := hI.system.pointsTo k u
  simp only [one_mul, velocity_orient M.circle_attaching.isCurveFamily, orient, hu] at h
  cases hk : ε k <;>
    simp only [signOf, hk, Bool.false_eq_true, if_false, if_true, Int.cast_neg, Int.cast_one,
      one_mul, map_neg, neg_mul, Complex.neg_im] at h ⊢ <;> linarith

/-- A symmetry that keeps the circle `k` carries its parameter by the lift. -/
theorem map_circle (hperm : s.perm = 1) (k : Fin n) (x : ℝ) :
    s.map (M.circle k (Circle.exp x)) = M.circle k (Circle.exp (s.lift k x)) := by
  have h := s.isReparametrised.curve k x
  rwa [hperm] at h

/-- Its base angle on the circle `k`. -/
theorem base_eq (hperm : s.perm = 1) (k : Fin n) : s.base k = s.lift k (M.baseAngle k) := by
  simp [base, reparamAngles, hperm, ← Equiv.Perm.inv_def]

/-- **The loops of the moved stems** are pushed apart and arrive from the left. -/
theorem isPushedLoop_stem (C : CutDrawing M.base M.disc M.circle σ M.stem M.baseAngle)
    (hperm : s.perm = 1) (hpos : ∀ k, 0 < deriv (s.lift k) (M.baseAngle k))
    (hu₀ : ∀ k, u₀ k ∈ Ioo (0 : ℝ) 1)
    (heq : ∀ k, EqOn (s.map ∘ M.stem k) (M.stem k) (Icc 0 (u₀ k)))
    (hI : IsChangeData ε Y I) (h1 : 1 ∈ Y) (hs : s ∈ Y) (k : Fin n) :
    CutDrawing.IsPushedLoop C I.push I.time (corners Y) k (s.map ∘ M.stem k) (s.base k) (u₀ k) := by
  have hg := M.circle_attaching.isCurveFamily
  have hbase : s.map M.base = M.base := s.mem.2 (mem_of_mem_nhds M.disc_mem)
  have hz : M.base ∉ ⋃ j, range (M.circle j) := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (M.disc_off j).1 (mem_of_mem_nhds M.disc_mem) hj
  have hstem := C.isSidePath_stem (M.stem_continuous k) (M.stem_of_nonpos k 0 le_rfl)
  have hend : s.map (M.stem k 1) = M.circle k (Circle.exp (s.base k)) := by
    rw [M.stem_of_one_le k 1 le_rfl, map_circle hperm, base_eq hperm]
  refine ⟨⟨s.map.continuous.comp (M.stem_continuous k), ?_, ?_, fun t ht => ?_, ?_⟩, hstem,
    hend, hu₀ k, heq k, (hI.tether s hs).pushable _ (map_stem_mem_support ε s k), ?_, ?_⟩
  · rw [Function.comp_apply, M.stem_of_nonpos k 0 le_rfl, hbase]
  · exact ⟨_, hend.symm⟩
  · rintro (h | h)
    · exact hstem.mem t ht (Or.inl (s.map.injective (h.trans hbase.symm)))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      obtain ⟨l, rfl⟩ := s.perm.surjective j
      rw [← image_range_circle] at hj
      obtain ⟨q, hq, e⟩ := hj
      exact hstem.mem t ht (Or.inr (mem_iUnion.2 ⟨l, s.map.injective e ▸ hq⟩))
  · exact C.eventually_side_map hg k (s.map.contMDiff.of_le (by simp)) s.mem.1 (map_circle hperm k)
      ((s.isReparametrised.contDiff k).differentiable one_ne_zero _).hasDerivAt (hpos k)
      (M.stem_continuous k) (M.stem_of_one_le k 1 le_rfl) hstem.side
  · exact (hI.tether 1 h1).pushable _ (map_stem_mem_support ε 1 k)
  · rw [← arc_orient ε M.circle s.base M.baseAngle k]
    exact isPushablePath_arc (hI.system.family.continuous k)
      (fun t t' ht ht' hts h0 x hx y hy =>
        hI.system.points t t' ht ht' hts h0 x hx y (mem_iUnion.2 ⟨k, hy⟩))
      ((hI.tether s hs).base_mem k) ((hI.tether 1 h1).base_mem k)

/-- **A moved stem crosses its push as the stem does**, at all small times. -/
theorem eventually_crossCount_stem (hperm : s.perm = 1)
    (hpos : ∀ k, 0 < deriv (s.lift k) (M.baseAngle k)) (hI : IsChangeData ε Y I) (h1 : 1 ∈ Y)
    (k : Fin n) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), FloerTheory.AbsoluteGrading.crossCount (I.push u) (s.map ∘ M.stem k) (s.map
        ∘ M.stem k) =
      FloerTheory.AbsoluteGrading.crossCount (I.push u) (M.stem k) (M.stem k) := by
  have hg := M.circle_attaching.isCurveFamily
  refine eventually_crossCount_self_map hI.index.push s.map s.mem.1 (M.isCompact_range_stem k)
    hI.index.ne_zero ((hI.tether 1 h1).pushable _ (map_stem_mem_support ε 1 k)) fun t ht => ?_
  rcases ht with rfl | rfl
  · have hbase : s.map M.base = M.base := s.mem.2 (mem_of_mem_nhds M.disc_mem)
    rw [M.stem_of_nonpos k 0 le_rfl, hbase]
    have hid : s.map =ᶠ[𝓝 M.base] id := Filter.mem_of_superset M.disc_mem fun x hx => s.mem.2 hx
    refine ⟨M.stemDir, I.field M.base, ?_, (M.stem_start k).of_inter M.disc_mem ?_, ?_⟩
    · rw [hid.mfderiv_eq, mfderiv_id]
      rfl
    · rintro q ⟨⟨t, rfl⟩, hq⟩
      exact ⟨t, (s.map.injective (s.mem.2 hq)).symm⟩
    · exact mul_pos hI.stem_side hI.stem_side
  · rw [M.stem_of_one_le k 1 le_rfl]
    set p := M.circle k (Circle.exp (M.baseAngle k))
    set T : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.map p
    set l := deriv (s.lift k) (M.baseAngle k)
    set w := velocity (M.circle k) (Circle.exp (s.lift k (M.baseAngle k)))
    have hTv : T (velocity (M.circle k) (Circle.exp (M.baseAngle k))) = l • w := by
      have e := s.isReparametrised.velocity_eq hg (M.isCurveFamily_movedCircle s.map) k
        (M.baseAngle k)
      rw [hperm] at e
      exact (MOV.velocity_comp (M.circle_attaching.1 k).contMDiff s.map.contMDiff
        (Circle.exp (M.baseAngle k))).symm.trans e
    refine ⟨T (velocity (M.circle k) (Circle.exp (M.baseAngle k))), T (I.field p), rfl, ?_, ?_⟩
    · rw [range_comp]
      exact (M.stem_tangent k).image s.map
    · have hdet : 0 < T.det := s.mem.1 p (mem_univ p)
      rw [im_conj_map_mul_map T]
      have h₁ := signOf_mul_im_pos hI k (Circle.exp (M.baseAngle k))
      have h₂ := signOf_mul_im_pos hI k (Circle.exp (s.lift k (M.baseAngle k)))
      rw [show s.map p = M.circle k (Circle.exp (s.lift k (M.baseAngle k))) from map_circle hperm k _,
        hTv, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul]
      have h₃ := mul_pos (mul_pos (hpos k) h₂) (mul_pos hdet h₁)
      have hsq : (signOf (ε k) : ℝ) * signOf (ε k) = 1 := by cases ε k <;> simp [signOf]
      calc (0 : ℝ) < _ := h₃
        _ = ((signOf (ε k) : ℝ) * signOf (ε k)) * (l * (conj w * I.field (M.circle k
              (Circle.exp (s.lift k (M.baseAngle k))))).im *
            (T.det * (conj (velocity (M.circle k) (Circle.exp (M.baseAngle k))) *
              I.field p).im)) := by ring
        _ = _ := by rw [hsq, one_mul]

/-- **The number of the change of tether** of a symmetry that keeps each circle with its
direction, less the turns at the base angles. -/
theorem changePair_add_baseTurns (C : CutDrawing M.base M.disc M.circle σ M.stem M.baseAngle)
    (hperm : s.perm = 1) (hpos : ∀ k, 0 < deriv (s.lift k) (M.baseAngle k))
    (hu₀ : ∀ k, u₀ k ∈ Ioo (0 : ℝ) 1)
    (heq : ∀ k, EqOn (s.map ∘ M.stem k) (M.stem k) (Icc 0 (u₀ k)))
    (hI : IsChangeData ε Y I) (h1 : 1 ∈ Y) (hs : s ∈ Y) :
    ((changePair I ε 1 s +
        (baseTurns I (orient ε M.circle) (orientTether ε 1) (orientTether ε s) : ℚ) / 4 : ℚ) : ℝ) *
          (2 * π) =
      -∑ i, ∑ j, C.loopAngle i (s.map ∘ M.stem i) (u₀ i) (s.base i) (C.centre (sideA j)) := by
  have hz : M.base ∉ ⋃ j, range (M.circle j) := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (M.disc_off j).1 (mem_of_mem_nhds M.disc_mem) hj
  have h := CutDrawing.pairing_change_stems hI.index.push M.circle_attaching.isCurveFamily hz
    hI.index.ne_zero (signOf_mul_im_pos hI) (isPushedLoop_stem C hperm hpos hu₀ heq hI h1 hs)
    (eventually_crossCount_stem hperm hpos hI h1)
  rw [← h]
  congr 2
  simp only [changePair, changeNumber, tetherShift, tetherCycle, orientTether, tether, arcs_orient,
    show (1 : Symmetry M).base = M.baseAngle from rfl,
    show ∀ k, ⇑(1 : Symmetry M).map ∘ M.stem k = M.stem k from fun _ => rfl]
  ring

end Symmetry

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
