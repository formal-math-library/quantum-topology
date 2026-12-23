import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Apart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Basic

/-!
# Data for changes of tether

For orientations `ε` of the standard circles the change from the tether of one symmetry to that of
another is counted with a field to the left of the oriented circles and on the first side of the
stems at the basepoint.  Any two such data give the same number, since their pushes are kept apart
from the circles and the moved stems at all small times.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.IsChangeData`: the
  data.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.changePair`: the
  number.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.changePair_congr`:
  **independence of the data**. -/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.Increment FloerAnalysis.TransverseField

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- A non-zero real factor of a direction keeps two vectors on one side of it. -/
theorem im_conj_smul_mul_im_conj_smul {r : ℝ} (hr : r ≠ 0) (w V V' : ℂ)
    (h : 0 < (conj w * V).im * (conj w * V').im) :
    0 < (conj (r • w) * V).im * (conj (r • w) * V').im := by
  have e : ∀ V : ℂ, (conj (r • w) * V).im = r * (conj w * V).im := fun V => by
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul]
  rw [e, e, mul_mul_mul_comm]
  exact mul_pos (mul_self_pos.2 hr) h

namespace GradingModel

namespace Symmetry

variable {n : ℕ} {M : GradingModel n}

/-- The moved stems at the signed angles. -/
def orientTether (ε : Fin n → Bool) (a : Symmetry M) : Tether M.Surface n :=
  ⟨signAngle ε a.base, a.tether.chain⟩

/-- The basepoint and the base points of the symmetries. -/
def corners (Y : Set (Symmetry M)) : Set M.Surface :=
  insert M.base (⋃ a ∈ Y, range fun k => a.map (M.basePoint k))

/-- A moved base point is a corner. -/
theorem moved_mem_corners {Y : Set (Symmetry M)} {a : Symmetry M} (ha : a ∈ Y) (k : Fin n) :
    a.map (M.basePoint k) ∈ corners Y :=
  Or.inr (mem_iUnion₂.2 ⟨a, ha, k, rfl⟩)

/-- Index data for the standard system with the orientations `ε` and the tethers of the symmetries
in `Y`: the section of the model, a field to the left and on the first side of the stems. -/
structure IsChangeData (ε : Fin n → Bool) (Y : Set (Symmetry M)) (I : IndexData M.Surface) :
    Prop where
  /-- The data. -/
  index : IsIndexData I (corners Y) M.base
  /-- The section. -/
  sect_eq : I.sect = M.sect
  /-- The system. -/
  system : IsSystemData I (corners Y) M.base (orient ε M.circle)
  /-- The tethers. -/
  tether : ∀ a ∈ Y, IsTether I.push I.time (corners Y) (orient ε M.circle) M.base
    (orientTether ε a)
  /-- The side of the stems at the basepoint. -/
  stem_side : 0 < (conj M.stemDir * I.field M.base).im

/-- The number of the change from the tether of `a` to that of `b`. -/
def changePair (I : IndexData M.Surface) (ε : Fin n → Bool) (a b : Symmetry M) : ℚ :=
  changeNumber I (orient ε M.circle) (orientTether ε a) (orientTether ε b)

variable {ε : Fin n → Bool} {Y Y' : Set (Symmetry M)} {I J : IndexData M.Surface}

/-- A symmetry carries each circle onto a circle. -/
theorem image_range_circle (a : Symmetry M) (l : Fin n) :
    a.map '' range (M.circle l) = range (M.circle (a.perm l)) := by
  have hg := M.circle_attaching.isCurveFamily
  rw [← range_comp]
  exact BordismPresentation.Markings.range_eq_of_subset (hg.continuous _) (hg.injective _)
    (a.map.continuous.comp (hg.continuous l)) (a.map.injective.comp (hg.injective l))
    (a.isReparametrised.range_subset l)

/-- The circles meet the stems moved by a symmetry only in their ends. -/
theorem eq_moved_of_mem {a : Symmetry M} {p : M.Surface} {i j : Fin n}
    (hp : p ∈ range (M.circle i)) (h : p ∈ range (a.map ∘ M.stem j)) :
    p = a.map (M.basePoint j) := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨l, rfl⟩ := a.perm.surjective i
  rw [← image_range_circle, Function.comp_apply] at hp
  obtain ⟨q, hq, e⟩ := hp
  obtain rfl := a.map.injective e
  exact congrArg a.map (eq_basePoint_of_mem hq ⟨t, rfl⟩)

/-- The corners are finitely many. -/
theorem finite_corners (hY : Y.Finite) : (corners Y).Finite :=
  (hY.biUnion fun _ _ => finite_range _).insert _

/-- The side of two data at a point of a circle. -/
theorem side_circle (hI : IsChangeData ε Y I) (hJ : IsChangeData ε Y' J) (k : Fin n) (t : Circle) :
    0 < (conj (velocity (M.circle k) t) * I.field (M.circle k t)).im *
      (conj (velocity (M.circle k) t) * J.field (M.circle k t)).im := by
  obtain ⟨u, hu⟩ : ∃ u, (if ε k then u else u⁻¹) = t :=
    ⟨if ε k then t else t⁻¹, by cases ε k <;> simp⟩
  have h₁ := hI.system.pointsTo k u
  have h₂ := hJ.system.pointsTo k u
  simp only [one_mul, velocity_orient M.circle_attaching.isCurveFamily, orient, hu] at h₁ h₂
  cases h : ε k <;>
    simp only [signOf, h, Bool.false_eq_true, if_false, if_true, Int.cast_neg, Int.cast_one,
      one_mul, map_neg, neg_mul, Complex.neg_im, neg_pos] at h₁ h₂
  · exact mul_pos_of_neg_of_neg h₁ h₂
  · exact mul_pos h₁ h₂

/-- **Separation of two data**: composites of their pushes keep the corners apart from the circles
and the moved stems. -/
theorem eventually_pushApartTwo (hI : IsChangeData ε Y I) (hJ : IsChangeData ε Y' J)
    (a b : Symmetry M) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      PushApartTwo I.push J.push (corners {a, b})
        ((⋃ k, range (M.circle k)) ∪ (⋃ k, range (a.map ∘ M.stem k)) ∪
          ⋃ k, range (b.map ∘ M.stem k)) t ∧
      PushApartTwo I.push J.push
        ((⋃ k, range (M.circle k)) ∪ (⋃ k, range (a.map ∘ M.stem k)) ∪
          ⋃ k, range (b.map ∘ M.stem k)) (corners {a, b}) t := by
  classical
  have hg := M.circle_attaching.isCurveFamily
  let A : (Fin n ⊕ Fin n) ⊕ Fin n → Set M.Surface :=
    Sum.elim (Sum.elim (fun k => range (M.circle k)) fun k => range (a.map ∘ M.stem k))
      fun k => range (b.map ∘ M.stem k)
  have hUA : (⋃ k, range (M.circle k)) ∪ (⋃ k, range (a.map ∘ M.stem k)) ∪
      (⋃ k, range (b.map ∘ M.stem k)) = ⋃ i, A i := by
    rw [iUnion_sum, iUnion_sum]
    rfl
  -- the corners other than the basepoint lie on the circles
  have hW : ∀ p ∈ corners {a, b}, p = M.base ∨ ∃ i, p ∈ range (M.circle i) := by
    rintro p (rfl | hp)
    · exact Or.inl rfl
    · obtain ⟨c, -, k, rfl⟩ := mem_iUnion₂.1 hp
      exact Or.inr ⟨c.perm k, _, c.circle_base k⟩
  have hstem : ∀ (c : Symmetry M) (p : M.Surface), p ∈ corners {a, b} → ∀ k,
      p ∈ range (c.map ∘ M.stem k) → ∃ w, IsTangentTo (range (c.map ∘ M.stem k)) p w ∧
        0 < (conj w * I.field p).im * (conj w * J.field p).im := by
    intro c p hp k hpk
    rcases hW p hp with rfl | ⟨i, hi⟩
    · refine ⟨_, (M.stem_start k).of_inter M.disc_mem ?_, mul_pos hI.stem_side hJ.stem_side⟩
      rintro q ⟨⟨t, rfl⟩, hq⟩
      exact ⟨t, (c.map.injective (c.mem.2 hq)).symm⟩
    · rw [eq_moved_of_mem hi hpk, range_comp]
      refine ⟨_, (M.stem_tangent k).image c.map, ?_⟩
      have e := c.isReparametrised.velocity_eq hg (M.isCurveFamily_movedCircle c.map) k
        (M.baseAngle k)
      have e' := MOV.velocity_comp (M.circle_attaching.1 k).contMDiff c.map.contMDiff
        (Circle.exp (M.baseAngle k))
      rw [← e', e]
      refine im_conj_smul_mul_im_conj_smul (c.isReparametrised.deriv_ne_zero _ _) _ _ _ ?_
      have hp' : c.map (M.basePoint k) =
          M.circle (c.perm k) (Circle.exp (c.lift k (M.baseAngle k))) :=
        c.isReparametrised.curve k (M.baseAngle k)
      rw [hp']
      exact side_circle hI hJ _ _
  rw [hUA]
  refine FloerTheory.AbsoluteGrading.eventually_pushApartTwo hI.index.push hJ.index.push
    (finite_corners (toFinite _)) ?_ fun p hp i hpi => ?_
  · rintro ((k | k) | k)
    · exact isCompact_range (hg.continuous k)
    all_goals
      simp only [A, Sum.elim_inl, Sum.elim_inr, range_comp]
      exact (M.isCompact_range_stem k).image (Diffeomorph.continuous _)
  · rcases i with (k | k) | k <;> simp only [A, Sum.elim_inl, Sum.elim_inr] at hpi ⊢
    · obtain ⟨t, rfl⟩ := hpi
      exact ⟨_, isTangentTo_circle hg k t, side_circle hI hJ k t⟩
    exacts [hstem a p hp k hpi, hstem b p hp k hpi]

/-- **Independence of the data.** -/
theorem changePair_congr (hI : IsChangeData ε Y I) (hJ : IsChangeData ε Y' J) {a b : Symmetry M}
    (ha : a ∈ Y) (hb : b ∈ Y) (ha' : a ∈ Y') (hb' : b ∈ Y') :
    changePair I ε a b = changePair J ε a b := by
  classical
  have hbt : baseTurns I (orient ε M.circle) (orientTether ε a) (orientTether ε b) =
      baseTurns J (orient ε M.circle) (orientTether ε a) (orientTether ε b) := by
    refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    rw [baseTurns_mul_velocity hI.index hI.system, baseTurns_mul_velocity hJ.index hJ.system,
      hI.sect_eq, hJ.sect_eq]
  set W := corners {a, b} with hWdef
  set U := (⋃ k, range (M.circle k)) ∪ (⋃ k, range (a.map ∘ M.stem k)) ∪
    ⋃ k, range (b.map ∘ M.stem k)
  -- a time that serves both data and both pushes
  obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 (eventually_pushApartTwo hI hJ a b)
  set t := min (δ / 2) (min |I.time| |J.time|)
  have ht0 : 0 < t := lt_min (div_pos hδ zero_lt_two)
    (lt_min (abs_pos.2 hI.index.ne_zero) (abs_pos.2 hJ.index.ne_zero))
  have htI : |t| ≤ |I.time| := by
    rw [abs_of_pos ht0]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htJ : |t| ≤ |J.time| := by
    rw [abs_of_pos ht0]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hWU, hUW⟩ := hδt (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  -- the chains in question start and end at the corners and lie in `U`
  have harcU : ∀ p q : Fin n → ℝ, ∀ γ ∈ (arcs (orient ε M.circle) p q).support, range γ ⊆ U := by
    intro p q γ hγ
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
    refine (range_arc_subset _ _ _).trans ?_
    rw [range_orient]
    exact (subset_iUnion (fun k => range (M.circle k)) k).trans
      (subset_union_left.trans subset_union_left)
  have hT : ∀ c : Symmetry M, (c = a ∨ c = b) →
      (∀ γ ∈ (orientTether ε c).chain.support, range γ ⊆ U) ∧
        ∀ γ ∈ (orientTether ε c).chain.support, γ 0 ∈ W ∧ γ 1 ∈ W := by
    intro c hc
    have hmem : ∀ γ ∈ (orientTether ε c).chain.support, ∃ k, γ = c.map ∘ M.stem k := fun γ hγ => by
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
      exact ⟨k, Finset.mem_singleton.1 (Finsupp.support_single_subset hk)⟩
    refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩ <;> obtain ⟨k, rfl⟩ := hmem γ hγ
    · rcases hc with rfl | rfl
      · exact (subset_iUnion (fun k => range (c.map ∘ M.stem k)) k).trans
          (subset_union_right.trans subset_union_left)
      · exact (subset_iUnion (fun k => range (c.map ∘ M.stem k)) k).trans subset_union_right
    · refine ⟨?_, ?_⟩
      · rw [Function.comp_apply, M.stem_of_nonpos k 0 le_rfl,
          show c.map M.base = M.base from c.mem.2 (mem_of_mem_nhds M.disc_mem)]
        exact Or.inl rfl
      · rw [Function.comp_apply, M.stem_of_one_le k 1 le_rfl]
        exact moved_mem_corners (by rcases hc with rfl | rfl <;> simp) k
  -- their pairings agree
  have key : ∀ {P Q : Chain M.Surface}, IsPushable I.push I.time (corners Y) P →
      IsPushable I.push I.time (corners Y) Q → IsPushable J.push J.time (corners Y') P →
      IsPushable J.push J.time (corners Y') Q → (∀ γ ∈ P.support, range γ ⊆ U) →
      (∀ γ ∈ Q.support, range γ ⊆ U) → (∀ γ ∈ P.support, γ 0 ∈ W ∧ γ 1 ∈ W) →
      (∀ γ ∈ Q.support, γ 0 ∈ W ∧ γ 1 ∈ W) →
      pairing I.push I.time P Q = pairing J.push J.time P Q := by
    intro P Q hP hQ hP' hQ' hPU hQU hPW hQW
    have hsub : W ⊆ corners Y := by
      rintro p (rfl | hp)
      · exact Or.inl rfl
      · obtain ⟨c, hc, k, rfl⟩ := mem_iUnion₂.1 hp
        rcases hc with rfl | rfl
        exacts [moved_mem_corners ha k, moved_mem_corners hb k]
    have res : ∀ {R : Chain M.Surface}, IsPushable I.push I.time (corners Y) R →
        (∀ γ ∈ R.support, γ 0 ∈ W ∧ γ 1 ∈ W) → IsPushable I.push I.time W R := fun hR hRW γ hγ =>
      ⟨(hR γ hγ).continuous, (hRW γ hγ).1, (hRW γ hγ).2, fun t t' ht ht' hts h0 x hx =>
        (hR γ hγ).apart t t' ht ht' hts h0 x (hsub hx)⟩
    rw [← pairing_time_eq hI.index.push hI.index.ne_zero ht0.ne' htI hP hQ,
      ← pairing_time_eq hJ.index.push hJ.index.ne_zero ht0.ne' htJ hP' hQ']
    exact pairing_push_eq hI.index.push hJ.index.push ht0.ne' hWU hUW (res hP hPW) (res hQ hQW)
      hPU hQU
  have hAW : ∀ {p q : Fin n → ℝ}, (∀ k, orient ε M.circle k (Circle.exp (p k)) ∈ W) →
      (∀ k, orient ε M.circle k (Circle.exp (q k)) ∈ W) →
      ∀ γ ∈ (arcs (orient ε M.circle) p q).support, γ 0 ∈ W ∧ γ 1 ∈ W := by
    intro p q hp hq γ hγ
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk), arc_zero, arc_one]
    exact ⟨hp k, hq k⟩
  have hbase : ∀ c : Symmetry M, (c = a ∨ c = b) → ∀ k,
      orient ε M.circle k (Circle.exp (signAngle ε c.base k)) ∈ W := fun c hc k => by
    obtain ⟨l, rfl⟩ := c.perm.surjective k
    rw [orient_exp_signAngle, c.circle_base]
    exact moved_mem_corners (by rcases hc with rfl | rfl <;> simp) l
  have hA₁ := harcU (orientTether ε b).base (orientTether ε a).base
  have hA₂ := hAW (hbase b (Or.inr rfl)) (hbase a (Or.inl rfl))
  have tI := hI.tether
  have tJ := hJ.tether
  have hc := hI.system.family.continuous
  have hPb := key (tI b hb).pushable (isPushable_arcs hc hI.system.points (tI b hb).base_mem
    (tI a ha).base_mem) (tJ b hb').pushable (isPushable_arcs hc hJ.system.points
    (tJ b hb').base_mem (tJ a ha').base_mem) (hT b (Or.inr rfl)).1 hA₁ (hT b (Or.inr rfl)).2 hA₂
  have hPa := key (isPushable_arcs hc hI.system.points (tI b hb).base_mem (tI a ha).base_mem)
    (tI a ha).pushable (isPushable_arcs hc hJ.system.points (tJ b hb').base_mem
    (tJ a ha').base_mem) (tJ a ha').pushable hA₁ (hT a (Or.inl rfl)).1 hA₂ (hT a (Or.inl rfl)).2
  have hba := key (tI b hb).pushable (tI a ha).pushable (tJ b hb').pushable (tJ a ha').pushable
    (hT b (Or.inr rfl)).1 (hT a (Or.inl rfl)).1 (hT b (Or.inr rfl)).2 (hT a (Or.inl rfl)).2
  have haa := key (tI a ha).pushable (tI a ha).pushable (tJ a ha').pushable (tJ a ha').pushable
    (hT a (Or.inl rfl)).1 (hT a (Or.inl rfl)).1 (hT a (Or.inl rfl)).2 (hT a (Or.inl rfl)).2
  simp only [changePair, changeNumber, tetherShift, tetherCycle, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, hbt, hPb, hPa, hba, haa]

end Symmetry

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
