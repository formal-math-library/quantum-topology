import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.ExistsPairData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Data

/-!
# Data for changes of tether exist

For every choice of orientations and finitely many symmetries there are a field to the left of the
oriented circles and on the first side of the stems at the basepoint, and a time at which its push
keeps the moved base points apart from the circles and the moved stems.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.exists_isChangeData`:
  the data. -/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

namespace Symmetry

variable {n : ℕ} {M : GradingModel n}

/-- A moved base point lies on a circle. -/
theorem moved_mem_range (a : Symmetry M) (k : Fin n) :
    a.map (M.basePoint k) ∈ range (M.circle (a.perm k)) :=
  ⟨_, a.circle_base k⟩

/-- **Data exist** for every choice of orientations and finitely many symmetries. -/
theorem exists_isChangeData (ε : Fin n → Bool) {Y : Set (Symmetry M)} (hY : Y.Finite) :
    ∃ I, IsChangeData ε Y I := by
  have hg := M.circle_attaching.isCurveFamily
  have hd := M.dual_attaching.isCurveFamily
  have hgo := isCurveFamily_orient hg ε
  have hbase : M.base ∈ M.disc := mem_of_mem_nhds M.disc_mem
  obtain ⟨V₀, hV₀, hP₀, -⟩ := exists_transverse hgo (isCurveFamily_orient hd fun _ => true)
    (crosses_orient hg hd (SmallTranslate.crosses_of_isTransversePair M.isDualPair.transverse) ε _)
    (sa := fun _ => 1) (sb := fun _ => 1) (fun _ => one_ne_zero) fun _ => one_ne_zero
  have hoff : ∀ p ∈ M.disc, p ∉ ⋃ k, range (M.circle k) := fun p hp h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (M.disc_off k).1 hp hk
  obtain ⟨V, hV, hVz, hVeq⟩ := exists_field_eqOn_compl hV₀
    (isCompact_iUnion fun k => isCompact_range (hg.continuous k)).isClosed
    (hoff M.base hbase) (Complex.I * M.stemDir)
  have hP : PointsTo (orient ε M.circle) (fun _ => 1) V := fun k t => by
    rw [hVeq (mem_iUnion.2 ⟨k, range_orient ε M.circle k ▸ mem_range_self t⟩)]
    exact hP₀ k t
  have hstem : 0 < (conj M.stemDir * V M.base).im := by
    rw [hVz, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im,
      Complex.ofReal_re]
    exact Complex.normSq_pos.2 M.stemDir_ne_zero
  obtain ⟨Φ, hΦ⟩ := exists_push hV
  have : Finite Y := hY
  let A : Y × Fin n → Set M.Surface := fun i => range (i.1.1.map ∘ M.stem i.2)
  have hfin := finite_corners hY
  have hW : ∀ p ∈ corners Y, p = M.base ∨ ∃ i, p ∈ range (M.circle i) := by
    rintro p (rfl | hp)
    · exact Or.inl rfl
    · obtain ⟨c, -, k, rfl⟩ := mem_iUnion₂.1 hp
      exact Or.inr ⟨_, c.moved_mem_range k⟩
  have hside : ∀ p ∈ corners Y, ∀ i, p ∈ A i →
      ∃ w, IsTangentTo (A i) p w ∧ (conj w * V p).im ≠ 0 := by
    rintro p hp ⟨⟨c, hc⟩, k⟩ hpi
    rcases hW p hp with rfl | ⟨i, hi⟩
    · refine ⟨_, (M.stem_start k).of_inter M.disc_mem ?_, hstem.ne'⟩
      rintro q ⟨⟨t, rfl⟩, hq⟩
      exact ⟨t, (c.map.injective (c.mem.2 hq)).symm⟩
    · rw [eq_moved_of_mem hi hpi]
      simp only [A, range_comp]
      refine ⟨_, (M.stem_tangent k).image c.map, ?_⟩
      have e := MOV.velocity_comp (M.circle_attaching.1 k).contMDiff c.map.contMDiff
        (Circle.exp (M.baseAngle k))
      rw [← e, c.isReparametrised.velocity_eq hg (M.isCurveFamily_movedCircle c.map) k
          (M.baseAngle k), Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc,
        Complex.im_ofReal_mul, show c.map (M.basePoint k) =
          M.circle (c.perm k) (Circle.exp (c.lift k (M.baseAngle k))) from
          c.isReparametrised.curve k (M.baseAngle k)]
      exact mul_ne_zero (c.isReparametrised.deriv_ne_zero _ _)
        (im_ne_zero_of_pointsTo_orient hg hP _ _)
  have hcompact : ∀ i, IsCompact (A i) := by
    rintro ⟨⟨c, hc⟩, k⟩
    simp only [A, range_comp]
    exact (M.isCompact_range_stem k).image c.map.continuous
  obtain ⟨t, ⟨h₁, hpts, hA⟩, ht⟩ := (((eventually_pushApart_self hΦ hgo hP).and
    (((eventually_all_finite hfin).2 fun q _ => eventually_pushApart_point hΦ hgo hP q).and
      (eventually_pushApart_points hΦ hfin hcompact hside))).filter_mono
        nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := {0}ᶜ))).exists
  refine ⟨⟨Φ, t, V, M.sect, M.zeros, M.sign⟩,
    ⟨hΦ, hV, ht, M.sect_continuous, M.zero_iff, M.zeros_simple, Or.inl rfl⟩, rfl,
    ⟨hgo, hP, fun k u h0 => hoff _ (interior_subset (M.zeros_subset ((M.zero_iff _).1 h0)))
        (mem_iUnion.2 ⟨k, range_orient ε M.circle k ▸ mem_range_self u⟩),
      by simpa only [range_orient] using hoff M.base hbase, h₁,
      fun a b ha hb hab h0 q hq => hpts q hq a b ha hb hab h0 q rfl⟩,
    fun a ha => ⟨fun f => ?_, IsPushable.sum _ fun k _ => isPushable_single
      ⟨a.map.continuous.comp (M.stem_continuous k), Or.inl (by
        simp [M.stem_of_nonpos k 0 le_rfl, map_base]), by
        simpa [M.stem_of_one_le k 1 le_rfl, basePoint] using moved_mem_corners ha k,
        hA (⟨a, ha⟩, k)⟩ 1, fun k => ?_⟩, hstem⟩
  · simp only [orientTether, orient_exp_signAngle]
    exact chainBoundary_tether a f
  · simp only [orientTether, orient_exp_signAngle]
    obtain ⟨l, rfl⟩ := a.perm.surjective k
    rw [a.circle_base]
    exact moved_mem_corners ha l

end Symmetry

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
