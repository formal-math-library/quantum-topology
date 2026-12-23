import Canon.Lemmas.Links3.Proofs.Crystal.Labelling
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalBasis

/-!
# The global elements of a labelling of `B(∞)`

The global element of a label in the sense of `Canon.NegativeHalf.CrystalLabelling.IsGlobal` is the
official element `G(b)` of the global crystal basis, for the member `b` of `B(∞)` of this label.
The former also asks that it has the degree of the label, which follows from the other conditions,
because the global elements span the integral form.
-/

open Canon Canon.CrystalLattice Canon.NegativeHalf Canon.NegativeHalf.CrystalLabelling
open Canon.QuantumGroup (crystalLabelling crystalLabelling_isCompatible)
open scoped Pointwise

namespace Published3.Links.GlobalElement

variable {I : Type*} {D : CartanDatum I}

/-- An element of the integral form that is fixed by the bar involution and lies in `q L(∞)` is
zero. -/
theorem eq_zero_of_bar_eq {x : NegativeHalf D} (hx : x ∈ integralForm D) (hbar : bar x = x)
    (hq : x ∈ qMul (crystalLattice D)) : x = 0 :=
  (crystalLabelling D).eq_zero_of_mem_span_isGlobal (S := Set.univ)
    (fun b _ => isGlobal_globalVec _ (crystalLabelling_isCompatible D) b)
    (by
      rw [Set.image_univ]
      exact mem_span_globalVec _ (crystalLabelling_isCompatible D) hx) hbar hq

variable {ι : Type*} (C : CrystalLabelling D ι)

/-- Every label has the class of an element of `B(∞)`, of the same degree. -/
theorem exists_label (b : ι) : ∃ c, (crystalLabelling D).deg c = C.deg b ∧
    (crystalLabelling D).vec c - C.vec b ∈ qMul (crystalLattice D) := by
  induction hd : (C.deg b).degree using Nat.strong_induction_on generalizing b with
  | _ d ih =>
    by_cases hb : b = C.one
    · exact ⟨(crystalLabelling D).one, by rw [hb, C.deg_one, CrystalLabelling.deg_one], by
        rw [hb, C.vec_one, CrystalLabelling.vec_one, sub_self]
        exact zero_mem _⟩
    · obtain ⟨i, b, rfl⟩ := C.exists_eq_next hb
      obtain ⟨c, hc, hv⟩ := ih _ (by
        rw [← hd, C.deg_next, map_add, Finsupp.degree_single]
        omega) b rfl
      refine ⟨(crystalLabelling D).next i c, by rw [CrystalLabelling.deg_next, hc, C.deg_next], ?_⟩
      have h1 := map_mem_qMul (kashiwaraF D i) (map_mem_wordLattice i) hv
      rw [map_sub] at h1
      have h2 := sub_mem (add_mem ((crystalLabelling D).vec_next i c) h1) (C.vec_next i b)
      rwa [sub_add_sub_cancel, sub_sub_sub_cancel_right] at h2

/-- The conditions on the global element of a label determine its degree. -/
theorem isGlobal_of_sub_mem {b : ι} {x : NegativeHalf D} (hx : x ∈ integralForm D)
    (hbar : bar x = x) (hb : x - C.vec b ∈ qMul (crystalLattice D)) : C.IsGlobal b x := by
  obtain ⟨c, hc, hv⟩ := exists_label C b
  have hg := isGlobal_globalVec _ (crystalLabelling_isCompatible D) c
  have h0 : x = globalVec _ (crystalLabelling_isCompatible D) c := by
    refine sub_eq_zero.1 (eq_zero_of_bar_eq (sub_mem hx hg.mem_integralForm) ?_ ?_)
    · rw [map_sub, hbar, hg.bar_eq]
    · have := sub_mem hb (add_mem hg.sub_mem hv)
      rwa [sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
  exact ⟨hx, h0 ▸ hc ▸ hg.mem_weightSpace, hbar, hb⟩

open QuantumGroup in
/-- **Global elements.**  The global element of a label in the sense of the proofs is the official
element `G(b)`, for the member `b` of `B(∞)` of this label. -/
theorem isGlobal_iff {C : QuantumGroup.CartanDatum I} (L : CrystalLabelling C.toOther ι) (b : ι)
    (x : NegativeHalf C.toOther) : L.IsGlobal b x ↔
      LusztigAlgebraB.ofOther C x = BasisCrystal.globalElement (CrystalLabelling.member L b) := by
  rw [BasisCrystal.eq_globalElement_iff]
  constructor
  · intro h
    exact ⟨(LusztigAlgebraB.ofOther_mem_integralForm_iff C _).2 h.mem_integralForm,
      by rw [← CanonicalBasis.ofOther_bar, h.bar_eq],
      NegativeCrystal.latticeEquiv C ⟨_, h.mem⟩, rfl,
      congrArg (NegativeCrystal.reductionEquiv C) (reduce_eq_reduce_iff.2 h.sub_mem)⟩
  · rintro ⟨h1, h2, y, hy, hb⟩
    obtain ⟨z, rfl⟩ := (NegativeCrystal.latticeEquiv C).surjective y
    obtain rfl : (z : NegativeHalf C.toOther) = x := (LusztigAlgebraB.ofOther C).injective hy
    refine isGlobal_of_sub_mem L ((LusztigAlgebraB.ofOther_mem_integralForm_iff C _).1 h1)
      ((LusztigAlgebraB.ofOther C).injective (by rw [CanonicalBasis.ofOther_bar, h2])) ?_
    exact reduce_eq_reduce_iff.1 ((NegativeCrystal.reductionEquiv C).injective hb)

end Published3.Links.GlobalElement
