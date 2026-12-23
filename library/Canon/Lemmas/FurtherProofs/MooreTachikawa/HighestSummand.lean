/-
The summand of highest weight of a tensor product of two irreducible representations.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.Semisimple
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Weights.Module
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.RepresentationStep

/-!
# The summand of highest weight

In the tensor product of irreducible representations of highest weights `l` and `m` the weight
`l + m` has multiplicity one, so one irreducible summand contains all vectors of this weight.

## Main results

* `FurtherProofs.MooreTachikawa.weightSpace_tensorObj_le_span`: the multiplicity.
* `FurtherProofs.MooreTachikawa.exists_highestSummand`: the summand.
-/

noncomputable section

open CategoryTheory FurtherTheory.GinzburgKazhdan HopfAlgebra RootPairing RootPairing.Base
  TensorProduct

universe u

namespace FurtherProofs.MooreTachikawa

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X ι Y : Type*} [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y} [R.IsReduced] {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : R.Base}
  {T : TriangularFrame φ b} {V W : FDComod k H}

section

variable [Simple V] {l : X} {v : V} (hv : (T.weightRep V).IsSingular l v)
  (hv0 : v ≠ 0)

include hv hv0

/-- **The highest weight of an irreducible representation has multiplicity one.** -/
theorem weightSpace_le_span : FDComod.weightSpace φ V l ≤ Submodule.span k {v} := fun x hx ↦ by
  have := Fintype.ofFinite ι
  rcases WeightRep.lowerSpan_component hv.mem le_rfl
    ((TriangularFrame.simple_iff_isSimple.1 ‹Simple V›).lowerSpan_eq_top hv hv0 ▸
      Submodule.mem_top : x ∈ (T.weightRep V).lowerSpan v) hx with h | ⟨-, h⟩
  · exact h ▸ zero_mem _
  · exact h

variable [Simple W] {m : X} {w : W} (hw : (T.weightRep W).IsSingular m w)
  (hw0 : w ≠ 0)

include hw hw0

/-- **The sum of two highest weights has multiplicity one in the tensor product.** -/
theorem weightSpace_tensorObj_le_span :
    FDComod.weightSpace φ (V.tensorObj W) (l + m) ≤ Submodule.span k {v ⊗ₜ[k] w} := fun x hx ↦ by
  have := isReduced_flip (P := R)
  have hx' : x ∈ (WeightRep.tensor (T.weightRep V) (T.weightRep W)).wt (l + m) :=
    ((T.weightRep_tensorObj V W).1 (l + m)).ge hx
  refine WeightRep.tensorWt_induction (T.weightRep V) (T.weightRep W)
    (p := (· ∈ Submodule.span k {v ⊗ₜ[k] w})) (zero_mem _) (fun _ _ ↦ add_mem) ?_ hx'
  intro ν ν' hν a ha c hc
  by_cases ha0 : a = 0
  · rw [ha0, zero_tmul]
    exact zero_mem _
  by_cases hc0 : c = 0
  · rw [hc0, tmul_zero]
    exact zero_mem _
  have h1 := sub_mem_corootCone_of_wt_ne_bot (TriangularFrame.simple_iff_isSimple.1 ‹Simple V›) hv
    hv0 ((Submodule.ne_bot_iff _).2 ⟨a, ha, ha0⟩)
  have h2 := sub_mem_corootCone_of_wt_ne_bot (TriangularFrame.simple_iff_isSimple.1 ‹Simple W›) hw
    hw0 ((Submodule.ne_bot_iff _).2 ⟨c, hc, hc0⟩)
  obtain rfl : l = ν := sub_eq_zero.1 (b.flip.eq_zero_of_mem_corootCone h1 (by
    rwa [show -(l - ν) = m - ν' by
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, hν, add_comm]]))
  obtain rfl : ν' = m := add_left_cancel hν
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (weightSpace_le_span hv hv0 ha)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (weightSpace_le_span hw hw0 hc)
  rw [← smul_tmul', tmul_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

end

variable [LieAlgebra.HasTrivialRadical k (PointDerivation k H)] [Simple V] [Simple W] {l m : X}
  {v : V} {w : W}

/-- **The summand of highest weight.**  The tensor product of irreducible representations of highest
weights `l` and `m` has a summand of highest weight `l + m`, which contains all vectors of this
weight. -/
theorem exists_highestSummand (hv : (T.weightRep V).IsSingular l v) (hv0 : v ≠ 0)
    (hw : (T.weightRep W).IsSingular m w) (hw0 : w ≠ 0) :
    ∃ (U : FDComod k H) (f : U ⟶ V.tensorObj W) (p : V.tensorObj W ⟶ U) (u : U), Simple U ∧
      (T.weightRep U).IsSingular (l + m) u ∧ u ≠ 0 ∧ FDComod.Hom.toLinearMap f u = v ⊗ₜ[k] w ∧
      FDComod.Hom.toLinearMap p (v ⊗ₜ[k] w : V ⊗[k] W) = u := by
  obtain ⟨n, Z, i, p, hZ, hip, hpi⟩ := exists_simple_summands (V.tensorObj W)
  have hline := weightSpace_tensorObj_le_span hv hv0 hw hw0
  obtain ⟨hwt, he, -⟩ := T.weightRep_tensorObj V W
  let t : V.tensorObj W := v ⊗ₜ[k] w
  have ht : (T.weightRep (V.tensorObj W)).IsSingular (l + m) t :=
    ⟨(hwt _).le (hv.tmul hw).mem, fun j ↦ (he j t).symm.trans ((hv.tmul hw).e_eq_zero j)⟩
  have ht0 : t ≠ 0 := fun h ↦ by
    obtain ⟨c, hc⟩ := Module.Projective.exists_dual_ne_zero k hv0
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_ne_zero k hw0
    exact mul_ne_zero hc hd (by simpa [t] using congrArg (LinearMap.mul' k k ∘ₗ map c d) h)
  obtain ⟨j, hj⟩ : ∃ j, FDComod.Hom.toLinearMap (p j) t ≠ 0 := by
    by_contra! h
    have h1 := LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap hpi) t
    rw [FDComod.toLinearMap_sum, LinearMap.sum_apply, FDComod.toLinearMap_id] at h1
    refine ht0 (h1.symm.trans (Finset.sum_eq_zero fun j _ ↦ ?_))
    rw [FDComod.toLinearMap_comp, LinearMap.comp_apply, h, map_zero]
  have hmap {M N : FDComod k H} (g : M ⟶ N) {x : M} (hx : (T.weightRep M).IsSingular (l + m) x) :
      (T.weightRep N).IsSingular (l + m) (FDComod.Hom.toLinearMap g x) := by
    obtain ⟨hw, he, -⟩ := (TriangularFrame.mem_homSubmodule_iff (F := T)).1 g.2
    exact ⟨hw _ x hx.mem, fun j ↦ (he j x).symm.trans (by rw [hx.e_eq_zero j, map_zero])⟩
  refine ⟨Z j, i j, p j, _, hZ j, hmap (p j) ht, hj, ?_, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hline (hmap (i j) (hmap (p j) ht)).mem)
  have h1 := LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap (hip j))
    (FDComod.Hom.toLinearMap (p j) t)
  rw [FDComod.toLinearMap_comp, LinearMap.comp_apply, ← hc, map_smul, FDComod.toLinearMap_id,
    LinearMap.id_apply] at h1
  have hc1 : c = 1 := smul_left_injective k hj (h1.trans (one_smul k _).symm)
  rw [← hc, hc1, one_smul]

end FurtherProofs.MooreTachikawa
