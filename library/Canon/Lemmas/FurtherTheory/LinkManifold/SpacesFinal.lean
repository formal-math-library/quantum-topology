/-
The identity is final among the spaces over a space.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.SpacesOver
import Canon.Lemmas.HigherCat.GoodCoverNerve
import Canon.Lemmas.InfinityCat.CoherentNerveFinal

/-!
# The final space over a space

A morphism from a space over `L` to `L` with the identity is a homotopy out of the map to `L` of the
source.  Such homotopies contract to the constant one.

## Main results

* `FurtherTheory.OverLink.LCOver.contractibleSpace_hom_final`
* `FurtherTheory.OverLink.LCOver.isStronglyFinal_final`: the identity of `L` is strongly final.
-/

open CategoryTheory Topology Simplicial InfinityCat InfinityCat.OperadicNerve
open scoped NNReal unitInterval

noncomputable section

namespace FurtherTheory.OverLink.LCOver

variable {L : Type} [TopologicalSpace L] [LocallyCompactSpace L] (M : LCOver L)

variable (L) in
/-- The space `L` with the identity. -/
def final : LCOver L := ⟨⟨L⟩, .id L⟩

variable {M} in
/-- The first part of a homotopy. -/
def shrink (s : I) (f : M ⟶ final L) : M ⟶ final L :=
  ⟨((Hom.path f).comp ⟨fun p => (unitInterval.toNNReal s * Hom.length f p, p), by fun_prop⟩,
    .const _ (unitInterval.toNNReal s) * Hom.length f, (Hom.path f).comp
      ⟨fun q => (min q.1 (unitInterval.toNNReal s * Hom.length f q.2), q.2), by fun_prop⟩),
    fun p => by
      change Hom.path f (min 0 _, p) = _
      rw [min_eq_left zero_le]
      exact Hom.path_zero f p, fun t p ht => by
      change Hom.path f (min t _, p) = Hom.path f (_, p)
      rw [min_eq_right (show unitInterval.toNNReal s * Hom.length f p ≤ t from ht)]⟩

/-- The first parts of homotopies depend continuously on the time and the homotopy. -/
theorem continuous_shrink : Continuous fun q : I × (M ⟶ final L) => shrink q.1 q.2 := by
  have hf : Continuous fun q : I × (M ⟶ final L) => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hs : Continuous fun q : I × (M ⟶ final L) => unitInterval.toNNReal q.1 :=
    unitInterval.toNNReal_continuous.comp continuous_fst
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_eval.comp ((hf.snd.snd.comp continuous_fst).prodMk (((hs.comp
      continuous_fst).mul (continuous_eval.comp ((hf.snd.fst.comp continuous_fst).prodMk
        continuous_snd))).prodMk continuous_snd))
  · exact (ContinuousMap.continuous_const'.comp hs).mul hf.snd.fst
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_eval.comp ((hf.snd.snd.comp continuous_fst).prodMk
      ((continuous_snd.fst.min ((hs.comp continuous_fst).mul (continuous_eval.comp
        ((hf.snd.fst.comp continuous_fst).prodMk continuous_snd.snd)))).prodMk continuous_snd.snd))

/-- The homotopies out of the map to `L` form a contractible space. -/
theorem contractibleSpace_hom_final : ContractibleSpace (M ⟶ final L) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨Hom.ofStrict M.toBase fun _ => rfl,
    ContinuousMap.Homotopic.symm ⟨⟨⟨_, continuous_shrink M⟩, fun f => ?_, fun f => ?_⟩⟩⟩
  · refine Hom.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun p => ?_)
      (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
    · change Hom.path f (unitInterval.toNNReal 0 * _, p) = M.toBase p
      simpa using Hom.path_zero f p
    · change unitInterval.toNNReal 0 * Hom.length f p = 0
      simp
    · change Hom.path f (min t (unitInterval.toNNReal 0 * _), p) = M.toBase p
      simpa using Hom.path_zero f p
  · refine Hom.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun p => ?_)
      (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
    · change Hom.path f (unitInterval.toNNReal 1 * Hom.length f p, p) = Hom.map f p
      rw [unitInterval.toNNReal_one, one_mul]
      exact Hom.path_of_le f _ p le_rfl
    · change unitInterval.toNNReal 1 * Hom.length f p = Hom.length f p
      simp
    · change Hom.path f (min t (unitInterval.toNNReal 1 * Hom.length f p), p) = Hom.path f (t, p)
      rcases le_total t (Hom.length f p) with ht | ht
      · simp [ht]
      · simpa [ht] using (Hom.path_of_le f _ p le_rfl).trans (Hom.path_of_le f t p ht).symm

variable (L) in
/-- **The identity of `L` is strongly final** among the spaces over `L`. -/
theorem isStronglyFinal_final :
    IsStronglyFinal (CoherentNerve.vertexOf (C := Obj L) (final L)) := by
  refine CoherentNerve.isStronglyFinal_vertexOf _ fun M => ?_
  have := contractibleSpace_hom_final (Obj.over M)
  exact (CoverNerve.contractsToPoint_toSSet_of_contractibleSpace
    (TopCat.of (Obj.over M ⟶ final L))).isWeakEquivalence_toUnit

end FurtherTheory.OverLink.LCOver
