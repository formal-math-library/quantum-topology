/-
Pointed mapping classes that act as inner automorphisms, and the outer classes of pointed mapping
classes.
-/
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.FurtherTheorems.PickrellXia
import Canon.Surface.DehnNielsenBaer

/-!
# Pointed mapping classes and the fundamental group

On an oriented manifold without boundary, every inner automorphism of the fundamental group comes
from a pointed mapping class, the end of an isotopy that drags the base point around a loop.  If the
manifold is path-connected, every orientation-preserving homeomorphism has the outer class of a
pointed mapping class.

## Main results

* `FurtherTheorems.PickrellXia.exists_fundamentalGroupAction_eq_conj`
* `FurtherTheorems.PickrellXia.exists_toOuterMulAut_eq`
-/

open Set Homeomorph
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheorems.PickrellXia

/-- The automorphism of a homeomorphism that fixes `x` is the one along the constant path. -/
theorem loopAut_eq_mulAutFundamentalGroup {S : Type*} [TopologicalSpace S] {x : S} (f : S ≃ₜ S)
    (h : f x = x) : loopAut f h = f.mulAutFundamentalGroup ((Path.refl x).cast h rfl) := by
  have key : ∀ {z : S} (h : z = x) (p : Path z z),
      FundamentalGroup.Concat.mk (p.cast h.symm h.symm) =
        .mk (((Path.refl x).cast h rfl).symm.trans (p.trans ((Path.refl x).cast h rfl))) := by
    rintro _ rfl p
    exact concatMk_eq_concatMk (by simp [Path.Homotopic.Quotient.mk_trans])
  refine MulEquiv.ext fun y => ?_
  obtain ⟨a, rfl⟩ := mk_surjective y
  exact (loopAut_mk f h a).trans ((key h _).trans (mulAutFundamentalGroup_concatMk f _ a).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold J ∞ S]
  [BoundarylessManifold J S] (o : Manifold.Orientation J S) (x : S)

omit [T2Space S] in
/-- An orientation-preserving homeomorphism that fixes `x` is one of the pointed manifold. -/
theorem mem_homeoGroup_singleton {f : S ≃ₜ S} (hf : o.HomeomorphPreserves o f) (hx : f x = x) :
    f ∈ Surface.homeoGroup o {x} :=
  ⟨hf, by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact fun _ h => h.elim,
    (image_singleton).trans (congrArg _ hx)⟩

/-- **Inner automorphisms come from pointed mapping classes.** -/
theorem exists_fundamentalGroupAction_eq_conj (c : FundamentalGroup.Concat S x) :
    ∃ f : Surface.HomeoMod o {x}, fundamentalGroupAction o x f = MulAut.conj c := by
  obtain ⟨q, rfl⟩ := mk_surjective c
  obtain ⟨L, hL, -, hLG, hL0, hLq⟩ := Surface.exists_tracking o q.symm.continuous
    fun s => BoundarylessManifold.isInteriorPoint
  rw [q.symm.source] at hLq
  have hL1 : L 1 x = x := by rw [hLq, q.symm.target]
  let F : ContinuousMap.Homotopy ((1 : S ≃ₜ S) : C(S, S)) (L 1 : C(S, S)) :=
    { toFun := fun p => L p.1 p.2
      continuous_toFun := hL
      map_zero_left := fun y => by rw [hL0]; rfl
      map_one_left := fun _ => rfl }
  have hp : (F.evalAt x).trans ((Path.refl x).cast hL1 rfl) = q.symm.trans (Path.refl x) :=
    Path.ext (funext fun t => by
      refine (Path.trans_apply _ _ t).trans
        (Eq.trans ?_ (Path.trans_apply q.symm (Path.refl x) t).symm)
      split_ifs
      · exact hLq _
      · rfl)
  refine ⟨Surface.HomeoMod.mk ⟨L 1, mem_homeoGroup_singleton o x
    (Surface.homeomorphPreserves_of_mem_diffeoGroup (hLG 1)) hL1⟩,
    (loopAut_eq_mulAutFundamentalGroup (L 1) hL1).trans
      ((mulAutFundamentalGroup_of_homotopy F _).symm.trans (MulEquiv.ext fun y => ?_))⟩
  obtain ⟨a, rfl⟩ := mk_surjective y
  rw [MulAut.conj_apply, FundamentalGroup.Concat.inv_mk, FundamentalGroup.Concat.mk_mul_mk,
    FundamentalGroup.Concat.mk_mul_mk, hp]
  refine (mulAutFundamentalGroup_concatMk (1 : S ≃ₜ S) (q.symm.trans (Path.refl x)) a).trans
    (concatMk_eq_concatMk ?_)
  change Path.Homotopic.Quotient.mk ((q.symm.trans (Path.refl x)).symm.trans
    (a.trans (q.symm.trans (Path.refl x)))) = _
  rw [Path.trans_symm, Path.refl_symm, Path.symm_symm]
  simp [Path.Homotopic.Quotient.trans_assoc]

omit [T2Space S] [BoundarylessManifold J S] in
/-- The outer class of a pointed mapping class is that of its automorphism. -/
theorem toOuterMulAut_mk_eq [PathConnectedSpace S] (f : Surface.homeoGroup o {x}) :
    MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk (f : S ≃ₜ S)) =
      QuotientGroup.mk (fundamentalGroupAction o x (Surface.HomeoMod.mk f)) :=
  (toOuterMulAut_eq_mk x (f : S ≃ₜ S) _).trans
    (congrArg _ (loopAut_eq_mulAutFundamentalGroup (f : S ≃ₜ S) (apply_eq_self f.2)).symm)

/-- **Every outer class of a mapping class is that of a pointed one.** -/
theorem exists_toOuterMulAut_eq [PathConnectedSpace S] {f : S ≃ₜ S}
    (hf : o.HomeomorphPreserves o f) :
    ∃ f' : Surface.HomeoMod o {x}, MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) =
      QuotientGroup.mk (fundamentalGroupAction o x f') := by
  have hG : f ∈ Surface.homeoGroup o ∅ :=
    ⟨hf, by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact fun _ h => h.elim,
      image_empty _⟩
  obtain ⟨f', ⟨hf'G, hf'x⟩, hi⟩ := Surface.exists_fixing_isotopicThrough
    (Surface.diffeoGroup_le_homeoGroup ∅)
    (fun f hf _ hy => Surface.isInteriorPoint_of_mem_fixing_boundary hf.2.1 hy)
    (BoundarylessManifold.isInteriorPoint (x := x)) hG
  obtain ⟨K, hK0, hK1, hK⟩ := isotopicThrough_iff.1 hi
  exact ⟨_, (toOuterMulAut_of_isotopicThrough x (isotopicThrough_iff.2 ⟨K, hK0, hK1, fun t =>
    (hK t).imp fun _ h => ⟨trivial, h.2⟩⟩)).trans (toOuterMulAut_mk_eq o x
      ⟨f', mem_homeoGroup_singleton o x hf'G.1 (hf'x x rfl)⟩)⟩

end FurtherTheorems.PickrellXia
