/-
The open book whose monodromy has one more twist along the boundary of the page.
-/
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Fibration

/-!
# One more twist along the boundary of the page

Let `T` be a tube of the connected binding of an open book with the angle of the pages.  The
manifold of a dual tube of `T`, run backwards and turned once, has the same pages off the new core,
and the new tube has their angle too; its longitude is that of `T` and its meridian is sheared.  So
this is an open book, with one more twist along the boundary in its monodromy.  The surgeries on the
two bindings that are framed by the pages have one result.

## Main definitions

* `FurtherProofs.ContactClass.backTurn T`: the tube run backwards and turned once.
* `FurtherProofs.ContactClass.skipTube`: the result of the surgery on the new binding as a dual
  tube of the old one.

## Main results

* `FurtherProofs.ContactClass.toBase_tube_backTurn`: the shear.
* `FurtherProofs.ContactClass.isOpenBook_backTurn`: the new open book.
-/

open Set Function FloerAnalysis HeegaardFloer Knot.Tube Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {N X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
  {π : N.carrier → ℂ}

/-- A knot has one component. -/
theorem iUnion_range_knot {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (L : Knot.Link (𝓡 3) M 1) :
    ⋃ i, range (L i) = range (L 0) :=
  iSup_unique (f := fun i => range (L i))

/-- The identification of a dual tube off the cores is a homeomorphism. -/
def complementHomeomorph (D : DualTube N X T) :
    ↥((⋃ i, range (D.knot i))ᶜ) ≃ₜ ↥((⋃ i, range (K i))ᶜ) where
  toEquiv := D.toBase.subtypeEquiv fun y => by
    rw [mem_compl_iff, mem_compl_iff, iUnion_range_knot, iUnion_range_knot, D.toBase_mem_core_iff]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y => ?_) _
    have hy : (y : X.carrier) ∉ range (D.knot 0) := iUnion_range_knot D.knot ▸ y.2
    exact (D.contMDiffAt_toBase y hy).continuousAt.comp continuous_subtype_val.continuousAt
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    have hx : D.toBase.symm x ∉ range (D.knot 0) := by
      rw [← D.toBase_mem_core_iff, D.toBase.apply_symm_apply, ← iUnion_range_knot K]
      exact x.2
    exact (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt
      (D.isLocalDiffeomorphAt_toBase hx)).continuousAt.comp continuous_subtype_val.continuousAt

/-- The tube run backwards and turned once. -/
def backTurn (T : Knot.Tube K) : Knot.Tube K.reverse := T.rev.twist fun _ => -1

/-- The tube run backwards has the orientation of the tube. -/
theorem preservesOrientation_backTurn (hT : T.PreservesOrientation N.orientation) :
    (backTurn T).PreservesOrientation N.orientation := fun i =>
  Knot.Tube.twist_preserves _ (Knot.Tube.rev_preserves (hT i))

/-- The core of the tube run backwards. -/
theorem range_reverse (i : Fin 1) : range (K.reverse i) = range (K i) := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, (Knot.Link.reverse_apply K i t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by rw [Knot.Link.reverse_apply, neg_neg]⟩

/-- **The shear.**  The new tube has the angle of the old one, and the longitude of the old one is
that of the new one less the angle. -/
theorem toBase_tube_backTurn (D : DualTube N X (backTurn T)) (t : ℝ) (z : ℂ) :
    D.toBase (D.tube 0 (t, Complex.exp z)) = T 0 (t - z.im, Complex.exp z) := by
  refine (D.toBase_dualPolarMap (t, z)).trans ?_
  rw [dualTurn_apply, dualPolarMap, backTurn, Knot.Tube.twist_apply, Knot.Tube.rev_apply, neg_sub,
    map_mul, ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
  congr 3
  apply Complex.ext <;> simp

/-- The pages frame the new binding. -/
theorem isPageFramed_backTurn (D : DualTube N X (backTurn T)) (hπ : IsPageFramed K π T) :
    IsPageFramed D.knot (π ∘ D.toBase) D.tube := fun i t w hw => by
  rw [Subsingleton.elim i 0, comp_apply, ← Complex.exp_log hw, toBase_tube_backTurn,
    hπ 0 _ _ (Complex.exp_ne_zero _)]

/-- **The new open book.** -/
theorem isOpenBook_backTurn (D : DualTube N X (backTurn T)) (hπ : IsPageFramed K π T)
    (hB : IsSupportingOpenBook.IsOpenBook N.orientation K π) :
    IsSupportingOpenBook.IsOpenBook X.orientation D.knot (π ∘ D.toBase) := by
  obtain ⟨hsm, ⟨p, hp, hb⟩, -⟩ := hB
  have hK : ⋃ i, range (K.reverse i) = ⋃ i, range (K i) := iUnion_congr range_reverse
  refine ⟨fun y hy => ?_, ?_, D.tube, D.preservesOrientation, isPageFramed_backTurn D hπ⟩
  · have hy' : y ∉ range (D.knot 0) := iUnion_range_knot D.knot ▸ hy
    obtain ⟨h1, h2, h3⟩ := hsm (D.toBase y) (by
      rwa [← hK, iUnion_range_knot, D.toBase_mem_core_iff])
    have hl := D.isLocalDiffeomorphAt_toBase hy'
    refine ⟨h1.comp y hl.contMDiffAt, h2, fun h0 => h3 ?_⟩
    rw [mfderiv_comp y (h1.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))] at h0
    ext v
    obtain ⟨u, rfl⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective v
    exact congrArg (fun A => A u) h0
  · let e := (complementHomeomorph D).trans (Homeomorph.setCongr (congrArg compl hK))
    refine ⟨p ∘ e, fun x => hp _, fun b => ?_⟩
    obtain ⟨t, ht⟩ := hb b
    exact ⟨(t.compHomeomorph e).transFiberHomeomorph (e.subtype fun _ => Iff.rfl).symm, ht⟩

/-- **The skipped surgery.**  The result of the surgery on the new binding framed by the pages is
that of the surgery on the old one. -/
def skipTube (D : DualTube N X (backTurn T)) (D₀ : DualTube X X₀ D.tube) : DualTube N X₀ T where
  knot := D₀.knot
  tube := D₀.tube.twist fun _ => -1
  preservesOrientation i := Knot.Tube.twist_preserves _ (D₀.preservesOrientation i)
  toBase := D₀.toBase.trans D.toBase
  toBase_dualPolarMap q := by
    obtain ⟨t, z⟩ := q
    have h : D₀.tube.twist (fun _ => -1) 0 (dualPolarMap (t, z)) =
        D₀.tube 0 (dualPolarMap (t, z - t * Complex.I)) := by
      rw [dualPolarMap, dualPolarMap, Knot.Tube.twist_apply, ← Complex.exp_add]
      congr 3
      push_cast
      ring
    rw [h, Equiv.trans_apply, D₀.toBase_dualPolarMap, dualTurn_apply, dualTurn_apply, dualPolarMap,
      toBase_tube_backTurn, dualPolarMap]
    congr 2
    · simp
    · simp
  toBase_mem_core_iff y := by
    rw [Equiv.trans_apply, ← range_reverse, D.toBase_mem_core_iff, D₀.toBase_mem_core_iff]
  contMDiffAt_toBase y hy := by
    have h := (D₀.toBase_mem_core_iff y).not.2 hy
    exact (D.contMDiffAt_toBase _ h).comp y (D₀.contMDiffAt_toBase y hy)
  preservesAt_toBase y hy := by
    have h := (D₀.toBase_mem_core_iff y).not.2 hy
    exact (D.preservesAt_toBase _ h).comp (D₀.preservesAt_toBase y hy)
      ((D.contMDiffAt_toBase _ h).mdifferentiableAt (by simp))
      ((D₀.contMDiffAt_toBase y hy).mdifferentiableAt (by simp))
  toBase_basepoint := by rw [Equiv.trans_apply, D₀.toBase_basepoint, D.toBase_basepoint]

end FurtherProofs.ContactClass

end
