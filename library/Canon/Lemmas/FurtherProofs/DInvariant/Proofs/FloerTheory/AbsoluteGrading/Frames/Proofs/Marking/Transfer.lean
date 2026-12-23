import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Reading

/-!
# Operations on side markings

A side marking is carried by a homeomorphism or by a homotopy equivalence that respects the
circles, moved to another base point along a path off its circles, and mirrored: the mirror
renumbers the handles backwards and inverts the surface word.

## Main definitions

* `FloerTheory.AbsoluteGrading.sideMirror g`: the automorphism that reverses the sides.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsSideMarking.of_retraction`: along a
  retraction.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsSideMarking.rebase`: the change of base
  point.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsSideMarking.mirror`: the mirror.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.sideMirror_surfaceRelator`: the mirror
  inverts the surface word. -/

open Set Function Topology FundamentalGroup

open FurtherProofs.DInvariant.Surface.Johnson (genA genB)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {g : ℕ}

/-- The substitution of the mirror. -/
private def mirrorHom (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) :=
  FreeGroup.lift (Sum.elim (fun i => genB i.rev * genA i.rev * (genB i.rev)⁻¹)
    fun i => (genB i.rev)⁻¹)

/-- The substitution is an involution. -/
private theorem mirrorHom_mirrorHom :
    (mirrorHom g).comp (mirrorHom g) = MonoidHom.id _ := by
  ext (i | i) <;> simp [mirrorHom, genA, genB, mul_assoc]

variable (g) in
/-- **The mirror of the free basis**: it exchanges the two sides and reverses their order. -/
def sideMirror : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup (Fin g ⊕ Fin g) :=
  MonoidHom.toMulEquiv (mirrorHom g) (mirrorHom g) mirrorHom_mirrorHom mirrorHom_mirrorHom

/-- The mirror of a first generator. -/
theorem sideMirror_genA (i : Fin g) :
    sideMirror g (genA i) = genB i.rev * genA i.rev * (genB i.rev)⁻¹ := by
  simp [sideMirror, mirrorHom, genA]

/-- The mirror of a second generator. -/
theorem sideMirror_genB (i : Fin g) : sideMirror g (genB i) = (genB i.rev)⁻¹ := by
  simp [sideMirror, mirrorHom, genB]

/-- The reversed first side is a second side. -/
theorem rev_sideA (i : Fin g) : (sideA i).rev = sideB i.rev := by
  refine Fin.ext ?_
  simp [sideA, sideB, Fin.val_rev]
  omega

/-- The reversed second side is a first side. -/
theorem rev_sideB (i : Fin g) : (sideB i).rev = sideA i.rev := by
  refine Fin.ext ?_
  simp [sideA, sideB, Fin.val_rev]
  omega

/-- The mirror reverses the sides and their directions. -/
theorem sideMirror_sideWord (k : Fin (g * 2)) :
    sideMirror g (sideWord k) = (sideWord k.rev)⁻¹ := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k
  · rw [rev_sideA, sideWord_sideA, sideWord_sideB, sideMirror_genA]
    group
  · rw [rev_sideB, sideWord_sideA, sideWord_sideB]
    simp only [map_mul, map_inv, sideMirror_genA, sideMirror_genB]
    group

/-- **The mirror inverts the surface word.** -/
theorem sideMirror_surfaceRelator :
    sideMirror g (Surface.surfaceRelator g) = (Surface.surfaceRelator g)⁻¹ := by
  rw [← sideHom_prod, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn,
    List.prod_inv_reverse, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Function.comp_apply,
    sideHom_of, sideMirror_sideWord]
  congr 2
  exact Fin.ext (by simp [Fin.val_rev]; omega)

/-- The mirror keeps the words in the sides. -/
theorem sideMirror_mem {w : FreeGroup (Fin g ⊕ Fin g)} (hw : w ∈ (sideHom g).range) :
    sideMirror g w ∈ (sideHom g).range := by
  obtain ⟨y, rfl⟩ := hw
  refine ⟨FreeGroup.lift (fun k => (FreeGroup.of k.rev)⁻¹) y, ?_⟩
  refine DFunLike.congr_fun (f := (sideHom g).comp _)
    (g := (sideMirror g).toMonoidHom.comp (sideHom g)) (FreeGroup.ext_hom _ _ fun k => ?_) y
  simp [sideMirror_sideWord]

namespace IsSideMarking

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A side marking carried along a retraction**: `ι` embeds `X` in `Y`, `r` retracts `Y` onto it,
homotopically to the identity relative to the base point, and only circles go onto circles. -/
theorem of_retraction {x₀ : X} {y₀ : Y}
    {E : FundamentalGroup X x₀ ≃* FreeGroup (Fin g ⊕ Fin g)} {C : Fin g → C(Circle, X)}
    (hE : IsSideMarking E C) (ι : C(X, Y)) (r : C(Y, X)) (hι₀ : ι x₀ = y₀) (hr₀ : r y₀ = x₀)
    (hrι : ∀ x, r (ι x) = x) (hιr : (ι.comp r).HomotopicRel (ContinuousMap.id Y) {y₀})
    (hr : ∀ y i, r y ∈ range (C i) → y ∈ range (ι.comp (C i))) :
    ∃ E' : FundamentalGroup Y y₀ ≃* FreeGroup (Fin g ⊕ Fin g),
      IsSideMarking E' (fun i => ι.comp (C i)) ∧
        ∀ a, E' (mapOfEq ι hι₀ a) = E a := by
  have h₁ : (r.comp ι).HomotopicRel (ContinuousMap.id X) {x₀} :=
    (show r.comp ι = ContinuousMap.id X from ContinuousMap.ext hrι) ▸
      ContinuousMap.HomotopicRel.refl _
  let R : FundamentalGroup Y y₀ ≃* FundamentalGroup X x₀ :=
    MulEquiv.ofBijective (mapOfEq r hr₀)
      (bijective_mapOfEq_of_homotopicRel r ι hr₀ hι₀ hιr h₁)
  have hRι : ∀ a, R (mapOfEq ι hι₀ a) = a := fun a =>
    (DFunLike.congr_fun (mapOfEq_comp ι r hι₀ hr₀ (hrι x₀)) a).trans
      (DFunLike.congr_fun (mapOfEq_eq_id_of_homotopicRel h₁ _) a)
  have hmap : ∀ (l : Path x₀ x₀), mapOfEq ι hι₀ (fromPath (Path.Homotopic.Quotient.mk l)) =
      fromPath (Path.Homotopic.Quotient.mk ((l.map ι.continuous).cast hι₀.symm hι₀.symm)) :=
    fun l => by
      rw [mapOfEq_apply]
      rfl
  refine ⟨R.trans E, ⟨fun i => fun a b h => hE.injective i (by
    simpa [hrι] using congrArg r h), fun l hl => ?_, fun k => ?_, fun i => ?_⟩,
      fun a => congrArg E (hRι a)⟩
  · let l' : Path x₀ x₀ := (l.map r.continuous).cast hr₀.symm hr₀.symm
    have h : R (fromPath (Path.Homotopic.Quotient.mk l)) =
        fromPath (Path.Homotopic.Quotient.mk l') := by
      show mapOfEq r hr₀ _ = _
      rw [mapOfEq_apply]
      rfl
    show E (R _) ∈ _
    rw [h]
    refine hE.off_mem l' fun t ht => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 ht
    exact hl t (mem_iUnion.2 ⟨i, hr (l t) i hi⟩)
  · obtain ⟨l, hl, hk⟩ := hE.exists_side k
    refine ⟨_, fun t ht => ?_, (congrArg E ((congrArg R (hmap l).symm).trans (hRι _))).trans hk⟩
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 ht
    refine hl t (mem_iUnion.2 ⟨i, z, ?_⟩)
    have h := congrArg r (show ι (C i z) = ι (l t) from hz)
    rwa [hrι, hrι] at h
  · have h := (hE.representsLoop i).map_of_eq ι hι₀
    rwa [← R.symm_apply_apply (mapOfEq ι hι₀ _), hRι] at h

/-- **A side marking moved along a path off its circles.** -/
theorem rebase {x₀ x₁ : X} {E : FundamentalGroup X x₀ ≃* FreeGroup (Fin g ⊕ Fin g)}
    {C : Fin g → C(Circle, X)} (hE : IsSideMarking E C) (p : Path x₀ x₁)
    (hp : ∀ t, p t ∉ ⋃ i, range (C i)) :
    IsSideMarking ((fundamentalGroupMulEquivOfPath p).symm.trans E) C := by
  have hconj : ∀ l : Path x₁ x₁, (fundamentalGroupMulEquivOfPath p).symm
      (fromPath (Path.Homotopic.Quotient.mk l)) =
        fromPath (Path.Homotopic.Quotient.mk (p.trans (l.trans p.symm))) := fun l => by
    rw [MulEquiv.symm_apply_eq]
    have h : fromPath (Path.Homotopic.Quotient.mk (p.trans (l.trans p.symm))) =
        fundamentalGroupMulEquivOfPath p.symm (fromPath (Path.Homotopic.Quotient.mk l)) := by
      rw [fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
      rfl
    have h' := fundamentalGroupMulEquivOfPath_symm_apply p.symm
      (fromPath (Path.Homotopic.Quotient.mk l))
    rw [Path.symm_symm] at h'
    rw [h]
    exact h'.symm
  refine ⟨hE.injective, fun l hl => ?_, fun k => ?_, fun i => ?_⟩
  · show E ((fundamentalGroupMulEquivOfPath p).symm _) ∈ _
    rw [hconj]
    refine hE.off_mem _ fun t => ?_
    have h : range (p.trans (l.trans p.symm)) ⊆ (⋃ i, range (C i))ᶜ := by
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩)
      exacts [hp u, hl u, hp u]
    exact h ⟨t, rfl⟩
  · obtain ⟨l, hl, hk⟩ := hE.exists_side k
    refine ⟨p.symm.trans (l.trans p), fun t => ?_, ?_⟩
    · have h : range (p.symm.trans (l.trans p)) ⊆ (⋃ i, range (C i))ᶜ := by
        rw [Path.trans_range, Path.trans_range, Path.symm_range]
        rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩)
        exacts [hp u, hl u, hp u]
      exact h ⟨t, rfl⟩
    · refine (congrArg E ?_).trans hk
      refine (fundamentalGroupMulEquivOfPath p).symm_apply_eq.2 ?_
      rw [fundamentalGroupMulEquivOfPath_apply]
      rfl
  · show RepresentsLoop ((fundamentalGroupMulEquivOfPath p) (E.symm (genA i))) (C i)
    exact (representsLoop_mulEquivOfPath_iff p).2 (hE.representsLoop i)

/-- **The mirror of a side marking.** -/
theorem mirror {x₀ : X} {E : FundamentalGroup X x₀ ≃* FreeGroup (Fin g ⊕ Fin g)}
    {C : Fin g → C(Circle, X)} (hE : IsSideMarking E C) :
    IsSideMarking (E.trans (sideMirror g)) (fun i => C i.rev) := by
  have hU : (⋃ i, range (C (Fin.rev i))) = ⋃ i, range (C i) :=
    Fin.rev_surjective.iUnion_comp fun i => range (C i)
  refine ⟨fun i => hE.injective _, fun l hl => sideMirror_mem (hE.off_mem l (hU ▸ hl)),
    fun k => ?_, fun i => ?_⟩
  · obtain ⟨l, hl, hk⟩ := hE.exists_side k.rev
    refine ⟨l.symm, fun t => hU ▸ hl _, ?_⟩
    show sideMirror g (E (fromPath (Path.Homotopic.Quotient.mk l))⁻¹) = _
    rw [map_inv, map_inv, hk, sideMirror_sideWord, Fin.rev_rev, inv_inv]
  · refine (hE.representsLoop i.rev).iff_isConj.2
      (isConj_iff.2 ⟨(E.symm (genB i.rev))⁻¹⁻¹, ?_⟩)
    show _ = E.symm ((sideMirror g).symm (genA i))
    have h : (sideMirror g).symm (genA i) = sideMirror g (genA i) := rfl
    rw [h, sideMirror_genA, map_mul, map_mul, map_inv, inv_inv]

end IsSideMarking

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
