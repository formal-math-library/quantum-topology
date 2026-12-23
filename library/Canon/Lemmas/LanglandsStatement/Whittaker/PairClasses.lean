import Canon.Lemmas.DerivedGeometry.DG.PairEdgeHomology
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.LanglandsStatement.Whittaker.PairFrames

/-!
# Classes of degree zero of pairs and frames

A map of pairs pushes classes of degree zero semilinearly, along a triangle the long map pushes
as the composite, and the class of a frame is a basis of the classes of degree zero over the
homology of the algebra.

## Main definitions and results

* `DerivedGeometry.SemifreePair.pushClass f`, with `pushClass_of_triangle`;
* `LanglandsStatement.IsFrame.bijective_smul_class`: the class of a frame is a basis.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) (v w : N.cycles 0)

/-- Two cycles have one class exactly when they differ by a boundary. -/
theorem mk_eq_mk_iff_sub_mem :
    (QuotientAddGroup.mk v : N.homology 0) = QuotientAddGroup.mk w ↔
      v.1 - w.1 ∈ N.boundaries 0 :=
  (QuotientAddGroup.eq_iff_sub_mem
    (N := (N.boundaries 0).addSubgroupOf (N.cycles 0))).trans AddSubgroup.mem_addSubgroupOf

end DerivedGeometry.DGModule

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k] {X Y Z : SemifreePair k}

/-- The map on classes of degree zero of a map of pairs. -/
def pushClass (f : X ⟶ Y) : X.module.toDGModule.homology 0 →ₛₗ[
    (CommDGAlgCat.zeroHomologyMap (algMap f)).toRingHom] Y.module.toDGModule.homology 0 :=
  DGModule.homologyMapAlong (algMap f) (DGModuleOver.Hom.map f) 0

/-- The class of a cycle is pushed to that of its image. -/
theorem pushClass_mk (f : X ⟶ Y) (v : X.module.toDGModule.cycles 0) :
    pushClass f (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (LanglandsStatement.pushCycle f v) := by
  refine (DGModule.homologyMapAlong_mk (algMap f) (DGModuleOver.Hom.map f) 0 v).trans ?_
  exact congrArg QuotientAddGroup.mk (Subtype.ext rfl)

variable [Algebra ℚ k]

/-- **Along a triangle the long map pushes classes as the composite.** -/
theorem pushClass_of_triangle [Quasicategory (moduleFamily k)] {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} {t : (moduleFamily k) _⦋2⦌} (h₂ : (moduleFamily k).δ 2 t = edge f)
    (h₀ : (moduleFamily k).δ 0 t = edge g) (h₁ : (moduleFamily k).δ 1 t = edge h)
    (c : X.module.toDGModule.homology 0) : pushClass g (pushClass f c) = pushClass h c := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [pushClass_mk, pushClass_mk, pushClass_mk]
  exact (DGModule.mk_eq_mk_iff_sub_mem _ _ _).2 (sub_mem_boundaries_of_triangle h₂ h₀ h₁ v.2)

end DerivedGeometry.SemifreePair

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {N : DGModule R.obj}

/-- The class of a frame is a basis of the classes of degree zero. -/
theorem IsFrame.bijective_smul_class {v : N.cycles 0} (hv : IsFrame N v) :
    Function.Bijective fun r : R.zeroHomology =>
      r • (QuotientAddGroup.mk v : N.homology 0) := by
  refine ⟨fun r s h => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine Ideal.Quotient.eq.2 ?_
    have hb : (a - b).1 • v.1 ∈ N.boundaries 0 := by
      have h' := (DGModule.mk_eq_mk_iff_sub_mem N _ _).1 h
      exact (sub_smul a.1 b.1 v.1).symm ▸ h'
    obtain ⟨y, hy, e⟩ := (hv 0).2 (a - b).1 (a - b).2.1 (a - b).2.2 hb
    exact ⟨y, by simpa using hy, e⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨r, hr, hd, hb⟩ := (hv 0).1 z.1 z.2
    refine ⟨Ideal.Quotient.mk _ (⟨r, hr, hd⟩ : CommDGAlgCat.zeroCycles R), ?_⟩
    exact (DGModule.mk_eq_mk_iff_sub_mem N _ _).2 hb

end LanglandsStatement

end
