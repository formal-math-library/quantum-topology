import Canon.CobordismProgram.Theta.Proofs.ValuePlanes
import Canon.CobordismProgram.ThomZoom.Proofs.ThomStabilise
import Canon.Lemmas.Links2.Proofs.StructuredPlane.LinearPlane
import Canon.Lemmas.Links2.Proofs.StructuredPlane.ThetaValue

/-!
# Spaces of values of a tangential structure

The proofs have two more spaces of `d`-planes of `ℝ^N` with a `θ`-structure: the planes with a value
of the structure, and the values themselves, which determine their plane.  Both are the official
space `Published2.StructuredPlane`.

## Main results

* `Published2.Links.StructuredPlane.valuePlaneHomeomorph`: the planes with a value.
* `Published2.Links.StructuredPlane.planeValueHomeomorph`: the values.
* `Published2.Links.StructuredPlane.map_planeValueHomeomorph`: linear automorphisms act on the
  values as they do officially.
* `Published2.Links.StructuredPlane.planeValueSucc_planeValueHomeomorph`: so does the inclusion of
  `ℝ^N` in `ℝ^(N + 1)`.
-/

open CobordismProgram CobordismProgram.Submanifolds CobordismProgram.Theta

noncomputable section

namespace Published2.Links.StructuredPlane

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)} {N : ℕ}

/-- A plane with an official structure as a plane with a value. -/
def toValuePlane (p : ThetaPlane θ N) : ValuePlane θ N :=
  ⟨(p.plane, value p), isThetaValue_iff.2 ⟨p, rfl, rfl⟩⟩

/-- The projection to a plane fixes the vectors of the plane. -/
theorem rangeRestrict_coe (L : RealGrassmannian d (EuclideanSpace ℝ (Fin N))) (v : L.toSubmodule) :
    L.1.rangeRestrict v = v := by
  obtain ⟨_, u, rfl⟩ := v
  exact Subtype.ext (projection_idem L u)

/-- The value of a structure. -/
theorem valueColumns_toLinearPlane (p : ThetaPlane θ N) (m : ℕ) :
    valueColumns (toLinearPlane p) m = (value p).2 m := by
  have h := valueColumns_spec (toLinearPlane p) m
  have hp := rangeRestrict_coe p.plane (p.equiv.symm (unitProjection θ p.point m))
  refine structure_injective (isStructure_columns p) h.1 (congrArg Subtype.val hp) (h.2.trans ?_)
  refine (congrArg (fun w : ℕ →₀ ℝ => ⇑w) ?_).trans (combine_columns p _).symm
  exact congrArg TangentialFibre.vec
    ((p.equiv.apply_symm_apply _).symm.trans (congrArg p.equiv hp.symm))

/-- The structure of a value. -/
theorem structureColumn_toValuePlane (p : ThetaPlane θ N) (i : Fin N) :
    ⇑(structureColumn (toValuePlane p) i) = columns p i := by
  have h := structureColumn_spec (toValuePlane p) i
  refine congrArg (fun w : ℕ →₀ ℝ => ⇑w) (value_injective _ h.1 (TangentialFibre.vec_mem _)
    (h.2.trans ?_))
  exact ((columnsMap_symm p.equiv (p.equiv (p.plane.1.rangeRestrict _))).trans
    (congrArg Subtype.val (p.equiv.symm_apply_apply _))).symm

/-- The two kinds of spaces of planes with a structure have the same points. -/
theorem bijective_toValuePlane : Function.Bijective (toValuePlane (θ := θ) (N := N)) := by
  refine ⟨fun p q h => isEmbedding_toLinearPlane.injective (Subtype.ext ?_), fun ⟨⟨L, y⟩, h⟩ => ?_⟩
  · refine Prod.ext congr(($h).1.1) (Prod.ext congr(($h).1.2.1) (funext fun i => ?_))
    exact (structureColumn_toValuePlane p i).symm.trans
      ((congrArg (fun r => ⇑(structureColumn r i)) h).trans (structureColumn_toValuePlane q i))
  · obtain ⟨p, hp, rfl⟩ := isThetaValue_iff.1 h
    obtain rfl : p.plane = L :=
      Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff p.plane.2.1 L.2.1).2 hp)
    exact ⟨p, rfl⟩

/-- **Planes with a value.**  The space of the `d`-planes of `ℝ^N` with an official `θ`-structure is
the space of the planes with a value of the structure. -/
def valuePlaneHomeomorph : ThetaPlane θ N ≃ₜ ValuePlane θ N where
  toEquiv := .ofBijective toValuePlane bijective_toValuePlane
  continuous_toFun := by
    have h : Continuous fun p : ThetaPlane θ N => (toLinearPlane p).1 :=
      continuous_subtype_val.comp isEmbedding_toLinearPlane.continuous
    refine .subtype_mk (h.fst.prodMk (h.snd.fst.prodMk (continuous_pi fun m => ?_))) _
    exact ((continuous_valueColumns m).comp isEmbedding_toLinearPlane.continuous).congr
      fun p => valueColumns_toLinearPlane p m
  continuous_invFun := by
    have h : Continuous fun q : ValuePlane θ N => q.1 := continuous_subtype_val
    refine isEmbedding_toLinearPlane.continuous_iff.2 (continuous_induced_rng.2 ?_)
    refine (h.fst.prodMk (h.snd.fst.prodMk (continuous_pi continuous_structureColumn))).congr
      fun q => ?_
    obtain ⟨p, rfl⟩ := bijective_toValuePlane.2 q
    have hp := (Equiv.ofBijective _ bijective_toValuePlane).symm_apply_apply p
    refine Eq.trans (b := (toLinearPlane p).1) ?_ (congrArg (fun r => (toLinearPlane r).1) hp.symm)
    exact Prod.ext rfl (Prod.ext rfl (funext (structureColumn_toValuePlane p)))

/-- A value that is admissible at some plane is so at the plane that it determines. -/
theorem isThetaValue_planeMap (y : PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d) :
    IsThetaValue θ (planeMap θ _ y).toSubmodule y.1 := by
  obtain ⟨W, hW, hy⟩ := y.2
  exact (isPlaneMap_planeMap θ _ y W hW hy).symm ▸ hy

/-- The planes with a value are the values that are admissible at some plane. -/
def valuePlaneHomeomorphPlaneValue :
    ValuePlane θ N ≃ₜ PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d where
  toFun q := ⟨q.1.2, q.1.1.toSubmodule, q.1.1.2.2, q.2⟩
  invFun y := ⟨(planeMap θ _ y, y.1), isThetaValue_planeMap y⟩
  left_inv q := Subtype.ext (Prod.ext (Subtype.ext
    ((ContinuousLinearMap.IsStarProjection.ext_iff (planeMap θ _ _).2.1 q.1.1.2.1).2
      (isPlaneMap_planeMap θ _ _ _ q.1.1.2.2 q.2))) rfl)
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.snd).subtype_mk _
  continuous_invFun := ((planeMap θ _).continuous.prodMk continuous_subtype_val).subtype_mk _

/-- **Values of a tangential structure.**  The space of the `d`-planes of `ℝ^N` with an official
`θ`-structure is the space of the values that the proofs allow at `d`-planes of `ℝ^N`. -/
def planeValueHomeomorph :
    ThetaPlane θ N ≃ₜ PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d :=
  valuePlaneHomeomorph.trans valuePlaneHomeomorphPlaneValue

/-- A value is admissible at the plane of the structure only. -/
theorem isAdmissible_iff (p : ThetaPlane θ N) (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    (thetaKind θ _).IsAdmissible W (planeValueHomeomorph p).1 ↔ p.plane.toSubmodule = W := by
  have h : IsThetaValue θ p.plane.toSubmodule (value p) := isThetaValue_iff.2 ⟨p, rfl, rfl⟩
  exact ⟨fun h' => h.span_eq.symm.trans (IsThetaValue.span_eq h'), fun h' => h' ▸ h⟩

/-- Linear automorphisms of `ℝ^N` act on the values as they do officially. -/
theorem map_planeValueHomeomorph (p : ThetaPlane θ N)
    {f : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)} (hf : Function.Injective f) :
    (thetaKind θ _).map f (planeValueHomeomorph p).1 =
      (planeValueHomeomorph (StructuredPlane.map f.toLinearMap hf p)).1 :=
  (value_map hf p).symm

/-- **Stabilisation.**  The map of the proofs that takes a value at a plane of `ℝ^N` to one at a
plane of `ℝ^(N + 1)` is the official stabilisation. -/
theorem planeValueSucc_planeValueHomeomorph (p : ThetaPlane θ N) :
    planeValueSucc θ N (planeValueHomeomorph p) =
      planeValueHomeomorph (StructuredPlane.stabilise N p) := by
  refine Subtype.ext (Eq.trans ?_ (value_map (EuclideanSpace.stageInclusion N).injective p).symm)
  refine Prod.ext rfl (funext fun m => ?_)
  show inclSucc N ((value p).2 m) = EuclideanSpace.stageInclusion N ((value p).2 m)
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [inclSucc_last]
    exact (Fin.snoc_last (α := fun _ => ℝ) _ _).symm
  · rw [inclSucc_castSucc]
    exact (Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _).symm

end Published2.Links.StructuredPlane
