import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedUnion
import Canon.Lemmas.FurtherProofs.PLTopology.Collar
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Corners
import Canon.Lemmas.StatementNotions.PLCollar.Examples

/-!
# External collars

A compact piecewise-linear manifold with an external collar on its whole boundary is homeomorphic to
the manifold itself.

## Main definitions

* `PLTopology.withCollar V J`: the manifold `V` with the external collar `∂V × J`.
* `PLTopology.externalCollar V J`: the embedding of `V`.

## Main results

* `PLTopology.exists_homeo_withCollar`
-/

open Set PLBlob
open scoped Manifold

noncomputable section

namespace PLTopology

variable {k : ℕ} (V : Manifold (k + 1)) (J : OneBall)

/-- The boundary of a manifold has no boundary. -/
instance : IsEmpty V.boundary.bdry := by
  obtain ⟨ι, -⟩ := (BoundaryPart.whole V).exists_corner
  exact ⟨fun y ↦ isEmptyElim (ι y)⟩

/-- The manifold `V` with an external collar on the whole boundary. -/
abbrev withCollar : Manifold (k + 1) := (BoundaryPart.whole V).collar J J.1.fst (.inl rfl)

/-- The external collar. -/
abbrev collarMap : V.boundary.cylinder J → withCollar V J :=
  (BoundaryPart.whole V).collarCylinder J (.inl rfl)

variable {V J} in
theorem mem_range_withCollar_incl {q : withCollar V J} :
    q ∈ range (withCollar V J).incl ↔ q ∈ range (collarMap V J ∘ V.boundary.cylinderEnd J) := by
  refine (BoundaryPart.whole V).mem_range_collar_right_incl.trans ⟨?_, fun h ↦ .inr (.inl h)⟩
  rintro (⟨y, -⟩ | h | ⟨q, -⟩)
  exacts [isEmptyElim y, h,
    isEmptyElim (V.boundary.bdry.cylinderProj J q)]

/-- The embedding of `V` in `V` with the external collar `∂V × J`. -/
def externalCollar : CollarEmbedding V (withCollar V J) where
  incl x := ⟨Fin.cons J.1.fst x.1, .inl ⟨rfl, x.2⟩⟩
  proj := BoundaryPart.collarProj
  level q := ((BoundaryPart.whole V).collarHeight q).1 - J.1.fst
  top b := (mem_range_withCollar_incl.2 ⟨b, rfl⟩).choose
  isPL_incl := isPL_cons (isPL_const (⟨J.1.fst, trivial⟩ : (univ : Set ℝ))) isPL_id fun _ ↦ rfl
  isPL_proj := BoundaryPart.isPL_collarProj
  isPL_level := isPL_of_affine (P := (withCollar V J).carrier) (Q := univ)
    (f := fun q ↦ ⟨((BoundaryPart.whole V).collarHeight q).1 - J.1.fst, trivial⟩)
    (.subtype_mk ((continuous_subtype_val.comp BoundaryPart.isPL_collarHeight.continuous).sub
      continuous_const) _) ((LinearMap.proj (0 : Fin (V.ambientDim + 1))).toAffineMap -
        .const ℝ _ J.1.fst) fun _ ↦ rfl
  isPL_top := (isPL_iff_val fun b ↦ congrArg Subtype.val
    (mem_range_withCollar_incl.2 ⟨b, rfl⟩).choose_spec.symm).1
      (((BoundaryPart.whole V).isPL_collarCylinder J _).comp (V.boundary.isPL_cylinderEnd J))
  proj_incl v := rfl
  level_incl v := sub_self _
  proj_top b := by
    rw [(mem_range_withCollar_incl.2 ⟨b, rfl⟩).choose_spec]
    rfl
  top_surjective b := by
    obtain ⟨b', hb'⟩ := mem_range_withCollar_incl.1 ⟨b, rfl⟩
    exact ⟨b', (withCollar V J).incl_injective
      ((mem_range_withCollar_incl.2 ⟨b', rfl⟩).choose_spec.trans hb')⟩
  ext h h' := BoundaryPart.collar_ext (sub_left_injective h') h
  level_nonneg v := sub_nonneg.2 ((BoundaryPart.whole V).collarHeight v).2.1
  exists_incl_eq v hv := by
    obtain ⟨b, hb⟩ := (v.2.resolve_left fun h ↦ hv (sub_eq_zero.2 h.1)).2
    refine ⟨b, Subtype.ext hb, ?_⟩
    rw [(mem_range_withCollar_incl.2 ⟨b, rfl⟩).choose_spec]
    exact sub_le_sub_right ((BoundaryPart.whole V).collarHeight v).2.2 _
  exists_eq b t ht := by
    rw [(mem_range_withCollar_incl.2 ⟨b, rfl⟩).choose_spec] at ht
    exact ⟨collarMap V J ⟨Fin.cons (t + J.1.fst) b.1, ⟨le_add_of_nonneg_left ht.1,
      add_le_of_le_sub_right ht.2⟩, b.2⟩, rfl, add_sub_cancel_right _ _⟩

theorem incl_top_externalCollar (b : V.boundary) :
    (withCollar V J).incl ((externalCollar V J).top b) =
      collarMap V J (V.boundary.cylinderEnd J b) :=
  (mem_range_withCollar_incl.2 ⟨b, rfl⟩).choose_spec

theorem isFull_externalCollar : (externalCollar V J).IsFull := fun b ↦ by
  rw [incl_top_externalCollar]
  exact sub_pos.2 J.2

variable {V} in
/-- Full collars that are contained in the manifold are external collars. -/
theorem exists_homeo_of_isFull {o : CollarEmbedding V V} (ho : o.IsFull) (h : ∀ b, o.top b = b) :
    ∃ e : (withCollar V J).Homeo V, (∀ v, e ((externalCollar V J).incl v) = o.incl v) ∧
      (∀ q, o.proj (e q) = BoundaryPart.collarProj q) ∧
        ∀ b, e (collarMap V J (V.boundary.cylinderEnd J b)) = V.incl b := by
  obtain ⟨e, he, he'⟩ := (isFull_externalCollar V J).exists_homeo ho
  refine ⟨e, he, he', fun b ↦ ?_⟩
  obtain ⟨b', hb'⟩ := (mem_rim_homeo_iff e).2 (mem_range_withCollar_incl.2 ⟨b, rfl⟩)
  have h1 := (congrArg o.proj hb').trans (he' _)
  have h2 := o.proj_top b'
  rw [h] at h2
  exact hb'.symm.trans (h2.symm.trans h1)

/-- **A manifold with an external collar on its whole boundary is homeomorphic to the manifold.** -/
theorem exists_homeo_withCollar : ∃ e : (withCollar V J).Homeo V,
    ∀ b, e (collarMap V J (V.boundary.cylinderEnd J b)) = V.incl b := by
  obtain ⟨l, -, hl⟩ := exists_isFull_stack_lens V (fun _ ↦ ∅) fun _ ↦
    ⟨1 / 2, id, by norm_num, by norm_num⟩
  obtain ⟨e, -, -, he⟩ := exists_homeo_of_isFull J hl (HalfBicollar.stack_top l)
  exact ⟨e, he⟩

end PLTopology

end
