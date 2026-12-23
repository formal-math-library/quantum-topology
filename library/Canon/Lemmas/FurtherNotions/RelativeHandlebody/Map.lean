/-
Maps of front boundaries induced by maps of space.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Basic
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# Maps of front boundaries

A smooth map of space that carries the points outside the feet of one region to those of another,
and identified points to identified points, induces a map of the front boundaries.  When it is
injective it carries framed links to framed links.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.IsEmbedding R R' g`: the map `g` induces an embedding of
  front boundaries, `Region.IsEmbedding.map`.
* `FurtherNotions.RelativeHandlebody.Region.IsEmbedding.mapLink`: the image of a framed link.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.IsEmbedding.trace_image`: the image of a subset of the front
  boundary is drawn as the image of its drawing.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R R' R'' : Region}

/-! ### Subsets of the front boundary and their drawings -/

/-- A point lies in the drawing of `A` when it lies outside the feet and its class lies in `A`. -/
theorem mem_trace_iff {A : Set R.Front} {p : Space} :
    p ∈ R.trace A ↔ ∃ h : p ∈ R.outside, R.toFront ⟨p, h⟩ ∈ A :=
  Iff.rfl

/-- A point outside the feet lies in the drawing of `A` exactly when its class lies in `A`. -/
theorem coe_mem_trace_iff {A : Set R.Front} {p : R.outside} :
    (p : Space) ∈ R.trace A ↔ R.toFront p ∈ A :=
  ⟨fun h => h.2, fun h => ⟨p.2, h⟩⟩

/-- Drawings lie outside the feet. -/
theorem trace_subset (A : Set R.Front) : R.trace A ⊆ R.outside :=
  fun _ h => h.1

/-- The drawing of a union is the union of the drawings. -/
theorem trace_union (A B : Set R.Front) : R.trace (A ∪ B) = R.trace A ∪ R.trace B := by
  ext p
  simp only [mem_trace_iff, mem_union]
  exact exists_or

/-- A drawing is contained in another exactly when the drawn subsets are. -/
theorem trace_subset_trace_iff {A B : Set R.Front} : R.trace A ⊆ R.trace B ↔ A ⊆ B := by
  refine ⟨fun h x hx => ?_, fun h p hp => ⟨hp.1, h hp.2⟩⟩
  obtain ⟨p, rfl⟩ := R.surjective_toFront x
  exact coe_mem_trace_iff.1 (h (coe_mem_trace_iff.2 hx))

/-- A subset of the front boundary is determined by its drawing. -/
theorem trace_injective (R : Region) : Injective R.trace := fun _ _ h =>
  (trace_subset_trace_iff.1 h.le).antisymm (trace_subset_trace_iff.1 h.ge)

/-- Two drawings are disjoint exactly when the drawn subsets are. -/
theorem disjoint_trace_iff {A B : Set R.Front} :
    Disjoint (R.trace A) (R.trace B) ↔ Disjoint A B := by
  simp only [disjoint_left]
  refine ⟨fun h x hx hx' => ?_, fun h p hp hp' => h hp.2 hp'.2⟩
  obtain ⟨p, rfl⟩ := R.surjective_toFront x
  exact h (coe_mem_trace_iff.2 hx) (coe_mem_trace_iff.2 hx')

/-- The drawing of a subset contains with a point all points identified with it. -/
theorem mem_trace_of_rel {A : Set R.Front} {p q : Space} (hp : p ∈ R.trace A) (hq : q ∈ R.outside)
    (h : R.Rel p q) : q ∈ R.trace A :=
  ⟨hq, by
    rw [← (toFront_eq_toFront_iff (p := ⟨p, hp.1⟩) (q := ⟨q, hq⟩)).2 h]
    exact hp.2⟩

/-! ### Induced maps -/

/-- The map `g` of space induces an embedding of the front boundary of `R` in the front boundary
of `R'`: it is smooth with injective differentials, and outside the feet it respects and reflects
the identifications. -/
structure IsEmbedding (R R' : Region) (g : Space → Space) : Prop where
  contDiff : ContDiff ℝ ∞ g
  injective_fderiv : ∀ p ∈ R.outside, Injective (fderiv ℝ g p)
  mem_outside : ∀ p ∈ R.outside, g p ∈ R'.outside
  rel_iff : ∀ p ∈ R.outside, ∀ q ∈ R.outside, (R'.Rel (g p) (g q) ↔ R.Rel p q)
  exists_eq_of_rel : ∀ p ∈ R.outside, ∀ q ∈ R'.outside, R'.Rel (g p) q →
    ∃ p' ∈ R.outside, g p' = q

namespace IsEmbedding

variable {g g' : Space → Space} (h : R.IsEmbedding R' g)

/-- The map of the points outside the feet. -/
def mapOutside (p : R.outside) : R'.outside :=
  ⟨g p, h.mem_outside p p.2⟩

/-- The induced map of the front boundaries. -/
def map : R.Front → R'.Front :=
  Quotient.map h.mapOutside fun p q hpq => (h.rel_iff p p.2 q q.2).2 hpq

/-- The induced map sends the class of a point to the class of its image. -/
theorem map_toFront (p : R.outside) : h.map (R.toFront p) = R'.toFront (h.mapOutside p) :=
  rfl

/-- The induced map of front boundaries is injective. -/
theorem injective_map : Injective h.map := by
  intro x y hxy
  obtain ⟨p, rfl⟩ := R.surjective_toFront x
  obtain ⟨q, rfl⟩ := R.surjective_toFront y
  rw [h.map_toFront, h.map_toFront, toFront_eq_toFront_iff] at hxy
  exact toFront_eq_toFront_iff.2 ((h.rel_iff p p.2 q q.2).1 hxy)

/-- The map of the points outside the feet is smooth. -/
theorem contMDiff_mapOutside : ContMDiff (𝓡 3) (𝓡 3) ∞ h.mapOutside := by
  refine ((Manifold.isLocalDiffeomorph_subtype_val R'.outside).contMDiff_comp_iff_left ?_).1
    (h.contDiff.contMDiff.comp contMDiff_subtype_val)
  exact (h.contDiff.continuous.comp continuous_subtype_val).subtype_mk _

/-- The induced map of front boundaries is smooth. -/
theorem contMDiff_map : ContMDiff (𝓡 3) (𝓡 3) ∞ h.map :=
  (isLocalDiffeomorph_toFront.contMDiff_comp_iff R.surjective_toFront).1
    (isLocalDiffeomorph_toFront.contMDiff.comp h.contMDiff_mapOutside)

/-- The differentials of the induced map are injective. -/
theorem injective_mfderiv_map (x : R.Front) : Injective (mfderiv (𝓡 3) (𝓡 3) h.map x) := by
  obtain ⟨p, rfl⟩ := R.surjective_toFront x
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hq : MDifferentiableAt (𝓡 3) (𝓡 3) R.toFront p :=
    isLocalDiffeomorph_toFront.mdifferentiable hn p
  have hq' : MDifferentiableAt (𝓡 3) (𝓡 3) R'.toFront (h.mapOutside p) :=
    isLocalDiffeomorph_toFront.mdifferentiable hn _
  have hm : MDifferentiableAt (𝓡 3) (𝓡 3) h.mapOutside p :=
    h.contMDiff_mapOutside.mdifferentiableAt hn
  have hM : MDifferentiableAt (𝓡 3) (𝓡 3) h.map (R.toFront p) :=
    h.contMDiff_map.mdifferentiableAt hn
  have hv : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : R.outside → Space) p :=
    (Manifold.isLocalDiffeomorph_subtype_val R.outside).mdifferentiable hn p
  have hv' : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : R'.outside → Space) (h.mapOutside p) :=
    (Manifold.isLocalDiffeomorph_subtype_val R'.outside).mdifferentiable hn _
  have hg : MDifferentiableAt (𝓡 3) (𝓡 3) g (p : Space) :=
    h.contDiff.contMDiff.mdifferentiableAt hn
  have e1 : (mfderiv (𝓡 3) (𝓡 3) h.map (R.toFront p)).comp (mfderiv (𝓡 3) (𝓡 3) R.toFront p) =
      (mfderiv (𝓡 3) (𝓡 3) R'.toFront (h.mapOutside p)).comp
        (mfderiv (𝓡 3) (𝓡 3) h.mapOutside p) := by
    rw [← mfderiv_comp p hM hq, ← mfderiv_comp p hq' hm]
    rfl
  have e2 : (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : R'.outside → Space) (h.mapOutside p)).comp
      (mfderiv (𝓡 3) (𝓡 3) h.mapOutside p) = (mfderiv (𝓡 3) (𝓡 3) g (p : Space)).comp
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : R.outside → Space) p) := by
    rw [← mfderiv_comp p hv' hm, ← mfderiv_comp p hg hv]
    rfl
  have i2 : Injective (mfderiv (𝓡 3) (𝓡 3) h.mapOutside p) := fun v w hvw => by
    refine ((Manifold.isLocalDiffeomorph_subtype_val
      R.outside).mfderivToContinuousLinearEquiv hn p).injective (h.injective_fderiv p p.2 ?_)
    rw [← mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun e2 v).symm.trans ((congrArg (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : R'.outside → Space) (h.mapOutside p)) hvw).trans (DFunLike.congr_fun e2 w))
  intro x y hxy
  obtain ⟨v, rfl⟩ := (isLocalDiffeomorph_toFront.mfderivToContinuousLinearEquiv hn p).surjective x
  obtain ⟨w, rfl⟩ := (isLocalDiffeomorph_toFront.mfderivToContinuousLinearEquiv hn p).surjective y
  exact congrArg _ (i2 ((isLocalDiffeomorph_toFront.mfderivToContinuousLinearEquiv hn
    (h.mapOutside p)).injective ((DFunLike.congr_fun e1 v).symm.trans
      (hxy.trans (DFunLike.congr_fun e1 w)))))

/-- The image of a subset of the front boundary is drawn as the image of its drawing. -/
theorem trace_image (A : Set R.Front) : R'.trace (h.map '' A) = g '' R.trace A := by
  ext q
  constructor
  · rintro ⟨hq, x, hx, hxq⟩
    obtain ⟨p, rfl⟩ := R.surjective_toFront x
    obtain ⟨p', hp', rfl⟩ := h.exists_eq_of_rel p p.2 q hq (toFront_eq_toFront_iff.1 hxq)
    exact ⟨p', mem_trace_of_rel (coe_mem_trace_iff.2 hx) hp'
      ((h.rel_iff p p.2 p' hp').1 (toFront_eq_toFront_iff.1 hxq)), rfl⟩
  · rintro ⟨p, ⟨hp, hpA⟩, rfl⟩
    exact ⟨h.mem_outside p hp, _, hpA, rfl⟩

/-- The image of a framed link in the front boundary. -/
def mapLink (L : FramedLink (𝓡 3) R.Front) : FramedLink (𝓡 3) R'.Front where
  carrier := h.map '' L
  exists_bands := L.exists_bands_image h.contMDiff_map h.injective_map.injOn
    (fun x _ => h.injective_mfderiv_map x) fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The image of a framed link is drawn as the image of its drawing. -/
theorem trace_mapLink (L : FramedLink (𝓡 3) R.Front) :
    R'.trace (h.mapLink L) = g '' R.trace L :=
  h.trace_image _

end IsEmbedding

end FurtherNotions.RelativeHandlebody.Region

end
