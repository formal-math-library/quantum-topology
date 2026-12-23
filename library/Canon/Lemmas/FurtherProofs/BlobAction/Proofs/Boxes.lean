import Canon.Lemmas.FurtherProofs.BlobAction.PolytopeBlobs
import Canon.Lemmas.FurtherProofs.BlobAction.RegionSqueezes
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.FieldLevels
import Mathlib.Analysis.BoxIntegral.Box.Basic

/-!
# Boxes in blobs

Boxes in the cube are blobs in each blob `B`, by a chart of `B`.  The levels of the coordinates cut
them into smaller boxes.

## Main definitions

* `PLBlob.Polytope.ofBox I`: a box as a polytope.
* `FurtherProofs.BlobAction.slab I i h`: the part of a box between two levels of a coordinate.
* `FurtherProofs.BlobAction.IsBoxIn B I c`: the blob `c` is the box `I` in the blob `B`.

## Main results

* `FurtherProofs.BlobAction.isBoxIn_slab`: parts of boxes between levels are boxes.
-/

open Set PLTopology BoxIntegral
open scoped Manifold

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- A box as a polytope. -/
def Polytope.ofBox (I : Box (Fin k)) : Polytope k k where
  carrier := Icc I.lower I.upper
  isPolytope := by
    let p (i : Fin k) : (Fin k → ℝ) →ᵃ[ℝ] ℝ := AffineMap.proj i
    have h := isPolyhedron_biInter Finset.univ fun i _ =>
      (isPolyhedron_halfSpace (p i - .const ℝ _ (I.lower i))).inter
        (isPolyhedron_halfSpace (.const ℝ _ (I.upper i) - p i))
    refine IsPolyhedron.isPolytope ?_ isCompact_Icc
    convert h using 1
    ext x
    simp [p, Pi.le_def, forall_and]
  nonempty := ⟨I.lower, left_mem_Icc.2 fun i => (I.lower_lt_upper i).le⟩
  finrank_eq := by
    have h : (interior (Icc I.lower I.upper)).Nonempty := by
      rw [interior_Icc_pi]
      exact ⟨fun i => (I.lower i + I.upper i) / 2, fun i => by
        have := I.lower_lt_upper i
        constructor <;> linarith⟩
    rw [← direction_affineSpan, (convex_Icc _ _).interior_nonempty_iff_affineSpan_eq_top.1 h,
      AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]

namespace Blob

variable {X : Manifold (k + 1)} {T : Blob X} {P Q : Polytope (k + 1) (k + 1)}

/-- The part of a blob with values in a given set is unique. -/
theorem IsPreimage.eq {f : T.ball → ℝ} {I : Set ℝ} {E E' : Blob X} (h : T.IsPreimage f I E)
    (h' : T.IsPreimage f I E') : E = E' := by
  have key : ∀ {E E' : Blob X}, T.IsPreimage f I E → T.IsPreimage f I E' → E' ≤ E := by
    rintro E E' ⟨i, hi, -, hiE⟩ ⟨i', hi', -, hiE'⟩
    obtain ⟨e, rfl⟩ := hi.exists_homeo hi'
    exact ⟨e, isPart_homeo _, by rw [← hiE, ← hiE']; rfl⟩
  exact (key h' h).antisymm (key h h')

/-- A polytope in a polytope that is cut out by the values of a function. -/
theorem isPreimage_sub (T : Blob X) (hP : P.carrier ⊆ cube (k + 1)) (hQ : Q.carrier ⊆ cube (k + 1))
    {g : (Fin (k + 1) → ℝ) → ℝ} {I : Set ℝ} (h : P.carrier = Q.carrier ∩ g ⁻¹' I) :
    (T.sub hQ).IsPreimage (fun y => g (T.subHomeo hQ y).1) I (T.sub hP) := by
  have hPQ : P.carrier ⊆ Q.carrier := h ▸ inter_subset_left
  have hp := (isPart_homeo (T.subHomeo hQ).symm).comp
    ((Polytope.isPart_incl hPQ).comp (isPart_homeo (T.subHomeo hP)))
  refine ⟨_, ⟨hp.isPL, ?_, ?_⟩, hp, funext fun x => ?_⟩
  · exact (EquivLike.injective _).comp ((inclusion_injective hPQ).comp (EquivLike.injective _))
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [mem_preimage, Function.comp_apply, PLHomeo.apply_symm_apply]
      exact (h.subset (T.subHomeo hP x).2).2
    · intro hy
      refine ⟨(T.subHomeo hP).symm ⟨_, h.superset ⟨(T.subHomeo hQ y).2, hy⟩⟩, ?_⟩
      simp only [Function.comp_apply, PLHomeo.apply_symm_apply]
      exact (T.subHomeo hQ).symm_apply_apply y
  · rw [Function.comp_apply, ← T.map_ofChart hQ, Function.comp_apply, PLHomeo.apply_symm_apply,
      ← T.map_ofChart hP]
    rfl

/-- The points of a polytope in a larger one. -/
theorem exists_map_sub_eq (T : Blob X) (hP : P.carrier ⊆ cube (k + 1))
    (hQ : Q.carrier ⊆ cube (k + 1)) (hPQ : P.carrier ⊆ Q.carrier) (y : (T.sub hP).ball) :
    ∃ y' : (T.sub hQ).ball, (T.sub hQ).map y' = (T.sub hP).map y ∧
      (T.subHomeo hQ y').1 = (T.subHomeo hP y).1 := by
  have h := (T.subHomeo hQ).apply_symm_apply ⟨_, hPQ (T.subHomeo hP y).2⟩
  refine ⟨(T.subHomeo hQ).symm ⟨_, hPQ (T.subHomeo hP y).2⟩, ?_, congrArg Subtype.val h⟩
  rw [← T.map_ofChart hQ, h, ← T.map_ofChart hP]
  rfl

theorem isPLMap_coord (T : Blob X) (h : P.carrier ⊆ cube (k + 1)) (i : Fin (k + 1)) :
    PL.IsPLMap 𝓘(ℝ, ℝ) fun y => (T.subHomeo h y).1 i := by
  have hp : PL.IsPLMap 𝓘(ℝ, ℝ) fun x : P.carrier => x.1 i :=
    isPL_of_affine (Q := (univ : Set ℝ)) (f := fun x : P.carrier => ⟨x.1 i, mem_univ _⟩)
      (((continuous_apply i).comp continuous_subtype_val).subtype_mk _) (AffineMap.proj i)
      fun x => rfl
  exact isPLMap_comp hp (isPart_homeo (T.subHomeo h)).isPL

end Blob

end PLBlob

namespace FurtherProofs.BlobAction

open PLBlob

section Slab

variable {ι : Type*} [DecidableEq ι] (I : Box ι) (i : ι) {l u : ℝ} (h : l < u)

/-- The part of a box where a coordinate lies in an interval. -/
def slab : Box ι where
  lower := Function.update I.lower i l
  upper := Function.update I.upper i u
  lower_lt_upper j := by
    by_cases hj : j = i
    · subst hj
      simp [h]
    · simp [hj]

theorem Icc_slab (hl : I.lower i ≤ l) (hu : u ≤ I.upper i) :
    Icc (slab I i h).lower (slab I i h).upper = Icc I.lower I.upper ∩ {x | x i ∈ Icc l u} := by
  ext x
  simp only [slab, mem_Icc, update_le_iff, le_update_iff, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨fun j => ?_, fun j => ?_⟩, h1, h3⟩ <;> by_cases hj : j = i
    exacts [hj ▸ hl.trans h1, h2 j hj, hj ▸ h3.trans hu, h4 j hj]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h3, fun j _ => h1 j⟩, h4, fun j _ => h2 j⟩

theorem sum_slab [Fintype ι] : ∑ j, ((slab I i h).upper j - (slab I i h).lower j) =
    ∑ j, (I.upper j - I.lower j) - (I.upper i - I.lower i) + (u - l) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _
    (fun j => I.upper j - I.lower j) (Finset.mem_univ i), Finset.sum_congr rfl
    fun j hj => show _ = I.upper j - I.lower j by simp [slab, Finset.ne_of_mem_erase hj]]
  simp [slab]
  ring

end Slab

variable {k : ℕ} {X : Manifold (k + 1)} (B : Blob X) {I : Box (Fin (k + 1))}

/-- The blob `c` is the box `I` in the chart of the blob `B`. -/
def IsBoxIn (B : Blob X) (I : Box (Fin (k + 1))) (c : Blob X) : Prop :=
  ∃ h : (Polytope.ofBox I).carrier ⊆ cube (k + 1), c = B.sub h

variable (h : (Polytope.ofBox I).carrier ⊆ cube (k + 1)) {i : Fin (k + 1)} {l u : ℝ}

/-- The values of the coordinates of a box. -/
theorem mem_range_coord (hl : I.lower i ≤ l) (hu : l ≤ I.upper i) :
    l ∈ range fun y => (B.subHomeo h y).1 i := by
  have hx : Function.update I.lower i l ∈ (Polytope.ofBox I).carrier :=
    ⟨le_update_iff.2 ⟨hl, fun _ _ => le_rfl⟩,
      update_le_iff.2 ⟨hu, fun j _ => (I.lower_lt_upper j).le⟩⟩
  refine ⟨(B.subHomeo h).symm ⟨_, hx⟩, ?_⟩
  simp only [PLHomeo.apply_symm_apply]
  exact Function.update_self i l I.lower

variable (hlu : l < u) (hl : I.lower i ≤ l) (hu : u ≤ I.upper i)
include hl hu

theorem slab_subset : (Polytope.ofBox (slab I i hlu)).carrier ⊆ (Polytope.ofBox I).carrier :=
  (Icc_slab I i hlu hl hu).subset.trans inter_subset_left

variable {J : Set ℝ} (hJ : ∀ x, I.lower i ≤ x → x ≤ I.upper i → (x ∈ J ↔ x ∈ Icc l u))
include hJ

theorem isPreimage_slab : (B.sub h).IsPreimage (fun y => (B.subHomeo h y).1 i) J
    (B.sub ((slab_subset hlu hl hu).trans h)) := by
  refine B.isPreimage_sub (g := fun x => x i) _ h ((Icc_slab I i hlu hl hu).trans ?_)
  ext x
  exact and_congr_right fun hx => (hJ (x i) (hx.1 i) (hx.2 i)).symm

/-- Parts of boxes between levels of a coordinate are boxes. -/
theorem isBoxIn_slab {c : Blob X} (hc : (B.sub h).IsPreimage (fun y => (B.subHomeo h y).1 i) J c) :
    IsBoxIn B (slab I i hlu) c :=
  ⟨(slab_subset hlu hl hu).trans h, hc.eq (isPreimage_slab B h hlu hl hu hJ)⟩

end FurtherProofs.BlobAction
