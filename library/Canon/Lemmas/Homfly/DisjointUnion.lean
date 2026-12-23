/-
The framed Homfly skein of a surface that consists of disjoint pieces.
-/
import Canon.Lemmas.BareCurves.SkeinProduct
import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Lemmas.Homfly.EmbeddingFactor
import Canon.Lemmas.Manifold.Orientation.EuclideanDet

/-!
# The skein of a disjoint union

If the open surfaces `F i` are pairwise disjoint, then the skein of their union is the tensor
product of their skeins: the classes of framed links over the pieces go to the class of their union.

## Main results

* `Homfly.ClosedSkein.multilinear_ext`: multilinear maps of skeins are determined by their values
  on classes of links.
* `Homfly.IsDisjointFamily.bijective_lift_pushMap`: the tensor product.
-/

noncomputable section

namespace Homfly

open BareCurves Set
open scoped ContDiff TensorProduct

variable {k : ℕ} {F : Fin k → Set ℂ} {G : Set ℂ} {R : Type*} [CommRing R] {x v : Rˣ} {z : R}
  {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The element that a multiple of the class of a link gives. -/
theorem ClosedSkein.proj_single (x v : Rˣ) (z : R) (L : ClosedLink G) (a : R) :
    proj G x v z (Finsupp.single (Quot.mk _ L) a) = a • mk x v z L := by
  rw [← Finsupp.smul_single_one, map_smul]
  rfl

/-- Multilinear maps of skeins that agree on the classes of framed links are equal. -/
theorem ClosedSkein.multilinear_ext {N : Type*} [AddCommGroup N] [Module R N]
    {m m' : MultilinearMap R (fun i : Fin k => ClosedSkein (F i) x v z) N}
    (h : ∀ D : ∀ i, ClosedLink (F i),
      m (fun i => mk x v z (D i)) = m' fun i => mk x v z (D i)) : m = m' := by
  classical
  ext P
  choose f hf using fun i => proj_surjective (F i) x v z (P i)
  have hP : P = fun i => ∑ a ∈ (f i).support, f i a • mk x v z a.out := by
    funext i
    rw [← hf i]
    conv_lhs => rw [← Finsupp.sum_single (f i), Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [← proj_single, Quot.out_eq]
  rw [hP, MultilinearMap.map_sum_finset, MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ, h]

/-- Linear maps of a skein that agree on the classes of framed links are equal. -/
theorem ClosedSkein.linear_ext {N : Type*} [AddCommGroup N] [Module R N]
    {l l' : ClosedSkein G x v z →ₗ[R] N} (h : ∀ L, l (mk x v z L) = l' (mk x v z L)) : l = l' := by
  ext a
  induction a using ClosedSkein.induction_mk with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r D => rw [map_smul, map_smul, h]

/-- Links with the same framed points have the same class. -/
theorem ClosedSkein.mk_eq_of_points_eq {L L' : ClosedLink G} (h : L.1.points = L'.1.points) :
    mk x v z L = mk x v z L' :=
  mk_congr (IsSurfaceTangle.mk_eq_of_points_eq L L' h)

/-- The surfaces are open and pairwise disjoint. -/
structure IsDisjointFamily (F : Fin k → Set ℂ) : Prop where
  /-- Each surface is open. -/
  isOpen (i : Fin k) : IsOpen (F i)
  /-- Distinct surfaces are disjoint. -/
  eq_of_mem {i j : Fin k} {w : ℂ} : w ∈ F i → w ∈ F j → i = j

namespace IsDisjointFamily

variable (h : IsDisjointFamily F)
include h

/-- The points over a piece. -/
theorem mem_thickening {i : Fin k} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ thickening (F i) ↔ shadow p ∈ F i := by
  rw [thickening, (h.isOpen i).interior_eq]
  rfl

/-- The points over the union. -/
theorem mem_thickening_iUnion {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ thickening (⋃ i, F i) ↔ ∃ i, p ∈ thickening (F i) := by
  rw [thickening, (isOpen_iUnion h.isOpen).interior_eq]
  simp only [h.mem_thickening]
  exact mem_iUnion

/-- The other pieces. -/
theorem others (i : Fin k) : IsOpen (⋃ j : {j // j ≠ i}, F j) ∧
    Disjoint (F i) (⋃ j : {j // j ≠ i}, F j) ∧ (⋃ i, F i) ⊆ F i ∪ ⋃ j : {j // j ≠ i}, F j := by
  refine ⟨isOpen_iUnion fun j => h.isOpen j, disjoint_left.2 fun w hw hw' => ?_,
    iUnion_subset fun j w hw => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hw'
    exact j.2 (h.eq_of_mem hj hw)
  · rcases eq_or_ne j i with rfl | hj
    · exact Or.inl hw
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, hw⟩)

/-- The inclusions of the thickened pieces form a family of embeddings. -/
theorem isEmbeddingFamily : IsEmbeddingFamily F (⋃ i, F i) fun _ => id where
  contDiffOn _ := contDiffOn_id
  preservesAt _ p _ := Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.2 (by
    simp [fderiv_id, ContinuousLinearMap.det])
  eq_imp i j p hp q hq e := by
    obtain rfl : p = q := e
    exact ⟨h.eq_of_mem (h.mem_thickening.1 hp) (h.mem_thickening.1 hq), rfl⟩
  mapsTo i _ hp := h.mem_thickening_iUnion.2 ⟨i, hp⟩

/-- The part of a framed link over one piece. -/
def part (L : ClosedLink (⋃ i, F i)) (i : Fin k) : ClosedLink (F i) :=
  (exists_over (h.isOpen i) (h.others i).1 (h.others i).2.1 (h.others i).2.2 L).choose

/-- The framed points of the part over a piece. -/
theorem points_part (L : ClosedLink (⋃ i, F i)) (i : Fin k) :
    (h.part L i).1.points = L.1.points ∩ {q | shadow q.1 ∈ F i} :=
  (exists_over (h.isOpen i) (h.others i).1 (h.others i).2.1 (h.others i).2.2 L).choose_spec

/-- A coordinate cube over the union lies over one piece. -/
theorem exists_isChartIn (hφ : IsChartIn (thickening (⋃ i, F i)) φ) :
    ∃ i, IsChartIn (thickening (F i)) φ := by
  have h0 := mem_image_of_mem φ Skein.zero_mem_standardBall
  obtain ⟨i, hi⟩ := mem_iUnion.1 (interior_subset (hφ.2 h0))
  exact ⟨i, (isChartIn_or (h.isOpen i) (h.others i).1 (h.others i).2.1 (h.others i).2.2
    hφ).resolve_right fun h' => disjoint_left.1 (h.others i).2.1 hi (interior_subset (h'.2 h0))⟩

/-- A combination of classes of links goes to the same combination of the tensor products of the
classes of their parts. -/
def splitFinsupp (x v : Rˣ) (z : R) :
    (Quot (FramedCurves.Isotopic (IsSurfaceTangle (⋃ i, F i) ∅ ∅)) →₀ R) →ₗ[R]
      ⨂[R] i, ClosedSkein (F i) x v z :=
  Finsupp.linearCombination R fun q => Quot.lift
    (fun L => PiTensorProduct.tprod R fun i => ClosedSkein.mk x v z (h.part L i))
    (fun L L' hL => congrArg _ (funext fun i => ClosedSkein.mk_congr (Quot.sound
      (isotopic_over (h.isOpen i) (h.others i).1 (h.others i).2.1 (h.others i).2.2 hL
        (h.points_part L i) (h.points_part L' i))))) q

/-- The value on the class of a link. -/
theorem splitFinsupp_single (L : ClosedLink (⋃ i, F i)) (a : R) :
    h.splitFinsupp x v z (Finsupp.single (Quot.mk _ L) a) =
      a • PiTensorProduct.tprod R fun i => ClosedSkein.mk x v z (h.part L i) :=
  Finsupp.linearCombination_single R a _

/-- Where a link agrees with another one off a coordinate cube over one piece, its parts are those
of the other link but for this piece. -/
theorem tprod_part {i : Fin k} (hφ : IsChartIn (thickening (F i)) φ)
    {L L' : ClosedLink (⋃ i, F i)} (hL : AgreeOff φ L.1 L'.1) :
    PiTensorProduct.tprod R (fun j => ClosedSkein.mk x v z (h.part L' j)) =
      (PiTensorProduct.tprod R).toLinearMap (fun j => ClosedSkein.mk x v z (h.part L j)) i
        (ClosedSkein.mk x v z (h.part L' i)) := by
  rw [MultilinearMap.toLinearMap_apply]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]
  · rw [Function.update_of_ne hj]
    exact (ClosedSkein.mk_eq_of_points_eq (points_eq_over
      (disjoint_left.2 fun w hw hw' => hj (h.eq_of_mem hw hw')) hφ (h.points_part L j)
      (h.points_part L' j) hL)).symm

/-- The relators go to zero. -/
theorem splitFinsupp_eq_zero
    {w : Quot (FramedCurves.Isotopic (IsSurfaceTangle (⋃ i, F i) ∅ ∅)) →₀ R}
    (hw : w ∈ skeinRelators (thickening (⋃ i, F i)) (IsSurfaceTangle (⋃ i, F i) ∅ ∅) x v z ∪
      circleRelators (⋃ i, F i) v z) : h.splitFinsupp x v z w = 0 := by
  have key : ∀ {i : Fin k} {r : Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅)) →₀ R},
      r ∈ skeinRelators (thickening (F i)) (IsSurfaceTangle (F i) ∅ ∅) x v z ∪
        circleRelators (F i) v z → ClosedSkein.proj (F i) x v z r = 0 := fun hr =>
    (ClosedSkein.proj_eq_proj_iff.2 (by rw [sub_zero]; exact Submodule.subset_span hr)).trans
      (map_zero _)
  rcases hw with (⟨φ, Tp, Tm, Tz, h1, h2, h3, h4, h5, h6, rfl⟩ | ⟨φ, T, T', h1, h2, h3, h4, rfl⟩)
    | ⟨φ, T, T', h1, h2, h3, h4, rfl⟩
  all_goals obtain ⟨i, hi⟩ := h.exists_isChartIn h1
  · have := key (Or.inl (Or.inl ⟨φ, h.part Tp i, h.part Tm i, h.part Tz i, hi,
      showsPicture_over hi (h.points_part Tp i) h2, showsPicture_over hi (h.points_part Tm i) h3,
      showsPicture_over hi (h.points_part Tz i) h4,
      agreeOff_over (h.points_part Tp i) (h.points_part Tm i) h5,
      agreeOff_over (h.points_part Tp i) (h.points_part Tz i) h6, rfl⟩))
    rw [map_sub, map_sub, splitFinsupp_single, splitFinsupp_single, splitFinsupp_single,
      h.tprod_part hi (L := Tp) (L' := Tp) rfl, h.tprod_part hi h5, h.tprod_part hi h6,
      ← map_smul, ← map_smul, ← map_smul, ← map_sub, ← map_sub, ← ClosedSkein.proj_single,
      ← ClosedSkein.proj_single, ← ClosedSkein.proj_single, ← map_sub, ← map_sub, this, map_zero]
  · have := key (Or.inl (Or.inr ⟨φ, h.part T i, h.part T' i, hi,
      showsPicture_over hi (h.points_part T i) h2, showsPicture_over hi (h.points_part T' i) h3,
      agreeOff_over (h.points_part T i) (h.points_part T' i) h4, rfl⟩))
    rw [map_sub, splitFinsupp_single, splitFinsupp_single,
      h.tprod_part hi (L := T) (L' := T) rfl, h.tprod_part hi h4, ← map_smul, ← map_smul,
      ← map_sub, ← ClosedSkein.proj_single, ← ClosedSkein.proj_single, ← map_sub, this, map_zero]
  · have := key (Or.inr ⟨φ, h.part T i, h.part T' i, hi,
      showsPicture_over hi (h.points_part T i) h2, showsPicture_over hi (h.points_part T' i) h3,
      agreeOff_over (h.points_part T i) (h.points_part T' i) h4, rfl⟩)
    rw [map_sub, splitFinsupp_single, splitFinsupp_single,
      h.tprod_part hi (L := T) (L' := T) rfl, h.tprod_part hi h4, ← map_smul, ← map_smul,
      ← map_sub, ← ClosedSkein.proj_single, ← ClosedSkein.proj_single, ← map_sub, this, map_zero]

/-- The class of a link goes to the tensor product of the classes of its parts. -/
def split (x v : Rˣ) (z : R) :
    ClosedSkein (⋃ i, F i) x v z →ₗ[R] ⨂[R] i, ClosedSkein (F i) x v z :=
  Submodule.liftQ _ (h.splitFinsupp x v z)
    (Submodule.span_le.2 fun _ hw => h.splitFinsupp_eq_zero hw)

/-- The value on the class of a link. -/
theorem split_mk (L : ClosedLink (⋃ i, F i)) : h.split x v z (ClosedSkein.mk x v z L) =
    PiTensorProduct.tprod R fun i => ClosedSkein.mk x v z (h.part L i) :=
  (h.splitFinsupp_single L 1).trans (one_smul R _)

/-- **The skein of a disjoint union is the tensor product of the skeins of the pieces.** -/
theorem bijective_lift_pushMap (x v : Rˣ) (z : R) : Function.Bijective
    (PiTensorProduct.lift (ClosedSkein.pushMap h.isEmbeddingFamily x v z)) := by
  have hp : ∀ D : ∀ i, ClosedLink (F i),
      (h.isEmbeddingFamily.push D).1.points = ⋃ i, (D i).1.points := fun D =>
    (h.isEmbeddingFamily.points_pushUnion fun i => (D i).2).trans (by simp)
  refine Function.bijective_iff_has_inverse.2 ⟨h.split x v z, DFunLike.congr_fun (f :=
    (h.split x v z).comp (PiTensorProduct.lift (ClosedSkein.pushMap h.isEmbeddingFamily x v z)))
    (g := LinearMap.id) ?_, DFunLike.congr_fun (f := (PiTensorProduct.lift (ClosedSkein.pushMap
      h.isEmbeddingFamily x v z)).comp (h.split x v z)) (g := LinearMap.id) ?_⟩
  · refine PiTensorProduct.ext (ClosedSkein.multilinear_ext fun D => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.lift.tprod, ClosedSkein.pushMap_mk, split_mk, LinearMap.id_apply]
    refine congrArg _ (funext fun i => ClosedSkein.mk_eq_of_points_eq ?_)
    rw [h.points_part, hp]
    ext q
    refine ⟨fun ⟨hq, hi⟩ => ?_, fun hq => ⟨mem_iUnion.2 ⟨i, hq⟩, shadow_mem hq⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    obtain rfl := h.eq_of_mem hi (shadow_mem hj)
    exact hj
  · refine ClosedSkein.linear_ext fun L => ?_
    rw [LinearMap.comp_apply, split_mk, PiTensorProduct.lift.tprod, ClosedSkein.pushMap_mk,
      LinearMap.id_apply]
    refine ClosedSkein.mk_eq_of_points_eq ?_
    simp only [hp, h.points_part, ← inter_iUnion, inter_eq_left]
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.1 (shadow_mem hq)
    exact mem_iUnion.2 ⟨i, hi⟩

end IsDisjointFamily

end Homfly
