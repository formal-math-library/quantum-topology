/-
Data for the number of solutions on disjoint unions of halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfData
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumSlicing

/-!
# Data on disjoint unions of halves

Finitely many halves with perturbations and insertions are one half with a perturbation and
insertions.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsSum.later`: later starts of the necks.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.isCountData`: the data on the disjoint union.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The components of open and closed parts.** -/
theorem connectedComponent_eq_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : X → Y} (hj : Topology.IsOpenEmbedding j) (hj' : IsClosed (range j)) (x : X) :
    connectedComponent (j x) = j '' connectedComponent x := by
  refine Subset.antisymm ?_ (hj.continuous.image_connectedComponent_subset x)
  have h1 : connectedComponent (j x) ⊆ range j :=
    (show IsClopen (range j) from ⟨hj', hj.isOpen_range⟩).connectedComponent_subset ⟨x, rfl⟩
  rw [← inter_eq_left.2 h1, ← image_preimage_eq_inter_range]
  exact image_mono ((isPreconnected_connectedComponent.preimage_of_isOpenMap hj.injective
    hj.isOpenMap h1).subset_connectedComponent mem_connectedComponent)

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {α : Type} {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {L : TwistedHalf f A c} {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, K a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece}

namespace TwistedHalf.IsSum

variable (h : L.IsSum M φ j)

include h

/-- The position of the frame on the slices. -/
theorem turn_eq (a : α) (y : K a) : A (φ a y) = B a y := by
  have hφ := (h.isFrameEmbedding a).isLocalDiffeomorph.mdifferentiable (by simp) y
  have hj := h.isEmbedding a
  have h0 : (0 : ℝ) < 1 := one_pos
  have h1 : L.neck ∘ Prod.map id (φ a) =ᶠ[𝓝 ((1 : ℝ), y)] j a ∘ (M a).neck := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (0 : ℝ) < ((1 : ℝ), y).1 from h0)] with p hp using h.neck_eq a p.1 p.2 hp
  ext i l
  have h2 := mfderiv_comp_apply ((1 : ℝ), y) (f := Prod.map id (φ a)) (g := L.neck)
    ((L.isProductEnd.isProductPart.contMDiffAt (p := ((1 : ℝ), φ a y)) h0).mdifferentiableAt
      (by simp)) (mdifferentiableAt_id.prodMap hφ) (InstantonFloer.cylinderFrame (e a) i (1, y))
  have h3 := mfderiv_comp_apply ((1 : ℝ), y) (g := j a) (hj.contMDiff.mdifferentiableAt (by simp))
    (((M a).isProductEnd.isProductPart.contMDiffAt (p := ((1 : ℝ), y)) h0).mdifferentiableAt
      (by simp)) (InstantonFloer.cylinderFrame (e a) i (1, y))
  rw [mfderiv_prodMap_cylinderFrame (hasDerivAt_id _) hφ fun i => (h.isFrameEmbedding a).mfderiv_eq
    i y] at h2
  rw [(M a).isProductEnd.mfderiv_eq _ i h0, map_sum] at h3
  have h4 := (L.isProductEnd.mfderiv_eq (1, φ a y) i h0).symm.trans (h2.symm.trans
    ((DFunLike.congr_fun (h1.mfderiv_eq (I := 𝓘(ℝ, ℝ).prod J) (I' := 𝓡 4)) _).trans h3))
  simp only [map_smul, hj.mfderiv_frame] at h4
  rw [← h.neck_eq a 1 y h0] at h4
  have h5 := Fintype.linearIndependent_iff.1 (L.toPiece.isLocalFrameOn.linearIndependent
    (mem_univ (L.neck (1, φ a y)))) (fun l => A (φ a y) i l - B a y i l) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h4) l
  exact sub_eq_zero.1 h5

/-- **Disjoint unions of halves** with later starts of the necks. -/
theorem later [Nonempty N] [∀ a, Nonempty (K a)] (r : ℝ≥0) :
    (L.later r).IsSum (fun a => (M a).later r) φ j where
  isFrameEmbedding := h.isFrameEmbedding
  isEmbedding := h.isEmbedding
  bijective := h.bijective
  time_eq := h.time_eq
  neckTime_eq a x := congrArg (fun t => lateTime (t - r)) (h.neckTime_eq a x)
  complexField_eq := h.complexField_eq
  neck_eq a t y ht := by
    rw [later_neck, later_neck, h.neck_eq a _ y (by positivity)]

/-- Forms on the slices. -/
theorem sliceForm_eq (D : Fin 4 → L.toPiece → ℍ[ℝ]) {t : ℝ} (ht : 0 < t) (a : α) :
    (fun i y => sliceForm A L.neck D t i (φ a y)) =
      sliceForm (B a) (M a).neck (fun i x => D i (j a x)) t := by
  funext i y
  simp only [sliceForm, productForm, h.turn_eq, h.neck_eq a t y ht]

variable [Fintype α] [∀ a, MeasurableSpace (M a).toPiece] [∀ a, BorelSpace (M a).toPiece]
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).toPiece.frame pairTwist}

/-- **Free parts** of disjoint unions. -/
theorem isFreeHalf (hP : P.IsSum Q j) {V : ∀ a, Set (K a)} {W : ∀ a, Set (M a).toPiece}
    (hW : ∀ a, (M a).IsFreeHalf (V a) (Q a) (W a)) :
    L.IsFreeHalf (⋃ a, φ a '' V a) P (⋃ a, j a '' W a) where
  isOpen := isOpen_iUnion fun a => (h.isEmbedding a).isOpenEmbedding.isOpenMap _ (hW a).isOpen
  smul_mem g z hz := by
    obtain ⟨a, x, hx, rfl⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨a, g • x, (hW a).smul_mem g hx, (h.isEmbedding a).map_smul g x⟩
  isPreconnected z := by
    obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma h.bijective z
    rw [connectedComponent_eq_image (h.isEmbedding a).isOpenEmbedding
      (Piece.isClosedEmbedding_sigma h.isEmbedding h.bijective a).isClosed_range]
    convert ((hW a).isPreconnected x).image (j a)
      (h.isEmbedding a).contMDiff.continuous.continuousOn using 1
    ext z
    constructor
    · rintro ⟨hz, y, hy, rfl⟩
      exact ⟨y, ⟨(mem_iUnion_image_iff h.bijective.1).1 hz, hy⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨mem_iUnion.2 ⟨a, y, hy, rfl⟩, y, hy', rfl⟩
  neck_mem_iff {t z} ht := by
    obtain ⟨⟨a, y⟩, rfl⟩ := h.bijective_slices.2 z
    dsimp only
    rw [h.neck_eq a t y ht, mem_iUnion_image_iff h.bijective.1,
      mem_iUnion_image_iff h.bijective_slices.1]
    exact (hW a).neck_mem_iff ht
  disjoint := disjoint_left.2 fun z hz hz' => by
    obtain ⟨a, x, hx, rfl⟩ := mem_iUnion.1 hz
    rw [hP.support_eq, mem_iUnion_image_iff h.bijective.1] at hz'
    exact disjoint_left.1 (hW a).disjoint hx hz'
  exists_subset := by
    choose T hT using fun a => (hW a).exists_subset
    obtain ⟨r, hr⟩ := (finite_range T).bddAbove
    refine ⟨r, fun z hz => ?_⟩
    obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma h.bijective z
    exact mem_iUnion.2 ⟨a, x, hT a ((hr ⟨a, rfl⟩).trans_lt (hz.trans_eq (h.time_eq a x))), rfl⟩

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [∀ a, IsManifold J ∞ (K a)] [∀ a, MeasurableSpace (K a)]
  [∀ a, BorelSpace (K a)]
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : ∀ a, IsLocalFrameOn J E' ∞ (e a) univ}
  {S : SliceTerm hf pairTwist} {R : ∀ a, SliceTerm (he a) pairTwist}
  (hS : ∀ a D i y, S.toFun D i (φ a y) = (R a).toFun (fun i y => D i (φ a y)) i y)
  (hS' : ∀ a D d i y, S.deriv D d i (φ a y) =
    (R a).deriv (fun i y => D i (φ a y)) (fun i y => d i (φ a y)) i y)

include hS hS'

/-- **Terms of the slices** on the parts are terms of the slices on the disjoint union. -/
theorem isEndTerm (hP : P.IsSum Q j) {ρ : ℝ → ℝ}
    (hQ : ∀ a, (Q a).IsEndTerm (R a) (M a).neckTime (B a) (M a).neck ρ) :
    P.IsEndTerm S L.neckTime A L.neck ρ := by
  have hN : ∀ z, ∃ a y, φ a y = z := fun z => by
    obtain ⟨⟨a, y⟩, hy⟩ := h.bijective_slices.2 z
    exact ⟨a, y, hy⟩
  refine ⟨hP.isLocalOver h.bijective fun a => ?_, fun {D t} i z hD ht => ?_,
    fun {D d t} i z hD hd ht => ?_⟩
  · simp only [h.neckTime_eq]
    exact (hQ a).isLocalOver
  · obtain ⟨a, y, rfl⟩ := hN z
    rw [hS, h.sliceForm_eq D ht, ← (hQ a).toFun_eq i y ((h.isEmbedding a).isConnection_comp hD) ht]
    simp only [h.turn_eq, h.neck_eq a t y ht, hP.toFun_eq]
  · obtain ⟨a, y, rfl⟩ := hN z
    rw [hS', h.sliceForm_eq D ht, h.sliceForm_eq d ht, ← (hQ a).deriv_eq i y
      ((h.isEmbedding a).isConnection_comp hD) ((h.isEmbedding a).isConnection_comp hd) ht]
    simp only [h.turn_eq, h.neck_eq a t y ht, hP.deriv_eq]

/-- **Data on a disjoint union of halves**, if the insertions are those of the parts. -/
theorem isCountData (hP : P.IsSum Q j) {V : ∀ a, Set (K a)} {l : ∀ a, List (Place (M a).toPiece)}
    {l' : List (Place L.toPiece)} {i : (Σ a, Fin (l a).length) ≃ Fin l'.length}
    (hl : ∀ a n, ((l a).get n).IsImage (j a) (l'.get (i ⟨a, n⟩))) {ϑ : Type}
    {C : ∀ a, Insertions (M a).toPiece.frame (Fin 2 → ℤˣ) (Fin (l a).length) ϑ ℂ}
    {C' : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l'.length) ϑ ℂ}
    (hQ : ∀ a, (M a).IsCountData (R a) (V a) (l a) (Q a) (C a)) (hC : C'.IsSum C i j)
    (hC' : C'.IsAdmissible P) : L.IsCountData S (⋃ a, φ a '' V a) l' P C' where
  isEndTerm := h.isEndTerm hS hS' hP fun a => (hQ a).isEndTerm
  exists_hasDomain := by
    choose r hr using fun a => (hQ a).exists_hasDomain
    obtain ⟨s, hs⟩ := (finite_range r).bddAbove
    refine ⟨s, hP.hasDomain h.bijective fun a u v huv => hr a u v fun x hx => huv ?_⟩
    exact (h.time_eq a x).trans_le (le_trans (α := ℝ) hx (hs ⟨a, rfl⟩))
  exists_isSlicedBy := h.exists_isSlicedBy hP fun a => (hQ a).exists_isSlicedBy
  isAdmissible := hC'
  isAt := hC.isAt h.isEmbedding h.bijective hl (fun a => (hQ a).isAt)
    fun a => (hQ a).isAdmissible.domain_subset
  runsIn := hC.runsIn fun a => (hQ a).runsIn
  exists_region_subset := by
    choose r hr using fun a => (hQ a).exists_region_subset
    obtain ⟨s, hs⟩ := (finite_range r).bddAbove
    refine ⟨s, fun n => ?_⟩
    obtain ⟨⟨a, n⟩, rfl⟩ := i.surjective n
    rw [(hC.isImage a).region_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact (h.neckTime_eq a x).trans_le (le_trans (α := ℝ) (hr a n hx) (hs ⟨a, rfl⟩))
  exists_isFreePart := by
    choose W hW hW' using fun a => (hQ a).exists_isFreePart
    refine ⟨_, h.isFreeHalf hP hW, fun n => ?_⟩
    obtain ⟨⟨a, n⟩, rfl⟩ := i.surjective n
    rw [(hC.isImage a).domain_eq]
    exact (image_mono (hW' a n)).trans (subset_iUnion (fun a => j a '' W a) a)

end TwistedHalf.IsSum

end FurtherProofs.PropertyP
