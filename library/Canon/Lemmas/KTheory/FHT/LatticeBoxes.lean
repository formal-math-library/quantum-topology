/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback
import Canon.Lemmas.KTheory.Sections.Pieces
import Mathlib.Topology.LocallyClosed

/-!
# Boxes in a real coordinate space and their groups

For a twisting on a coordinate space with trivial action, if every box with one half-closed ray
and otherwise points or open intervals has no groups, then an open interval in a coordinate may
be widened to the line, and the boundary from a point of a coordinate line is bijective.  The two
boundaries from the sides of a point differ by a sign, so the boundary from the two ends of a
segment is the difference of those of the ends.

## Main definitions

* `KTheory.coordBox`: the boxes.
* `KTheory.CompactOperatorBundle.upperBoundary`: the shift of degree from a coordinate point.

## Main results

* `KTheory.CompactOperatorBundle.bijective_upperBoundary`: the shift is bijective.
* `KTheory.CompactOperatorBundle.bijective_boxPush_update_Ioo`: widening an interval.
* `KTheory.CompactOperatorBundle.boxPush_boundary_segment`: the boundary of a segment.
* `KTheory.CompactOperatorBundle.upperBoundary_translateK`: naturality for translations.
-/

open Topology Function Set

noncomputable section

namespace KTheory

variable {G ι : Type*} [Group G]

/-- A product of subsets of the line, in the coordinate space with trivial action. -/
def coordBox (s : ι → Set ℝ) : SubMulAction G (WithTrivialAction G (ι → ℝ)) where
  carrier := {x | ∀ i, x.out i ∈ s i}
  smul_mem' _ _ hx := hx

theorem mem_coordBox {s : ι → Set ℝ} {x : WithTrivialAction G (ι → ℝ)} :
    x ∈ coordBox (G := G) s ↔ ∀ i, x.out i ∈ s i :=
  Iff.rfl

/-- A coordinate of a cell: a point or an open interval, possibly unbounded. -/
def IsCellCoord (A : Set ℝ) : Prop :=
  (∃ a, A = {a}) ∨ (IsOpen A ∧ A.OrdConnected)

theorem coordBox_mono {s s' : ι → Set ℝ} (h : ∀ i, s i ⊆ s' i) :
    (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ))) ⊆ coordBox (G := G) s' :=
  fun _ hx i => h i (hx i)

omit [Group G] in
theorem continuous_coord (i : ι) : Continuous fun x : WithTrivialAction G (ι → ℝ) => x.out i :=
  continuous_apply i

variable [Finite ι]

omit [Group G] in
theorem locallyCompactSpace_coords : LocallyCompactSpace (WithTrivialAction G (ι → ℝ)) :=
  inferInstanceAs (LocallyCompactSpace (ι → ℝ))

/-- Boxes with locally closed sides are locally compact. -/
theorem locallyCompactSpace_coordBox {s : ι → Set ℝ} (h : ∀ i, IsLocallyClosed (s i)) :
    LocallyCompactSpace (coordBox (G := G) s) := by
  have := locallyCompactSpace_coords (G := G) (ι := ι)
  choose U Z hU hZ hs using h
  refine IsLocallyClosed.locallyCompactSpace
    ⟨⋂ i, (fun x : WithTrivialAction G (ι → ℝ) => x.out i) ⁻¹' U i,
      ⋂ i, (fun x : WithTrivialAction G (ι → ℝ) => x.out i) ⁻¹' Z i,
      isOpen_iInter_of_finite fun i => (hU i).preimage (continuous_coord i),
      isClosed_iInter fun i => (hZ i).preimage (continuous_coord i), Set.ext fun x => ?_⟩
  simp only [SetLike.mem_coe, mem_coordBox, hs, mem_inter_iff, mem_iInter, mem_preimage]
  exact forall_and

theorem IsCellCoord.isLocallyClosed {A : Set ℝ} (h : IsCellCoord A) : IsLocallyClosed A := by
  rcases h with ⟨a, rfl⟩ | ⟨ho, -⟩
  exacts [isClosed_singleton.isLocallyClosed, ho.isLocallyClosed]

/-- A box whose sides are relatively open in those of a larger one is open in it. -/
theorem isOpenEmbedding_coordBox {s s' : ι → Set ℝ} (h : ∀ i, s i ⊆ s' i)
    (ho : ∀ i, ∃ U, IsOpen U ∧ s i = s' i ∩ U) :
    IsOpenEmbedding (Set.inclusion (coordBox_mono (G := G) h)) := by
  choose U hU hs using ho
  refine IsOpenEmbedding.inclusion (coordBox_mono h) ?_
  rw [show (Subtype.val ⁻¹' (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ))) :
      Set (coordBox (G := G) s' : Set (WithTrivialAction G (ι → ℝ)))) = Subtype.val ⁻¹'
        ⋂ i, (fun x : WithTrivialAction G (ι → ℝ) => x.out i) ⁻¹' U i from Set.ext fun x => by
    simp only [mem_preimage, mem_iInter, SetLike.mem_coe, mem_coordBox, hs, mem_inter_iff]
    exact ⟨fun hx i => (hx i).2, fun hx i => ⟨x.2 i, hx i⟩⟩]
  exact (isOpen_iInter_of_finite fun i => (hU i).preimage (continuous_coord i)).preimage
    continuous_subtype_val

/-- If a class dies on the whole and splits, the images of its two summands are opposite. -/
theorem eq_neg_of_split_boundary {A B W M : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup W] [AddCommGroup M] {p : A →+ W} {p' : B →+ W} {q : W →+ A} {q' : W →+ B}
    {π : W →+ M} {pA : A →+ M} {pB : B →+ M} (hsplit : ∀ z, p (q z) + p' (q' z) = z)
    (hA : ∀ u, π (p u) = pA u) (hB : ∀ w, π (p' w) = pB w) (y : W) (hy : π y = 0) {u : A}
    {w : B} (hu : q y = u) (hw : q' y = w) : pA u = -pB w := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← hA, ← hB, ← map_add, ← hu, ← hw, hsplit, hy]

/-- A homomorphism on a split group is determined on the summands. -/
theorem apply_eq_sub_of_split {A B W M : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup W] [AddCommGroup M] {p : A →+ W} {p' : B →+ W} {q : W →+ A} {q' : W →+ B}
    {f : W →+ M} {fA : A →+ M} {fB : B →+ M} (hsplit : ∀ z, p (q z) + p' (q' z) = z)
    (hA : ∀ u, f (p u) = fA u) (hB : ∀ v, f (p' v) = -fB v) (w : W) :
    f w = fA (q w) - fB (q' w) := by
  conv_lhs => rw [← hsplit w]
  rw [map_add, hA, hB, sub_eq_add_neg]

variable [DecidableEq ι]

omit [Finite ι] in
theorem update_subset_update {s : ι → Set ℝ} {k : ι} {A B : Set ℝ} (h : A ⊆ B) (i : ι) :
    update s k A i ⊆ update s k B i := by
  rcases eq_or_ne i k with rfl | hi
  · simpa using h
  · simp [hi]

omit [Finite ι] in
theorem exists_isOpen_update {s : ι → Set ℝ} {k : ι} {A B : Set ℝ}
    (h : ∃ U, IsOpen U ∧ A = B ∩ U) (i : ι) :
    ∃ U, IsOpen U ∧ update s k A i = update s k B i ∩ U := by
  rcases eq_or_ne i k with rfl | hi
  · simpa using h
  · exact ⟨univ, isOpen_univ, by simp [hi]⟩

/-- A side cut into a relatively open part and the rest cuts the box. -/
theorem coordBox_isCut (s : ι → Set ℝ) (k : ι) {A B C : Set ℝ} (hB : B = A ∪ C)
    (hd : Disjoint A C) (hA : ∃ U, IsOpen U ∧ A = B ∩ U) :
    CompactOperatorBundle.IsCut (coordBox (G := G) (update s k A))
      (coordBox (update s k B)) (coordBox (update s k C)) := by
  subst hB
  have hCsub := coordBox_mono (G := G) (update_subset_update (s := s) (k := k)
    (subset_union_right (s := A) (t := C)))
  have hmem : ∀ {D : Set ℝ} {x : WithTrivialAction G (ι → ℝ)},
      x ∈ coordBox (G := G) (update s k D) → x.out k ∈ D := fun {D x} hx => by simpa using hx k
  refine ⟨coordBox_mono (update_subset_update subset_union_left), hCsub, fun x hx => ?_, ?_,
    isOpenEmbedding_coordBox (update_subset_update subset_union_left) (exists_isOpen_update hA),
    ⟨IsEmbedding.inclusion hCsub, ?_⟩⟩
  · refine (hmem hx).imp (fun hk i => ?_) fun hk i => ?_
    all_goals rcases eq_or_ne i k with rfl | hi
    exacts [by simpa using hk, by simpa [hi] using hx i, by simpa using hk,
      by simpa [hi] using hx i]
  · exact Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 hd (hmem hx) (hmem hx')
  · obtain ⟨U, hU, hAU⟩ := hA
    rw [Set.range_inclusion hCsub, show {x : (coordBox (G := G) (update s k (A ∪ C)) :
        Set (WithTrivialAction G (ι → ℝ))) | (x : WithTrivialAction G (ι → ℝ)) ∈
          (coordBox (G := G) (update s k C) : Set (WithTrivialAction G (ι → ℝ)))} =
        Subtype.val ⁻¹' ((fun x : WithTrivialAction G (ι → ℝ) => x.out k) ⁻¹' U)ᶜ from
      Set.ext fun x => ⟨fun hx hU' => Set.disjoint_left.1 hd
          (hAU.symm.subset ⟨hmem x.2, hU'⟩) (hmem hx),
        fun hx i => by
          rcases eq_or_ne i k with rfl | hi
          · rw [update_self]
            exact (hmem x.2).resolve_left fun h => hx (hAU.subset h).2
          · simpa [hi] using x.2 i⟩]
    exact ((hU.preimage (continuous_coord k)).isClosed_compl).preimage continuous_subtype_val

namespace CompactOperatorBundle


variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {H Q : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q)

omit [Finite ι] in
/-- The boxes with one half-closed ray and otherwise points or open intervals have no groups. -/
def HalfBoxesVanish : Prop :=
  ∀ (s : ι → Set ℝ) (k : ι) (a : ℝ), (∀ i, i ≠ k → IsCellCoord (s i)) →
    ∀ A, (A = Ici a ∨ A = Iic a) → ∀ (j : ℕ) (x : σ.PartK (coordBox (update s k A)) j), x = 0

omit [DecidableEq ι] in
/-- Extension by zero from a box to a larger one in which it is open. -/
def boxPush {s s' : ι → Set ℝ} (h : ∀ i, s i ⊆ s' i) (ho : ∀ i, ∃ U, IsOpen U ∧ s i = s' i ∩ U)
    (j : ℕ) : σ.PartK (coordBox s) j →+ σ.PartK (coordBox s') j :=
  σ.isBundleMap_id.pushK (coordBox_mono h) (isOpenEmbedding_coordBox h ho) j

omit [DecidableEq ι] in
theorem boxPush_eq {s s' : ι → Set ℝ} (h : ∀ i, s i ⊆ s' i)
    (ho : ∀ i, ∃ U, IsOpen U ∧ s i = s' i ∩ U) (j : ℕ) :
    σ.boxPush h ho j =
      σ.isBundleMap_id.pushK (coordBox_mono h) (isOpenEmbedding_coordBox h ho) j :=
  rfl

omit [DecidableEq ι] in
theorem boxPush_boxPush {s s' s'' : ι → Set ℝ} (h : ∀ i, s i ⊆ s' i)
    (ho : ∀ i, ∃ U, IsOpen U ∧ s i = s' i ∩ U) (h' : ∀ i, s' i ⊆ s'' i)
    (ho' : ∀ i, ∃ U, IsOpen U ∧ s' i = s'' i ∩ U) (h'' : ∀ i, s i ⊆ s'' i)
    (ho'' : ∀ i, ∃ U, IsOpen U ∧ s i = s'' i ∩ U) (j : ℕ) (x : σ.PartK (coordBox s) j) :
    σ.boxPush h' ho' j (σ.boxPush h ho j x) = σ.boxPush h'' ho'' j x :=
  IsBundleMap.pushK_pushK _ _ _ _ _ _ (isOpenEmbedding_coordBox h'' ho'') j x

omit [DecidableEq ι] in
/-- The groups of equal boxes. -/
def boxCast {s s' : ι → Set ℝ} (h : s = s') (j : ℕ) :
    σ.PartK (coordBox s) j →+ σ.PartK (coordBox s') j :=
  σ.boxPush (fun i => (congrFun h i).subset)
    (fun i => ⟨univ, isOpen_univ, by rw [congrFun h i, inter_univ]⟩) j

omit [DecidableEq ι] in
theorem bijective_boxCast {s s' : ι → Set ℝ} (h : s = s') (j : ℕ) :
    Bijective (σ.boxCast h j) :=
  σ.isBundleMap_id.bijective_pushK
    (coordBox_mono fun i => (congrFun h i).subset)
    (isOpenEmbedding_coordBox (fun i => (congrFun h i).subset)
      fun i => ⟨univ, isOpen_univ, by rw [congrFun h i, inter_univ]⟩)
    (fun y => ⟨⟨y.1, h ▸ y.2⟩, rfl⟩) j

variable (s : ι → Set ℝ) (k : ι)

/-- Widening the open part of a side over a part with no groups is bijective. -/
theorem bijective_boxPush_of_isZero {A B C : Set ℝ} (hB : B = A ∪ C) (hd : Disjoint A C)
    (hA : ∃ U, IsOpen U ∧ A = B ∩ U) (hlc : LocallyCompactSpace (coordBox (G := G) (update s k B)))
    (h0 : ∀ j (x : σ.PartK (coordBox (update s k C)) j), x = 0) (hsub : A ⊆ B) (j : ℕ) :
    Bijective (σ.boxPush (update_subset_update (s := s) (k := k) hsub)
      (exists_isOpen_update hA) j) := by
  have hc := coordBox_isCut (G := G) s k hB hd hA
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
    fun y => (hc.exact_push_pull (τ := σ) j y).1 (h0 j _)⟩
  obtain ⟨y, rfl⟩ := (hc.exact_boundary_push (τ := σ) j x).1 hx
  rw [h0 (j + 1) y, map_zero]

variable {s k} (hs : ∀ i, i ≠ k → IsCellCoord (s i))

include hs in
omit [Finite ι] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem isLocallyClosed_update {B : Set ℝ} (hB : IsLocallyClosed B) (i : ι) :
    IsLocallyClosed (update s k B i) := by
  rcases eq_or_ne i k with rfl | hi
  · simpa using hB
  · simpa [hi] using (hs i hi).isLocallyClosed

include hs

/-- **An open interval in a coordinate may be widened to the line.** -/
theorem bijective_boxPush_update_Ioo (hσ : σ.HalfBoxesVanish) {a b : ℝ} (hab : a < b) (j : ℕ) :
    Bijective (σ.boxPush (update_subset_update (s := s) (k := k) (subset_univ (Ioo a b)))
      (exists_isOpen_update ⟨Ioo a b, isOpen_Ioo, by simp⟩) j) := by
  have h₁ : Bijective (σ.boxPush (update_subset_update (s := s) (k := k) Ioo_subset_Ioi_self)
      (exists_isOpen_update ⟨Iio b, isOpen_Iio, (Ioi_inter_Iio (a := a) (b := b)).symm⟩) j) :=
    σ.bijective_boxPush_of_isZero s k (C := Ici b)
      (Ioo_union_Ici_eq_Ioi hab).symm (Set.disjoint_left.2 fun x hx hx' => not_le.2 hx.2 hx')
      ⟨Iio b, isOpen_Iio, (Ioi_inter_Iio (a := a) (b := b)).symm⟩
      (locallyCompactSpace_coordBox (isLocallyClosed_update hs isOpen_Ioi.isLocallyClosed))
      (hσ s k b hs _ (Or.inl rfl)) Ioo_subset_Ioi_self j
  have h₂ : Bijective (σ.boxPush (update_subset_update (s := s) (k := k) (subset_univ (Ioi a)))
      (exists_isOpen_update ⟨Ioi a, isOpen_Ioi, by simp⟩) j) :=
    σ.bijective_boxPush_of_isZero s k (C := Iic a)
      (union_comm _ _ |>.trans Iic_union_Ioi).symm (Iic_disjoint_Ioi le_rfl).symm
      ⟨Ioi a, isOpen_Ioi, (univ_inter _).symm⟩
      (locallyCompactSpace_coordBox (isLocallyClosed_update hs isOpen_univ.isLocallyClosed))
      (hσ s k a hs _ (Or.inr rfl)) (subset_univ _) j
  convert h₂.comp h₁
  exact funext fun x => (σ.boxPush_boxPush _ _ _ _ _ _ j x).symm

omit hs [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem isCut_Ioi (a : ℝ) : IsCut (coordBox (G := G) (update s k (Ioi a)))
    (coordBox (update s k (Ici a))) (coordBox (update s k {a})) :=
  coordBox_isCut s k (by rw [union_singleton, Ioi_insert]) (disjoint_singleton_right.2
    (lt_irrefl a))
    ⟨Ioi a, isOpen_Ioi, (inter_eq_right.2 Ioi_subset_Ici_self).symm⟩

omit hs [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem isCut_Iio (a : ℝ) : IsCut (coordBox (G := G) (update s k (Iio a)))
    (coordBox (update s k (Iic a))) (coordBox (update s k {a})) :=
  coordBox_isCut s k (by rw [union_singleton, Iio_insert]) (disjoint_singleton_right.2
    (lt_irrefl a))
    ⟨Iio a, isOpen_Iio, (inter_eq_right.2 Iio_subset_Iic_self).symm⟩

omit hs [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem isCut_punctured (a : ℝ) : IsCut (coordBox (G := G) (update s k {a}ᶜ))
    (coordBox (update s k univ)) (coordBox (update s k {a})) :=
  coordBox_isCut s k (compl_union_self _).symm disjoint_compl_left
    ⟨{a}ᶜ, isOpen_compl_singleton, (univ_inter _).symm⟩

/-- **The shift of degree from a point of a coordinate line**: the boundary to the ray above it,
extended by zero. -/
def upperBoundary (a : ℝ) (j : ℕ) :
    σ.PartK (coordBox (update s k {a})) (j + 1) →+ σ.PartK (coordBox (update s k univ)) j :=
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Ici a) isClosed_Ici.isLocallyClosed)
  (σ.boxPush (update_subset_update (subset_univ (Ioi a)))
      (exists_isOpen_update ⟨Ioi a, isOpen_Ioi, by simp⟩) j).comp
    ((isCut_Ioi a).boundary j)

theorem upperBoundary_eq (a : ℝ) (j : ℕ)
    [LocallyCompactSpace (coordBox (G := G) (update s k (Ici a)))] :
    σ.upperBoundary hs a j = (σ.boxPush (update_subset_update (s := s) (k := k)
      (subset_univ (Ioi a)))
      (exists_isOpen_update ⟨Ioi a, isOpen_Ioi, by simp⟩) j).comp
        ((isCut_Ioi (G := G) (s := s) (k := k) a).boundary (τ := σ) j) :=
  rfl

/-- The boundary to the ray below a point, extended by zero. -/
def lowerBoundary (a : ℝ) (j : ℕ) :
    σ.PartK (coordBox (update s k {a})) (j + 1) →+ σ.PartK (coordBox (update s k univ)) j :=
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Iic a) isClosed_Iic.isLocallyClosed)
  (σ.boxPush (update_subset_update (subset_univ (Iio a)))
      (exists_isOpen_update ⟨Iio a, isOpen_Iio, by simp⟩) j).comp
    ((isCut_Iio a).boundary j)

theorem lowerBoundary_eq (a : ℝ) (j : ℕ)
    [LocallyCompactSpace (coordBox (G := G) (update s k (Iic a)))] :
    σ.lowerBoundary hs a j = (σ.boxPush (update_subset_update (s := s) (k := k)
      (subset_univ (Iio a)))
      (exists_isOpen_update ⟨Iio a, isOpen_Iio, by simp⟩) j).comp
        ((isCut_Iio (G := G) (s := s) (k := k) a).boundary (τ := σ) j) :=
  rfl

/-- **The shift of degree is bijective.** -/
theorem bijective_upperBoundary (hσ : σ.HalfBoxesVanish) (a : ℝ) (j : ℕ) :
    Bijective (σ.upperBoundary hs a j) := by
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Ici a) isClosed_Ici.isLocallyClosed)
  have h₀ := hσ s k a hs _ (Or.inl rfl)
  have hc := isCut_Ioi (G := G) (s := s) (k := k) a
  rw [σ.upperBoundary_eq hs, AddMonoidHom.coe_comp]
  refine (σ.bijective_boxPush_of_isZero s k (A := Ioi a) (B := univ) (C := Iic a)
    (union_comm _ _ |>.trans Iic_union_Ioi).symm (Iic_disjoint_Ioi le_rfl).symm
    ⟨Ioi a, isOpen_Ioi, (univ_inter _).symm⟩
    (locallyCompactSpace_coordBox (isLocallyClosed_update hs isOpen_univ.isLocallyClosed))
    (hσ s k a hs _ (Or.inr rfl)) (subset_univ _) j).comp
      ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
        fun y => ?_⟩
  · obtain ⟨y, rfl⟩ := (hc.exact_pull_boundary (τ := σ) j x).1 (by with_reducible exact hx)
    rw [h₀ (j + 1) y, map_zero]
  · obtain ⟨u, hu⟩ := (hc.exact_boundary_push (τ := σ) j y).1 (h₀ j (hc.push j y))
    exact ⟨u, by with_reducible exact hu⟩

/-- **The two boundaries of a point are opposite.** -/
theorem lowerBoundary_eq_neg (a : ℝ) (j : ℕ)
    (x : σ.PartK (coordBox (update s k {a})) (j + 1)) :
    σ.lowerBoundary hs a j x = -σ.upperBoundary hs a j x := by
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := univ) isOpen_univ.isLocallyClosed)
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Ici a) isClosed_Ici.isLocallyClosed)
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Iic a) isClosed_Iic.isLocallyClosed)
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := {a}ᶜ) isOpen_compl_singleton.isLocallyClosed)
  have hne : ({a}ᶜ : Set ℝ) = Iio a ∪ Ioi a := (Iio_union_Ioi (a := a)).symm
  have hL : IsCut (coordBox (G := G) (update s k (Iio a))) (coordBox (update s k {a}ᶜ))
      (coordBox (update s k (Ioi a))) :=
    coordBox_isCut s k hne ((Iio_disjoint_Ici le_rfl).mono_right Ioi_subset_Ici_self)
      ⟨Iio a, isOpen_Iio,
      (inter_eq_right.2 (hne ▸ subset_union_left)).symm⟩
  have hR : IsCut (coordBox (G := G) (update s k (Ioi a))) (coordBox (update s k {a}ᶜ))
      (coordBox (update s k (Iio a))) :=
    coordBox_isCut s k (hne.trans (union_comm _ _))
      ((Iio_disjoint_Ici le_rfl).mono_right Ioi_subset_Ici_self).symm ⟨Ioi a,
      isOpen_Ioi, (inter_eq_right.2 (hne ▸ subset_union_right)).symm⟩
  have hc := isCut_punctured (G := G) (s := s) (k := k) a
  set y := hc.boundary (τ := σ) j x
  -- restricted to each ray the boundary is the one of that ray
  have hCa : IsProperMap (MapsTo.restrict id (coordBox (G := G) (update s k {a}) :
      Set (WithTrivialAction G (ι → ℝ))) (coordBox (G := G) (update s k {a}) :
        Set (WithTrivialAction G (ι → ℝ))) (mapsTo_id _)) := isProperMap_id
  have hU : IsProperMap (MapsTo.restrict id (coordBox (G := G) (update s k (Ici a)) :
      Set (WithTrivialAction G (ι → ℝ))) (coordBox (G := G) (update s k univ) :
        Set (WithTrivialAction G (ι → ℝ))) (coordBox_mono (update_subset_update
          (subset_univ _)))) :=
    (coordBox_isCut (G := G) s k (A := Iio a) (C := Ici a) Iio_union_Ici.symm
      (Iio_disjoint_Ici le_rfl) ⟨Iio a, isOpen_Iio,
        (univ_inter _).symm⟩).isClosedEmbedding.isProperMap
  have hU' : IsProperMap (MapsTo.restrict id (coordBox (G := G) (update s k (Iic a)) :
      Set (WithTrivialAction G (ι → ℝ))) (coordBox (G := G) (update s k univ) :
        Set (WithTrivialAction G (ι → ℝ))) (coordBox_mono (update_subset_update
          (subset_univ _)))) :=
    (coordBox_isCut (G := G) s k (A := Ioi a) (C := Iic a)
      (union_comm _ _ |>.trans Iic_union_Ioi).symm
      (Iic_disjoint_Ioi le_rfl).symm
      ⟨Ioi a, isOpen_Ioi, (univ_inter _).symm⟩).isClosedEmbedding.isProperMap
  have hup : hL.pull j y = (isCut_Ioi a).boundary (τ := σ) j x := by
    refine (hc.boundary_pullK (isCut_Ioi a) σ.isBundleMap_id _ hL.right_subset (mapsTo_id _) hU
      hL.isClosedEmbedding.isProperMap hCa j x).trans ?_
    exact congrArg _ (pullK_id hCa _ x)
  have hdown : hR.pull j y = (isCut_Iio a).boundary (τ := σ) j x := by
    refine (hc.boundary_pullK (isCut_Iio a) σ.isBundleMap_id _ hR.right_subset (mapsTo_id _) hU'
      hR.isClosedEmbedding.isProperMap hCa j x).trans ?_
    exact congrArg _ (pullK_id hCa _ x)
  have hsub : Iio a ⊆ ({a}ᶜ : Set ℝ) := hne ▸ subset_union_left
  have hsub' : Ioi a ⊆ ({a}ᶜ : Set ℝ) := hne ▸ subset_union_right
  have hsplit := hL.push_pull_add (τ := σ) hR j
  have hy := (hc.exact_boundary_push (τ := σ) j y).2 ⟨x, rfl⟩
  simp only [IsCut.push,
    ← σ.boxPush_eq (update_subset_update hsub) (exists_isOpen_update
      ⟨Iio a, isOpen_Iio, (inter_eq_right.2 hsub).symm⟩),
    ← σ.boxPush_eq (update_subset_update hsub') (exists_isOpen_update
      ⟨Ioi a, isOpen_Ioi, (inter_eq_right.2 hsub').symm⟩),
    ← σ.boxPush_eq (update_subset_update (s := s) (k := k) (subset_univ ({a}ᶜ : Set ℝ)))
      (exists_isOpen_update ⟨{a}ᶜ, isOpen_compl_singleton, (univ_inter _).symm⟩)] at hsplit hy
  simp only [σ.upperBoundary_eq hs, σ.lowerBoundary_eq hs, AddMonoidHom.comp_apply]
  exact eq_neg_of_split_boundary hsplit
    (fun u => σ.boxPush_boxPush _ _ _ _ _ _ j u) (fun u => σ.boxPush_boxPush _ _ _ _ _ _ j u)
    y hy hdown hup

omit hs [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The pair of ends of a segment cuts it. -/
theorem isCut_segment {a b : ℝ} (hab : a < b) :
    IsCut (coordBox (G := G) (update s k (Ioo a b))) (coordBox (update s k (Icc a b)))
      (coordBox (update s k {a, b})) :=
  coordBox_isCut s k (by
      ext x; simp only [mem_Icc, mem_union, mem_Ioo, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨h₁, h₂⟩
        rcases h₁.eq_or_lt with h | h
        · exact Or.inr (Or.inl h.symm)
        rcases h₂.eq_or_lt with h' | h'
        exacts [Or.inr (Or.inr h'), Or.inl ⟨h, h'⟩]
      · rintro (⟨h₁, h₂⟩ | rfl | rfl) <;> constructor <;> linarith)
    (Set.disjoint_left.2 fun x hx hx' => by
      rcases hx' with rfl | rfl
      exacts [lt_irrefl _ hx.1, lt_irrefl _ hx.2])
    ⟨Ioo a b, isOpen_Ioo, (inter_eq_right.2 Ioo_subset_Icc_self).symm⟩

/-- What a segment sends from its lower end goes by the boundary to the ray above it. -/
theorem boxPush_boundary_left_end {a b : ℝ} (hab : a < b) (j : ℕ)
    (hlc : LocallyCompactSpace (coordBox (G := G) (update s k (Icc a b))))
    (ha : IsCut (coordBox (G := G) (update s k {a})) (coordBox (update s k {a, b}))
      (coordBox (update s k {b})))
    (u : σ.PartK (coordBox (update s k {a})) (j + 1)) :
    σ.boxPush (update_subset_update (subset_univ (Ioo a b)))
        (exists_isOpen_update ⟨Ioo a b, isOpen_Ioo, by simp⟩) j
        ((isCut_segment hab).boundary j (ha.push (j + 1) u)) = σ.upperBoundary hs a j u := by
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Ici a) isClosed_Ici.isLocallyClosed)
  have hI : Ico a b = Ici a ∩ Iio b := Ici_inter_Iio.symm
  have := locallyCompactSpace_coordBox (G := G) (isLocallyClosed_update hs (B := Ico a b)
    (hI ▸ isClosed_Ici.isLocallyClosed.inter isOpen_Iio.isLocallyClosed))
  have hL : IsCut (coordBox (G := G) (update s k (Ioo a b))) (coordBox (update s k (Ico a b)))
      (coordBox (update s k {a})) :=
    coordBox_isCut s k (by rw [union_singleton, Ioo_insert_left hab])
      (disjoint_singleton_right.2 fun h => lt_irrefl _ h.1)
      ⟨Ioi a, isOpen_Ioi, by ext x; exact ⟨fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩,
        fun h => ⟨h.2, h.1.2⟩⟩⟩
  have oid : ∀ T : SubMulAction G (WithTrivialAction G (ι → ℝ)),
      IsOpenEmbedding ((mapsTo_id (T : Set (WithTrivialAction G (ι → ℝ))) :
        MapsTo id _ _).restrict id (T : Set (WithTrivialAction G (ι → ℝ)))
          (T : Set (WithTrivialAction G (ι → ℝ)))) := fun _ => IsOpenEmbedding.id
  have e := hL.boundary_pushK (τ := σ) (isCut_segment hab) σ.isBundleMap_id
    (coordBox_mono (update_subset_update Ico_subset_Icc_self)) (mapsTo_id _) ha.left_subset
    (isOpenEmbedding_coordBox (update_subset_update Ico_subset_Icc_self) (exists_isOpen_update
      ⟨Iio b, isOpen_Iio, by ext x; exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩⟩)) (oid _) ha.isOpenEmbedding j u
  have f := hL.boundary_pushK (τ := σ) (isCut_Ioi a) σ.isBundleMap_id
    (coordBox_mono (update_subset_update Ico_subset_Ici_self))
    (coordBox_mono (update_subset_update Ioo_subset_Ioi_self)) (mapsTo_id _)
    (isOpenEmbedding_coordBox (update_subset_update Ico_subset_Ici_self)
      (exists_isOpen_update ⟨Iio b, isOpen_Iio, hI⟩))
    (isOpenEmbedding_coordBox (update_subset_update Ioo_subset_Ioi_self) (exists_isOpen_update
      ⟨Iio b, isOpen_Iio, (Ioi_inter_Iio (a := a) (b := b)).symm⟩)) (oid _) j u
  rw [pushK_id] at e f
  simp only [← σ.boxPush_eq (update_subset_update Ioo_subset_Ioi_self)
    (exists_isOpen_update ⟨Iio b, isOpen_Iio, (Ioi_inter_Iio (a := a) (b := b)).symm⟩)] at f
  simp only [σ.upperBoundary_eq hs, AddMonoidHom.comp_apply, IsCut.push]
  exact (congrArg _ e.symm).trans ((σ.boxPush_boxPush
    (update_subset_update Ioo_subset_Ioi_self)
    (exists_isOpen_update ⟨Iio b, isOpen_Iio, (Ioi_inter_Iio (a := a) (b := b)).symm⟩) _
    (exists_isOpen_update ⟨Ioi a, isOpen_Ioi, by simp⟩) _ _ j _).symm.trans (congrArg _ f))

/-- What a segment sends from its upper end goes by the boundary to the ray below it. -/
theorem boxPush_boundary_right_end {a b : ℝ} (hab : a < b) (j : ℕ)
    (hlc : LocallyCompactSpace (coordBox (G := G) (update s k (Icc a b))))
    (hb : IsCut (coordBox (G := G) (update s k {b})) (coordBox (update s k {a, b}))
      (coordBox (update s k {a})))
    (u : σ.PartK (coordBox (update s k {b})) (j + 1)) :
    σ.boxPush (update_subset_update (subset_univ (Ioo a b)))
        (exists_isOpen_update ⟨Ioo a b, isOpen_Ioo, by simp⟩) j
        ((isCut_segment hab).boundary j (hb.push (j + 1) u)) = σ.lowerBoundary hs b j u := by
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Iic b) isClosed_Iic.isLocallyClosed)
  have hI : Ioc a b = Iic b ∩ Ioi a := Ioi_inter_Iic.symm.trans (inter_comm _ _)
  have := locallyCompactSpace_coordBox (G := G) (isLocallyClosed_update hs (B := Ioc a b)
    (hI ▸ isClosed_Iic.isLocallyClosed.inter isOpen_Ioi.isLocallyClosed))
  have hR : IsCut (coordBox (G := G) (update s k (Ioo a b))) (coordBox (update s k (Ioc a b)))
      (coordBox (update s k {b})) :=
    coordBox_isCut s k (by rw [union_singleton, Ioo_insert_right hab])
      (disjoint_singleton_right.2 fun h => lt_irrefl _ h.2)
      ⟨Iio b, isOpen_Iio, by ext x; exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩⟩
  have oid : ∀ T : SubMulAction G (WithTrivialAction G (ι → ℝ)),
      IsOpenEmbedding ((mapsTo_id (T : Set (WithTrivialAction G (ι → ℝ))) :
        MapsTo id _ _).restrict id (T : Set (WithTrivialAction G (ι → ℝ)))
          (T : Set (WithTrivialAction G (ι → ℝ)))) := fun _ => IsOpenEmbedding.id
  have e := hR.boundary_pushK (τ := σ) (isCut_segment hab) σ.isBundleMap_id
    (coordBox_mono (update_subset_update Ioc_subset_Icc_self)) (mapsTo_id _) hb.left_subset
    (isOpenEmbedding_coordBox (update_subset_update Ioc_subset_Icc_self) (exists_isOpen_update
      ⟨Ioi a, isOpen_Ioi, by ext x; exact ⟨fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩,
        fun h => ⟨h.2, h.1.2⟩⟩⟩)) (oid _) hb.isOpenEmbedding j u
  have f := hR.boundary_pushK (τ := σ) (isCut_Iio b) σ.isBundleMap_id
    (coordBox_mono (update_subset_update Ioc_subset_Iic_self))
    (coordBox_mono (update_subset_update Ioo_subset_Iio_self)) (mapsTo_id _)
    (isOpenEmbedding_coordBox (update_subset_update Ioc_subset_Iic_self)
      (exists_isOpen_update ⟨Ioi a, isOpen_Ioi, hI⟩))
    (isOpenEmbedding_coordBox (update_subset_update Ioo_subset_Iio_self) (exists_isOpen_update
      ⟨Ioi a, isOpen_Ioi, Ioi_inter_Iio.symm.trans (inter_comm _ _)⟩)) (oid _) j u
  rw [pushK_id] at e f
  simp only [← σ.boxPush_eq (update_subset_update Ioo_subset_Iio_self)
    (exists_isOpen_update ⟨Ioi a, isOpen_Ioi, Ioi_inter_Iio.symm.trans (inter_comm _ _)⟩)] at f
  simp only [σ.lowerBoundary_eq hs, AddMonoidHom.comp_apply, IsCut.push]
  exact (congrArg _ e.symm).trans ((σ.boxPush_boxPush
    (update_subset_update Ioo_subset_Iio_self)
    (exists_isOpen_update ⟨Ioi a, isOpen_Ioi, Ioi_inter_Iio.symm.trans (inter_comm _ _)⟩) _
    (exists_isOpen_update ⟨Iio b, isOpen_Iio, by simp⟩) _ _ j _).symm.trans (congrArg _ f))

/-- **The boundary of a segment is the difference of those of its two ends.** -/
theorem boxPush_boundary_segment {a b : ℝ} (hab : a < b) (j : ℕ)
    (hlc : LocallyCompactSpace (coordBox (G := G) (update s k (Icc a b))))
    (ha : IsCut (coordBox (G := G) (update s k {a})) (coordBox (update s k {a, b}))
      (coordBox (update s k {b})))
    (hb : IsCut (coordBox (G := G) (update s k {b})) (coordBox (update s k {a, b}))
      (coordBox (update s k {a})))
    (w : σ.PartK (coordBox (update s k {a, b})) (j + 1)) :
    σ.boxPush (update_subset_update (subset_univ (Ioo a b)))
        (exists_isOpen_update ⟨Ioo a b, isOpen_Ioo, by simp⟩) j
        ((isCut_segment hab).boundary j w) =
      σ.upperBoundary hs a j (hb.pull (j + 1) w) -
        σ.upperBoundary hs b j (ha.pull (j + 1) w) := by
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := {a, b}) (toFinite _).isClosed.isLocallyClosed)
  exact apply_eq_sub_of_split (f := (σ.boxPush (update_subset_update (subset_univ (Ioo a b)))
      (exists_isOpen_update ⟨Ioo a b, isOpen_Ioo, by simp⟩) j).comp
        ((isCut_segment (G := G) (s := s) (k := k) hab).boundary (τ := σ) j))
    (ha.push_pull_add (τ := σ) hb (j + 1)) (σ.boxPush_boundary_left_end hs hab j hlc ha)
    (fun u => (σ.boxPush_boundary_right_end hs hab j hlc hb u).trans
      (σ.lowerBoundary_eq_neg hs b j u)) w

/-- **The shift of degree commutes with widening the other sides.** -/
theorem upperBoundary_boxPush {s' : ι → Set ℝ} (hs' : ∀ i, i ≠ k → IsCellCoord (s' i))
    (h : ∀ i, i ≠ k → s i ⊆ s' i) (ho : ∀ i, i ≠ k → ∃ U, IsOpen U ∧ s i = s' i ∩ U) (a : ℝ)
    (j : ℕ) (h₁ : ∀ i, update s k {a} i ⊆ update s' k {a} i)
    (ho₁ : ∀ i, ∃ U, IsOpen U ∧ update s k {a} i = update s' k {a} i ∩ U)
    (h₂ : ∀ i, update s k univ i ⊆ update s' k univ i)
    (ho₂ : ∀ i, ∃ U, IsOpen U ∧ update s k univ i = update s' k univ i ∩ U)
    (x : σ.PartK (coordBox (update s k {a})) (j + 1)) :
    σ.boxPush h₂ ho₂ j (σ.upperBoundary hs a j x) =
      σ.upperBoundary hs' a j (σ.boxPush h₁ ho₁ (j + 1) x) := by
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Ici a) isClosed_Ici.isLocallyClosed)
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs' (B := Ici a) isClosed_Ici.isLocallyClosed)
  have hsub : ∀ (A : Set ℝ) i, update s k A i ⊆ update s' k A i := fun A i => by
    rcases eq_or_ne i k with rfl | hi
    · simp
    · simpa [hi] using h i hi
  have hopen : ∀ (A : Set ℝ) i, ∃ U, IsOpen U ∧ update s k A i = update s' k A i ∩ U :=
    fun A i => by
    rcases eq_or_ne i k with rfl | hi
    · exact ⟨univ, isOpen_univ, by simp⟩
    · simpa [hi] using ho i hi
  have e := (isCut_Ioi (G := G) (s := s) (k := k) a).boundary_pushK (τ := σ) (isCut_Ioi a)
    σ.isBundleMap_id (coordBox_mono (hsub (Ici a))) (coordBox_mono (hsub (Ioi a)))
    (coordBox_mono h₁) (isOpenEmbedding_coordBox (hsub (Ici a)) (hopen (Ici a)))
    (isOpenEmbedding_coordBox (hsub (Ioi a)) (hopen (Ioi a)))
    (isOpenEmbedding_coordBox h₁ ho₁) j x
  simp only [← σ.boxPush_eq (hsub (Ioi a)) (hopen (Ioi a)), ← σ.boxPush_eq h₁ ho₁] at e
  simp only [σ.upperBoundary_eq hs, σ.upperBoundary_eq hs', AddMonoidHom.comp_apply]
  refine Eq.trans ?_ (congrArg (σ.boxPush (update_subset_update (subset_univ (Ioi a)))
    (exists_isOpen_update ⟨Ioi a, isOpen_Ioi, by simp⟩) j) e)
  refine (σ.boxPush_boxPush (update_subset_update (subset_univ (Ioi a)))
    (exists_isOpen_update ⟨Ioi a, isOpen_Ioi, by simp⟩) h₂ ho₂
    (fun i => (update_subset_update (subset_univ (Ioi a)) i).trans (h₂ i)) (fun i => ?_) j
      ((isCut_Ioi a).boundary j x)).trans
    (σ.boxPush_boxPush (hsub (Ioi a)) (hopen (Ioi a)) (update_subset_update (subset_univ (Ioi a)))
      (exists_isOpen_update ⟨Ioi a, isOpen_Ioi, by simp⟩) _ _ j
      ((isCut_Ioi a).boundary j x)).symm
  rcases eq_or_ne i k with rfl | hi
  · exact ⟨Ioi a, isOpen_Ioi, by simp⟩
  · simpa [hi] using ho i hi

omit hs

section Translation

variable {v : ι → ℝ} {f : WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)}
  (hf : ∀ x i, (f x).out i = x.out i + v i) {F : Q → Q} (hb : IsBundleMap σ σ f F)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [DecidableEq ι] [Finite ι] in
include hf in
/-- A translation takes a box to the translated one. -/
theorem mapsTo_translation {s s' : ι → Set ℝ} (h : ∀ i r, r + v i ∈ s' i ↔ r ∈ s i) :
    MapsTo f (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ)))
      (coordBox (G := G) s' : Set (WithTrivialAction G (ι → ℝ))) := fun x hx i => by
  rw [hf]; exact (h i _).2 (hx i)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [DecidableEq ι] [Finite ι] in
include hf in
/-- A translation is a homeomorphism between a box and the translated one. -/
theorem isOpenEmbedding_translation {s s' : ι → Set ℝ} (h : ∀ i r, r + v i ∈ s' i ↔ r ∈ s i) :
    IsOpenEmbedding ((mapsTo_translation hf h).restrict f
      (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ)))
      (coordBox (G := G) s' : Set (WithTrivialAction G (ι → ℝ)))) := by
  let e : WithTrivialAction G (ι → ℝ) ≃ₜ WithTrivialAction G (ι → ℝ) :=
    Homeomorph.addRight (G := ι → ℝ) v
  have he : ∀ x, e x = f x := fun x => funext fun i => (hf x i).symm
  have hp : ∀ x, x ∈ coordBox (G := G) s ↔ e x ∈ coordBox (G := G) s' := fun x => by
    rw [he]; exact forall_congr' fun i => by rw [hf]; exact (h i _).symm
  rw [show (mapsTo_translation hf h).restrict f
      (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ)))
      (coordBox (G := G) s' : Set (WithTrivialAction G (ι → ℝ))) = e.subtype hp from
    funext fun x => Subtype.ext (he x.1).symm]
  exact (e.subtype hp).isOpenEmbedding

/-- The action of a translation on the groups of boxes. -/
def translateK {s s' : ι → Set ℝ} (h : ∀ i r, r + v i ∈ s' i ↔ r ∈ s i) (j : ℕ) :
    σ.PartK (coordBox s) j →+ σ.PartK (coordBox s') j :=
  hb.pushK (mapsTo_translation hf h) (isOpenEmbedding_translation hf h) j

omit [DecidableEq ι] [Finite ι] in
/-- Translation is bijective. -/
theorem bijective_translateK {s s' : ι → Set ℝ} (h : ∀ i r, r + v i ∈ s' i ↔ r ∈ s i) (j : ℕ) :
    Bijective (σ.translateK hf hb h j) :=
  hb.bijective_pushK (mapsTo_translation hf h) (isOpenEmbedding_translation hf h)
    (fun y => ⟨⟨fun i => y.1.out i - v i, fun i =>
    (h i (y.1.out i - v i)).1 (by rw [sub_add_cancel]; exact y.2 i)⟩,
      Subtype.ext (funext fun i => (hf _ i).trans (sub_add_cancel _ _))⟩) j

omit [DecidableEq ι] in
/-- Translations commute with extensions between boxes. -/
theorem translateK_boxPush {s t s' t' : ι → Set ℝ} (h : ∀ i, s i ⊆ t i)
    (ho : ∀ i, ∃ U, IsOpen U ∧ s i = t i ∩ U) (h' : ∀ i, s' i ⊆ t' i)
    (ho' : ∀ i, ∃ U, IsOpen U ∧ s' i = t' i ∩ U) (hs : ∀ i r, r + v i ∈ s' i ↔ r ∈ s i)
    (ht : ∀ i r, r + v i ∈ t' i ↔ r ∈ t i) (j : ℕ) (x : σ.PartK (coordBox s) j) :
    σ.translateK hf hb ht j (σ.boxPush h ho j x) =
      σ.boxPush h' ho' j (σ.translateK hf hb hs j x) := by
  have o := isOpenEmbedding_coordBox (G := G) h ho
  have o' := isOpenEmbedding_coordBox (G := G) h' ho'
  exact (hb.pushK_pushK σ.isBundleMap_id (mapsTo_translation hf ht)
    (isOpenEmbedding_translation hf ht) (coordBox_mono h) o
    ((isOpenEmbedding_translation hf ht).comp o) j x).trans
    (σ.isBundleMap_id.pushK_pushK hb (coordBox_mono h') o' (mapsTo_translation hf hs)
      (isOpenEmbedding_translation hf hs) (o'.comp (isOpenEmbedding_translation hf hs)) j x).symm

omit [Finite ι] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem update_translation {s s' : ι → Set ℝ} {k : ι} {A A' : Set ℝ}
    (h : ∀ i, i ≠ k → ∀ r, r + v i ∈ s' i ↔ r ∈ s i) (hA : ∀ r, r + v k ∈ A' ↔ r ∈ A) (i : ι)
    (r : ℝ) : r + v i ∈ update s' k A' i ↔ r ∈ update s k A i := by
  rcases eq_or_ne i k with rfl | hi
  · simpa using hA r
  · simpa [hi] using h i hi r

/-- **Translations commute with the shift of degree.** -/
theorem upperBoundary_translateK {s s' : ι → Set ℝ} {k : ι}
    (hs : ∀ i, i ≠ k → IsCellCoord (s i)) (hs' : ∀ i, i ≠ k → IsCellCoord (s' i))
    (h : ∀ i, i ≠ k → ∀ r, r + v i ∈ s' i ↔ r ∈ s i) {a a' : ℝ} (ha : a + v k = a') (j : ℕ)
    (h₁ : ∀ i r, r + v i ∈ update s' k {a'} i ↔ r ∈ update s k {a} i)
    (h₂ : ∀ i r, r + v i ∈ update s' k univ i ↔ r ∈ update s k univ i)
    (x : σ.PartK (coordBox (update s k {a})) (j + 1)) :
    σ.translateK hf hb h₂ j (σ.upperBoundary hs a j x) =
      σ.upperBoundary hs' a' j (σ.translateK hf hb h₁ (j + 1) x) := by
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Ici a) isClosed_Ici.isLocallyClosed)
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs' (B := Ici a') isClosed_Ici.isLocallyClosed)
  have hI : ∀ i r, r + v i ∈ update s' k (Ioi a') i ↔ r ∈ update s k (Ioi a) i :=
    update_translation h fun r => by simp [← ha]
  have hC : ∀ i r, r + v i ∈ update s' k (Ici a') i ↔ r ∈ update s k (Ici a) i :=
    update_translation h fun r => by simp [← ha]
  have e := (isCut_Ioi (G := G) (s := s) (k := k) a).boundary_pushK (τ := σ)
    (isCut_Ioi a') hb (mapsTo_translation hf hC) (mapsTo_translation hf hI)
    (mapsTo_translation hf h₁) (isOpenEmbedding_translation hf hC)
    (isOpenEmbedding_translation hf hI) (isOpenEmbedding_translation hf h₁) j x
  simp only [σ.upperBoundary_eq hs, σ.upperBoundary_eq hs', AddMonoidHom.comp_apply, translateK,
    boxPush_eq]
  refine Eq.trans ?_ (congrArg (σ.isBundleMap_id.pushK
    (coordBox_mono (update_subset_update (subset_univ (Ioi a'))))
    (isOpenEmbedding_coordBox (update_subset_update (subset_univ (Ioi a')))
      (exists_isOpen_update ⟨Ioi a', isOpen_Ioi, by simp⟩)) j) e)
  have m := coordBox_mono (G := G) (update_subset_update (s := s) (k := k) (subset_univ (Ioi a)))
  have m' := coordBox_mono (G := G)
    (update_subset_update (s := s') (k := k) (subset_univ (Ioi a')))
  have o := isOpenEmbedding_coordBox (G := G) (update_subset_update (s := s) (k := k)
    (subset_univ (Ioi a))) (exists_isOpen_update ⟨Ioi a, isOpen_Ioi, by simp⟩)
  have o' := isOpenEmbedding_coordBox (G := G) (update_subset_update (s := s') (k := k)
    (subset_univ (Ioi a'))) (exists_isOpen_update ⟨Ioi a', isOpen_Ioi, by simp⟩)
  exact (hb.pushK_pushK σ.isBundleMap_id (mapsTo_translation hf h₂)
    (isOpenEmbedding_translation hf h₂) m o
    ((isOpenEmbedding_translation hf h₂).comp o) j ((isCut_Ioi a).boundary j x)).trans
    (σ.isBundleMap_id.pushK_pushK hb m' o' (mapsTo_translation hf hI)
      (isOpenEmbedding_translation hf hI) (o'.comp (isOpenEmbedding_translation hf hI)) j
      ((isCut_Ioi a).boundary j x)).symm

end Translation

end CompactOperatorBundle

end KTheory
