/-
Manifolds glued along collars of ends: separation, compactness and uniqueness.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Published2.Collar.EndCollar

/-!
# Manifolds glued along collars of ends

Let `M` be glued from `A` and `B` along end collars by the diffeomorphism `φ`.

* `M` is Hausdorff when `A` and `B` are.
* `M` is compact exactly when `A` and `B` are compact up to their collars.
* `M` is determined by the data up to a unique diffeomorphism that commutes with the inclusions, and
  this diffeomorphism preserves orientation for oriented gluings.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Collar

variable {E H E₁ H₁ E₂ H₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I : ModelWithCorners ℝ E H} {J₁ : ModelWithCorners ℝ E₁ H₁} {J₂ : ModelWithCorners ℝ E₂ H₂}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₁ F] [IsManifold J₁ ∞ F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H₂ G] [IsManifold J₂ ∞ G]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

/-- Points of an open Hausdorff subspace have disjoint open neighbourhoods in the whole space. -/
private theorem separated {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {f : X → Y} (hf : IsOpenEmbedding f) {x y : X} (hxy : f x ≠ f y) :
    ∃ u v, IsOpen u ∧ IsOpen v ∧ f x ∈ u ∧ f y ∈ v ∧ Disjoint u v := by
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation fun e => hxy (congrArg f e)
  exact ⟨_, _, hf.isOpenMap _ hu, hf.isOpenMap _ hv, mem_image_of_mem _ hxu,
    mem_image_of_mem _ hyv, (disjoint_image_iff hf.injective).2 huv⟩

/-- A collar of an end is an open embedding of the cylinder. -/
theorem IsEndCollar.isOpenEmbedding {c : F × ℝ → A} (h : IsEndCollar J₁ I c) :
    IsOpenEmbedding c :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph.contMDiff.continuous h.injective
    h.isLocalDiffeomorph.isOpenMap

/-- A collar of an end leaves every compact set: the heights of the collar points in a compact set
are bounded above. -/
theorem IsEndCollar.exists_height_bound {c : F × ℝ → A} (h : IsEndCollar J₁ I c) {K : Set A}
    (hK : IsCompact K) : ∃ T : ℝ, ∀ p t, c (p, t) ∈ K → t ≤ T := by
  have h1 : c '' (c ⁻¹' K ∩ {p | 0 ≤ p.2}) = K ∩ c '' {p | 0 ≤ p.2} := by
    rw [image_preimage_inter]
  have h2 : IsCompact (c ⁻¹' K ∩ {p : F × ℝ | 0 ≤ p.2}) :=
    h.isOpenEmbedding.isInducing.isCompact_iff.2 (h1 ▸ hK.inter_right h.isClosed_image)
  obtain ⟨T, hT⟩ := (h2.image continuous_snd).bddAbove
  refine ⟨max T 0, fun p t hp => ?_⟩
  rcases le_total t 0 with ht | ht
  · exact ht.trans (le_max_right _ _)
  · exact (hT ⟨(p, t), ⟨hp, ht⟩, rfl⟩).trans (le_max_left _ _)

namespace IsGluing

variable {a : F × ℝ → A} {b : G × ℝ → B} {φ : F ≃ₘ^∞⟮J₁, J₂⟯ G} {i : A → M} {j : B → M}

/-- The two sides of the seam are disjoint: a point of the first piece below the positive half of
its collar is no point of the second piece below the positive half of its collar. -/
theorem disjoint_image_compl (h : IsGluing I a b φ i j) :
    Disjoint (i '' (a '' {p | 0 ≤ p.2})ᶜ) (j '' (b '' {p | 0 ≤ p.2})ᶜ) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨p, t, rfl, rfl⟩ := (h.apply_eq_apply_iff x y).1 hxy.symm
  rcases le_total 0 t with ht | ht
  · exact hx ⟨(p, t), ht, rfl⟩
  · exact hy ⟨(φ p, -t), neg_nonneg.2 ht, rfl⟩

/-- The first piece is an open subspace. -/
theorem isOpenEmbedding_left (h : IsGluing I a b φ i j) : IsOpenEmbedding i :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph_left.contMDiff.continuous
    h.injective_left h.isLocalDiffeomorph_left.isOpenMap

/-- The second piece is an open subspace. -/
theorem isOpenEmbedding_right (h : IsGluing I a b φ i j) : IsOpenEmbedding j :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph_right.contMDiff.continuous
    h.injective_right h.isLocalDiffeomorph_right.isOpenMap

/-- Every point of the glued manifold comes from one of the two pieces. -/
theorem exists_eq (h : IsGluing I a b φ i j) (z : M) : (∃ x, i x = z) ∨ ∃ y, j y = z := by
  have hz : z ∈ range i ∪ range j := h.range_union_range ▸ mem_univ z
  exact hz

/-- The point of the first collar at height `t` is the point of the second one at height `-t`. -/
theorem apply_collar (h : IsGluing I a b φ i j) (p : F) (t : ℝ) :
    i (a (p, t)) = j (b (φ p, -t)) :=
  (h.apply_eq_apply_iff _ _).2 ⟨p, t, rfl, rfl⟩

/-- The point of the second collar at height `t` is the point of the first one at height `-t`. -/
theorem apply_collar_right (h : IsGluing I a b φ i j) (q : G) (t : ℝ) :
    j (b (q, t)) = i (a (φ.symm q, -t)) := by
  rw [h.apply_collar, φ.apply_symm_apply, neg_neg]

/-- A manifold glued from two Hausdorff manifolds is Hausdorff. -/
theorem t2Space [T2Space A] [T2Space B] (h : IsGluing I a b φ i j) : T2Space M := by
  have hmixed : ∀ x y, i x ≠ j y →
      ∃ u v, IsOpen u ∧ IsOpen v ∧ i x ∈ u ∧ j y ∈ v ∧ Disjoint u v := by
    intro x y hxy
    by_cases hx : x ∈ a '' {p | 0 ≤ p.2}
    · obtain ⟨⟨p, t⟩, -, rfl⟩ := hx
      rw [h.apply_collar] at hxy ⊢
      exact separated h.isOpenEmbedding_right hxy
    by_cases hy : y ∈ b '' {p | 0 ≤ p.2}
    · obtain ⟨⟨q, t⟩, -, rfl⟩ := hy
      rw [h.apply_collar_right] at hxy ⊢
      exact separated h.isOpenEmbedding_left hxy
    exact ⟨_, _, h.isOpenEmbedding_left.isOpenMap _ h.isEndCollar_left.isClosed_image.isOpen_compl,
      h.isOpenEmbedding_right.isOpenMap _ h.isEndCollar_right.isClosed_image.isOpen_compl,
      mem_image_of_mem _ hx, mem_image_of_mem _ hy, h.disjoint_image_compl⟩
  refine ⟨fun z w hzw => ?_⟩
  rcases h.exists_eq z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rcases h.exists_eq w with ⟨x', rfl⟩ | ⟨y', rfl⟩
  · exact separated h.isOpenEmbedding_left hzw
  · exact hmixed _ _ hzw
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := hmixed _ _ hzw.symm
    exact ⟨v, u, hv, hu, hyv, hxu, huv.symm⟩
  · exact separated h.isOpenEmbedding_right hzw

/-- The first piece up to the seam is what the second piece leaves when its part below the seam is
taken away. -/
theorem image_compl_left (h : IsGluing I a b φ i j) :
    i '' (a '' {p | 0 < p.2})ᶜ = (j '' (b '' {p | 0 ≤ p.2})ᶜ)ᶜ := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨p, t, rfl, rfl⟩ := (h.apply_eq_apply_iff x y).1 hxy.symm
    refine hx ⟨(p, t), ?_, rfl⟩
    by_contra ht
    exact hy ⟨(φ p, -t), neg_nonneg.2 (not_lt.1 fun h' : 0 < t => ht h'), rfl⟩
  · intro hz
    rcases h.exists_eq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · refine ⟨x, ?_, rfl⟩
      rintro ⟨⟨p, t⟩, ht, rfl⟩
      refine hz ⟨b (φ p, -t), ?_, (h.apply_collar p t).symm⟩
      rintro ⟨q, hq, hqt⟩
      rw [h.isEndCollar_right.injective hqt] at hq
      exact (neg_lt_zero.2 (show (0 : ℝ) < t from ht)).not_ge hq
    · have hy : y ∈ b '' {p | 0 ≤ p.2} := by
        by_contra hy
        exact hz ⟨y, hy, rfl⟩
      obtain ⟨⟨q, s⟩, hs, rfl⟩ := hy
      rw [h.apply_collar_right]
      refine ⟨_, ?_, rfl⟩
      rintro ⟨p, hp, hps⟩
      rw [h.isEndCollar_left.injective hps] at hp
      exact (neg_nonpos.2 (show (0 : ℝ) ≤ s from hs)).not_gt hp

/-- Exchanging the two pieces gives a gluing by the inverse diffeomorphism. -/
theorem symm (h : IsGluing I a b φ i j) : IsGluing I b a φ.symm j i where
  isEndCollar_left := h.isEndCollar_right
  isEndCollar_right := h.isEndCollar_left
  isLocalDiffeomorph_left := h.isLocalDiffeomorph_right
  isLocalDiffeomorph_right := h.isLocalDiffeomorph_left
  injective_left := h.injective_right
  injective_right := h.injective_left
  range_union_range := by rw [union_comm, h.range_union_range]
  apply_eq_apply_iff y x := by
    rw [eq_comm, h.apply_eq_apply_iff]
    constructor
    · rintro ⟨p, t, rfl, rfl⟩
      exact ⟨φ p, -t, rfl, by rw [φ.symm_apply_apply, neg_neg]⟩
    · rintro ⟨q, t, rfl, rfl⟩
      exact ⟨φ.symm q, -t, rfl, by rw [φ.apply_symm_apply, neg_neg]⟩

/-- A glued manifold is compact exactly when its pieces are compact up to their collars: the pieces
are then the interiors of compact manifolds with boundary `F` and `G`. -/
theorem compactSpace_iff [T2Space M] (h : IsGluing I a b φ i j) :
    CompactSpace M ↔ IsCompact (a '' {p | 0 < p.2})ᶜ ∧ IsCompact (b '' {p | 0 < p.2})ᶜ := by
  constructor
  · intro _
    refine ⟨h.isOpenEmbedding_left.isInducing.isCompact_iff.2 ?_,
      h.isOpenEmbedding_right.isInducing.isCompact_iff.2 ?_⟩
    · rw [h.image_compl_left]
      exact (h.isOpenEmbedding_right.isOpenMap _
        h.isEndCollar_right.isClosed_image.isOpen_compl).isClosed_compl.isCompact
    · rw [h.symm.image_compl_left]
      exact (h.isOpenEmbedding_left.isOpenMap _
        h.isEndCollar_left.isClosed_image.isOpen_compl).isClosed_compl.isCompact
  · rintro ⟨hA, hB⟩
    refine ⟨?_⟩
    convert (hA.image h.isOpenEmbedding_left.continuous).union
      (hB.image h.isOpenEmbedding_right.continuous) using 1
    rw [h.image_compl_left, eq_comm, eq_univ_iff_forall]
    intro z
    by_cases hz : z ∈ j '' (b '' {p | 0 ≤ p.2})ᶜ
    · obtain ⟨y, hy, rfl⟩ := hz
      exact Or.inr ⟨y, fun ⟨p, hp, hpy⟩ => hy ⟨p, (show 0 < p.2 from hp).le, hpy⟩, rfl⟩
    · exact Or.inl hz

/-- The map from the disjoint union of the two pieces onto the glued manifold is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_sumElim (h : IsGluing I a b φ i j) :
    IsLocalDiffeomorph I I ∞ (Sum.elim i j) := by
  rintro (x | y)
  · exact isLocalDiffeomorphAt_comp_inl_iff.1 (h.isLocalDiffeomorph_left x)
  · exact isLocalDiffeomorphAt_comp_inr_iff.1 (h.isLocalDiffeomorph_right y)

/-- The map from the disjoint union of the two pieces to the glued manifold is onto. -/
theorem surjective_sumElim (h : IsGluing I a b φ i j) : Surjective (Sum.elim i j) := fun z =>
  (h.exists_eq z).elim (fun ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩) fun ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩

/-- Two manifolds glued in the same way make the same identifications. -/
private theorem sumElim_eq {i' : A → M'} {j' : B → M'} (h : IsGluing I a b φ i j)
    (h' : IsGluing I a b φ i' j') {x y : A ⊕ B} (hxy : Sum.elim i j x = Sum.elim i j y) :
    Sum.elim i' j' x = Sum.elim i' j' y := by
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg i' (h.injective_left hxy)
  · exact (h'.apply_eq_apply_iff x y).2 ((h.apply_eq_apply_iff x y).1 hxy)
  · exact ((h'.apply_eq_apply_iff y x).2 ((h.apply_eq_apply_iff y x).1 hxy.symm)).symm
  · exact congrArg j' (h.injective_right hxy)

/-- **The glued manifold is unique**: two manifolds glued from the same pieces in the same way are
diffeomorphic by exactly one diffeomorphism that commutes with the inclusions of the pieces. -/
theorem existsUnique_diffeomorph {i' : A → M'} {j' : B → M'} (h : IsGluing I a b φ i j)
    (h' : IsGluing I a b φ i' j') :
    ∃! Φ : M ≃ₘ^∞⟮I, I⟯ M', (∀ x, Φ (i x) = i' x) ∧ ∀ y, Φ (j y) = j' y := by
  have hq := h.surjective_sumElim
  have hq' := h'.surjective_sumElim
  have hf : ∀ s, Sum.elim i' j' (surjInv hq (Sum.elim i j s)) = Sum.elim i' j' s := fun s =>
    sumElim_eq h h' (surjInv_eq hq _)
  have hg : ∀ s, Sum.elim i j (surjInv hq' (Sum.elim i' j' s)) = Sum.elim i j s := fun s =>
    sumElim_eq h' h (surjInv_eq hq' _)
  refine ⟨⟨⟨fun z => Sum.elim i' j' (surjInv hq z), fun z => Sum.elim i j (surjInv hq' z),
    fun z => ?_, fun z => ?_⟩, ?_, ?_⟩, ⟨fun x => hf (Sum.inl x), fun y => hf (Sum.inr y)⟩, ?_⟩
  · exact (hg _).trans (surjInv_eq hq z)
  · exact (hf _).trans (surjInv_eq hq' z)
  · exact (h.isLocalDiffeomorph_sumElim.contMDiff_comp_iff hq).1
      (h'.isLocalDiffeomorph_sumElim.contMDiff.congr hf)
  · exact (h'.isLocalDiffeomorph_sumElim.contMDiff_comp_iff hq').1
      (h.isLocalDiffeomorph_sumElim.contMDiff.congr hg)
  · rintro Ψ ⟨hi, hj⟩
    refine Diffeomorph.ext fun z => ?_
    obtain ⟨x | y, rfl⟩ := hq z
    · exact (hi x).trans (hf (Sum.inl x)).symm
    · exact (hj y).trans (hf (Sum.inr y)).symm

end IsGluing

/-- **The glued oriented manifold is unique**: two oriented manifolds glued from the same oriented
pieces in the same way are diffeomorphic by an orientation-preserving diffeomorphism that commutes
with the inclusions of the pieces. -/
theorem IsOrientedGluing.exists_diffeomorph {oA : Manifold.Orientation I A}
    {oB : Manifold.Orientation I B} {oM : Manifold.Orientation I M}
    {oM' : Manifold.Orientation I M'} {a : F × ℝ → A} {b : G × ℝ → B} {φ : F ≃ₘ^∞⟮J₁, J₂⟯ G}
    {i : A → M} {j : B → M} {i' : A → M'} {j' : B → M'}
    (h : IsOrientedGluing oA oB oM a b φ i j) (h' : IsOrientedGluing oA oB oM' a b φ i' j') :
    ∃ Φ : M ≃ₘ^∞⟮I, I⟯ M', oM.Preserves oM' Φ ∧ (∀ x, Φ (i x) = i' x) ∧ ∀ y, Φ (j y) = j' y := by
  obtain ⟨Φ, ⟨hi, hj⟩, -⟩ := h.toIsGluing.existsUnique_diffeomorph h'.toIsGluing
  refine ⟨Φ, fun z => ?_, hi, hj⟩
  have hΦ : ∀ z, MDifferentiableAt I I Φ z := fun z => Φ.contMDiff.mdifferentiable (by simp) z
  rcases h.exists_eq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · refine (h.preserves_left x).of_comp_right ?_ (hΦ _)
      (h.isLocalDiffeomorph_left.contMDiff.mdifferentiable (by simp) x)
    rw [show Φ ∘ i = i' from funext hi]
    exact h'.preserves_left x
  · refine (h.preserves_right y).of_comp_right ?_ (hΦ _)
      (h.isLocalDiffeomorph_right.contMDiff.mdifferentiable (by simp) y)
    rw [show Φ ∘ j = j' from funext hj]
    exact h'.preserves_right y

end Published2.Collar
