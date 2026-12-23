import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SchurSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.WordPieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LevelClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ImageClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.KernelBasis
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.RankBases

/-!
# The stalks of the pieces of the weight filtration

The pieces of the weight filtration of the sheaf of a coloured diagram are direct images of constant
sheaves on closed substacks. The stalks of their cohomology sheaves have bases of Schur classes, for
the partitions in boxes. So they have the degrees of the Grassmannians of the kernels of the
matrices of the letters.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_kernelOver_image_iso`: by purity, the signs of the letters
  only change the twist.
* `FurtherNotions.WebsterWilliamson.hasRankBases_levelImage`: the bases for a web with square blocks.
* `FurtherNotions.WebsterWilliamson.hasRankBases_adicPiece`: the bases for a coloured diagram.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Web
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Boxes

variable {ι : Type} [Fintype ι] {I r : ι → ℕ} {d : ℕ} {ν : ∀ t, Fin (I t) → ℕ}
  (h : ν ∈ boxes I r d)

include h

/-- Boxes with partitions have at least as many columns as the partitions have parts. -/
theorem le_of_mem_boxes (t : ι) : I t ≤ r t := by
  by_contra! ht
  have := (mem_boxes.1 h).1 t ⟨r t, ht⟩
  lia

/-- The size of partitions in boxes. -/
theorem le_sum_of_mem_boxes : d ≤ ∑ t, 2 * (I t * (r t - I t)) := by
  rw [← (mem_boxes.1 h).2.2, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ Nat.mul_le_mul_left 2
    ((Finset.sum_le_card_nsmul _ _ (r t - I t) fun i _ ↦ ?_).trans_eq (by simp))
  have := (mem_boxes.1 h).1 t i
  lia

end Boxes

section Images

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ}

/-- Isomorphic complexes have the same bases. -/
theorem HasRankBases.of_iso {ι : Type*} [Fintype ι] {m : ι → ℕ}
    {φ : ∀ t, Map S (matrixStack (m t) k)} {I : ι → ℕ} {e : ℤ} {R : Type} [CommRing R]
    {X Y : Plus (WeilSheaf S F R)} (h : HasRankBases ℓ φ I e X) (i : X ≅ Y) :
    HasRankBases ℓ φ I e Y := fun n ↦ by
  obtain ⟨Λ, u, _, N, h, hN⟩ := h n
  exact ⟨Λ, u, _, N, h.of_iso ((Plus.homologyFunctor _ n).mapIso i), hN⟩

/-- Isomorphic sections have isomorphic direct images. -/
theorem ClosedOver.nonempty_image_iso_of_sections [Fact ℓ.Prime] [NeZero (ℓ : k)] {φ : Map T S}
    (hφ : φ.IsSmooth) {U U' V V' : OpenPart T} {b b' : ℤ}
    (e : (sections F ℓ ⟨T, φ, hφ, U, V⟩).obj (constantTwist F ℓ T b) ≅
      (sections F ℓ ⟨T, φ, hφ, U', V'⟩).obj (constantTwist F ℓ T b')) :
    Nonempty (image F ℓ ⟨T, φ, hφ, U, V⟩ b ≅ image F ℓ ⟨T, φ, hφ, U', V'⟩ b') :=
  ⟨(inverseImage hφ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.mapIso e⟩

end Images

section Open

variable {N : ℕ} {W : Web N} {ι : Type} {m A : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {k : Type} [Field k]

/-- If all letters have the sign `1`, then their first columns vanish on the closed part. -/
theorem levelOpen_one :
    levelOpen k hκ 1 A 1 = nonzeroPart (isBlockUnion_kernelEntries A hκ) k := by
  have key {J : ι → ℕ} (hJ : IsBlockUnion (kernelWeb κ A) (kernelEntries κ J)) (h : J = A) :
      nonzeroPart hJ k = nonzeroPart (isBlockUnion_kernelEntries A hκ) k := by
    subst h
    rfl
  exact key _ (Set.indicator_eq_self.2 fun _ _ ↦ rfl)

end Open

variable {N : ℕ} {W : Web N} [Finite W.Edge] {ι : Type} [Fintype ι] {m A : ι → ℕ}
  {κ : ∀ t, W.Corner (m t)} (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {σ : ι → ℤˣ}
  (hA : ∀ t, A t ≤ m t) {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

include hA

/-- **Purity for the pieces**: the signs of the letters only change the twist. -/
theorem nonempty_kernelOver_image_iso [Finite W.Vertex] {b b' : ℤ}
    (h : b + (∑ t, m t * {t | σ t = -1}.indicator A t : ℕ) = b') :
    Nonempty ((kernelOver k hκ σ A).image F ℓ b' ≅ (kernelOver k hκ 1 A).image F ℓ b) := by
  have hE := isBlockUnion_kernelEntries A hκ
  obtain ⟨e⟩ := nonempty_sections_constantTwist_iso (k := k) (F := F) (ℓ := ℓ) hκ hA hE
    (fun _ ↦ rfl) rfl rfl h
  obtain ⟨e'⟩ := nonempty_sections_constantTwist_iso (k := k) (F := F) (ℓ := ℓ) (σ := 1) hκ hA hE
    (fun _ ↦ rfl) rfl (r := 0) (by simp [Set.indicator]) (add_zero b)
  exact ClosedOver.nonempty_image_iso_of_sections (W.isSmooth_fromRefined _ k) (e ≪≫ e'.symm)

variable (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
  W.edge (W.right (κ t).vertex) ((κ t).col j))

include hs

/-- The pieces for letters with the sign `1` have bases of Schur classes. -/
theorem hasRankBases_kernelOver_image (b : ℤ) : HasRankBases ℓ (fun t ↦ (κ t).map k) A (2 * b)
    ((kernelOver k hκ 1 A).image F ℓ b) := fun n ↦ by
  have (S : QuotientStack k) := HasExt.standard (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  obtain ⟨c⟩ := nonempty_chernClasses k F ℓ
  obtain hn | hn := lt_or_ge (2 * b + n) 0
  · exact ⟨Empty, 1, _, _, isStalkBasis_of_isZero (ClosedOver.isZero_homology_image _ hn) _,
      fun _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
  obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le hn
  have hU := isOpenQuotient_toClosedPart
    (openSubstack_of_hom F (nonzeroPart (isBlockUnion_kernelEntries A hκ) k))
      (constantSheaf F ℓ ∅ b)
  have hN := hasClassBasis_kernelWeb (hn := neg_add_cancel n)
    (h := show -n + (D : ℤ) = 2 * b by lia) c hκ hs hA (isUnion_firstColumns hκ hA) hU
  obtain ⟨x, hx, -⟩ := ClosedOver.exists_isStalkBasis (P := kernelOver k hκ 1 A)
    (L := fun b ↦ closedPartObj _ (constantSheaf F ℓ ∅ b))
    (hasFullSupport_kernelOver hκ fun _ ↦ rfl) (levelOpen_one (k := k) hκ ▸ hU) hN
  refine ⟨_, _, x, _, hx, fun T ν hν ↦ ⟨⟨-(b - (∑ t, ∑ i, ν t i : ℕ)), ?_, fun q hq ↦ ?_⟩,
    le_of_mem_boxes hν, ?_⟩⟩
  · have := (mem_boxes.1 hν).2.2
    lia
  · rw [show q = (isUnit_natCard k ℓ).unit from Units.ext hq]
  · have := le_sum_of_mem_boxes hν
    lia

/-- **The pieces for all levels** have bases of Schur classes. -/
theorem hasRankBases_levelImage [Finite W.Vertex] [DecidableEq ι] :
    HasRankBases ℓ (fun t ↦ (κ t).map k) A (-∑ t, (A t * (A t - σ t) : ℤ))
      (levelImage k F ℓ hκ σ A) := by
  obtain ⟨e⟩ := nonempty_kernelOver_image_iso (k := k) (F := F) (ℓ := ℓ) hκ hA
    (sub_add_cancel (levelTwist m σ A) _)
  rw [← two_mul_levelTwist_sub (m := m)]
  exact (hasRankBases_kernelOver_image hκ hA hs _).of_iso e.symm

omit [Finite W.Edge] hA hs [Fintype ι] in
/-- **The pieces of a coloured diagram** have bases of Schur classes. -/
theorem hasRankBases_adicPiece {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}
    (I : Levels μ w) : HasRankBases ℓ (fun t ↦ (letterCorner μ w t).map k) (fun t ↦ I t)
      (-∑ t, ((I t : ℕ) * ((I t : ℕ) - letterSign w t) : ℤ)) (adicPiece k F ℓ I) :=
  hasRankBases_levelImage (injective_letterCorner μ w) (le_letterSize I) (letterCorner_edge_col μ w)

end FurtherNotions.WebsterWilliamson
