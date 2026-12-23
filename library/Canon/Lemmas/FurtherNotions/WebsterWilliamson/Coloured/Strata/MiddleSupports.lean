import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.PieceSupports
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.RelativeSupports

/-!
# The pieces of neighbouring levels on a stratum

Let all letters of a coloured diagram have the sign `-1`, and let a square block have constant rank
`r` on a locally closed substack. Consider the maps from a sheaf on it to the pieces of the weight
filtration for two neighbouring levels, and to the direct image over both of them. There the powers
of the Chern class of a column are a basis: those for the level `n + 1` up to the exponent `n`,
together with those for the level `n` below the rank.

## Main results

* `FurtherNotions.WebsterWilliamson.bijective_levelCorrespondence`: the basis.
* `FurtherNotions.WebsterWilliamson.eq_zero_of_left_pull_eq_sum`: the coefficients of large powers
  determine the maps to the piece of the larger level.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {N : ℕ}

section Points

variable {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {A B : ι → ℕ} {t : ι} {n : Fin (m t)}
  (hB : B t = n) (hA : A t = n + 1) (h : ∀ s ≠ t, A s = B s) {k : Type} [CommRing k]

/-- Where the entries of a column have no common zero, the first columns for the larger level have
none. -/
theorem mem_levelOpen_of_mem_nonzeroPart {R : Type} [CommRing R] [Algebra k R]
    {x : ((middleWeb κ B A).stack k).Points R}
    (hx : x ∈ (nonzeroPart (isBlockUnion_columnEntries hB hA h hκ) k).1 R) :
    (fromMiddleWeb.map k).onPoints x ∈ (levelOpen k hκ (-1) A (-1)).1 R := by
  rw [levelOpen_neg_one]
  exact (entryIdeal_firstLevel hB hA h x).trans (top_le_iff.1 ((Eq.ge hx).trans le_sup_right))

/-- If the first columns for the larger level do not vanish in a point, then those for the smaller
level or the column between them do not vanish. -/
theorem mem_or_mem_of_mem_levelOpen {L : Type} [Field L] [Algebra k L]
    {x : ((middleWeb κ B A).stack k).Points L}
    (hx : (fromMiddleWeb.map k).onPoints x ∈ (levelOpen k hκ (-1) A (-1)).1 L) :
    (((kernelWeb κ B).fromRefined (kernelColumns (W := W) κ A)).map k).onPoints x ∈
        (levelOpen k hκ (-1) B (-1)).1 L ∨
      x ∈ (nonzeroPart (isBlockUnion_columnEntries hB hA h hκ) k).1 L := by
  rw [levelOpen_neg_one] at hx ⊢
  by_contra! h'
  refine bot_ne_top (α := Ideal L) (Eq.trans ?_ hx)
  refine Eq.trans ?_ (entryIdeal_firstLevel hB hA h x).symm
  rw [(Ideal.eq_bot_or_top _).resolve_right h'.1, (Ideal.eq_bot_or_top _).resolve_right h'.2,
    sup_bot_eq]

end Points

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F]

variable {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {A B : ι → ℕ} {t : ι} {n : Fin (m t)}
  (hs : ∀ i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j))

section Levels

variable (hB : B t = n) (hA : A t = n + 1) (h : ∀ s ≠ t, A s = B s)

include hs

/-- The powers of the Chern class of a column for the smaller level. -/
theorem isExtBasis_cokernel_level {U V : OpenPart (W.stack k)} {r : ℕ}
    (hr : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
      (matrixStack.points L (((κ t).map k).onPoints x)).rank = r)
    {X : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])}
    (hX : stratumSheaves F ℤ_[ℓ] U V X) (hπ : ((((kernelWeb κ B).fromRefined
      (kernelColumns (W := W) κ A)).map k).comp
        (nonzeroPart (isBlockUnion_columnEntries hB hA h hκ) k).inclusion).IsSmooth)
    (b : ℤ) (i : ℕ) :
    IsExtBasis (inverseImage hπ ℤ_[ℓ]) (fun i : Fin r ↦ c.inverseImagePow
      ((isSplit_fromMiddleWeb hκ (.inr ⟨hA, hB⟩) h).character.pullback
        (nonzeroPart (isBlockUnion_columnEntries hB hA h hκ) k).inclusion) hπ b i)
      ((cokernel (extensionByZeroAdjunction F _ (levelOpen k hκ (-1) B (-1))).counit).obj
        ((inverseImage (W.isSmooth_fromRefined (kernelColumns κ B) k) ℤ_[ℓ]).obj X)) i := by
  rw [levelOpen_neg_one]
  refine isExtBasis_cokernel c (W.isSmooth_fromRefined (kernelColumns κ B) k)
    (isSplit_fromMiddleWeb hκ (.inr ⟨hA, hB⟩) h) (R := Set.range (κ t).row) ?_
      (isBlockUnion_columnEntries hB hA h hκ) (fun v i j ↦ .rfl) (fun L _ _ x hx hx' hx'' ↦
        (rank_toBlock_kernelWeb hκ hB hs hx'').trans (hr L _ hx hx')) hX @hπ b i
  rintro i i' hi ⟨l, rfl⟩
  exact (κ t).exists_row l i' (kernelWeb_edge_eq_iff.1 hi).1

/-- The powers of the Chern class of a column for the larger level. -/
theorem isExtBasis_firstLevel
    (hφ : ((fromMiddleWeb : (middleWeb κ B A).Hom (kernelWeb κ A)).map k).IsSmooth) (b : ℤ)
    (X : Sheaf (etaleTopology ((kernelWeb κ A).stack k) F) (ModuleCat.{0} ℤ_[ℓ])) (i : ℕ) :
    IsExtBasis (inverseImage hφ ℤ_[ℓ]) (fun i : Fin (n + 1) ↦ c.inverseImagePow
      (isSplit_fromMiddleWeb hκ (.inr ⟨hA, hB⟩) h).character hφ b i) X i :=
  isExtBasis_of_card_eq c (isSplit_firstLevel hB hA h hκ)
    (card_kernelWeb_edge_eq (B := A) hκ (.inl ⟨hA, rfl⟩) hs) @hφ b X i

end Levels

variable (h : IsStep (-1) t n A B) {U V : OpenPart (W.stack k)} {r : ℕ}
  (hr : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
    (matrixStack.points L (((κ t).map k).onPoints x)).rank = r)
  {X : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])}
  (hX : stratumSheaves F ℤ_[ℓ] U V X) {b : ℤ}

include hs hr hX

/-- **The pieces of neighbouring levels on a stratum.** Every map from a sheaf on it to the direct
image over both levels has unique coefficients for the powers of the Chern class over the larger
level, and for those below the rank over the smaller level. -/
theorem bijective_levelCorrespondence {s : Fin (n + 1) → ℤ} (hs' : ∀ i, s i + (i : ℕ) = b)
    {s' : Fin r → ℤ} (hs'' : ∀ i, s' i + (i : ℕ) = b) (i : ℤ) : Function.Bijective fun x :
      (∀ e, ((Plus.singleFunctor _ 0).obj X)⟦i⟧ ⟶ (kernelOver k hκ (-1) A).image F ℓ (s e)) ×
        (∀ e, ((Plus.singleFunctor _ 0).obj X)⟦i⟧ ⟶ (kernelOver k hκ (-1) B).image F ℓ (s' e)) ↦
      ∑ e, x.1 e ≫ (levelCorrespondence (k := k) hκ h).left.pull F ℓ (s e) ≫
          ClosedOver.mulPow c (levelCorrespondence hκ h).character (hs' e) +
        ∑ e, x.2 e ≫ (levelCorrespondence (k := k) hκ h).right.pull F ℓ (s' e) ≫
          ClosedOver.mulPow c (levelCorrespondence hκ h).character (hs'' e) := by
  obtain ⟨hA, hB⟩ := (h.eq_or.resolve_left fun h ↦ by simp at h).2
  have hφ : (((kernelWeb κ B).fromRefined (kernelColumns (W := W) κ A)).map k).IsSmooth :=
    (kernelWeb κ B).isSmooth_fromRefined (kernelColumns (W := W) κ A) k
  have hφ' : ((fromMiddleWeb : (middleWeb κ B A).Hom (kernelWeb κ A)).map k).IsSmooth :=
    fromMiddleWeb.isSmooth_map k Function.injective_id fun _ _ _ ↦ id
  have hE := isBlockUnion_columnEntries hB hA h.eq_of_ne hκ
  have hπ : ((((kernelWeb κ B).fromRefined (kernelColumns (W := W) κ A)).map k).comp
      (nonzeroPart hE k).inclusion).IsSmooth := hφ.comp (nonzeroPart hE k).isSmooth_inclusion
  exact bijective_fromPullback_add_pull c @hφ (levelCorrespondence (k := k) hκ h).left
    (D := nonzeroPart hE k) hs'' hs' (fun L _ _ ↦ notMem_levelOpen_neg_one hκ B) @hπ
    (isExtBasis_cokernel_level c hκ hs hB hA h.eq_of_ne hr hX @hπ b)
    (fun R _ _ x ↦ mem_levelOpen_of_mem_nonzeroPart hκ hB hA h.eq_of_ne)
    (fun L _ _ x ↦ mem_or_mem_of_mem_levelOpen hκ hB hA h.eq_of_ne) @hφ' rfl
    (isExtBasis_firstLevel c hκ hs hB hA h.eq_of_ne @hφ' b) i

/-- A map to the piece of the larger level is zero, if its inverse image has only powers below the
rank over the smaller level. -/
theorem eq_zero_of_left_pull_eq_sum {i : ℤ} {d : ℕ} {s : Fin d → ℤ}
    (hs' : ∀ e, s e + (e : ℕ) = b)
    {a : ∀ e, ((Plus.singleFunctor _ 0).obj X)⟦i⟧ ⟶ (kernelOver k hκ (-1) B).image F ℓ (s e)}
    (ha : ∀ e : Fin d, r ≤ e → a e = 0)
    {u : ((Plus.singleFunctor _ 0).obj X)⟦i⟧ ⟶ (kernelOver k hκ (-1) A).image F ℓ b}
    (hu : u ≫ (levelCorrespondence (k := k) hκ h).left.pull F ℓ b =
      ∑ e, a e ≫ (levelCorrespondence (k := k) hκ h).right.pull F ℓ (s e) ≫
        ClosedOver.mulPow c (levelCorrespondence hκ h).character (hs' e)) : u = 0 :=
  eq_zero_of_pull_eq_sum (fun h₁ _ h₂ ↦
    (bijective_levelCorrespondence c hκ hs h hr hX h₁ h₂ i).1) hs' ha hu

end FurtherNotions.WebsterWilliamson
