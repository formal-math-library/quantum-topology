import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelZero
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.SplitWebs
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.ColumnBlocks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.LineSupports
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernExistence

/-!
# The supports of the pieces of the weight filtration

On a locally closed substack where the square blocks of a web have constant ranks, the sections of a
piece of the weight filtration with support in it are made of those of constant sheaves, by finite
sums and direct summands. The proof is an induction over the levels of the letters.

## Main definitions

* `FurtherNotions.WebsterWilliamson.levelSupport F ℓ hκ A b`: the piece, as a direct image of sections
  with support.

## Main results

* `FurtherNotions.WebsterWilliamson.isExtBasis_cokernel`: powers of the Chern class of a column.
* `FurtherNotions.WebsterWilliamson.prop_levelSupport`: the step of the induction.
* `FurtherNotions.WebsterWilliamson.prop_levelSupport_of_constantTwist`: properties of constant sheaves
  that hold for the pieces.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

section Strata

variable {R : Type} [CommRing R] {U V : OpenPart S} {X : WeilSheaf S F R}

/-- The sheaves on a locally closed substack. -/
theorem stratumSheaves_iff : stratumSheaves F R U V X ↔ IsZero ((restriction F R U).obj X) ∧
    IsZero ((cokernel (extensionByZeroAdjunction F R V).counit).obj X) := by
  obtain ⟨e, -⟩ := (isOpenQuotient_cokernel_π V X).exists_iso
    (isOpenQuotient_toClosedPart (openSubstack_of_hom F V) X)
  exact and_congr_right fun _ ↦ e.symm.isZero_iff

/-- Inverse images. -/
theorem stratumSheaves.inverseImage (h : stratumSheaves F R U V X) {φ : Map T S}
    (hφ : φ.IsSmooth) : stratumSheaves F R (openPreimage φ U) (openPreimage φ V)
      ((QuotientStack.inverseImage hφ R).obj X) := by
  refine ⟨(isZero_restriction_iff_subsingleton _).2 fun q hq ↦
    (isZero_restriction_iff_subsingleton _).1 h.1 ((chartMap hφ).obj q) hq, ?_⟩
  obtain ⟨e, -⟩ := ((isOpenQuotient_toClosedPart (openSubstack_of_hom F V) X).inverseImage
    hφ).exists_iso (isOpenQuotient_toClosedPart (openSubstack_of_hom F (openPreimage φ V)) _)
  exact ((QuotientStack.inverseImage hφ R).map_isZero h.2).of_iso e.symm

/-- Restrictions to closed substacks. -/
theorem stratumSheaves.exists_cokernel (h : stratumSheaves F R U V X) (Z : OpenPart S) :
    ∃ U' : OpenPart S, (∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L),
      x ∉ U'.1 L → x ∉ U.1 L ∧ x ∉ Z.1 L) ∧
        stratumSheaves F R U' V ((cokernel (extensionByZeroAdjunction F R Z).counit).obj X) := by
  obtain ⟨U', h₁, h₂⟩ := OpenPart.exists_union {U, Z}
  let π := (cokernel.π (extensionByZeroAdjunction F R Z).counit).app X
  have hπ := isOpenQuotient_cokernel_π Z X
  have := hπ.epi
  refine ⟨U', fun L _ _ x hx ↦ ⟨fun h ↦ hx (h₁ U (by simp) _ _ _ h),
    fun h ↦ hx (h₁ Z (by simp) _ _ _ h)⟩, isZero_restriction_of_cover h₂ ?_, (h.of_epi π).2⟩
  rintro _ (rfl | rfl)
  · exact (h.of_epi π).1
  · exact isZero_restriction_of_isOpenQuotient hπ

end Strata

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {N : ℕ}

section Splits

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F] {W Y Y' Q : Web N} {f : Y.Hom W}
  (hf : (f.map k).IsSmooth) {f' : Y'.Hom W} (hf' : (f'.map k).IsSmooth) {g : Q.Hom Y}
  {g' : Q.Hom Y'} (h : f'.comp g' = f.comp g) {a : Y.Vertex} {p p' : Fin N}
  (hg : g.IsSplit (Y.right a) p) {x : Y'.Edge} (hg' : g'.IsSplit x p') {d d' r : ℕ}
  (hd : Fintype.card {q // Y.edge (Y.right a) q = Y.edge (Y.right a) p} = d)
  (hd' : Fintype.card {q // Y'.edge x q = Y'.edge x p'} = d' + 1) {R : Set (Fin N)}
  (hR : ∀ i i', Y.edge (Y.left a) i = Y.edge (Y.left a) i' → i ∈ R → i' ∈ R)
  {E : Q.Vertex → Set (Fin N × Fin N)} (hE : Q.IsBlockUnion E)
  (hE' : ∀ v i j, (i, j) ∈ E v ↔ v = g.vertex a ∧ i ∈ R ∧ j = p) {U V : OpenPart (W.stack k)}
  {Z : OpenPart (Y.stack k)} (hr : ∀ (L : Type) [Field L] [Algebra k L] (x : (Y.stack k).Points L),
    (f.map k).onPoints x ∈ V.1 L → (f.map k).onPoints x ∉ U.1 L → x ∉ Z.1 L →
      ((Y.points L x a).1.1.toBlock (· ∈ R)
        (Y.edge (Y.right a) · = Y.edge (Y.right a) p)).rank = r)
  {Z' : OpenPart (Y'.stack k)} (hZ : (openPreimage (g.map k) Z).1 ≤ (openPreimage (g'.map k) Z').1)
  (hD : (nonzeroPart hE k).1 ≤ (openPreimage (g'.map k) Z').1)
  (hZD : ∀ (L : Type) [Field L] [Algebra k L] (x : (Q.stack k).Points L),
    x ∈ (openPreimage (g'.map k) Z').1 L →
      x ∈ (openPreimage (g.map k) Z).1 L ∨ x ∈ (nonzeroPart hE k).1 L)
  (P : ObjectProperty (Plus (WeilSheaf (Weil.openSubstack V) F ℤ_[ℓ]))) [P.IsStableUnderRetracts]
  [P.IsClosedUnderFiniteProducts]

include hR hE' hr in
/-- Let a block have constant rank on the complement of `Z`, over a locally closed substack. Then the
powers of the Chern class of a column, below the rank, are a basis where the column does not vanish,
for the restrictions to this complement of the sheaves on the locally closed substack. -/
theorem isExtBasis_cokernel {X : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])}
    (hX : stratumSheaves F ℤ_[ℓ] U V X)
    (hπ : ((g.map k).comp (nonzeroPart hE k).inclusion).IsSmooth) (b : ℤ) (m : ℕ) :
    IsExtBasis (inverseImage hπ ℤ_[ℓ]) (fun i : Fin r ↦
      c.inverseImagePow (hg.character.pullback (nonzeroPart hE k).inclusion) hπ b i)
        ((cokernel (extensionByZeroAdjunction F _ Z).counit).obj ((inverseImage hf ℤ_[ℓ]).obj X))
          m := by
  obtain ⟨U', hU', hY⟩ := (hX.inverseImage @hf).exists_cokernel Z
  exact hg.isExtBasis_of_rank_eq hR hE hE' (fun L _ _ x hx hx' ↦
    hr L x hx (hU' L x hx').1 (hU' L x hx').2) c @hπ b hY m

include c h hg hg' hd hd' hR hE' hr hZ hD hZD in
/-- A property of the direct images for the twists on one web holds for those on another web. Both
have a common refinement that splits off a column. Where the column does not vanish, a block has
constant rank. -/
theorem prop_localSupport_of_isSplit (hP : ∀ b, P ((localSupport F ℓ U V).obj
      ((directSupport F ℓ hf Z).obj (constantTwist F ℓ _ b)))) (b : ℤ) :
    P ((localSupport F ℓ U V).obj ((directSupport F ℓ hf' Z').obj (constantTwist F ℓ _ b))) := by
  have hπ : ((g.map k).comp (nonzeroPart hE k).inclusion).IsSmooth :=
    hg.isSmooth.comp (nonzeroPart hE k).isSmooth_inclusion
  refine prop_localSupport c (r := min r d) @hf hg.isSmooth @hπ (min_le_right _ _) b
    (fun X m ↦ isExtBasis_of_card_eq c hg hd hg.isSmooth b X m) (fun X hU hV m ↦ ?_) @hf'
      hg'.isSmooth (fun X m ↦ isExtBasis_of_card_eq c hg' hd' hg'.isSmooth b X m)
        (congrArg (Web.Hom.map k) h) hZ hD hZD P hP
  obtain ⟨U', hU', hY⟩ := ((stratumSheaves_iff.2 ⟨hU, hV⟩).inverseImage @hf).exists_cokernel Z
  refine hg.isExtBasis_of_rank_eq hR hE hE' (fun L _ _ x hx hx' ↦ ?_) c @hπ b hY m
  have h₁ := hr L x hx (hU' L x hx').1 (hU' L x hx').2
  rw [h₁, min_eq_left]
  rw [← h₁, ← hd]
  exact Matrix.rank_le_card_width _

end Splits

variable {W : Web N} {ι : Type} {m : ι → ℕ}
  {κ : ∀ t, W.Corner (m t)} (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)

variable (F ℓ) in
/-- The direct image of a constant sheaf with support where the first columns of the square blocks
vanish. -/
def levelSupport (A : ι → ℕ) (b : ℤ) : Plus (Sheaf (etaleTopology (W.stack k) F)
    (ModuleCat.{0} ℤ_[ℓ])) :=
  (directSupport F ℓ (W.isSmooth_fromRefined (kernelColumns κ A) k)
    (nonzeroPart (isBlockUnion_kernelEntries A hκ) k)).obj (constantTwist F ℓ _ b)

/-- The direct image of a constant sheaf under an equivalence. -/
theorem nonempty_directSupport_constantTwist_iso {f : Map T S} (hf : f.IsEquivalence)
    (hf' : f.IsSmooth) {Z : OpenPart T}
    (h : ∀ (L : Type) [Field L] [Algebra k L] (x : T.Points L), x ∉ Z.1 L) (b : ℤ) :
    Nonempty ((directSupport F ℓ hf' Z).obj (constantTwist F ℓ T b) ≅ constantTwist F ℓ S b) := by
  have := hf.isLocalEquivalence.isEquivalence_inverseImage F ℤ_[ℓ]
  obtain ⟨e⟩ := nonempty_closedPart_iso_id F ℤ_[ℓ] h true
  obtain ⟨i⟩ := nonempty_mapDerivedPlus_comp_iso
    (.ofIsLeftAdjoint (inverseImage (F := F) hf' ℤ_[ℓ]))
  exact ⟨(inverseImage (F := F) hf' ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.mapIso (e.app _ ≪≫
    (twistIso (constantIso F hf' ℓ) b).symm) ≪≫ i.app _⟩

/-- The piece of level zero. -/
theorem nonempty_levelSupport_zero_iso (b : ℤ) :
    Nonempty (levelSupport F ℓ hκ 0 b ≅ constantTwist F ℓ (W.stack k) b) := by
  refine nonempty_directSupport_constantTwist_iso ?_
    (W.isSmooth_fromRefined (kernelColumns κ 0) k) (fun L _ _ x hx ↦ ?_) b
  · refine (W.fromRefined (kernelColumns κ 0)).isEquivalence_map_of_bijective k
      Function.bijective_id Function.bijective_id (fun _ _ _ ↦ id) fun x i j hij ↦
        kernelWeb_edge_eq_iff.2 ⟨hij, iff_of_false ?_ ?_⟩
    all_goals exact fun ⟨_, _, _, hj, _⟩ ↦ Nat.not_lt_zero _ hj
  · refine bot_ne_top (α := Ideal L) (Eq.trans (Eq.symm ?_) hx)
    refine Ideal.span_eq_bot.2 ?_
    rintro _ ⟨a, p, ⟨_, _, _, j, hj, -⟩, rfl⟩
    exact (Nat.not_lt_zero _ hj).elim

variable [IsAlgClosed F]

/-- A property of the sections of the pieces with support in a locally closed substack holds for a
level, if it holds for the level below. -/
theorem prop_levelSupport {A B : ι → ℕ} {t : ι} {n : Fin (m t)} (hB : B t = n) (hA : A t = n + 1)
    (h : ∀ s ≠ t, A s = B s) (hs : ∀ i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
      W.edge (W.right (κ t).vertex) ((κ t).col j)) {U V : OpenPart (W.stack k)} {r : ℕ}
    (hr : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
      (matrixStack.points L (((κ t).map k).onPoints x)).rank = r)
    (P : ObjectProperty (Plus (WeilSheaf (Weil.openSubstack V) F ℤ_[ℓ]))) [P.IsStableUnderRetracts]
    [P.IsClosedUnderFiniteProducts]
    (hP : ∀ b, P ((localSupport F ℓ U V).obj (levelSupport F ℓ hκ B b))) (b : ℤ) :
    P ((localSupport F ℓ U V).obj (levelSupport F ℓ hκ A b)) := by
  have (S : QuotientStack k) := HasExt.standard (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  obtain ⟨c⟩ := nonempty_chernClasses k F ℓ
  have h₁ := isSplit_fromMiddleWeb hκ (.inr ⟨hA, hB⟩) h
  have h₂ := isSplit_firstLevel hB hA h hκ
  obtain ⟨d, hd⟩ : ∃ d, d + 1 + n = m t := ⟨m t - n - 1, by lia⟩
  have h₃ := card_kernelWeb_edge_eq (B := B) hκ (.inr ⟨hB, hd⟩) hs
  have h₄ := card_kernelWeb_edge_eq (B := A) hκ (.inl ⟨hA, rfl⟩) hs
  have hE := isBlockUnion_columnEntries hB hA h hκ
  refine prop_localSupport_of_isSplit c (W.isSmooth_fromRefined (kernelColumns κ B) k)
    (W.isSmooth_fromRefined (kernelColumns κ A) k) rfl h₁ h₂ h₃ h₄ (R := Set.range (κ t).row)
      ?_ hE (fun v i j ↦ .rfl) (fun L _ _ x hx hx' hx'' ↦
        (rank_toBlock_kernelWeb hκ hB hs hx'').trans (hr L _ hx hx')) ?_ ?_ ?_ P hP b
  · rintro i i' hi ⟨l, rfl⟩
    exact (κ t).exists_row l i' (kernelWeb_edge_eq_iff.1 hi).1
  · exact fun R _ _ x hx ↦ (entryIdeal_firstLevel hB hA h x).trans
      (top_le_iff.1 ((Eq.ge hx).trans le_sup_left))
  · exact fun R _ _ x hx ↦ (entryIdeal_firstLevel hB hA h x).trans
      (top_le_iff.1 ((Eq.ge hx).trans le_sup_right))
  · intro L _ _ x hx
    by_contra! h'
    refine bot_ne_top (α := Ideal L) (Eq.trans ?_ hx)
    refine Eq.trans ?_ (entryIdeal_firstLevel hB hA h x).symm
    rw [(Ideal.eq_bot_or_top _).resolve_right h'.1, (Ideal.eq_bot_or_top _).resolve_right h'.2,
      sup_bot_eq]

/-- **The supports of the pieces.** A property of the sections of the constant sheaves with support
in a locally closed substack holds for the pieces, if finite sums and direct summands keep it and if
the square blocks have constant ranks there. -/
theorem prop_levelSupport_of_constantTwist [Finite ι] {A : ι → ℕ} (hA : ∀ t, A t ≤ m t)
    (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
      W.edge (W.right (κ t).vertex) ((κ t).col j)) {U V : OpenPart (W.stack k)} {r : ι → ℕ}
    (hr : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
      ∀ t, (matrixStack.points L (((κ t).map k).onPoints x)).rank = r t)
    (P : ObjectProperty (Plus (WeilSheaf (Weil.openSubstack V) F ℤ_[ℓ]))) [P.IsStableUnderRetracts]
    [P.IsClosedUnderFiniteProducts]
    (hP : ∀ b, P ((localSupport F ℓ U V).obj (constantTwist F ℓ _ b))) (b : ℤ) :
    P ((localSupport F ℓ U V).obj (levelSupport F ℓ hκ A b)) := by
  classical
  have := Fintype.ofFinite ι
  induction hn : ∑ t, A t generalizing A b with
  | zero =>
    obtain rfl : A = 0 := funext fun t ↦ Finset.sum_eq_zero_iff.1 hn t (Finset.mem_univ t)
    obtain ⟨e⟩ := nonempty_levelSupport_zero_iso (F := F) (ℓ := ℓ) (k := k) hκ b
    exact P.prop_of_iso ((localSupport F ℓ U V).mapIso e).symm (hP b)
  | succ n ih =>
    obtain ⟨t, -, ht⟩ : ∃ t ∈ Finset.univ, A t ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by lia)
    let B := Function.update A t (A t - 1)
    have hB (s) : B s ≤ A s := by
      obtain rfl | hs := eq_or_ne s t
      · simp [B]
      · simp [B, hs]
    have hB' : ∑ t, B t = n := by
      have := Finset.sum_update_of_mem (Finset.mem_univ t) A (A t - 1)
      have := Finset.add_sum_erase Finset.univ A (Finset.mem_univ t)
      rw [Finset.sdiff_singleton_eq_erase] at *
      lia
    have := hA t
    exact prop_levelSupport hκ (n := ⟨A t - 1, by lia⟩) (B := B) (by simp [B]) (by simp; lia)
      (fun s hs ↦ by simp [B, hs]) (hs t) (fun L _ _ x hx hx' ↦ hr L x hx hx' t) P
        (fun b ↦ ih (fun s ↦ (hB s).trans (hA s)) b hB') b

end FurtherNotions.WebsterWilliamson
