import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SectionsIsos
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.EntryThom

/-!
# Thom classes for the levels of letters

For given levels of the letters of a coloured diagram, the weight filtration has a piece. It is the
direct image of the sections with support in a closed part, on another closed part. The Thom class
of the entries for the letters with supports identifies these sections with a constant sheaf on the
intersection of both closed parts, after all strands are divided. We show that this isomorphism
exists before as well.

## Main definitions

* `FurtherNotions.WebsterWilliamson.flagsToKernel κ A`: the map of webs that merges the strands.
* `FurtherNotions.WebsterWilliamson.levelLift`: the map that the Thom class gives.

## Main results

* `FurtherNotions.WebsterWilliamson.isIso_levelLift`: it is an isomorphism.
* `FurtherNotions.WebsterWilliamson.exists_levelIso`: it comes from an isomorphism.
-/

universe w

open CategoryTheory DerivedCategory Abelian WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} (A : ι → ℕ)
  (σ : ι → ℤˣ)

variable (κ) in
/-- All strands are divided. -/
def flagsToKernel : W.flags.Hom (kernelWeb κ A) :=
  W.fromFlags.toRefined fun _ _ _ h ↦ iff_of_eq (congrArg (· ∈ _) h)

variable (κ) in
theorem isSmooth_flagsToKernel (k : Type) [CommRing k] : ((flagsToKernel κ A).map k).IsSmooth :=
  (flagsToKernel κ A).isSmooth_map k Function.injective_id fun _ _ _ ↦ id

variable (κ) in
/-- The entries in the first columns of the letters with a given sign. -/
abbrev signEntries (s : ℤˣ) (a : W.Vertex) : Set (Fin N × Fin N) :=
  kernelEntries κ ({t | σ t = s}.indicator A) a

/-- Every letter has one of the two signs. -/
theorem indicator_sign (t : ι) :
    {t | σ t = -1}.indicator A t = 0 ∧ {t | σ t = 1}.indicator A t = A t ∨
      {t | σ t = -1}.indicator A t = A t ∧ {t | σ t = 1}.indicator A t = 0 := by
  obtain h | h := Int.units_eq_one_or (σ t) <;> simp [Set.indicator, h]

theorem indicator_one : {t | (1 : ι → ℤˣ) t = 1}.indicator A = A :=
  Set.indicator_eq_self.2 fun _ _ ↦ rfl

/-- The entries of square blocks lie in the blocks of the vertices. -/
theorem vertex_eq_of_mem_kernelEntries (a : W.Vertex) :
    ∀ p ∈ kernelEntries κ A a, W.vertex a p.1 = W.vertex a p.2 := by
  rintro ⟨_, _⟩ ⟨t, rfl, ⟨i, rfl⟩, j, -, rfl⟩
  exact (κ t).vertex_eq i j

variable (κ) in
/-- The zeros of the entries for all letters. -/
theorem isUnion_signEntries (k : Type) [Field k] :
    IsUnion (entryOpen (W := W) (kernelEntries κ A) k)
      (entryOpen (W := W) (signEntries κ A σ (-1)) k)
      (entryOpen (W := W) (signEntries κ A σ 1) k) :=
  isUnion_nonzeroPart _ _ _ (kernelEntries_union (κ := κ) (indicator_sign A σ))

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)

/-- The points where the entries for letters with a given sign have no common zero. -/
theorem mem_levelOpen_iff {k : Type} [Field k] (s : ℤˣ) (R : Type) [CommRing R] [Algebra k R]
    (x : (W.flags.stack k).Points R) : x ∈ (entryOpen (W := W) (signEntries κ A σ s) k).1 R ↔
      ((flagsToKernel κ A).map k).onPoints x ∈ (levelOpen k hκ σ A s).1 R :=
  mem_nonzeroPart_iff (flagsToKernel κ A) (isBlockUnion_kernelEntries_of_eq_or A hκ
    (J := {t | σ t = s}.indicator A) fun t ↦ Set.indicator_eq_zero_or_self _ _ t)
    (isBlockUnion_flags (W := W) (signEntries κ A σ s))
      (fun b _ ↦ ⟨fun hp ↦ ⟨b, rfl, hp⟩, fun ⟨_, ha, hp⟩ ↦ ha ▸ hp⟩) R x

/-- The points where the entries for all letters have no common zero. -/
theorem mem_levelOpen_one_iff {k : Type} [Field k] (R : Type) [CommRing R] [Algebra k R]
    (x : (W.flags.stack k).Points R) : x ∈ (entryOpen (W := W) (kernelEntries κ A) k).1 R ↔
      ((flagsToKernel κ A).map k).onPoints x ∈ (levelOpen k hκ 1 A 1).1 R :=
  mem_nonzeroPart_iff (flagsToKernel κ A) (isBlockUnion_kernelEntries_of_eq_or A hκ
    (J := {t | (1 : ι → ℤˣ) t = 1}.indicator A) fun t ↦ Set.indicator_eq_zero_or_self _ _ t)
    (isBlockUnion_flags (W := W) (kernelEntries κ A)) (fun b _ ↦
      ⟨fun hp ↦ ⟨b, rfl, (indicator_one A).symm ▸ hp⟩,
        fun ⟨_, ha, hp⟩ ↦ ha ▸ (indicator_one A) ▸ hp⟩) R x

/-- The quotient stack where all strands are divided lies over the one for given levels. -/
theorem isOver_flagsToKernel (k : Type) [Field k] :
    (kernelOver k hκ σ A).IsOver ((flagsToKernel κ A).map k)
      (entryOpen (W := W) (signEntries κ A σ (-1)) k)
      (entryOpen (W := W) (signEntries κ A σ 1) k) where
  isSmooth := isSmooth_flagsToKernel κ A k
  mem_support R _ _ x := (mem_levelOpen_iff A σ hκ (-1) R x).1
  mem_closed R _ _ x := (mem_levelOpen_iff A σ hκ 1 R x).2

variable [Finite W.Vertex] {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {r : ℕ} (hr : Nat.card (EntriesIn (signEntries κ A σ (-1))) = r)
  {b b' : ℤ} (h : b + r = b')

/-- The map to the sections with support that the Thom class gives. -/
def levelLift : (Charts.closedPart F ℤ_[ℓ] (entryOpen (W := W) (kernelEntries κ A) k) false).obj
      (constantTwist F ℓ (W.flags.stack k) b) ⟶
    (sectionsOn F ℓ (entryOpen (W := W) (signEntries κ A σ (-1)) k)
      (entryOpen (W := W) (signEntries κ A σ 1) k)).obj (constantTwist F ℓ (W.flags.stack k) b') :=
  (isUnion_signEntries κ A σ k).closedLift (entryThom (vertex_eq_of_mem_kernelEntries _) c hr h)

variable [Finite W.Edge]

include hκ in
/-- The map is an isomorphism. -/
theorem isIso_levelLift : IsIso (levelLift (F := F) A σ c hr h) := by
  have hs (s : ℤˣ) : ∀ a, ∀ p ∈ signEntries κ A σ s a, W.vertex a p.1 = W.vertex a p.2 :=
    vertex_eq_of_mem_kernelEntries _
  have hu (a : W.Vertex) : signEntries κ A σ 1 a ∪ signEntries κ A σ (-1) a = kernelEntries κ A a :=
    (Set.union_comm _ _).trans (kernelEntries_union (indicator_sign A σ) a)
  have hn := (natCard_entriesIn hu (disjoint_kernelEntries (κ := κ) hκ fun t ↦
    (indicator_sign A σ t).symm.imp And.right And.left)).trans (congrArg (_ + ·) hr)
  have key := closedPair_comp_entryThom (F := F) (vertex_eq_of_mem_kernelEntries (κ := κ) A) c hn
    (b := b) (by push_cast; lia) (hs 1) (hs (-1)) hu rfl hr (b' := b' + _) rfl h
  refine IsUnion.isIso_closedLift _ (x' := entryThom (hs 1) c rfl rfl)
    (isIso_map_entryThom (hs 1) c _ _) ?_
  exact (congrArg (fun g ↦ IsIso ((Charts.closedPart F ℤ_[ℓ] (entryOpen (W := W) (kernelEntries κ A)
    k) true).map g)) key).mpr (isIso_map_entryThom _ c _ _)

/-- The map comes from an isomorphism. -/
theorem exists_levelIso [Fintype ι] (hA : ∀ t, A t ≤ m t) :
    ∃ e : (Charts.closedPart F ℤ_[ℓ] (levelOpen k hκ 1 A 1) false).obj
          (constantTwist F ℓ (kernelOver k hκ σ A).source b) ≅
        ((kernelOver k hκ σ A).sections F ℓ).obj
          (constantTwist F ℓ (kernelOver k hκ σ A).source b'),
      (isOver_flagsToKernel A σ hκ k).Lifts (fun R _ _ x ↦ (mem_levelOpen_one_iff A hκ R x).2)
        e.hom (levelLift A σ c hr h) := by
  have h₁ := isIso_levelLift (F := F) A σ hκ c hr h
  have : Finite (kernelWeb κ A).Vertex := ‹Finite W.Vertex›
  have : Finite (kernelWeb κ A).Edge := ‹Finite W.Edge›
  have : Finite W.flags.Edge := ‹Finite W.Edge›
  have hJ := isBlockUnion_kernelEntries_of_eq_or A hκ (J := {t | (1 : ι → ℤˣ) t = 1}.indicator A)
    fun t ↦ Set.indicator_eq_zero_or_self _ _ t
  have w := nonempty_sections_constantTwist_iso (F := F) (ℓ := ℓ) (σ := σ) hκ hA hJ
    (fun a ↦ congrArg (kernelEntries κ · a) (indicator_one A)) (U := levelOpen k hκ 1 A 1) rfl
    ((natCard_kernelEntries hκ fun t ↦ (Set.indicator_le_self _ _ t).trans (hA t)).symm.trans hr) h
  exact exists_iso_sections (isOver_flagsToKernel A σ hκ k)
    (fun R _ _ x ↦ (mem_levelOpen_iff A σ hκ (-1) R x).2)
    (fun R _ _ x ↦ (mem_levelOpen_iff A σ hκ 1 R x).1) (mem_levelOpen_one_iff A hκ)
    (Web.Hom.bijective_onPoints (f := flagsToKernel κ A) (fun _ _ _ ↦ id) Function.bijective_id)
    ((kernelWeb κ A).isConnectedCover_fromSpace k F) (W.flags.isConnectedCover_fromSpace k F)
    (isComplement_nonzeroPart hJ) (w.map Iso.symm) (@asIso _ _ _ _ _ h₁)

end FurtherNotions.WebsterWilliamson
