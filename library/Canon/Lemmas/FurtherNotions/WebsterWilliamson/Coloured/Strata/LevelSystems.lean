import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.StratumLevels

/-!
# Systems of classes with support on a stratum

Let all letters of a coloured diagram have the sign `-1`, and let their square blocks have constant
ranks on a locally closed substack. Consider the maps from a shift of a sheaf on it to the pieces of
the weight filtration, after all strands are divided. Let there be a homomorphism from them to a
module, that takes the products with Chern classes to those with elements of the ring. If the
elements for each letter have the properties of Chern classes, then the maps form systems of classes
with support.

## Main definition

* `FurtherNotions.WebsterWilliamson.levelClasses hκ φ A`: the homomorphism from the maps to a piece.

## Main results

* `FurtherNotions.WebsterWilliamson.isLevelSystem_levelClasses`: the systems.
* `FurtherNotions.WebsterWilliamson.injective_levelClasses`: the homomorphism is injective.
-/

universe w v

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Web WebsterWilliamson.Schur
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open ClosedOver

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {W : Web N} {ι : Type}
  {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
  {M : Type*} [AddCommGroup M]

/-- The maps to a piece as elements of a group, that contains the maps where all strands are
divided. -/
def levelClasses {X : Plus (Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))}
    (φ : Maps F ℓ X (flagsOver W k) →+ M) (A : ι → ℕ) : Maps F ℓ X (kernelOver k hκ (-1) A) →+ M :=
  φ.comp (flagsToLevel hκ fun _ ↦ rfl).pullMaps

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F] [DecidableEq ι] [Finite W.Vertex] [Finite W.Edge]
  (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ)
  {U V : OpenPart (W.stack k)} {r : ι → ℕ}
  (hr : ∀ t (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
    (matrixStack.points L (((κ t).map k).onPoints x)).rank = r t)
  {X : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])}
  (hX : stratumSheaves F ℤ_[ℓ] U V X) {i : ℤ} {R : Type*} [CommRing R] [Module R M]
  {φ : Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧) (flagsOver W k) →+ M} {x : ι → ℕ → R}
  (hx : ∀ t (n : Fin (m t)) e u, φ (mulMaps c (P := flagsOver W k) (columnCharacter κ n k) e u) =
    x t n ^ e • φ u)

include hr hX hx

/-- The maps to the pieces for all levels of a letter are a system of classes with support. -/
theorem isLevelSystem_levelClasses {t : ι} {A : ι → ℕ} {M₀ : Type*} [AddCommGroup M₀] {G : M₀ →+ M}
    {Q : ℕ → AddSubgroup M} (h : IsSchurSystem (m t) (x t) G Q)
    (hQ : ∀ n ≤ m t, ∀ u, levelClasses hκ φ (Function.update A t n) u ∈ Q n)
    (h₀ : Function.Injective (levelClasses hκ φ (Function.update A t 0))) :
    IsLevelSystem (m t) (r t) (x t) G Q (fun n ↦ levelClasses hκ φ (Function.update A t n))
      (levelStep c hκ hs hN (σ := -1) (t := t) rfl _ A) where
  __ := h
  mem hn := hQ _ hn
  injective := h₀
  exists_coefficient {n} hn u := by
    obtain ⟨a, ha, h'⟩ :=
      exists_pullMaps_flagsToLevel_eq (n := ⟨n, hn⟩) c hκ hs (hr t) hX hN u
    refine ⟨a, (congrArg φ ha).trans ((map_sum φ _ _).trans ?_), h'⟩
    exact Finset.sum_congr rfl fun e _ ↦ hx t ⟨n, hn⟩ e _
  exists_support {n} hn y := by
    obtain ⟨w, v, h'⟩ :=
      exists_mulMaps_pullMaps_flagsToLevel_eq (n := ⟨n, hn⟩) c hκ hs (hr t) hX (m t - 1) y
    refine ⟨w, v, (hx t ⟨n, hn⟩ _ _).symm.trans ((congrArg φ h').trans ((map_add φ _ _).trans
      (congrArg₂ _ ((map_sum φ _ _).trans ?_) ((map_sum φ _ _).trans ?_))))⟩
    · exact Finset.sum_congr rfl fun e _ ↦ hx t ⟨n, hn⟩ e _
    · exact Finset.sum_congr rfl fun e _ ↦ hx t ⟨n, hn⟩ e _

include hs hN

/-- If the maps for the level zero of all letters are determined by their classes, then those for
all levels are. -/
theorem injective_levelClasses [Finite ι]
    (h : ∀ t A, (∀ s, A s ≤ m s) → ∃ (M₀ : Type v) (_ : AddCommGroup M₀) (G : M₀ →+ M)
      (Q : ℕ → AddSubgroup M), IsSchurSystem (m t) (x t) G Q ∧
        ∀ n ≤ m t, ∀ u, levelClasses hκ φ (Function.update A t n) u ∈ Q n)
    (h₀ : Function.Injective (levelClasses hκ φ 0)) {A : ι → ℕ} (hA : ∀ s, A s ≤ m s) :
    Function.Injective (levelClasses hκ φ A) := by
  induction A using WellFoundedLT.induction with
  | ind A ih =>
    by_cases h' : A = 0
    · rwa [h']
    obtain ⟨t, ht⟩ := Function.ne_iff.1 h'
    have hA' : Function.update A t 0 < A := update_lt_self_iff.2 (Nat.pos_of_ne_zero ht)
    obtain ⟨M₀, _, G, Q, h₁, h₂⟩ := h t A hA
    have h₃ := isLevelSystem_levelClasses hκ c hs hN hr hX hx h₁ h₂
      (ih _ hA' fun s ↦ (hA'.le s).trans (hA s))
    have h₄ : Function.Injective (levelClasses hκ φ (Function.update A t (A t))) :=
      (injective_iff_map_eq_zero _).2 fun u hu ↦
        h₃.eq_zero_of_mem_smallSchur (hA t) (hu ▸ zero_mem _)
    rwa [Function.update_eq_self] at h₄

end FurtherNotions.WebsterWilliamson
