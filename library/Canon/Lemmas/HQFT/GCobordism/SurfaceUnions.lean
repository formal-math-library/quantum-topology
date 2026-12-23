/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.DisjointSum
import Canon.Lemmas.HQFT.GCobordism.Basic
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Maps
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Gluing

/-!
# Disjoint unions of homotopy X-manifolds

## Main definitions

* `HQFT.HomotopyXManifold.sum S T`: the disjoint union.
* `HQFT.HomotopyXManifold.empty`: the empty one.
* `HQFT.HomotopyXManifold.XHomeomorph.sumCongr` and the associativity, symmetry and units of the
  disjoint union.
-/

open scoped Manifold ContDiff
open Set Topology FieldTheoryResults.HQFTUnique

universe v

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

namespace ManifoldOrientation

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A B C : Type} [TopologicalSpace A] [ChartedSpace H A]
  [IsManifold I ∞ A] [TopologicalSpace B] [ChartedSpace H B]

/-- Forgetting an empty second piece of a disjoint union preserves the orientations. -/
theorem isPreserving_sumEmpty [IsEmpty B] (o : ManifoldOrientation I A)
    (o' : ManifoldOrientation I B) :
    (o.sum o').IsPreserving o (Diffeomorph.sumEmpty I A ∞ : A ⊕ B → A) := by
  have h : (Diffeomorph.sumEmpty I A ∞ : A ⊕ B → A) = Sum.elim id isEmptyElim := by
    funext p
    rcases p with a | a
    exacts [rfl, isEmptyElim a]
  rw [h]
  exact isPreserving_sumElim
    (fun m => h ▸ (Diffeomorph.sumEmpty I A ∞ (M' := B)).mdifferentiable (by simp) m)
    o.isPreserving_id fun b => isEmptyElim b

variable [IsManifold I ∞ B] [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]

/-- The regrouping of the three pieces of a disjoint union preserves the orientations. -/
theorem isPreserving_sumAssoc (o : ManifoldOrientation I A) (o' : ManifoldOrientation I B)
    (o'' : ManifoldOrientation I C) : ((o.sum o').sum o'').IsPreserving (o.sum (o'.sum o''))
      (Diffeomorph.sumAssoc I A ∞ B C) :=
  isPreserving_sumElim (fun m => (Diffeomorph.sumAssoc I A ∞ B C).mdifferentiable (by simp) m)
    (isPreserving_sumElim
      (fun m => (contMDiff_id.sumMap ContMDiff.inl :
        ContMDiff I I ∞ (Sum.map id Sum.inl : A ⊕ B → A ⊕ (B ⊕ C))).mdifferentiable (by simp) m)
      (o.isPreserving_inl (o'.sum o''))
      ((o.isPreserving_inr (o'.sum o'')).comp (o'.isPreserving_inl o'')
        (fun _ => (isLocalDiffeomorph_inr _).mdifferentiableAt (by decide))
        fun _ => (isLocalDiffeomorph_inl _).mdifferentiableAt (by decide)))
    ((o.isPreserving_inr (o'.sum o'')).comp (o'.isPreserving_inr o'')
      (fun _ => (isLocalDiffeomorph_inr _).mdifferentiableAt (by decide))
      fun _ => (isLocalDiffeomorph_inr _).mdifferentiableAt (by decide))

end ManifoldOrientation

section Classes

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {P : Set A} {Q : Set B}

/-- The map of pairs on a disjoint union. -/
def BasedMap.sum (g : BasedMap X x A P) (g' : BasedMap X x B Q) :
    BasedMap X x (A ⊕ B) (Sum.inl '' P ∪ Sum.inr '' Q) :=
  ⟨⟨Sum.elim g.1 g'.1, g.1.continuous.sumElim g'.1.continuous⟩, by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    exacts [g.2 p hp, g'.2 p hp]⟩

/-- Homotopies on both pieces of a disjoint union. -/
theorem homotopicRel_sum {Y : Type*} [TopologicalSpace Y] {g h : C(A ⊕ B, Y)}
    (h₀ : (g.comp ⟨Sum.inl, continuous_inl⟩).HomotopicRel (h.comp ⟨Sum.inl, continuous_inl⟩) P)
    (h₁ : (g.comp ⟨Sum.inr, continuous_inr⟩).HomotopicRel (h.comp ⟨Sum.inr, continuous_inr⟩) Q) :
    g.HomotopicRel h (Sum.inl '' P ∪ Sum.inr '' Q) := by
  obtain ⟨F⟩ := h₀
  obtain ⟨F'⟩ := h₁
  exact Supplements.GraphHQFT.homotopicRel_of_agree (i := ⟨Sum.inl, continuous_inl⟩)
    (j := ⟨Sum.inr, continuous_inr⟩) .inl .inr range_inl_union_range_inr F F'
    fun _ _ _ h => (Sum.inl_ne_inr h).elim

/-- The class of maps on a disjoint union with given classes on both pieces. -/
def BasedMap.HomotopyClass.sum : HomotopyClass X x A P → HomotopyClass X x B Q →
    HomotopyClass X x (A ⊕ B) (Sum.inl '' P ∪ Sum.inr '' Q) :=
  Quotient.map₂ BasedMap.sum fun _ _ h _ _ h' => homotopicRel_sum h h'

end Classes

namespace HomotopyXManifold

/-- The disjoint union of two homotopy X-manifolds. -/
def sum (S T : HomotopyXManifold.{0} X x n) : HomotopyXManifold.{0} X x n :=
  { sumPointed S.toPointedClosedManifold T.toPointedClosedManifold with
    charClass := S.charClass.sum T.charClass }

/-- The empty homotopy X-manifold. -/
def empty (X : Type v) [TopologicalSpace X] (x : X) (n : ℕ) : HomotopyXManifold.{0} X x n :=
  (Model.emptyX X x n).toHomotopy

/-- The empty homotopy X-manifold has no points. -/
instance (n : ℕ) : IsEmpty (empty X x n).M :=
  inferInstanceAs (IsEmpty (Model.emptyX X x n).M)

namespace XHomeomorph

variable {R S T R' S' T' : HomotopyXManifold.{0} X x n}

/-- The disjoint union of two X-homeomorphisms. -/
def sumCongr (e : S.XHomeomorph S') (f : T.XHomeomorph T') : (S.sum T).XHomeomorph (S'.sum T') where
  toDiffeomorph := e.toDiffeomorph.sumCongr f.toDiffeomorph
  isPreserving := isPreserving_sumElim
    (fun m => (e.toDiffeomorph.sumCongr f.toDiffeomorph).mdifferentiable (by simp) m)
    ((S'.orientation.isPreserving_inl T'.orientation).comp e.isPreserving
      (fun m => (isLocalDiffeomorph_inl m).mdifferentiableAt (by decide))
      fun m => e.toDiffeomorph.mdifferentiable (by simp) m)
    ((S'.orientation.isPreserving_inr T'.orientation).comp f.isPreserving
      (fun m => (isLocalDiffeomorph_inr m).mdifferentiableAt (by decide))
      fun m => f.toDiffeomorph.mdifferentiable (by simp) m)
  image_basepoints := by
    change Sum.map e.toDiffeomorph f.toDiffeomorph '' (Sum.inl '' S.basepoints ∪
      Sum.inr '' T.basepoints) = Sum.inl '' S'.basepoints ∪ Sum.inr '' T'.basepoints
    rw [← e.image_basepoints, ← f.image_basepoints, image_union, image_image, image_image,
      image_image, image_image]
    rfl
  charClass_comp := by
    change BasedMap.HomotopyClass.comap _ _ (S'.charClass.sum T'.charClass) =
      S.charClass.sum T.charClass
    rw [← e.charClass_comp, ← f.charClass_comp]
    obtain ⟨g, hg⟩ := Quotient.exists_rep S'.charClass
    obtain ⟨g', hg'⟩ := Quotient.exists_rep T'.charClass
    rw [← hg, ← hg']
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext (by
      rintro (m | m) <;> rfl)))

variable (R S T)

/-- The exchange of the two pieces of a disjoint union. -/
def sumComm : (S.sum T).XHomeomorph (T.sum S) where
  toDiffeomorph := Diffeomorph.sumComm (𝓡 n) S.M ∞ T.M
  isPreserving := S.orientation.isPreserving_swap T.orientation
  image_basepoints := by
    change Sum.swap '' (Sum.inl '' S.basepoints ∪ Sum.inr '' T.basepoints) =
      Sum.inl '' T.basepoints ∪ Sum.inr '' S.basepoints
    rw [image_union, image_image, image_image, union_comm]
    rfl
  charClass_comp := by
    change BasedMap.HomotopyClass.comap _ _ (T.charClass.sum S.charClass) =
      S.charClass.sum T.charClass
    obtain ⟨g, hg⟩ := Quotient.exists_rep S.charClass
    obtain ⟨g', hg'⟩ := Quotient.exists_rep T.charClass
    rw [← hg, ← hg']
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext (by
      rintro (m | m) <;> rfl)))

/-- The regrouping of the three pieces of a disjoint union. -/
def sumAssoc : ((R.sum S).sum T).XHomeomorph (R.sum (S.sum T)) where
  toDiffeomorph := Diffeomorph.sumAssoc (𝓡 n) R.M ∞ S.M T.M
  isPreserving := R.orientation.isPreserving_sumAssoc S.orientation T.orientation
  image_basepoints := by
    change Equiv.sumAssoc R.M S.M T.M '' (Sum.inl '' (Sum.inl '' R.basepoints ∪
        Sum.inr '' S.basepoints) ∪ Sum.inr '' T.basepoints) =
      Sum.inl '' R.basepoints ∪ Sum.inr '' (Sum.inl '' S.basepoints ∪ Sum.inr '' T.basepoints)
    simp only [image_union, image_image, union_assoc]
    rfl
  charClass_comp := by
    change BasedMap.HomotopyClass.comap _ _ (R.charClass.sum (S.charClass.sum T.charClass)) =
      (R.charClass.sum S.charClass).sum T.charClass
    obtain ⟨g, hg⟩ := Quotient.exists_rep R.charClass
    obtain ⟨g', hg'⟩ := Quotient.exists_rep S.charClass
    obtain ⟨g'', hg''⟩ := Quotient.exists_rep T.charClass
    rw [← hg, ← hg', ← hg'']
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext (by
      rintro ((m | m) | m) <;> rfl)))

/-- Forgetting an empty second piece. -/
def sumEmpty : (S.sum (empty X x n)).XHomeomorph S where
  toDiffeomorph := Diffeomorph.sumEmpty (M' := (empty X x n).M) (𝓡 n) S.M ∞
  isPreserving := S.orientation.isPreserving_sumEmpty (empty X x n).orientation
  image_basepoints := by
    show Equiv.sumEmpty S.M (empty X x n).M ''
      (Sum.inl '' S.basepoints ∪ Sum.inr '' (empty X x n).basepoints) = S.basepoints
    rw [image_union, image_image, image_image]
    simp [Set.eq_empty_of_isEmpty]
  charClass_comp := by
    change BasedMap.HomotopyClass.comap _ _ S.charClass = S.charClass.sum (empty X x n).charClass
    obtain ⟨g, hg⟩ := Quotient.exists_rep S.charClass
    rw [← hg]
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext (by
      rintro (m | m)
      · rfl
      · exact isEmptyElim (α := (empty X x n).M) m)))

/-- Forgetting an empty first piece. -/
def emptySum : ((empty X x n).sum S).XHomeomorph S :=
  (sumComm (empty X x n) S).trans (sumEmpty S)

end XHomeomorph

end HomotopyXManifold

end HQFT

end
