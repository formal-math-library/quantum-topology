/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Entry
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Sum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.MarkSum

/-!
# The matrix of a cobordism without graph

An X-cobordism is a coloured cut graph with no coupons.  With the triangles of marks of its bases
on the boundary, its matrix has the values of fillings as entries.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.empty`: the empty graph.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.ofXCobordism`: a cobordism without graph.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.entry_ofXCobordism`: the entries of its matrix.
-/

open Function Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT
  HQFT.StateSum DefectTQFT
open CenterInduction TensorCat.Grading TensorCat.Grading.GCentre CategoryTheory.PivotalCategoryB
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The empty graph. -/
def CutGraph.empty (W : HQFT.Cobordism.{0} 2) : CutGraph W where
  coupons := 0
  size := Fin.elim0
  size_pos c := c.elim0
  perm := 1
  cut := ∅
  coupon := Fin.elim0
  arc a := a.1.elim0
  isThick_coupon c := c.elim0
  isThick_arc a := a.1.elim0
  arc_eq a := a.1.elim0
  arc_start a := a.1.elim0
  arc_end a := a.1.elim0
  coupon_disjoint c := c.elim0
  arc_disjoint a := a.1.elim0
  cut_disjoint a := a.1.elim0
  arc_coupon a := a.1.elim0

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

namespace ColouredCutGraph

section

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] (S : BraidedGCrossed k G B) (φ : FundamentalGroup.Concat X x ≃* G)

/-- An X-cobordism as a coloured graph without coupons. -/
def ofXCobordism (W : XCobordism.{0} X x 2) : ColouredCutGraph S φ where
  space := W.toCobordism
  graph := .empty W.toCobordism
  map := W.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  colouring :=
    { strandTrack := fun r => r.1.1.1.elim0
      couponTrack := fun c => c.elim0
      degree := fun r => r.1.1.1.elim0
      degree_eq := fun r => r.1.1.1.elim0
      colour := fun r => r.1.1.1.elim0
      colour_mem := fun r => r.1.1.1.elim0
      inElem := fun c => c.elim0
      inElem_eq := fun c => c.elim0
      outElem := fun c => c.elim0
      outElem_eq := fun c => c.elim0
      hom := fun c => c.elim0 }

end

variable (W : XCobordism.{0} X x 2) {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}

/-- The triangles of a mark of the incoming base, in the cobordism. -/
def inFace (r : m₀.T.Simplex 2) : C(stdSimplex ℝ (Fin 3), W.W) :=
  (⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩ : C(_, W.W)).comp r.toSingular

/-- The triangles of a mark of the outgoing base, in the cobordism. -/
def outFace (r : m₁.T.Simplex 2) : C(stdSimplex ℝ (Fin 3), W.W) :=
  (⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩ : C(_, W.W)).comp r.toSingular

/-- The region of a cobordism with marks is regular. -/
theorem isRegular_ofXCobordism {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] (S : BraidedGCrossed k G B) (φ : FundamentalGroup.Concat X x ≃* G)
    (η : ∀ q, Path ((ofXCobordism S φ W).map q) x) :
    ((ofXCobordism S φ W).region (Sum.elim (inFace W (m₀ := m₀)) (outFace W (m₁ := m₁)))
      η).IsRegular := by
  have : IsEmpty (ofXCobordism S φ W).graph.End := ⟨fun a => a.1.1.1.elim0⟩
  obtain ⟨p₀, mate₀, h₀⟩ := exists_isTilePattern m₀.isOfClass
    (toClosedSurface W.xBase₀).orientation (fun a : Empty => a.elim) (fun a => a.elim)
    (fun a => a.1.elim)
  obtain ⟨p₁, mate₁, h₁⟩ := exists_isTilePattern m₁.isOfClass
    (toClosedSurface W.xBase₁).orientation (fun a : Empty => a.elim) (fun a => a.elim)
    (fun a => a.1.elim)
  have h := (h₀.sum h₁).rename (Equiv.equivOfIsEmpty (ofXCobordism S φ W).graph.End _)
  let place : C(W.base₀.M ⊕ W.base₁.M, W.W) :=
    ⟨Sum.elim W.incl₀ W.incl₁, W.isClosedEmbedding₀.continuous.sumElim
      W.isClosedEmbedding₁.continuous⟩
  have hf : Sum.elim (inFace W (m₀ := m₀)) (outFace W (m₁ := m₁)) = fun t => place.comp
      (Sum.elim (fun r => (⟨.inl, continuous_inl⟩ : C(_, W.base₀.M ⊕ W.base₁.M)).comp r.toSingular)
        (fun r => (⟨.inr, continuous_inr⟩ : C(_, W.base₀.M ⊕ W.base₁.M)).comp r.toSingular) t) := by
    funext t
    cases t <;> rfl
  refine (congrArg (fun f => ((ofXCobordism S φ W).region f η).IsRegular) hf).mpr
    (isRegular_region _ (place := place) ?_ ?_ isEmptyElim ((congrArg
      (fun ε => IsTilePattern _ ε _ _ _ _) (funext isEmptyElim)).mp h) η)
  · exact W.isClosedEmbedding₀.injective.sumElim W.isClosedEmbedding₁.injective fun p q h =>
      disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ ⟨q, h.symm⟩
  · exact (Sum.elim_range _ _).trans W.range_union

section Value

attribute [local instance] leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ}
  [IsIdempotentComplete C] [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The weight of the empty graph is one. -/
theorem weight_ofXCobordism
    (D : (ofXCobordism (Crossing.structure' hγ.anchor cr) φ W).Splits R)
    (m : (ofXCobordism (Crossing.structure' hγ.anchor cr) φ W).CutSlits R)
    (χ : W.W → R.Label) (s : W.W → ℕ) :
    (ofXCobordism (Crossing.structure' hγ.anchor cr) φ W).weight D m χ s = 1 := by
  classical
  have h₀ : IsEmpty (ofXCobordism (Crossing.structure' hγ.anchor cr) φ W).graph.Strand :=
    ⟨fun r => r.1.1.1.elim0⟩
  have h₁ : IsEmpty (Fin (ofXCobordism (Crossing.structure' hγ.anchor cr) φ W).graph.coupons) :=
    inferInstanceAs (IsEmpty (Fin 0))
  refine (Fintype.sum_subsingleton _ fun r => isEmptyElim r.1).trans ?_
  simp [slitWeight]

variable {n : G → ℕ} {S : ∀ a, Fin (n a) → C} (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
  [Nonempty (Reps.ofFamily hγ n S hS).Label]
  [∀ (g : G) (V : C), HasBiproduct (summand ((Reps.ofFamily hγ n S hS).S g)
    (duals ((Reps.ofFamily hγ n S hS).S g)) V)]

/-- **The matrix of a cobordism without graph** has the values of fillings as entries. -/
theorem entry_ofXCobordism (hD : categoryDim k (S 1) ≠ 0)
    (D : (ofXCobordism (Crossing.structure' hγ.anchor cr) φ W).Splits (Reps.ofFamily hγ n S hS))
    (m : (ofXCobordism (Crossing.structure' hγ.anchor cr) φ W).CutSlits (Reps.ofFamily hγ n S hS))
    (η : ∀ q, Path ((ofXCobordism (Crossing.structure' hγ.anchor cr) φ W).map q) x)
    (hη₀ : ∀ v h', ∃ h : W.xBase₀.charMap (m₀.T.vertex v) = W.charMap (W.incl₀ (m₀.T.vertex v)),
      ((η ⟨W.incl₀ (m₀.T.vertex v), h'⟩).cast h rfl).Homotopic (m₀.path v))
    (hη₁ : ∀ v h', ∃ h : W.xBase₁.charMap (m₁.T.vertex v) = W.charMap (W.incl₁ (m₁.T.vertex v)),
      ((η ⟨W.incl₁ (m₁.T.vertex v), h'⟩).cast h rfl).Homotopic (m₁.path v))
    (F : Filling W m₀ m₁) (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS))
    (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS)) :
    (ofXCobordism (Crossing.structure' hγ.anchor cr) φ W).entry D m (inFace W (m₀ := m₀))
        (outFace W (m₁ := m₁)) η (markColouring m₁ φ _ c₁) (markColouring m₀ φ _ c₀) =
      F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ := by
  let R := Reps.ofFamily hγ n S hS
  let P := ofXCobordism (Crossing.structure' hγ.anchor cr) φ W
  have hsup : P.graph.support = ∅ := eq_empty_of_forall_notMem fun p h => by
    rcases h with h | h
    exacts [(mem_iUnion.1 h).choose.elim0, (mem_iUnion.1 h).choose.1.elim0]
  have hext : P.graph.exterior = univ := by
    refine (congrArg (fun A => (interior A)ᶜ) (eq_empty_of_forall_notMem fun q h => ?_)).trans
      (by rw [interior_empty, compl_empty])
    rcases h with h | h
    exacts [(mem_iUnion.1 h).choose.elim0, (mem_iUnion.1 h).choose.1.elim0]
  refine Eq.trans ?_ (Region.sum_markFrozen (φ := φ) hS hD hext hsup (fun _ => rfl) hη₀ hη₁ ?_
    (isRegular_ofXCobordism W (m₀ := m₀) (m₁ := m₁) (Crossing.structure' hγ.anchor cr) φ η) F c₀ c₁)
  · let Q := P.region (Sum.elim (inFace W (m₀ := m₀)) (outFace W (m₁ := m₁))) η
    refine congrArg (_ * ·) (congrArg (Q.sum φ R) (funext₂ fun χ s => ?_))
    rw [weight_ofXCobordism W D m χ s, mul_one]
    exact ite_mul_ite_eq_markFrozen (isMarkValue_iff m₁ φ R W.incl₁ c₁ χ s)
      (isMarkValue_iff m₀ φ R W.incl₀ c₀ χ s)
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨i | r | r, rfl⟩
      exacts [i.1.elim0, .inl ⟨r, rfl⟩, .inr ⟨r, rfl⟩]
    · rintro _ ⟨r, rfl⟩
      exact ⟨.inr (.inl r), rfl⟩
    · rintro _ ⟨r, rfl⟩
      exact ⟨.inr (.inr r), rfl⟩

end Value

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
