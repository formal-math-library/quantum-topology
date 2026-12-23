/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Theory
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Choice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.EmptyGraph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.MarkPath

/-!
# Marks as frames of surfaces without marked points

The triangles and paths of a mark of an X-surface are a frame of the surface as a coloured surface
without marked points.  Its states are the colourings of the mark, and the matrix of a cobordism
without graph in two such frames has the values of fillings as entries.

## Main definitions

* `FurtherTheorems.GraphHQFT.markFrame`: the frame of a mark.
* `FurtherTheorems.GraphHQFT.markState`: its states.
* `FurtherTheorems.GraphHQFT.CutBordism.ofXCobordism`: a cobordism without graph.

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.mat_ofXCobordism`: the matrix of a cobordism without graph.
-/

open Function Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT
  HQFT.StateSum DefectTQFT FieldTheoryResults.DeltaSurface
open CenterInduction TensorCat.Grading TensorCat.Grading.GCentre
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {N : XManifold.{0} X x 2} (m : Mark x N)
  {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

section Pattern

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] (S : BraidedGCrossed k G B)

instance : IsEmpty (Fin (LabelledSurface.ofXManifold S φ N).marks) :=
  inferInstanceAs (IsEmpty (Fin 0))

/-- The triangles of a mark are a pattern on the surface as a coloured surface. -/
theorem exists_isTilePattern_ofXManifold : ∃ (positive : m.T.Simplex 2 → Bool)
    (mate : m.T.Simplex 2 × Fin 3 → Option (m.T.Simplex 2 × Fin 3)),
    IsTilePattern (LabelledSurface.ofXManifold S φ N).tile
      (LabelledSurface.ofXManifold S φ N).sign TriangulationB.Simplex.toSingular positive mate
        fun b => b.1.elim0 :=
  exists_isTilePattern m.isOfClass (toClosedSurface N).orientation _ _ _

end Pattern

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C} {M : XManifold.{0} X x 2}
  (R : Reps k γ)

variable (S : BraidedGCrossed k G γ.GCentre)
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

/-- **The frame of a mark.** -/
def markFrame : Frame (LabelledSurface.ofXManifold S φ N) R where
  Tri := m.T.Simplex 2
  finite := inferInstance
  tri r := r.toSingular
  positive := (exists_isTilePattern_ofXManifold m φ S).choose
  mate := (exists_isTilePattern_ofXManifold m φ S).choose_spec.choose
  side b := b.1.elim0
  isTilePattern := (exists_isTilePattern_ofXManifold m φ S).choose_spec.choose_spec
  path q := markPath m q.1
  path_corner a := a.elim0
  split a := a.elim0

theorem degree_markFrame : (markFrame m φ R S).degree = markDegree m φ :=
  funext₂ (deg_edgeCurve m φ)

/-- **The states of the frame of a mark** are the colourings of the mark. -/
def markState : (markFrame m φ R S).State ≃ m.Col φ R :=
  (Equiv.prodUnique _ _).trans
    ((Equiv.cast (congrArg (fun d => Colouring (fun r : m.T.Simplex 2 => r.toSingular) d R)
      (degree_markFrame m φ R S))).trans (markColouring m φ R).symm)

theorem label_markState (i : (markFrame m φ R S).State) :
    (markColouring m φ R (markState m φ R S i)).label = i.1.label := by
  have key : ∀ {d d' : m.T.Simplex 2 → Fin 3 → G} (h : d = d')
      (c : Colouring (fun r : m.T.Simplex 2 => r.toSingular) d R),
      (cast (congrArg (fun d => Colouring (fun r : m.T.Simplex 2 => r.toSingular) d R) h) c).label =
        c.label := by
    rintro d _ rfl c
    rfl
  exact (congrArg Colouring.label ((markColouring m φ R).apply_symm_apply _)).trans
    (key (degree_markFrame m φ R S) i.1)

theorem state_markState (i : (markFrame m φ R S).State) :
    (markColouring m φ R (markState m φ R S i)).state = i.1.state := by
  have key : ∀ {d d' : m.T.Simplex 2 → Fin 3 → G} (h : d = d')
      (c : Colouring (fun r : m.T.Simplex 2 => r.toSingular) d R),
      (cast (congrArg (fun d => Colouring (fun r : m.T.Simplex 2 => r.toSingular) d R) h) c).state =
        c.state := by
    rintro d _ rfl c
    rfl
  exact (congrArg Colouring.state ((markColouring m φ R).apply_symm_apply _)).trans
    (key (degree_markFrame m φ R S) i.1)

variable (W : XCobordism.{0} X x 2) (e₀ : M.XHomeomorph W.xBase₀) (e₁ : N.XHomeomorph W.xBase₁)

/-- **A cobordism without graph** between surfaces without marked points. -/
def CutBordism.ofXCobordism :
    CutBordism (LabelledSurface.ofXManifold S φ M) (LabelledSurface.ofXManifold S φ N) where
  toColouredCutGraph := .ofXCobordism S φ W
  place := ⟨Sum.elim (W.incl₀ ∘ e₀.toDiffeomorph) (W.incl₁ ∘ e₁.toDiffeomorph),
    (W.isClosedEmbedding₀.continuous.comp e₀.toDiffeomorph.continuous).sumElim
      (W.isClosedEmbedding₁.continuous.comp e₁.toDiffeomorph.continuous)⟩
  injective_place := (W.isClosedEmbedding₀.injective.comp e₀.toDiffeomorph.injective).sumElim
    (W.isClosedEmbedding₁.injective.comp e₁.toDiffeomorph.injective) fun _ _ h =>
      disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩
  range_place := (Sum.elim_range _ _).trans ((congrArg₂ (· ∪ ·)
    (e₀.toDiffeomorph.surjective.range_comp _) (e₁.toDiffeomorph.surjective.range_comp _)).trans
      W.range_union)
  mark := ⟨fun i => i.1.1.1.elim0, Sum.elim (fun a => a.elim0) fun a => a.elim0,
    fun i => i.1.1.1.elim0, fun i => i.elim (fun a => a.elim0) fun a => a.elim0⟩
  mark_end i := i.1.1.1.elim0
  tile_eq i := i.1.1.1.elim0
  map_inl m _ := e₀.charMap_comp m.1
  map_inr m _ := e₁.charMap_comp m.1
  colourIso r := r.1.1.1.elim0
  track_eq r := r.1.1.1.elim0

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable [IsAlgClosed k] [PathConnectedSpace X] [IsIdempotentComplete C] {hγ : γ.IsGFusion k}
  {n : G → ℕ} {J : ∀ a, Fin (n a) → C} (hJ : ∀ a, γ.IsRepresentativeSimples k a (J a))
  [Nonempty (Reps.ofFamily hγ n J hJ).Label]
  [∀ (g : G) (V : C), HasBiproduct (summand ((Reps.ofFamily hγ n J hJ).S g)
    (duals ((Reps.ofFamily hγ n J hJ).S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}

/-- **The matrix of a cobordism without graph** has the values of fillings as entries. -/
theorem CutBordism.mat_ofXCobordism (hD : PivotalCategoryB.categoryDim k (J 1) ≠ 0) (a : Mark x M)
    (b : Mark x N) (F : Filling W (a.push e₀) (b.push e₁)) :
    (CutBordism.ofXCobordism φ (Crossing.structure' hγ.anchor cr) W e₀ e₁).mat
        (markFrame a φ (Reps.ofFamily hγ n J hJ) _) (markFrame b φ (Reps.ofFamily hγ n J hJ) _) =
      (F.value φ (Reps.ofFamily hγ n J hJ)).submatrix
        ((Mark.pushIso e₁ b).colEquiv φ _ ∘ markState b φ _ _)
        ((Mark.pushIso e₀ a).colEquiv φ _ ∘ markState a φ _ _) := by
  classical
  let B := CutBordism.ofXCobordism φ (Crossing.structure' hγ.anchor cr) W e₀ e₁
  have h := B.nonempty_choice (markFrame a φ (Reps.ofFamily hγ n J hJ) _)
    (markFrame b φ (Reps.ofFamily hγ n J hJ) _) hD
  ext j i
  refine (congrFun (congrFun (dif_pos h) j) i).trans ?_
  have h₀ : ∀ v h', ∃ h'' : W.xBase₀.charMap ((a.push e₀).T.vertex v) =
      W.charMap (W.incl₀ ((a.push e₀).T.vertex v)), ((h.some.path
        ⟨W.incl₀ ((a.push e₀).T.vertex v), h'⟩).cast h'' rfl).Homotopic ((a.push e₀).path v) :=
    fun v h' => ⟨rfl, (h.some.path_inl ⟨a.T.vertex v, fun a => a.elim0⟩ h').trans
      (cast_homotopic (markPath_vertex a v) _)⟩
  have h₁ : ∀ v h', ∃ h'' : W.xBase₁.charMap ((b.push e₁).T.vertex v) =
      W.charMap (W.incl₁ ((b.push e₁).T.vertex v)), ((h.some.path
        ⟨W.incl₁ ((b.push e₁).T.vertex v), h'⟩).cast h'' rfl).Homotopic ((b.push e₁).path v) :=
    fun v h' => ⟨rfl, (h.some.path_inr ⟨b.T.vertex v, fun a => a.elim0⟩ h').trans
      (cast_homotopic (markPath_vertex b v) _)⟩
  refine Eq.trans ?_ (ColouredCutGraph.entry_ofXCobordism W hJ hD h.some.split
    (B.slits i.2 j.2) h.some.path h₀ h₁ F _ _)
  have hl₀ := (label_push φ _ e₀ a (markState a φ _ _ i)).trans (label_markState a φ _ _ i)
  have hs₀ := (state_push φ _ e₀ a (markState a φ _ _ i)).trans (state_markState a φ _ _ i)
  have hl₁ := (label_push φ _ e₁ b (markState b φ _ _ j)).trans (label_markState b φ _ _ j)
  have hs₁ := (state_push φ _ e₁ b (markState b φ _ _ j)).trans (state_markState b φ _ _ j)
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (Colouring.norm_eq_of_injective (t := fun r : a.T.Simplex 2 => r.toSingular)
      e₀.toDiffeomorph.injective (fun _ _ => rfl) i.1 _ hl₀).symm
  · let Q := (ColouredCutGraph.ofXCobordism (Crossing.structure' hγ.anchor cr) φ W).region
      (Sum.elim (ColouredCutGraph.inFace W (m₀ := a.push e₀))
        (ColouredCutGraph.outFace W (m₁ := b.push e₁))) h.some.path
    exact congrArg (B.value h.some.split (B.slits i.2 j.2) _ h.some.path) (funext₂ fun χ s =>
      congrArg₂ (· * ·) (congrFun₂ (Q.frozen_eq_of_eq (.inr ∘ .inr) hl₁ hs₁) χ s).symm
        (congrFun₂ (Q.frozen_eq_of_eq (.inr ∘ .inl) hl₀ hs₀) χ s).symm)

end FurtherTheorems.GraphHQFT

end
