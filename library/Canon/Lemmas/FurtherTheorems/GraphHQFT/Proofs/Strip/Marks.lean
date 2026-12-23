/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.RegularRegion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.MarkSum

/-!
# Marks as frames of surfaces without marked points

The triangles and paths of a mark of an X-surface are a frame of the surface as a coloured surface
without marked points.  Its states are the colourings of the mark, and the matrix of a cobordism
without graph in two such frames has the values of fillings as entries.

## Main definitions

* `FurtherTheory.GraphHQFT.Frame.ofMark`: the frame of a mark.
* `FurtherTheory.GraphHQFT.Frame.stateOfMark`: its states.
* `FurtherTheory.GraphHQFT.ColouredCobordism.choiceOfXCobordism`: the choices for a cobordism
  without graph.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.entry_ofXCobordism`: its entries.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (Region markPath markColouring markDegree deg_edgeCurve)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open scoped Manifold unitInterval

universe w w' v' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The weight of a graph without strata is one. -/
theorem Dress.weight_eq_one {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'}
    [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C}
    [F.Monoidal] {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {ι : Type}
    {tip : ι → Fin Γ.arcs × Bool} (d : Dress F Γ tip) [IsEmpty Γ.Stratum] [IsEmpty ι]
    (rises : Γ.Flank → Bool) (out : ι → Bool) (b : ι → ℕ) {G : Type w'} [Group G]
    {γ : Grading G C} (R : Reps k γ) (tri : Γ.Flank × Bool → C(stdSimplex ℝ (Fin 3), W.W))
    (χ : W.W → R.Label) (s : W.W → ℕ) : d.weight rises out b R tri χ s = 1 := by
  have : IsEmpty (Fin Γ.arcs) := ⟨fun r => isEmptyElim (.inl r : Γ.Stratum)⟩
  have : IsEmpty (Fin Γ.coupons) := ⟨fun c => isEmptyElim (.inr c : Γ.Stratum)⟩
  have : IsEmpty Γ.Leg := ⟨fun l => isEmptyElim l.1⟩
  rw [weight, openWeight, finsum_unique, finsum_unique]
  simp [finprod_of_isEmpty]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (S : BraidedGCrossed k G γ.GCentre)
  (φ : FundamentalGroup.Concat X x ≃* G) {M N : XManifold.{0} X x 2}

instance : IsEmpty (ColouredSurface.ofXManifold S φ N).marks :=
  inferInstanceAs (IsEmpty (∅ : Set N.M))

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] in
/-- The triangles of a mark are a pattern on the surface. -/
theorem exists_isRimPattern_ofXManifold (m : Mark x N) : ∃ (positive : m.T.Simplex 2 → Bool)
    (mate : m.T.Simplex 2 × Fin 3 → Option (m.T.Simplex 2 × Fin 3)),
    IsRimPattern (fun a : (ColouredSurface.ofXManifold S φ N).marks => isEmptyElim a)
      (ColouredSurface.ofXManifold S φ N).sign TriangulationB.Simplex.toSingular positive mate
        fun b => isEmptyElim b.1 := by
  obtain ⟨positive, mate, h⟩ := FurtherTheorems.GraphHQFT.exists_isTilePattern m.isOfClass
    (toClosedSurface N).orientation
    (fun a : (ColouredSurface.ofXManifold S φ N).marks => isEmptyElim a)
    (ColouredSurface.ofXManifold S φ N).sign fun b => isEmptyElim b.1
  exact ⟨positive, mate, { h with tri_side := isEmptyElim }⟩

/-- **The frame of a mark.** -/
def Frame.ofMark (m : Mark x N) : Frame (ColouredSurface.ofXManifold S φ N) where
  tile := isEmptyElim
  isTile := isEmptyElim
  tile_mark := isEmptyElim
  tile_direction := isEmptyElim
  tile_disjoint a := isEmptyElim a
  tile_basepoints := isEmptyElim
  map := ⟨_, rfl⟩
  Tri := m.T.Simplex 2
  finite := inferInstance
  tri r := r.toSingular
  positive := (exists_isRimPattern_ofXManifold S φ m).choose
  mate := (exists_isRimPattern_ofXManifold S φ m).choose_spec.choose
  side b := isEmptyElim b.1
  isRimPattern := (exists_isRimPattern_ofXManifold S φ m).choose_spec.choose_spec
  path q := markPath m q.1
  point := isEmptyElim
  track := isEmptyElim
  object := isEmptyElim
  objectIso := isEmptyElim
  way := isEmptyElim
  leads := isEmptyElim
  path_front := isEmptyElim

variable [RightRigidCategory γ.GCentre]

theorem Frame.degree_ofMark (m : Mark x N) : (Frame.ofMark S φ m).degree = markDegree m φ :=
  funext₂ (deg_edgeCurve m φ)

/-- Colourings with equal degrees. -/
def congrColouring {R : Reps k γ} {Y T : Type} [TopologicalSpace Y]
    {t : T → C(stdSimplex ℝ (Fin 3), Y)} {d d' : T → Fin 3 → G} (h : d = d') :
    FurtherTheorems.GraphHQFT.Colouring t d R ≃ FurtherTheorems.GraphHQFT.Colouring t d' R where
  toFun c := { c with label_mem := h ▸ c.label_mem }
  invFun c := { c with label_mem := h ▸ c.label_mem }

/-- **The states of the frame of a mark** are the colourings of the mark. -/
def Frame.stateOfMark (R : Reps k γ) (m : Mark x N) : (Frame.ofMark S φ m).State R ≃ m.Col φ R :=
  (Equiv.sigmaUnique _ _).trans ((congrColouring (Frame.degree_ofMark S φ m)).trans
    (markColouring m φ R).symm)

theorem Frame.label_stateOfMark {R : Reps k γ} {m : Mark x N} (i : (Frame.ofMark S φ m).State R) :
    (markColouring m φ R (stateOfMark S φ R m i)).label = i.1.label :=
  congrArg FurtherTheorems.GraphHQFT.Colouring.label ((markColouring m φ R).apply_symm_apply _)

theorem Frame.state_stateOfMark {R : Reps k γ} {m : Mark x N} (i : (Frame.ofMark S φ m).State R) :
    (markColouring m φ R (stateOfMark S φ R m i)).state = i.1.state :=
  congrArg FurtherTheorems.GraphHQFT.Colouring.state ((markColouring m φ R).apply_symm_apply _)

variable (W : XCobordism.{0} X x 2) (e₀ : M.XHomeomorph W.xBase₀) (e₁ : N.XHomeomorph W.xBase₁)

/-- Paths to the base point that are on the bases those of marks. -/
theorem exists_path_ofMark [PathConnectedSpace X] (a : Mark x M) (b : Mark x N) (w : W.W) :
    ∃ η : Path (W.charMap w) x,
      (∀ m, w = W.incl₀ (e₀.toDiffeomorph m) → ∀ t, η t = markPath a m t) ∧
        ∀ m, w = W.incl₁ (e₁.toDiffeomorph m) → ∀ t, η t = markPath b m t := by
  by_cases h₀ : ∃ m, w = W.incl₀ (e₀.toDiffeomorph m)
  · obtain ⟨m, rfl⟩ := h₀
    refine ⟨(markPath a m).cast (e₀.charMap_comp m) rfl, fun m' h t => ?_, fun m' h => ?_⟩
    · rw [e₀.toDiffeomorph.injective (W.isClosedEmbedding₀.injective h)]
      rfl
    · exact (disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩).elim
  by_cases h₁ : ∃ m, w = W.incl₁ (e₁.toDiffeomorph m)
  · obtain ⟨m, rfl⟩ := h₁
    refine ⟨(markPath b m).cast (e₁.charMap_comp m) rfl, fun m' h => (h₀ ⟨m', h⟩).elim,
      fun m' h t => ?_⟩
    rw [e₁.toDiffeomorph.injective (W.isClosedEmbedding₁.injective h)]
    rfl
  · exact ⟨PathConnectedSpace.somePath _ _, fun m h => (h₀ ⟨m, h⟩).elim,
      fun m h => (h₁ ⟨m, h⟩).elim⟩

namespace ColouredCobordism

instance : IsEmpty (ColouredCobordism.ofXCobordism S φ W e₀ e₁).graph.Stratum :=
  inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0))

variable [PivotalCategoryB γ.GCentre] [PathConnectedSpace X] (a : Mark x M) (b : Mark x N)

/-- **The choices for a cobordism without graph** in the frames of marks. -/
def choiceOfXCobordism :
    (ColouredCobordism.ofXCobordism S φ W e₀ e₁).Choice (.ofMark S φ a) (.ofMark S φ b) where
  map := ⟨_, rfl⟩
  path q := (exists_path_ofMark W e₀ e₁ a b q.1).choose
  source :=
    { map_eq := fun m _ h => (congrArg W.charMap h).trans (e₀.charMap_comp m.1)
      path_eq := fun m w h => (exists_path_ofMark W e₀ e₁ a b w.1).choose_spec.1 m.1 h
      point := isEmptyElim
      track := isEmptyElim
      mapsTrack := isEmptyElim }
  target :=
    { map_eq := fun m _ h => (congrArg W.charMap h).trans (e₁.charMap_comp m.1)
      path_eq := fun m w h => (exists_path_ofMark W e₀ e₁ a b w.1).choose_spec.2 m.1 h
      point := isEmptyElim
      track := isEmptyElim
      mapsTrack := isEmptyElim }
  point := isEmptyElim
  track := isEmptyElim
  path_copy := isEmptyElim
  strips := .refl _
  strips_eq _ _ _ := rfl
  rises _ := true

variable {hγ : γ.IsGFusion k} {n : G → ℕ} {J : ∀ g, Fin (n g) → C}
  (hJ : ∀ g, γ.IsRepresentativeSimples k g (J g)) [Nonempty (Reps.ofFamily hγ n J hJ).Label]

/-- **The entries of a cobordism without graph** are the values of fillings. -/
theorem entry_ofXCobordism {T : PointedEilenbergMacLaneOne G X x} (hS : IsGCentreConstruction γ S)
    (hD : PivotalCategoryB.categoryDim k (J 1) ≠ 0) (F : Filling W (a.push e₀) (b.push e₁)) :
    (choiceOfXCobordism S T.fundamentalGroupEquiv W e₀ e₁ a b).entry hS (Reps.ofFamily hγ n J hJ) =
      (F.value T.fundamentalGroupEquiv (Reps.ofFamily hγ n J hJ)).submatrix
        ((Mark.pushIso e₁ b).colEquiv _ _ ∘ Frame.stateOfMark S _ _ b)
        ((Mark.pushIso e₀ a).colEquiv _ _ ∘ Frame.stateOfMark S _ _ a) := by
  ext j i
  rw [Matrix.submatrix_apply, Function.comp_apply, Function.comp_apply]
  let P := ColouredCobordism.ofXCobordism S T.fundamentalGroupEquiv W e₀ e₁
  let d := choiceOfXCobordism S T.fundamentalGroupEquiv W e₀ e₁ a b
  have hd : d.region.IsRegular := d.isRegular_region (fun c => c.elim0) isEmptyElim isEmptyElim
  have hbody : P.graph.body = ∅ := iUnion_of_empty _
  have hext : P.graph.exterior = univ := by
    rw [RibbonGraph.exterior, hbody, interior_empty, compl_empty]
  refine Eq.trans ?_ (Region.sum_markFrozen hJ hD hext (RibbonGraph.support_empty _)
    (fun _ => rfl) ?_ ?_ ?_ hd F _ _)
  · have hl₀ := (FurtherTheorems.GraphHQFT.label_push _ _ e₀ a _).trans (Frame.label_stateOfMark S _ i)
    have hs₀ := (FurtherTheorems.GraphHQFT.state_push _ _ e₀ a _).trans (Frame.state_stateOfMark S _ i)
    have hl₁ := (FurtherTheorems.GraphHQFT.label_push _ _ e₁ b _).trans (Frame.label_stateOfMark S _ j)
    have hs₁ := (FurtherTheorems.GraphHQFT.state_push _ _ e₁ b _).trans (Frame.state_stateOfMark S _ j)
    refine congrArg₂ (· * ·) ?_ (congrArg (d.region.sum _ _) (funext₂ fun χ s => ?_))
    · exact (FurtherTheorems.GraphHQFT.Colouring.norm_eq_of_injective
        (t := fun r : a.T.Simplex 2 => r.toSingular) e₀.toDiffeomorph.injective (fun _ _ => rfl)
          i.1 _ hl₀).symm
    · refine (congrArg (_ * ·) ((d.dress hS).weight_eq_one ..)).trans ((mul_one _).trans
        (FurtherTheorems.GraphHQFT.ite_mul_ite_eq_markFrozen ?_ ?_))
      · refine (FurtherTheorems.GraphHQFT.isMarkValue_iff (b.push e₁) _ _ W.incl₁ _ χ s).trans ?_
        rw [hl₁, hs₁]
        rfl
      · refine (FurtherTheorems.GraphHQFT.isMarkValue_iff (a.push e₀) _ _ W.incl₀ _ χ s).trans ?_
        rw [hl₀, hs₀]
        rfl
  · intro v h
    have h' : Path.cast (d.path ⟨W.incl₀ ((a.push e₀).T.vertex v), h⟩) rfl rfl =
        (a.push e₀).path v := Path.ext (funext fun t =>
      (d.source.path_eq ⟨a.T.vertex v, id⟩ _ rfl t).trans
        (congrArg (fun p : Path _ _ => p t) (FurtherTheorems.GraphHQFT.markPath_vertex a v)))
    exact ⟨rfl, h' ▸ .refl _⟩
  · intro v h
    have h' : Path.cast (d.path ⟨W.incl₁ ((b.push e₁).T.vertex v), h⟩) rfl rfl =
        (b.push e₁).path v := Path.ext (funext fun t =>
      (d.target.path_eq ⟨b.T.vertex v, id⟩ _ rfl t).trans
        (congrArg (fun p : Path _ _ => p t) (FurtherTheorems.GraphHQFT.markPath_vertex b v)))
    exact ⟨rfl, h' ▸ .refl _⟩
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨c | t | t, rfl⟩
      exacts [c.1.1.1.elim0, .inl ⟨t, rfl⟩, .inr ⟨t, rfl⟩]
    · rintro _ ⟨t, rfl⟩
      exact ⟨.inr (.inl t), rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨.inr (.inr t), rfl⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
