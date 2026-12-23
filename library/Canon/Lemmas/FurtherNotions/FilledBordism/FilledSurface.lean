import Canon.Lemmas.FurtherNotions.FilledBordism.ClosedSlab
import Canon.Lemmas.FurtherNotions.FilledBordism.Faces
import Canon.Lemmas.FurtherNotions.FilledBordism.Whole
import Canon.Lemmas.FurtherNotions.FilledBordism.MeetingIntervals

/-!
# Filled surfaces and the cylinders between them

Every filling of a closed surface has a place among the bordisms with coloured boundary.  The
cylinder over the surface, bounded by the product of the filling and an interval, is a filled
cobordism of signature zero between two places of the filling, one behind the other, and its class
is an isomorphism.

## Main results

* `FurtherNotions.exists_filledSurface`: every filling is a filled surface.
* `FurtherNotions.exists_filledCobordism_cylinder`: the cylinder is a filled cobordism.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
  {S : ClosedOrientedManifold 2} {H : BordismB (ClosedOrientedManifold.empty 2) S} {r : ℕ}
  {u : H.carrier → Fin r → ℝ} {a b c : ℝ}

/-- The slice of a slab over a filling of a surface, as a filled surface. -/
def FilledSurface.ofSlab
    {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}
    (h : IsSlab (n := 3) φ (p.1.2 0) H.orientation u a b)
    (hp : closedCells.HasUnitFaces 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1) p)
    (hc : ((p.1.1 3).a 0 (ExtSimplex.vertex 0) + (p.1.1 3).b 0 (ExtSimplex.vertex 0)) / 2 = c)
    (hac : a < c) (hcb : c < b) : FilledSurface hφ where
  surface := S
  filling := H
  cell := ClosedCells.obj hp
  dim := r
  embedding x := (u x, Pi.single 3 c)
  isFace := h.isFace_slice (closedCells.toCell_ofCell 3 _ (zeroIndex 1) p hp)
    ((height_half 0).trans hc) ((height_half 0).trans hc) hac hcb

/-- **Every filling is a filled surface.** -/
theorem exists_filledSurface (H : BordismB (ClosedOrientedManifold.empty 2) S) :
    ∃ N : FilledSurface hφ, (⟨N.surface, N.filling⟩ :
      Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨S, H⟩ := by
  obtain ⟨p, r, u, hp, h, hclosed⟩ := exists_isSlab_slabIntervals hφ H.orientation (zeroIndex 1)
  have h1 := slabIntervals_last_ends (k := fun i => (loopIndex 3 (zeroIndex 1) i).len)
    (ExtSimplex.vertex 0)
  exact ⟨FilledSurface.ofSlab hφ h hclosed (c := 1 / 2)
    (hp ▸ (congrArg₂ (fun a b : ℝ => (a + b) / 2) h1.1 h1.2).trans (by norm_num))
    (by norm_num) (by norm_num), rfl⟩

variable {hφ} in
/-- A morphism of filled surfaces is an isomorphism when it is one of the closed 3-morphisms. -/
theorem FilledSurface.isIso_of_isIso {N N' : FilledSurface hφ}
    {f : (hoCat.mk N.cell : hoCat ((filledBord E).obj (1 : ℕ))) ⟶ hoCat.mk N'.cell}
    (h : IsIso f) : IsIso (C := FilledSurface hφ) (X := N) (Y := N') f :=
  let ⟨g, hg⟩ := h
  ⟨g, hg⟩

/-- The incoming end of the cylinder lies at the first height. -/
theorem cylinderMap_inEnd {d : ℝ} (x : S.carrier) :
    cylinderMap H u c d ((cylinder S).inEnd x) = (u (H.outEnd x), Pi.single 3 c) := by
  have e : cylinderIncl S c d ((cylinder S).inEnd x) = (c, x) := by
    have h := cylinderDiffeomorph_inCollar_zero x
    exact (congrArg (fun z : Icc (0 : ℝ) 1 × S.carrier => (c + (d - c) * (z.1 : ℝ), z.2)) h).trans
      (Prod.ext (by simp) rfl)
  exact congrArg (slabMap 3 (u ∘ H.outEnd)) e

/-- The outgoing end of the cylinder lies at the second height. -/
theorem cylinderMap_outEnd {d : ℝ} (x : S.carrier) :
    cylinderMap H u c d ((cylinder S).outEnd x) = (u (H.outEnd x), Pi.single 3 d) := by
  have e : cylinderIncl S c d ((cylinder S).outEnd x) = (d, x) := by
    have h := cylinderDiffeomorph_outCollar_zero x
    exact (congrArg (fun z : Icc (0 : ℝ) 1 × S.carrier => (c + (d - c) * (z.1 : ℝ), z.2)) h).trans
      (Prod.ext (by simp) rfl)
  exact congrArg (slabMap 3 (u ∘ H.outEnd)) e

/-- The map of multi-indices that picks out the vertex `i` of the last direction. -/
def vertexMap (f : ∀ n : ℕ, Fin (n + 1)) :
    zeroIndex 1 ⟶ (consFunctor 0).obj (⦋1⦌, zeroIndex 0) := fun _ =>
  SimplexCategory.const ⦋0⦌ _ (f _)

variable {d a₀ b₀ a₁ b₁ : ℝ}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌}
  (h : IsSlab (n := 3) φ (p.1.2 0) H.orientation u a b)
  (hclosed : ClosedCells.IsClosed 3 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) p)
  (hc : ((p.1.1 3).a 0 (ExtSimplex.vertex 0) + (p.1.1 3).b 0 (ExtSimplex.vertex 0)) / 2 = c)
  (hd : ((p.1.1 3).a (Fin.last _) (ExtSimplex.vertex 0) +
    (p.1.1 3).b (Fin.last _) (ExtSimplex.vertex 0)) / 2 = d)
  (hac : a < c) (hcd : c < d) (hdb : d < b)

include h hac hcd hdb

/-- The cylinder over `S`, bounded by a slab over a filling of `S`, is a filled cobordism of
signature zero between two slices.  It is an isomorphism when the two intervals meet. -/
theorem exists_filledCobordism_of_isSlab
    (h₀ : IsSlab (n := 3) φ (((((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj
      (1 : ℕ)).map (loopIndexMap 3 (vertexMap fun _ => 0)).op).app (op ⦋0⦌) p).1.2 0)
        H.orientation u a₀ b₀) (hac₀ : a₀ < c) (hcb₀ : c < b₀)
    (h₁ : IsSlab (n := 3) φ (((((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj
      (1 : ℕ)).map (loopIndexMap 3 (vertexMap Fin.last)).op).app (op ⦋0⦌) p).1.2 0)
        H.orientation u a₁ b₁) (hac₁ : a₁ < d) (hcb₁ : d < b₁) :
    ∃ (f : FilledSurface.ofSlab hφ h₀ (ClosedCells.hasUnitFaces_map (vertexMap fun _ => 0) hclosed)
        hc hac₀ hcb₀ ⟶
      FilledSurface.ofSlab hφ h₁ (ClosedCells.hasUnitFaces_map (vertexMap Fin.last) hclosed) hd
        hac₁ hcb₁) (F : FilledCobordism f), F.signature = 0 ∧ F.bordism = cylinder S ∧
          ((p.1.1 3).a (Fin.last 1) (ExtSimplex.vertex 0) ≤ (p.1.1 3).b 0 (ExtSimplex.vertex 0) →
            IsIso f) := by
  have e := closedCells.toCell_ofCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) _ p hclosed
  have hc' := (height_half (p := p) 0).trans hc
  have hd' := (height_half (p := p) (Fin.last _)).trans hd
  obtain ⟨W, j, hW, hsign⟩ := h.exists_isWhole e (hac.trans_eq hc'.symm)
    (hc'.trans_lt (hcd.trans_eq hd'.symm)) (hd'.trans_lt hdb)
  exact ⟨_, {
    bordism := cylinder S
    bounding := W
    signature := 0
    isSignature := hsign
    cell := ClosedCells.cell hclosed
    source := ClosedCells.map_const_cell hclosed (vertexMap fun _ => 0)
    target := ClosedCells.map_const_cell hclosed (vertexMap Fin.last)
    homOfEdge_eq := rfl
    dim := r
    boundingEmbedding := j
    isWhole := hW
    embedding := cylinderMap H u c d
    isFace := h.isFace_cylinderMap e hc' hd' hac hcd hdb
    embedding_inEnd := fun x => congrArg extend (cylinderMap_inEnd x)
    embedding_outEnd := fun x => congrArg extend (cylinderMap_outEnd x) }, rfl, rfl, fun hle =>
      FilledSurface.isIso_of_isIso (isIso_hom_of_le hclosed hle
        (ClosedCells.map_const_cell hclosed (vertexMap fun _ => 0))
        (ClosedCells.map_const_cell hclosed (vertexMap Fin.last)))⟩

omit h hac hcd hdb

/-- **The cylinder is a filled cobordism** between two places of a filling, one behind the other,
and an isomorphism. -/
theorem exists_filledCobordism_cylinder (H : BordismB (ClosedOrientedManifold.empty 2) S) :
    ∃ N₀ N₁ : FilledSurface hφ,
      (⟨N₀.surface, N₀.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨S, H⟩ ∧
      (⟨N₁.surface, N₁.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨S, H⟩ ∧
      ∃ (f : N₀ ⟶ N₁) (F : FilledCobordism f), IsIso f ∧ F.signature = 0 ∧
        (⟨N₀.surface, N₁.surface, F.bordism⟩ : Σ S S', BordismB S S') = ⟨S, S, cylinder S⟩ := by
  obtain ⟨p, r, u, hp, h, hclosed⟩ := exists_isSlab_slabIntervals hφ H.orientation
    ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
  have hI : ∀ i : Fin 3, (p.1.1 i.castSucc).a 0 (ExtSimplex.vertex 0) < 0 ∧
      0 < (p.1.1 i.castSucc).b (Fin.last _) (ExtSimplex.vertex 0) := by
    rw [hp]
    exact fun i => slabIntervals_lt_zero
      (k := fun i => (loopIndex 3 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) i).len) i
        (by fin_cases i <;> exact one_ne_zero) (ExtSimplex.vertex 0)
  have hlast : p.1.1 3 = unitSteps 1 := by
    rw [hp]
    exact slabIntervals_last (n := 3)
      (k := fun i => (loopIndex 3 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) i).len)
  have hends : ∀ I : IntSimplex 1 0, I = unitSteps 1 → I.a 0 (ExtSimplex.vertex 0) = 0 ∧
      I.b 0 (ExtSimplex.vertex 0) = 1 / 2 ∧ I.a (Fin.last 1) (ExtSimplex.vertex 0) = 1 / 2 ∧
        I.b (Fin.last 1) (ExtSimplex.vertex 0) = 1 := by
    rintro _ rfl
    norm_num [unitSteps]
  obtain ⟨ha₀, hb₀, ha₁, hb₁⟩ := hends _ hlast
  have h₀ := h.map (vertexMap fun _ => 0) hI ha₀.ge (hb₀.trans_le (by norm_num))
  have h₁ := h.map (vertexMap Fin.last) hI ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans_eq ha₁.symm)
    hb₁.le
  obtain ⟨f, F, hF, hF', hf⟩ := exists_filledCobordism_of_isSlab hφ h hclosed (c := 1 / 4)
    (d := 3 / 4)
    ((congrArg₂ (fun a b : ℝ => (a + b) / 2) ha₀ hb₀).trans (by norm_num))
    ((congrArg₂ (fun a b : ℝ => (a + b) / 2) ha₁ hb₁).trans (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) h₀ (ha₀.trans_lt (by norm_num))
    ((by norm_num : (1 / 4 : ℝ) < 1 / 2).trans_eq hb₀.symm) h₁ (ha₁.trans_lt (by norm_num))
    ((by norm_num : (3 / 4 : ℝ) < 1).trans_eq hb₁.symm)
  exact ⟨_, _, rfl, rfl, f, F, hf (ha₁.trans_le hb₀.ge), hF,
    congrArg (fun W => (⟨S, S, W⟩ : Σ S S', BordismB S S')) hF'⟩

end FurtherNotions
