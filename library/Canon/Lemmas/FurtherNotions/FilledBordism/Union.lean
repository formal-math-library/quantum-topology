/-
The tensor product of filled cobordisms is the disjoint union.
-/
import Canon.Lemmas.HigherCat.ClosedCellsDiscrete
import Canon.Lemmas.FurtherNotions.FilledBordism.Faces

/-!
# Disjoint unions of filled cobordisms

The maps of Segal's category act on the manifolds of objects and arrows of the category of filled
cobordisms by disjoint unions.

## Main results

* `FurtherNotions.positiveFrames_map`: the manifold of the image under a map from `⟨m⟩` to `⟨1⟩` is the
  union of the manifolds of the entries that the map keeps.
* `FurtherNotions.disjoint_positiveFrames`: the manifolds of different entries have no common point.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord Bundle

namespace FurtherNotions

section Cell

variable {n i : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + i)) {a b : SegalGamma}
  {K : Fin n → SimplexCategory} (c : (((closedCellsGamma i A).obj a).obj (op K)) _⦋0⦌)

/-- The cell under a closed cell over `⟨a⟩`. -/
noncomputable def gammaCell : ((A.obj a).obj (op (loopIndex i K))) _⦋0⦌ :=
  (relLooping.toCell i (A.map (SegalGamma.unitHom a)) K).app (op ⦋0⦌) c

/-- The cell under the image is the image of the cell. -/
theorem gammaCell_map (f : a ⟶ b) :
    gammaCell A ((((closedCellsGamma i A).map f).app (op K)).app (op ⦋0⦌) c) =
      ((A.map f).app (op (loopIndex i K))).app (op ⦋0⦌) (gammaCell A c) := by
  have h := relLoopingMap_app_toCell i (𝟙 _) (A.map f) (u := A.map (SegalGamma.unitHom a))
    (u' := A.map (SegalGamma.unitHom b)) (by
      rw [← A.map_comp, Category.id_comp]
      exact congrArg A.map (SegalGamma.hom_zero_ext _ _)) K
  have h' := congrArg (fun t => t.app (op ⦋0⦌)) h
  exact ConcreteCategory.congr_hom h' c

end Cell

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E] {m : ℕ}

/-- The bordisms in different entries have no common point. -/
theorem eq_of_mem_of_mem {n d l : ℕ} {k : Fin d → ℕ}
    (p : StableBdryTuple (EuclideanSpace ℝ (Fin 4)) E n d m k l) {β β' : Fin m}
    {z z' : GraphInf (EuclideanSpace ℝ (Fin 4)) E d l} (hz : z ∈ p.1.2 β) (hz' : z' ∈ p.1.2 β')
    (h : z.1.1 = z'.1.1) : β = β' := by
  obtain ⟨q, -, -, hG⟩ := p.2
  by_contra hne
  exact Set.disjoint_left.1 (q.2.2 hne) ⟨z, ((hG β).subset hz).1, rfl⟩
    ⟨z', ((hG β').subset hz').1, h.symm⟩

/-- A Segal morphism keeps one entry. -/
theorem segalMorphism_succ_eq_one {β β' : Fin m} :
    (SegalGamma.segalMorphism m β).hom.toFun β'.succ = (1 : Fin 2) ↔ β' = β := by
  change (if β'.succ.val = β.succ.val then (1 : Fin 2) else 0) = 1 ↔ _
  simp [Fin.ext_iff]

variable {P : Type} [TopologicalSpace P] [MulAction (Matrix.rotationGroup 4) P]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
  {K : Fin 1 → SimplexCategory} (c : (((filledBord E).obj (m : ℕ)).obj (op K)) _⦋0⦌) {s t : ℝ}

/-- A frame of the image is one of some entry that the map keeps. -/
theorem mem_positiveFrames_map (f : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    {w : Ambient × (Fin 4 → Ambient)} :
    let p := gammaCell (n := 1) (i := 3) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) c
    let height := fun i (t : ℝ) => (1 - t) * (p.1.1 3).a i (ExtSimplex.vertex 0) +
      t * (p.1.1 3).b i (ExtSimplex.vertex 0)
    w ∈ positiveFrames hφ ((((filledBord E).map f).app (op K)).app (op ⦋0⦌) c) s t ↔
      w.1.2 3 ∈ Set.Icc (height 0 s) (height (Fin.last _) t) ∧
      ∃ β : Fin m, f.hom.toFun β.succ = (1 : Fin 2) ∧ ∃ q : P, ∀ i,
        (((w.1.1, w.1.2, ExtSimplex.vertex 0), w.2 i),
          (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 β := by
  intro p height
  have h : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      K).app (op ⦋0⦌) ((((filledBord E).map f).app (op K)).app (op ⦋0⦌) c) =
        (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).map f).app (op (loopIndex 3 K))).app
          (op ⦋0⦌) p :=
    gammaCell_map (n := 1) (i := 3) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) c f
  refine (mem_positiveFrames_iff h).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨q, hq⟩
    choose β hβ hβ' using fun i => Set.mem_iUnion₂.1 (hq i)
    exact ⟨β 0, hβ 0, q, fun i => eq_of_mem_of_mem p (hβ' i) (hβ' 0) rfl ▸ hβ' i⟩
  · rintro ⟨β, hβ, q, hq⟩
    exact ⟨q, fun i => Set.mem_iUnion₂.2 ⟨β, hβ, hq i⟩⟩

/-- **The manifold of the image is the union** of those of the entries that the map keeps. -/
theorem positiveFrames_map (f : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    positiveFrames hφ ((((filledBord E).map f).app (op K)).app (op ⦋0⦌) c) s t =
      ⋃ β : Fin m, ⋃ _ : f.hom.toFun β.succ = (1 : Fin 2), positiveFrames hφ
        ((((filledBord E).map (SegalGamma.segalMorphism m β)).app (op K)).app (op ⦋0⦌) c) s t := by
  ext w
  simp only [Set.mem_iUnion, exists_prop, mem_positiveFrames_map]
  constructor
  · rintro ⟨hw, β, hβ, hq⟩
    exact ⟨β, hβ, hw, β, segalMorphism_succ_eq_one.2 rfl, hq⟩
  · rintro ⟨β, hβ, hw, β', hβ', hq⟩
    obtain rfl := segalMorphism_succ_eq_one.1 hβ'
    exact ⟨hw, _, hβ, hq⟩

/-- The manifolds of different entries have no common point. -/
theorem disjoint_positiveFrames {β β' : Fin m} (h : β ≠ β') :
    Disjoint
      (Prod.fst '' positiveFrames hφ
        ((((filledBord E).map (SegalGamma.segalMorphism m β)).app (op K)).app (op ⦋0⦌) c) s t)
      (Prod.fst '' positiveFrames hφ
        ((((filledBord E).map (SegalGamma.segalMorphism m β')).app (op K)).app (op ⦋0⦌) c)
          s t) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h'⟩
  obtain ⟨-, _, h₁, q, hq⟩ := (mem_positiveFrames_map hφ c _).1 hw
  obtain ⟨-, _, h₂, q', hq'⟩ := (mem_positiveFrames_map hφ c _).1 hw'
  obtain rfl := segalMorphism_succ_eq_one.1 h₁
  obtain rfl := segalMorphism_succ_eq_one.1 h₂
  exact h (eq_of_mem_of_mem _ (hq 0) (hq' 0) (by
    simp only
    rw [h']))

end FurtherNotions
