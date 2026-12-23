/-
The value of a state and its probe after all rings are cut.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.DisjointPieces
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutTurns
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Star
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.TowerIsotopy
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushGraph

/-!
# The value of a state and its probe after all rings are cut

After all rings are cut the state and the probe fall apart into one piece in each star: the two
coupons of the vertex joined by three turns. Each piece is worth the composite of the two colours,
so the whole is worth the product of these numbers.

## Main results

* `LatticeConjectures.Skein.ThickGraph.spaceVal_turns`: the value of the pieces in the stars.
* `LatticeConjectures.Skein.ThickGraph.spaceVal_cut`: the value of the fully cut state and probe.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB
open RibbonDiagramB TensorCat
open scoped ContDiff Manifold Topology

universe v u w

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [RightRigidCategory C] [MonoidalCategory C] in
/-- The image of a union of figures is the union of their images. -/
theorem image_iSup_figure {ι : Sort*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (ψ : ℝ × ℝ × ℝ → M) (F : ι → Figure C) :
    Figure.image I ψ (⨆ i, F i) = ⨆ i, Figure.image I ψ (F i) := by
  refine Prod.ext ?_ ?_
  · simp only [Figure.image, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  · ext w
    simp only [Figure.image, Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨w₀, ⟨i, hi⟩, h⟩ => ⟨i, w₀, hi, h⟩, fun ⟨i, w₀, hi, h⟩ => ⟨w₀, ⟨i, hi⟩, h⟩⟩

variable {col : Fin 3 → C} {up : Fin 3 → Bool}
  (e : 𝟙_ C ⟶ tensorList (endObjs (threeRow col up)))
  (g : tensorList (endObjs (threeRow col up)) ⟶ 𝟙_ C)

/-- The drawing of the two coupons lies in the cube. -/
theorem shapePoints_boxShape_one : shapePoints (boxShape e g 1 1) ⊆ Icc 0 1 := by
  have hrow : ∀ x ∈ Icc (0 : ℝ) 1, squareRow 1 x = 1 / 4 + x / 2 := fun x _ => by simp [squareRow]
  rintro p (hp | hp) <;> simp only [mem_iUnion, mem_image] at hp <;> obtain ⟨i, s, hs, rfl⟩ := hp
  · change boxStrand 1 1 i s ∈ Icc 0 1
    have hl : legRow i ∈ Icc (1 / 4 : ℝ) (7 / 8) := by fin_cases i <;> norm_num [legRow]
    have h0 := arcBump_nonneg s
    have h1 := arcBump_le_one s
    simp only [boxStrand, boxDepth, boxPlace, attachAt, squareRow, sub_self, zero_mul, zero_add,
      one_mul, mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> nlinarith [hs.1, hs.2, hl.1, hl.2]
  · change boxSquare 1 1 i s ∈ Icc 0 1
    obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hs
    simp only [boxSquare, boxDepth, boxPlace, squareRow, sub_self, zero_mul, zero_add, one_mul,
      mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> fin_cases i <;> simp [squareLevel] <;> linarith

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

omit [RightRigidCategory C] [MonoidalCategory C] in
/-- The cube of a star: the box of its vertex, followed by the star. -/
theorem exists_starCube (hΓ : Γ.IsTrivalent) (v : V) :
    ∃ β, IsOrientedCube spaceManifoldOrientation β ∧ β '' Icc 0 1 ⊆ G.starMap v '' starDom ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β =ᶠ[𝓝 p] G.starMap v ∘ foldBox := by
  have hpos := isPositiveMap_starMap (G := G) hΓ v
  have hchart := hpos.isSpaceChart isOpen_starDom
  have hΦ : IsRegionEmbedding spaceManifoldOrientation spaceManifoldOrientation (G.starMap v)
      starDom := ⟨hchart.isOpen, hchart.contMDiffOn, hchart.injOn, hchart.preservesAt⟩
  have hfold : IsOrientedCube spaceManifoldOrientation foldBox :=
    ⟨foldBox_space.1.contMDiff, fun p => preservesAt_space_of_det3_pos (foldBox_space.2.2 p),
      foldBox_space.2.1.injOn⟩
  have hsub : foldBox '' Icc 0 1 ⊆ starDom :=
    image_subset_iff.2 fun p hp => Or.inl (mapsTo_foldBox hp)
  obtain ⟨β, hβ, hev⟩ := hΦ.exists_orientedCube hfold hsub
  refine ⟨β, hβ, ?_, hev⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨foldBox p, hsub (mem_image_of_mem _ hp), (hev p hp).self_of_nhds.symm⟩

/-- The object of the coupon at a vertex is that of the row of its three legs. -/
theorem coupColour_eq_legs (up : E → Bool) (col : E → C) (v : V) :
    G.coupColour up col v = tensorList (endObjs (threeRow
      (fun i => col (Γ.edge (G.legDart v i))) fun i => G.away up (G.legDart v i))) := by
  have key : ∀ d, (if (G.isHead d == up (Γ.edge d)) == false then col (Γ.edge d)
      else (col (Γ.edge d))ᘁ) = signedObj (col (Γ.edge d), G.away up d) := fun d => by
    cases h : G.isHead d <;> cases h' : up (Γ.edge d) <;> simp [away, h, h', signedObj]
  simp only [coupColour, key]
  rfl

variable [Fintype V] [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value of the pieces in the stars** is the product of the numbers that they carry. -/
theorem spaceVal_turns (hθ : IsRibbon θ) (hΓ : Γ.IsTrivalent) (colv : V → Fin 3 → C)
    (upv : V → Fin 3 → Bool) (σ : V → Fin 3 → ℝ) (hσ : ∀ v i, σ v i = 1 ∨ σ v i = -1)
    (ev : ∀ v, 𝟙_ C ⟶ tensorList (endObjs (threeRow (colv v) (upv v))))
    (gv : ∀ v, tensorList (endObjs (threeRow (colv v) (upv v))) ⟶ 𝟙_ C) {c : V → k}
    (hc : ∀ v, ev v ≫ gv v = c v • 𝟙 (𝟙_ C)) {T : InManifold C spaceManifoldOrientation}
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (⨆ v, (shapeFigure (turnShape (colv v) (upv v) (σ v) (ev v) (gv v) 0)).map (G.starMap v))) :
    spaceVal hθ T = (∏ v, c v) • 𝟙 (Boundary.empty : Boundary C).evalObj := by
  have hchart := fun v => (isPositiveMap_starMap (G := G) hΓ v).isSpaceChart isOpen_starDom
  choose K L hK hL hKL using fun v =>
    exists_turnDiagram_isotopic (ev v) (gv v) (hchart v) (hσ v)
  choose β hβ hβW hev using fun v => G.exists_starCube hΓ v
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hσ1 : ∀ v i, |σ v i| ≤ 1 := fun v i => by rcases hσ v i with h | h <;> simp [h]
  have hsub := fun v => shapePoints_turnShape_subset (colv v) (upv v) (ev v) (gv v) (hσ1 v) h0
  have hloose := fun v => turnShape_isLoose (colv v) (upv v) (ev v) (gv v) (hσ v) h0
  refine spaceVal_eq_prod_smul hθ (W := fun v => G.starMap v '' starDom) (K := K) (L := L)
    (fun v w hvw => ?_) (fun v => ?_) hKL hβ hβW
    (D := fun v => turnDiagram (ev v) (gv v)) (fun v => ?_) (fun v => ?_) ?_
  · simp only [disjoint_left, mem_image]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact hvw (starMap_inj hΓ hq hp h).1.symm
  · rw [support_of_figure_eq (hK v)]
    exact image_mono (hsub v)
  · have hl := boxShape_isLoose (a := 1) (ev v) (gv v) (right_mem_Icc.2 zero_le_one) (Or.inr rfl)
    have hpts := shapePoints_boxShape_one (ev v) (gv v)
    rw [hL v, ← shapeFigure_boxShape_one,
      ← shapeFigure_move foldBox (fun r => (hl.strand_contDiff r).differentiable (by simp))
        fun r s _ => foldBox_space.1.differentiable (by simp) _]
    exact image_shapeFigure_move_eq hl
      (fun p hp => (hchart v).mdifferentiableAt (Or.inl (mapsTo_foldBox (hpts hp))))
      (fun p _ => foldBox_space.1.differentiable (by simp) p)
      fun p hp => (hev v p (hpts hp)).symm
  · rw [eval_turnDiagram]
    exact hc v
  · rw [hT, image_iSup_figure]
    refine iSup_congr fun v => ?_
    rw [hK v, ← shapeFigure_move (G.starMap v)
      (fun r => ((hloose v).strand_contDiff r).differentiable (by simp)) fun r s hs =>
        ((isPositiveMap_starMap (G := G) hΓ v).contDiffOn.contDiffAt (isOpen_starDom.mem_nhds
          (hsub v (strand_mem_shapePoints r hs)))).differentiableAt (by simp)]
    exact image_shapeFigure_move_eq (hloose v) (fun _ _ => mdifferentiableAt_id)
      (fun p hp => ((isPositiveMap_starMap (G := G) hΓ v).contDiffOn.contDiffAt
        (isOpen_starDom.mem_nhds (hsub v hp))).differentiableAt (by simp))
      fun p _ => Filter.EventuallyEq.rfl

variable [Fintype E]

/-- **The value of a state and its probe after all rings are cut** is the product over the
vertices of the composites of the two colours. -/
theorem spaceVal_cut (hθ : IsRibbon θ) (hΓ : Γ.IsTrivalent) {ρ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hρ : ∀ q, (ρ q).1 = 3 / 8 + q.2.2 / 4 ∧ (ρ q).2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
      (ρ q).2.2 ∈ Ioo (-(1 / 4) : ℝ) (7 / 8))
    (hs : ContDiff ℝ ∞ ρ)
    (hring : ∀ y t, (t ≤ 1 / 2 ∨ 3 / 4 ≤ t) → ρ (1 / 2, y, t) = ringBox (1 / 2, y, t) ∧
      fderiv ℝ ρ (1 / 2, y, t) (1, 0, 0) =
        (1 / 16 : ℝ) • fderiv ℝ ringBox (1 / 2, y, t) (1, 0, 0))
    (up : E → Bool) (col : E → C) (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v)
    (ψ : ∀ v, G.coupColour up col v ⟶ 𝟙_ C) {c : V → k}
    (hc : ∀ v, φ v ≫ ψ v = c v • 𝟙 (𝟙_ C)) {T : InManifold C spaceManifoldOrientation}
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (G.layerFigure up false col (fun v => Arrow.mk (φ v)) ⊔
        G.layerFigure up true col (fun v => Arrow.mk (ψ v)) ⊔
          ⨆ j, (ringCutFigure (col ((Fintype.equivFin E).symm j))).map (G.edgeBox up ρ j))) :
    spaceVal hθ T = (∏ v, c v) • 𝟙 (Boundary.empty : Boundary C).evalObj := by
  refine G.spaceVal_turns hθ hΓ (fun v i => col (Γ.edge (G.legDart v i)))
    (fun v i => G.away up (G.legDart v i)) (fun v i => outward (G.away up (G.legDart v i)))
    (fun v i => ?_)
    (fun v => φ v ≫ eqToHom (G.coupColour_eq_legs up col v))
    (fun v => eqToHom (G.coupColour_eq_legs up col v).symm ≫ ψ v) (fun v => ?_) ?_
  · cases G.away up (G.legDart v i) <;> simp [outward]
  · rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact hc v
  · rw [hT, layerFigure_sup_cut hΓ hρ hs hring]
    · exact fun v => (Arrow.arrow_mk_comp_eqToHom _ _).symm
    · exact fun v => (Arrow.arrow_mk_eqToHom_comp _ _).symm

end ThickGraph

end LatticeConjectures.Skein
