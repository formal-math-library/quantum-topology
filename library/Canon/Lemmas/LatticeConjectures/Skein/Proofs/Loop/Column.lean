/-
A loop beside a state, as the column of the loop operator.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Diagrams
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.Assembly
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.Product
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.StateMultilinear

/-!
# A loop beside a state

The ring of a slab beside the graph of a configuration is isotopic in the body to the moved loop
beside it. An invariant that resolves this graph into coupons with the entries of the kernel of
the net takes on it the value of the column of the loop operator.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.map_eq_sum_couponGraph`: fused bands with
  contents in the boxes of the vertices give graphs of coupons.
* `LatticeConjectures.Skein.map_unionGraph_slabRing_eq_sum_loopOp`: the column of the loop
  operator.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonGraphB RibbonSkein Set
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {T : FusionTheory M} {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {P : Type*} [DecidableEq P]
  {b : {dir : E → D // Γ.IsBranching dir}}

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {U : Set (ℝ × ℝ × ℝ)}
  {f : InManifold C spaceManifoldOrientation → Z}

omit [DecidableEq V] [DecidableEq E] in
/-- **Contents of the boxes of the vertices give coupons.** A graph that consists of the lanes
along the middles of the bands and of diagrams in the boxes of the vertices has the value of
the graph of coupons whose coupons are the values of the diagrams. -/
theorem IsRegionInvariant.map_eq_couponGraph (hf : IsRegionInvariant ℂ θ U f)
    (hθ : TensorCat.IsRibbon θ) {G : ThickGraph Γ} (hU : G.core ⊆ U) (hΓ : Γ.IsTrivalent)
    {up : E → Bool} {col : E → C} {Q : V → BoxProfile}
    (hQ : ∀ v, (Q v).across (1 / 4) = -1 ∧ (Q v).across (5 / 8) = 0 ∧ (Q v).across (7 / 8) = 1)
    (Λ : ∀ v, Diagram (RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
      (RibbonDiagramB.boundary (G.vertexRow up col v)))
    (hX : (RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).IsCentred)
    (hY : ∀ v, (RibbonDiagramB.boundary (G.vertexRow up col v)).IsCentred)
    (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v)
    (hval : ∀ v, (Λ v).presentedVal hθ hX (hY v) =
      (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).hom ≫
        (φ v ≫ eqToHom (G.obj_vertexRow up col v).symm) ≫
          (RibbonDiagramB.rowEval (G.vertexRow up col v)).inv)
    {K : InManifold C spaceManifoldOrientation}
    (hK : K.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      ((⨆ e, curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e) (G.coreFraming e)
          (outward (up e)) (col e)) ⊔ ⨆ v, (Λ v).figure.map ((Q v).vertexBox G v))) :
    f K = f (G.couponGraph hΓ isSpaceChart_id (subset_univ _) up col φ) := by
  classical
  obtain ⟨S₀, hS, hS₀, hfig⟩ := G.exists_laneShape up col hQ hΓ
  have hσU : ∀ j, (id ∘ G.stateBox Q j) '' Icc 0 1 ⊆ U := by
    rintro j _ ⟨x, -, rfl⟩
    exact hU ((Q _).vertexBox_mem_core G _ x)
  set ψ := fun v => φ v ≫ eqToHom (G.obj_vertexRow up col v).symm with hψ
  rw [hf.eq_boxGraph (hψ := isSpaceChart_id) (hσ := G.isBoxes_vertexBox Q)
      (hσN := fun _ => subset_univ _) (hS := hS) (hN := subset_univ _) hθ
      (by rw [image_id]; exact hS₀.trans hU) hσU
      (fun j => Λ ((Fintype.equivFin V).symm j)) (fun _ => hX) (fun _ => hY _)
      (fun j => RibbonDiagramB.coupon _ _ (ψ ((Fintype.equivFin V).symm j)))
      (fun j => by erw [RibbonDiagramB.eval_coupon]; exact hval _)
      (hK.trans (by
        rw [hfig, ← (Fintype.equivFin V).symm.iSup_comp
          (g := fun v => (Λ v).figure.map ((Q v).vertexBox G v))]))]
  exact hf.map_isotopic ((G.isLooseIsotopic_boxGraph_stateShape up col hQ (hΓ := hΓ) φ
    isSpaceChart_id (subset_univ _) hfig ψ (fun v => by simp [hψ])
    (figure_looseGraph _ _ _)).mono hU)

omit [DecidableEq V] in
/-- **Fused bands and contents.** A graph of outer data and diagrams in boxes, some of whose
values are sums over choices: if each choice is given by diagrams that form, with the outer data,
lanes along the middles of the bands and diagrams in the boxes of the vertices, an invariant of
the graph is the sum over the choices of graphs of coupons. -/
theorem IsRegionInvariant.map_eq_sum_couponGraph (hf : IsRegionInvariant ℂ θ U f)
    (hθ : TensorCat.IsRibbon θ) {G : ThickGraph Γ} (hU : G.core ⊆ U) (hΓ : Γ.IsTrivalent)
    {Q : V → BoxProfile}
    (hQ : ∀ v, (Q v).across (1 / 4) = -1 ∧ (Q v).across (5 / 8) = 0 ∧ (Q v).across (7 / 8) = 1)
    {ι : Type} [Finite ι] [DecidableEq ι] {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {A A' : ι → FreeMonoidalCategory (C × Bool)} {S₁ : Shape C} {hσ : IsBoxes σ}
    {hS : IsOuter σ (fun j => RibbonDiagramB.boundary (A j))
      (fun j => RibbonDiagramB.boundary (A' j)) S₁}
    (hSU : shapePoints S₁ ⊆ U) (hσU : ∀ j, σ j '' Icc 0 1 ⊆ U)
    (hA : ∀ j, (RibbonDiagramB.boundary (A j)).IsCentred)
    (hA' : ∀ j, (RibbonDiagramB.boundary (A' j)).IsCentred)
    {band : E → ι} (hband : Function.Injective band) {K : E → Type*} [∀ e, Fintype (K e)]
    (φ : ∀ j, RibbonDiagramB.obj (A j) ⟶ RibbonDiagramB.obj (A' j))
    (Ξ₀ : ∀ j, Diagram (RibbonDiagramB.boundary (A j)) (RibbonDiagramB.boundary (A' j)))
    (hval₀ : ∀ j, (Ξ₀ j).presentedVal hθ (hA j) (hA' j) =
      (RibbonDiagramB.rowEval _).hom ≫ φ j ≫ (RibbonDiagramB.rowEval _).inv)
    {T' : InManifold C spaceManifoldOrientation}
    (hT : T'.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (shapeFigure S₁ ⊔ ⨆ j, (Ξ₀ j).figure.map (σ j)))
    (φ' : ∀ e, K e → (RibbonDiagramB.obj (A (band e)) ⟶ RibbonDiagramB.obj (A' (band e))))
    (hφ : ∀ e, φ (band e) = ∑ a, φ' e a)
    (Ξ : (∀ e, K e) → ∀ j, Diagram (RibbonDiagramB.boundary (A j))
      (RibbonDiagramB.boundary (A' j)))
    (hband' : ∀ k e, (Ξ k (band e)).presentedVal hθ (hA _) (hA' _) =
      (RibbonDiagramB.rowEval _).hom ≫ φ' e (k e) ≫ (RibbonDiagramB.rowEval _).inv)
    (hoff : ∀ k j, (∀ e, band e ≠ j) → (Ξ k j).presentedVal hθ (hA _) (hA' _) =
      (RibbonDiagramB.rowEval _).hom ≫ φ j ≫ (RibbonDiagramB.rowEval _).inv)
    (up : E → Bool) (col : (∀ e, K e) → E → C)
    (ψ : ∀ k v, 𝟙_ C ⟶ G.coupColour up (col k) v)
    (Λ : ∀ k v, Diagram (RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
      (RibbonDiagramB.boundary (G.vertexRow up (col k) v)))
    (hX : (RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).IsCentred)
    (hY : ∀ k v, (RibbonDiagramB.boundary (G.vertexRow up (col k) v)).IsCentred)
    (hval : ∀ k v, (Λ k v).presentedVal hθ hX (hY k v) =
      (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).hom ≫
        (ψ k v ≫ eqToHom (G.obj_vertexRow up (col k) v).symm) ≫
          (RibbonDiagramB.rowEval (G.vertexRow up (col k) v)).inv)
    (hfig : ∀ k,
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S₁ ⊔ ⨆ j, (Ξ k j).figure.map (σ j)) =
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
          ((⨆ e, curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e) (G.coreFraming e)
            (outward (up e)) (col k e)) ⊔ ⨆ v, (Λ k v).figure.map ((Q v).vertexBox G v))) :
    f T' =
      ∑ k, f (G.couponGraph hΓ isSpaceChart_id (subset_univ _) up (col k) (ψ k)) := by
  classical
  have hσU' : ∀ j, (id ∘ σ j) '' Icc 0 1 ⊆ U := by simpa using hσU
  let w : (∀ e, K e) → ∀ j, RibbonDiagramB.obj (A j) ⟶ RibbonDiagramB.obj (A' j) := fun k j =>
    (RibbonDiagramB.rowEval (A j)).inv ≫ (Ξ k j).presentedVal hθ (hA j) (hA' j) ≫
      (RibbonDiagramB.rowEval (A' j)).hom
  rw [hf.eq_boxGraph (hψ := isSpaceChart_id) (hσ := hσ) (hσN := fun _ => subset_univ _)
    (hS := hS) (hN := subset_univ _) hθ (by rwa [image_id]) hσU' Ξ₀ hA hA'
    (fun j => RibbonDiagramB.coupon (A j) (A' j) (φ j))
    (fun j => by rw [RibbonDiagramB.eval_coupon]; exact hval₀ j) hT,
    hf.map_boxGraph_eq_sum_pi (hψ := isSpaceChart_id) (hσ := hσ)
    (hσU := fun _ => subset_univ _) (hS := hS) (hU := subset_univ _) hθ (by rwa [image_id]) hσU'
    hband (fun _ _ => 1) (fun e a => RibbonDiagramB.coupon _ _ (φ' e a))
    (fun j => RibbonDiagramB.coupon (A j) (A' j) (φ j))
    (fun e => by simp [RibbonDiagramB.eval_coupon, hφ e])
    (fun k j => RibbonDiagramB.coupon _ _ (w k j))
    (fun k e => by simp [w, hband' k e])
    (fun k j hj => by simp [w, hoff k j hj])]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨S', hS', hfig'⟩ := exists_isLoose_boxes hσ hS (Ξ k)
  have hK : (looseGraph isSpaceChart_id hS'
      (subset_univ _)).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
        (shapeFigure S₁ ⊔ ⨆ j, (Ξ k j).figure.map (σ j)) :=
    (figure_looseGraph _ _ _).trans (by rw [hfig'])
  rw [Finset.prod_const_one, one_smul, ← hf.eq_boxGraph (hψ := isSpaceChart_id) (hσ := hσ)
    (hσN := fun _ => subset_univ _) (hS := hS) (hN := subset_univ _) hθ (by rwa [image_id]) hσU'
    (Ξ k) hA hA' (fun j => RibbonDiagramB.coupon _ _ (w k j))
    (fun j => by rw [RibbonDiagramB.eval_coupon]; simp [w]) hK]
  exact hf.map_eq_couponGraph hθ hU hΓ hQ (Λ k) hX (hY k) (ψ k) (hval k)
    (hK.trans (hfig k))

/-- **The loop beside a state is the column of the loop operator**, for an invariant that
resolves the moved loop beside the state into coupons with the entries of the kernel. -/
theorem map_unionGraph_slabRing_eq_sum_loopOp (L : PlaquetteCurves Γ P) {p : P} {s : M}
    (hbridge : (L.loopOp T B b p s).toLinearMap * Modular.admissibleProjection T b =
      (Modular.fusionScale T b).conjAlgEquiv ℂ
        (Modular.netOperator L (fun q => decide (q = p)) (fun _ => s) B b).toLinearMap)
    (hθ : TensorCat.IsRibbon θ) {G : ThickGraph Γ} (σ : Splittings B θ S)
    {f : InManifold C spaceManifoldOrientation → ℂ} (hf : IsRegionInvariant ℂ θ G.collarBody f)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    (hres : ∀ T' : InManifold C spaceManifoldOrientation, IsSpaceShape G.core T'
        (unionShape (G.configShape b.2 L.trivalent σ c) (G.movedRing L (S s) true p 1)) →
      ∃ ψ : ∀ k : ∀ e, EdgeChoice b
          (Modular.netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e,
          ∀ v, 𝟙_ C ⟶ G.coupColour (G.alongBranching b.1) (fun e => S (k e).1) v,
        f T' = ∑ k, f (G.couponGraph L.trivalent isSpaceChart_id (subset_univ _) _ _ (ψ k)) ∧
          ∀ k v, ψ k v = ∑ ℓ, (rootFactor Γ b v
              (Modular.netKernels L (fun q => decide (q = p)) (fun _ => s) B b) ℓ
              (localConfig Γ b.1 c v) (fun d => (k (Γ.edge d)).junction) * weightRatio b c v ℓ) •
            G.vertexCoupon b.2 L.trivalent σ (choiceLabel c k) v ℓ)
    {R : InManifold C spaceManifoldOrientation}
    (hR : R.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (G.slabTube L p)
      (shapeFigure (slabRing (S s) true 2 0))) :
    f (unionGraph (spaceState G b L σ c) R) =
      ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' •
        stateValue T b (spaceState G b L σ) f c' := by
  obtain ⟨T', hT', hiso⟩ := ThickGraph.exists_isLooseIsotopic_unionGraph_movedRing
    (T₀ := spaceState G b L σ c)
    ⟨G.stateShape_isLoose L.trivalent _ _ _, G.shapePoints_subset_core L.trivalent _ _ _,
      G.figure_stateOf b.2 L.trivalent σ _ _ c⟩ (S s) true p hR
  obtain ⟨ψ, hz, hψ⟩ := hres _ hT'
  rw [hf.map_isotopic hiso]
  exact eq_sum_loopOp_stateValue L hbridge σ hc
    (fun col => hf.exists_multilinearMap_couponGraph hθ G
      (ThickGraph.core_subset_bodyAt (by constructor <;> norm_num)) L.trivalent _ col) ψ hz hψ

end LatticeConjectures.Skein
