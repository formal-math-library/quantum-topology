/-
The graph invariant is linear in the part of the graph inside a cube.
-/
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.RibbonDiagram.CubeClass
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.TensorCat.EndScalar
import Canon.ReshetikhinTuraev.GraphTQFT

/-!
# Regularity of the graph invariant

Graphs in a closed 3-manifold given by surgery agree outside a cube that the surgery link misses,
and show in it the drawings of graphs `P i`.  They have invariants, and these satisfy every linear
relation that holds between the morphisms `F (P i)`.  So the invariant is linear in the morphism
of a coupon, two coupons on a strand may be composed, and a coupon with an identity removed.

## Main results

* `FurtherTheory.GraphTheory.isCubePicture_of_isRecolouring`
* `FurtherTheory.GraphTheory.exists_isGraphInvariant_of_isCubePicture`
-/

open CategoryTheory MonoidalCategory Metric RibbonGraphB ReshetikhinTuraev Set TensorCat

noncomputable section

universe w v u

namespace FurtherTheory.GraphTheory

section Evaluation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The value of a closed graph is linear in a part of it. -/
theorem sum_mul_endScalar_eval_comp (θ : 𝟭 C ≅ 𝟭 C)
    (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) {n : ℕ}
    {X Y Z : FreeMonoidalCategory (C × Bool)}
    (A : RibbonDiagramB C FreeMonoidalCategory.unit (Z.tensor X))
    (B : RibbonDiagramB C (Z.tensor Y) FreeMonoidalCategory.unit) (P : Fin n → RibbonDiagramB C X Y)
    {a : Fin n → k} (ha : ∑ i, a i • RibbonDiagramB.eval θ (P i) = 0) :
    ∑ i, a i * endScalar k (X := 𝟙_ C)
      (RibbonDiagramB.eval θ (A.comp (((RibbonDiagramB.id Z).tensor (P i)).comp B))) = 0 := by
  have hev : ∀ i, RibbonDiagramB.eval θ (A.comp (((RibbonDiagramB.id Z).tensor (P i)).comp B)) =
      RibbonDiagramB.eval θ A ≫ RibbonDiagramB.obj Z ◁ RibbonDiagramB.eval θ (P i) ≫
        RibbonDiagramB.eval θ B := fun i => by
    rw [RibbonDiagramB.eval_comp, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_tensor,
      RibbonDiagramB.eval_id]
    exact congrArg (fun f => RibbonDiagramB.eval θ A ≫ f ≫ RibbonDiagramB.eval θ B)
      (id_tensorHom _ _)
  have hlin : ∀ {W U V : C} (f : 𝟙_ C ⟶ W ⊗ U) (g : W ⊗ V ⟶ 𝟙_ C) (p : Fin n → (U ⟶ V)),
      ∑ i, a i • p i = 0 → ∑ i, a i * endScalar k (f ≫ W ◁ p i ≫ g) = 0 := by
    intro W U V f g p hp
    let φ : (U ⟶ V) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
      { toFun := fun q => f ≫ W ◁ q ≫ g
        map_add' := fun q q' => by simp
        map_smul' := fun c q => by simp }
    calc _ = endScalar k (φ (∑ i, a i • p i)) := by
          rw [map_sum, endScalar_sum h]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, endScalar_smul h]; rfl
      _ = 0 := by rw [hp, map_zero, endScalar_zero]
  simp only [hev]
  exact hlin _ _ _ ha

end Evaluation

open scoped Manifold ContDiff

section Picture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n m : ℕ}

/-- Diagrams that agree outside a cube still do when the same closed curves, which miss the cube,
are recoloured in all of them. -/
theorem isCubePicture_of_isRecolouring {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ} {F : Fin n → Figure C}
    {Λ Λ' : Fin n → Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h : SurfaceDiagram.IsCubePicture ε F fun i => (Λ i).toSurface)
    {κ : ∀ i, Fin m → Fin (Λ i).graph.ribbons} {γ : Fin m → ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, (Λ i).strand (κ i j) s = γ j s)
    (hγ : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, surfacePt (γ j s) ∉ ε '' Icc 0 1) {V : Fin m → C}
    (hΛ : ∀ i, (Λ i).IsRecolouring (κ i) V (Λ' i)) :
    SurfaceDiagram.IsCubePicture ε F fun i => (Λ' i).toSurface where
  cube := h.cube
  inside_eq i := by
    have hoff : ∀ p : ℝ × ℝ × ℝ, surfacePt p ∈ ε '' Icc 0 1 → ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
        p ≠ (Λ i).strand (κ i j) s := by
      rintro p hp j s hs rfl
      exact hγ j s hs (hκ i j s hs ▸ hp)
    rw [← h.inside_eq i, Diagram.figure_toSurface, Diagram.figure_toSurface]
    refine Prod.ext (Set.ext fun z => ?_) ?_
    · constructor
      · rintro ⟨⟨z, hz, rfl⟩, hm⟩
        rw [(hΛ i).2] at hz
        obtain ⟨X, hX, ⟨-, hc⟩ | ⟨j, s, hs, e, -⟩⟩ := hz
        · subst hc
          exact ⟨⟨z, hX, rfl⟩, hm⟩
        · exact absurd e (hoff z.1 hm j s hs)
      · rintro ⟨⟨z, hz, rfl⟩, hm⟩
        refine ⟨⟨z, ?_, rfl⟩, hm⟩
        rw [(hΛ i).2]
        exact ⟨_, hz, Or.inl ⟨fun j s hs => hoff z.1 hm j s hs, rfl⟩⟩
    · simp only [SurfaceFigure.inside, Figure.toSurface, (hΛ i).1]
  outside_eq := by
    have hle : ∀ i j, ∀ z ∈ ((Λ' i).toSurface.figure.outside (ε '' Icc 0 1)).1,
        z ∈ ((Λ' j).toSurface.figure.outside (ε '' Icc 0 1)).1 := by
      intro i j z hz
      rw [Diagram.figure_toSurface] at hz ⊢
      obtain ⟨⟨z, hz, rfl⟩, hm⟩ := hz
      rw [(hΛ i).2] at hz
      obtain ⟨X, hX, hc⟩ := hz
      have hX' : ((((z.1.1, z.1.2.1), z.1.2.2), z.2.1, z.2.2.1, X) : ((ℝ × ℝ) × ℝ) × _) ∈
          ((Λ j).toSurface.figure.outside (ε '' Icc 0 1)).1 := by
        rw [← h.outside_eq i j, Diagram.figure_toSurface]
        exact ⟨⟨_, hX, rfl⟩, hm⟩
      rw [Diagram.figure_toSurface] at hX'
      obtain ⟨⟨y, hy, e⟩, -⟩ := hX'
      have hy' : y = (z.1, z.2.1, z.2.2.1, X) := by
        simp only [Prod.mk.injEq] at e
        obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
        exact Prod.ext (Prod.ext e1 (Prod.ext e2 e3)) e4
      subst hy'
      refine ⟨⟨z, ?_, rfl⟩, hm⟩
      rw [(hΛ j).2]
      refine ⟨X, hy, hc.imp (fun hc => ⟨fun l s hs => ?_, hc.2⟩) ?_⟩
      · rw [hκ j l s hs, ← hκ i l s hs]
        exact hc.1 l s hs
      · rintro ⟨l, s, hs, e, hV⟩
        exact ⟨l, s, hs, by rw [hκ j l s hs, ← hκ i l s hs]; exact e, hV⟩
    intro i j
    refine Prod.ext (Set.ext fun z => ⟨hle i j z, hle j i z⟩) ?_
    have e := congrArg Prod.snd (h.outside_eq i j)
    simp only [Diagram.figure_toSurface] at e ⊢
    simpa only [SurfaceFigure.outside, Figure.toSurface, (hΛ i).1, (hΛ j).1] using e

end Picture

section Invariant

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **Regularity.**  Graphs presented by surgery on one framed link that agree outside a cube off
the link, and show in it the drawings of the graphs `P i`, have invariants that satisfy every
linear relation of the morphisms `F (P i)`. -/
theorem exists_isGraphInvariant_of_isCubePicture (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ) {n m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Fin n → Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κ : ∀ i, Fin m → Fin (Λ i).graph.ribbons} {T : Fin n → InManifold C o}
    (hT : ∀ i, CGP.IsSurgeryPresentation Tb φ (Λ i) (κ i) (T i))
    {X Y : FreeMonoidalCategory (C × Bool)} {P : Fin n → RibbonDiagramB C X Y}
    {B : Fin n → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    (hB : ∀ i, (B i).figure = (P i).figure) {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (B i).figure) fun i => (Λ i).toSurface)
    (hoff : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, surfacePt ((Λ i).strand (κ i j) s) ∉ ε '' Icc 0 1)
    (l : ℤ) :
    ∃ z : Fin n → k, (∀ i, IsGraphInvariant k θ D (T i) l (z i)) ∧
      ∀ a : Fin n → k, ∑ i, a i • RibbonDiagramB.eval θ (P i) = 0 → ∑ i, a i * z i = 0 := by
  have := hθ.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := hθ.2.1
  let : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hend := hθ.1.1.unit_end
  choose Λ' hΛ' using fun (col : Fin m → SimpleClass C) i =>
    Diagram.exists_isRecolouring_of_annular (Λ i) (κ i) (hT i).2.1 (fun j => ((hT i).2.2.1 j).1)
      fun j => (col j).out
  have hpres : ∀ col i, ∃ G, (Λ' col i).IsPresentedBy G := fun col i => by
    obtain ⟨G, D₁, hD₁, hdef⟩ := Diagram.exists_isDeformableTo_drawn
      (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) (Λ' col i)
    exact ⟨G, D₁, hD₁, hdef.symm⟩
  choose G hG using hpres
  refine ⟨fun i => _, fun i => ⟨⟨hθ, hS⟩, hD, inferInstance, m, L, Tb, φ, Λ i, κ i,
    fun col => endScalar k (RibbonDiagramB.eval θ (G col i)), hT i,
    fun col => ⟨Λ' col i, G col i, hΛ' col i, hG col i, (endScalar_smul_id_eq hend _).symm⟩, rfl⟩,
    fun a ha => ?_⟩
  have hcol : ∀ col, ∑ i, a i * endScalar k (RibbonDiagramB.eval θ (G col i)) = 0 := by
    intro col
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hγ : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1,
        (Λ i).strand (κ i j) s = (Λ i₀).strand (κ i₀ j) s := fun i j s _ => by
      obtain ⟨_, -, e₁⟩ := ((hT i).2.2.1 j).2.2
      obtain ⟨_, -, e₂⟩ := ((hT i₀).2.2.1 j).2.2
      refine CGP.sphereChart_injective ?_
      simpa using (e₁ s 0 (by simp)).trans (e₂ s 0 (by simp)).symm
    refine RibbonDiagramB.sum_mul_eq_zero_of_isCubePicture hθ.1.2
      (fun L => endScalar k (RibbonDiagramB.eval θ L))
      (fun A B hAB => by rw [RibbonDiagramB.eval_eq_of_isotopic hθ.1.2 hAB]) (Λ' col) P B hB
      (isCubePicture_of_isRecolouring h hγ (hoff i₀) (hΛ' col)) (G col) (hG col) a
      fun Z A B => sum_mul_endScalar_eval_comp θ hend A B P ha
  calc _ = ∑ i, ∑ col, anomalyFactor k θ D l * (surgeryFactor k θ D ((L.linkingMatrix fun j =>
            (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m *
          ((∏ j, ribbonScalarDim k θ (col j).out) *
            (a i * endScalar k (RibbonDiagramB.eval θ (G col i))))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun col _ => ?_
        simp only [← Finset.mul_sum, hcol, mul_zero]

end Invariant

end FurtherTheory.GraphTheory

end
