/-
Duality for surfaces with marked points in the category of decorated cobordisms.
-/
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.DGGPR.Universal.GraphCategory
import Canon.Lemmas.FurtherTheory.GraphTheory.BentRibbons
import Canon.Lemmas.FurtherTheory.GraphTheory.ZigzagWeight
import Canon.Lemmas.StatementNotions.DGGPR.GluingTarget

/-!
# Duality for surfaces with marked points

The bent cylinders over a decorated surface `S`, with the vertical ribbons over its marked points,
are a duality between `S` and the surface `S̄` with the opposite orientation and the opposite signs:
the zigzag of the two is the cylinder, with the sum of the weights.

## Main definitions and results

* `FurtherTheory.GraphTheory.sumCob`: the disjoint union of two decorated cobordisms.
* `FurtherTheory.GraphTheory.Bent.inCob`, `FurtherTheory.GraphTheory.Bent.outCob`: the bent
  cylinders with ribbons.
* `FurtherTheory.GraphTheory.coev_ev`: the zigzag identity in the category of decorated
  cobordisms.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set DGGPR DGGPR.DecoratedCobordism

noncomputable section

universe v u

namespace FurtherTheory.GraphTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Sum

variable {S S' T T' : DecoratedSurface C} (M : DecoratedCobordism S S') (N : DecoratedCobordism T T')

/-- The size of the parts of the cube in which two drawings are juxtaposed. -/
theorem eighth_mem : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) :=
  ⟨by norm_num, le_rfl⟩

/-- The disjoint union of two decorated cobordisms. -/
def sumCob : DecoratedCobordism (S.sum T) (S'.sum T') :=
  ⟨M.toBordismB.sum N.toBordismB, M.graph.juxtapose N.graph eighth_mem, M.weight + N.weight⟩

/-- It is a disjoint union. -/
theorem isDisjointUnion_sumCob : M.IsDisjointUnion N (sumCob M N) :=
  ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
    M.graph.figure_juxtapose_fst N.graph eighth_mem, M.graph.figure_juxtapose_snd N.graph eighth_mem,
    rfl⟩

/-- The points of the graph of a disjoint union. -/
theorem support_sumCob : (sumCob M N).graph.support =
    Sum.inl '' M.graph.support ∪ Sum.inr '' N.graph.support :=
  support_eq_of_disjointUnion (M₁ := M) (M₂ := N) (X := sumCob M N) (ψ := Diffeomorph.refl _ _ _)
    (CGP.isBordismEquiv_refl _) (M.graph.figure_juxtapose_fst N.graph eighth_mem)
    (M.graph.figure_juxtapose_snd N.graph eighth_mem)

/-- The image of the graph of a disjoint union under a map that is differentiable on it. -/
theorem map_figure_sumCob {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : (sumCob M N).toBordismB.carrier → Y)
    (hj : ∀ z ∈ (sumCob M N).graph.figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1) :
    ((sumCob M N).graph.figure.map j).1 =
        (M.graph.figure.map (j ∘ Sum.inl)).1 ∪ (N.graph.figure.map (j ∘ Sum.inr)).1 ∧
      ((sumCob M N).graph.figure.map j).2 =
        (M.graph.figure.map (j ∘ Sum.inl)).2 ∪ (N.graph.figure.map (j ∘ Sum.inr)).2 := by
  have h1 := M.graph.figure_juxtapose_fst N.graph eighth_mem
  have h2 := M.graph.figure_juxtapose_snd N.graph eighth_mem
  have hl := BordismFigure.map_map_of_mem Sum.inl j M.graph.figure
    (fun z _ => ContMDiff.inl.mdifferentiable (n := ∞) (by simp) z.1)
    fun z hz => hj _ (h1.superset (Or.inl ⟨z, hz, rfl⟩))
  have hr := BordismFigure.map_map_of_mem Sum.inr j N.graph.figure
    (fun z _ => ContMDiff.inr.mdifferentiable (n := ∞) (by simp) z.1)
    fun z hz => hj _ (h1.superset (Or.inr ⟨z, hz, rfl⟩))
  exact ⟨(congrArg (image _) h1).trans ((image_union _ _ _).trans
      (congrArg₂ (· ∪ ·) (congrArg Prod.fst hl) (congrArg Prod.fst hr))),
    (congrArg (image _) h2).trans ((image_union _ _ _).trans
      (congrArg₂ (· ∪ ·) (congrArg Prod.snd hl) (congrArg Prod.snd hr)))⟩

end Sum

namespace Bent

variable {S : DecoratedSurface C} {n : ℕ} (D : MarkTubes S n)

/-- The cylinder with the vertical ribbons and the weight `a`. -/
def cyl (a : ℤ) : DecoratedCobordism S S :=
  ⟨BordismB.cylinder S.surface, D.graph, a⟩

/-- The bent cylinder from the empty surface to `S ⊔ S̄`, with the weight `a`. -/
def inCob (a : ℤ) : DecoratedCobordism DecoratedSurface.empty (S.sum (opposite S)) :=
  ⟨(BordismB.cylinder S.surface).bendIn, inGraph D, a⟩

/-- The bent cylinder from `S̄ ⊔ S` to the empty surface, with the weight `a`. -/
def outCob (a : ℤ) : DecoratedCobordism ((opposite S).sum S) DecoratedSurface.empty :=
  ⟨(BordismB.cylinder S.surface).bendOut, outGraph D, a⟩

/-- The cylinder of weight `0` is an identity cylinder. -/
theorem isMappingCylinder_cyl :
    (cyl D 0).IsMappingCylinder (SurfaceIso.refl S).toDiffeomorph :=
  ⟨BordismB.cylinderDiffeomorph S.surface, CGP.isCylinderMap_cylinder S.surface, D.figure_graph,
    rfl⟩

/-- Two cylinders glue to a cylinder. -/
theorem exists_isGluing_cyl :
    ∃ a₁ a₂ : (BordismB.cylinder S.surface).carrier → (BordismB.cylinder S.surface).carrier,
      BordismB.IsGluing (BordismB.cylinder S.surface) (BordismB.cylinder S.surface)
        (BordismB.cylinder S.surface) a₁ a₂ ∧
      D.graph.support = a₁ '' D.graph.support ∪ a₂ '' D.graph.support ∧
      {z ∈ D.graph.figure.1 | z.1 ∉ range (a₁ ∘ (BordismB.cylinder S.surface).outEnd)} =
        (D.graph.figure.map a₁).1 ∪ (D.graph.figure.map a₂).1 := by
  obtain ⟨X, hX⟩ := exists_isGluing (cyl D 0) (cyl D 0)
  obtain ⟨a₁, a₂, h, hs, hf, -⟩ := StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hX
    (refl_gluing (isMappingCylinder_cyl D) hX)
  exact ⟨a₁, a₂, h, hs, hf⟩

/-- A set made of two copies of itself is made of four. -/
theorem image_zigzag {X : Type*} {a₁ a₂ : X → X} {s : Set X} (h : s = a₁ '' s ∪ a₂ '' s) :
    s = Sum.elim (a₂ ∘ a₁) (a₁ ∘ a₁) '' (Sum.inl '' s ∪ Sum.inr '' s) ∪
      Sum.elim (a₂ ∘ a₂) (a₁ ∘ a₂) '' (Sum.inl '' s ∪ Sum.inr '' s) := by
  have e₁ : a₁ '' s = a₁ '' (a₁ '' s) ∪ a₁ '' (a₂ '' s) := by rw [← image_union, ← h]
  have e₂ : a₂ '' s = a₂ '' (a₁ '' s) ∪ a₂ '' (a₂ '' s) := by rw [← image_union, ← h]
  refine h.trans ((congrArg₂ (· ∪ ·) e₁ e₂).trans ?_)
  simp only [image_union, image_image, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  rw [union_comm (_ ∪ _) (_ ∪ _), union_union_union_comm]

/-- The vertical ribbons of a cylinder glued from two cylinders, cut in four. -/
theorem figure_zigzag {a₁ a₂ : (BordismB.cylinder S.surface).carrier →
      (BordismB.cylinder S.surface).carrier}
    (h : BordismB.IsGluing (BordismB.cylinder S.surface) (BordismB.cylinder S.surface)
      (BordismB.cylinder S.surface) a₁ a₂)
    (hf : {z ∈ D.graph.figure.1 | z.1 ∉ range (a₁ ∘ (BordismB.cylinder S.surface).outEnd)} =
      (D.graph.figure.map a₁).1 ∪ (D.graph.figure.map a₂).1) :
    {z ∈ D.graph.figure.1 | z.1 ∉ range (a₁ ∘ (BordismB.cylinder S.surface).outEnd) ∧
        z.1 ∉ a₁ '' range (a₁ ∘ (BordismB.cylinder S.surface).outEnd) ∧
        z.1 ∉ a₂ '' range (a₁ ∘ (BordismB.cylinder S.surface).outEnd)} =
      (D.graph.figure.map (a₂ ∘ a₁)).1 ∪ (D.graph.figure.map (a₁ ∘ a₁)).1 ∪
        ((D.graph.figure.map (a₂ ∘ a₂)).1 ∪ (D.graph.figure.map (a₁ ∘ a₂)).1) := by
  have hV := fun z hz => D.graph.fst_mem_of_mem_figure (z := z) hz
  have d₁ : ∀ w, w ∉ (BordismB.cylinder S.surface).outCollar '' {p | p.1.1 0 = 0} →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) a₁ w := fun w hw =>
    (h.isLocalDiffeomorphAt_left w hw).mdifferentiableAt (by simp)
  have d₂ : ∀ w, w ∉ (BordismB.cylinder S.surface).inCollar '' {p | p.1.1 0 = 0} →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) a₂ w := fun w hw =>
    (h.isLocalDiffeomorphAt_right w hw).mdifferentiableAt (by simp)
  have c₁₁ := BordismFigure.map_map_of_mem a₁ a₁ D.graph.figure (fun z hz => d₁ _ (hV z hz).2.2)
    fun z _ => d₁ _ (h.left_not_mem_outSeam _)
  have c₁₂ := BordismFigure.map_map_of_mem a₁ a₂ D.graph.figure (fun z hz => d₁ _ (hV z hz).2.2)
    fun z hz => d₂ _ fun hw => (hV z hz).2.1 ((h.left_mem_inSeam_iff _).1 hw)
  have c₂₁ := BordismFigure.map_map_of_mem a₂ a₁ D.graph.figure (fun z hz => d₂ _ (hV z hz).2.1)
    fun z hz => d₁ _ fun hw => (hV z hz).2.2 ((h.right_mem_outSeam_iff _).1 hw)
  have c₂₂ := BordismFigure.map_map_of_mem a₂ a₂ D.graph.figure (fun z hz => d₂ _ (hV z hz).2.1)
    fun z _ => d₂ _ (h.right_not_mem_inSeam _)
  rw [← c₁₁, ← c₁₂, ← c₂₁, ← c₂₂]
  have hseam : ∀ w ∈ range (a₁ ∘ (BordismB.cylinder S.surface).outEnd),
      (∀ y, w ≠ (BordismB.cylinder S.surface).inCollar (Manifold.halfLineMk 0, y)) ∧
        ∀ y, w ≠ (BordismB.cylinder S.surface).outCollar (Manifold.halfLineMk 0, y) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨fun y' hy' => h.right_not_mem_inSeam _ ((mem_image_collar_zero_iff _ _).2
      ⟨y', (h.seam y).symm.trans hy'⟩), fun y' hy' => h.left_not_mem_outSeam _
      ((mem_image_collar_zero_iff _ _).2 ⟨y', hy'⟩)⟩
  have hsplit : ((D.graph.figure.map a₁).map a₂).1 ∪ ((D.graph.figure.map a₁).map a₁).1 ∪
      (((D.graph.figure.map a₂).map a₂).1 ∪ ((D.graph.figure.map a₂).map a₁).1) =
      (BordismFigure.map a₁ ((D.graph.figure.map a₁).1 ∪ (D.graph.figure.map a₂).1, ∅)).1 ∪
        (BordismFigure.map a₂ ((D.graph.figure.map a₁).1 ∪ (D.graph.figure.map a₂).1, ∅)).1 := by
    simp only [BordismFigure.map, image_union]
    rw [union_union_union_comm, union_comm]
  rw [hsplit, ← hf]
  ext z
  constructor
  · rintro ⟨hz, h0, h1, h2⟩
    obtain ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ := hf.subset ⟨hz, h0⟩
    · exact Or.inl ⟨w, ⟨hw, fun hs => h1 ⟨w.1, hs, rfl⟩⟩, rfl⟩
    · exact Or.inr ⟨w, ⟨hw, fun hs => h2 ⟨w.1, hs, rfl⟩⟩, rfl⟩
  · rintro (⟨w, ⟨hw, hs⟩, rfl⟩ | ⟨w, ⟨hw, hs⟩, rfl⟩)
    · obtain ⟨hz, h0⟩ := hf.superset (Or.inl ⟨w, hw, rfl⟩)
      refine ⟨hz, h0, fun ⟨w', hw', he⟩ => hs (h.injective_left he ▸ hw'), fun ⟨w', hw', he⟩ => ?_⟩
      obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 he.symm
      exact (hseam w' hw').1 y hy
    · obtain ⟨hz, h0⟩ := hf.superset (Or.inr ⟨w, hw, rfl⟩)
      refine ⟨hz, h0, fun ⟨w', hw', he⟩ => ?_, fun ⟨w', hw', he⟩ => hs (h.injective_right he ▸ hw')⟩
      obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 he
      exact (hseam w' hw').2 y hy

/-- **The zigzag with ribbons**: the two bent cylinders glue to the cylinder, with the sum of their
weights. -/
theorem isGluing_zigzag (a b : ℤ) :
    ((sumCob (inCob D a) (cyl D 0)).relabelOut (SurfaceIso.sumAssoc S (opposite S) S)).IsGluing
      (sumCob (cyl D 0) (outCob D b))
      (((cyl D (a + b)).relabelIn (SurfaceIso.emptySum S)).relabelOut
        (SurfaceIso.sumEmpty S).symm) := by
  obtain ⟨a₁, a₂, h, hs, hf⟩ := exists_isGluing_cyl D
  obtain ⟨β, hβ, hL⟩ := (S.sum ((opposite S).sum S)).isLagrangian
  have hz := h.zigzag h h
  have m₁ := map_figure_sumCob (inCob D a) (cyl D 0) (Sum.elim (a₂ ∘ a₁) (a₁ ∘ a₁)) fun z hzf =>
    (hz.isLocalDiffeomorphAt_left z.1 (((sumCob (inCob D a) (cyl D 0)).relabelOut
      (SurfaceIso.sumAssoc S (opposite S) S)).graph.fst_mem_of_mem_figure hzf).2.2
      ).mdifferentiableAt (by simp)
  have m₂ := map_figure_sumCob (cyl D 0) (outCob D b) (Sum.elim (a₂ ∘ a₂) (a₁ ∘ a₂)) fun z hzf =>
    (hz.isLocalDiffeomorphAt_right z.1 ((sumCob (cyl D 0)
      (outCob D b)).graph.fst_mem_of_mem_figure hzf).2.1).mdifferentiableAt (by simp)
  have eIn : (inGraph D).figure = D.graph.figure := (figure_inGraph D).trans D.figure_graph.symm
  have eOut : (outGraph D).figure = D.graph.figure := (figure_outGraph D).trans D.figure_graph.symm
  refine ⟨_, _, hz, ?_, ?_, ?_, β, hβ, ?_⟩
  · have h1 : ((sumCob (inCob D a) (cyl D 0)).relabelOut
        (SurfaceIso.sumAssoc S (opposite S) S)).graph.support =
        Sum.inl '' D.graph.support ∪ Sum.inr '' D.graph.support :=
      (CobordismGraph.support_relabelOut _ _).trans ((support_sumCob _ _).trans
        (congrArg (fun t => Sum.inl '' t ∪ Sum.inr '' D.graph.support) (support_inGraph D)))
    have h2 : (sumCob (cyl D 0) (outCob D b)).graph.support =
        Sum.inl '' D.graph.support ∪ Sum.inr '' D.graph.support :=
      (support_sumCob _ _).trans
        (congrArg (fun t => Sum.inl '' D.graph.support ∪ Sum.inr '' t) (support_outGraph D))
    refine ((CobordismGraph.support_relabelOut _ _).trans
      (CobordismGraph.support_relabelIn _ _)).trans ?_
    rw [h1, h2]
    exact image_zigzag hs
  · have e₁ := m₁.1.trans (congrArg (fun F => (BordismFigure.map (a₂ ∘ a₁) F).1 ∪
      (D.graph.figure.map (a₁ ∘ a₁)).1) eIn)
    have e₂ := m₂.1.trans (congrArg (fun F => (D.graph.figure.map (a₂ ∘ a₂)).1 ∪
      (BordismFigure.map (a₁ ∘ a₂) F).1) eOut)
    refine Eq.trans ?_ ((figure_zigzag D h hf).trans (congrArg₂ (· ∪ ·) e₁ e₂).symm)
    ext z
    refine and_congr_right fun _ => ?_
    have hin : ∀ y, a₂ (a₁ ((BordismB.cylinder S.surface).inEnd y)) =
        a₁ ((BordismB.cylinder S.surface).outEnd y) := fun y =>
      (congrArg a₂ (h.inCollar_zero y)).trans (h.seam y).symm
    constructor
    · refine fun hz => ⟨fun ⟨y, hy⟩ => hz ⟨Sum.inr (Sum.inl y), (hin y).trans hy⟩, ?_, ?_⟩
      · rintro ⟨_, ⟨x, rfl⟩, hx⟩
        exact hz ⟨Sum.inr (Sum.inr x), hx⟩
      · rintro ⟨_, ⟨x, rfl⟩, hx⟩
        exact hz ⟨Sum.inl x, hx⟩
    · rintro ⟨h0, h1, h2⟩ ⟨x | y | x, hx⟩
      · exact h2 ⟨_, ⟨x, rfl⟩, hx⟩
      · exact h0 ⟨y, (hin y).symm.trans hx⟩
      · exact h1 ⟨_, ⟨x, rfl⟩, hx⟩
  · refine (congrArg Prod.snd D.figure_graph).trans
      (Eq.symm ((congrArg₂ (· ∪ ·) m₁.2 m₂.2).trans ?_))
    have h0 : ∀ {F : BordismFigure C (BordismB.cylinder S.surface).carrier}
        (f : (BordismB.cylinder S.surface).carrier → (BordismB.cylinder S.surface).carrier),
        F = D.graph.figure → (F.map f).2 = ∅ := by
      rintro _ f rfl
      exact (congrArg (image _) (congrArg Prod.snd D.figure_graph)).trans (image_empty _)
    refine (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (h0 _ eIn) (h0 _ rfl))
      (congrArg₂ (· ∪ ·) (h0 _ rfl) (h0 _ eOut))).trans ?_
    simp only [union_self]
    rfl
  · refine Eq.trans ?_ (congrArg (a + 0 + (0 + b) - ·) (maslovIndexB_zigzag
      (L₀ := (DecoratedSurface.empty : DecoratedSurface C).lagrangian) (fun _ h => h) hL)).symm
    show a + b = a + 0 + (0 + b) - 0
    ring

end Bent

section Category

open SkeinStructure.GraphBasis

variable {R S T : GraphCob C}

/-- Reading the outgoing end through an isomorphism is composing with its morphism. -/
theorem homMk_comp_ofIso (M : DecoratedCobordism R.surface S.surface)
    (g : SurfaceIso S.surface T.surface) :
    GraphCob.homMk M ≫ GraphCob.ofIso g = GraphCob.homMk (S := R) (T := T) (M.relabelOut g) := by
  obtain ⟨A, -, hA⟩ := exists_isMappingCylinder g
  obtain ⟨X, hX⟩ := exists_isGluing M A
  rw [GraphCob.ofIso_eq_homMk g hA, GraphCob.homMk_comp hX]
  exact GraphCob.homMk_congr (hA.gluing_right hX)

/-- Reading the incoming end through an isomorphism is composing with its morphism. -/
theorem ofIso_comp_homMk (g : SurfaceIso R.surface S.surface)
    (M : DecoratedCobordism S.surface T.surface) :
    GraphCob.ofIso g ≫ GraphCob.homMk M = GraphCob.homMk (S := R) (T := T) (M.relabelIn g) := by
  obtain ⟨A, -, hA⟩ := exists_isMappingCylinder g
  obtain ⟨X, hX⟩ := exists_isGluing A M
  rw [GraphCob.ofIso_eq_homMk g hA, GraphCob.homMk_comp hX]
  exact GraphCob.homMk_congr (hA.gluing_left hX)

variable {n : ℕ} (D : MarkTubes S.surface n)

/-- The bent cylinder from the empty surface. -/
def coev (a : ℤ) : 𝟙_ (GraphCob C) ⟶ S ⊗ ⟨opposite S.surface⟩ :=
  GraphCob.homMk (S := 𝟙_ (GraphCob C)) (T := S ⊗ ⟨opposite S.surface⟩) (Bent.inCob D a)

/-- The bent cylinder to the empty surface. -/
def ev (a : ℤ) : (⟨opposite S.surface⟩ : GraphCob C) ⊗ S ⟶ 𝟙_ (GraphCob C) :=
  GraphCob.homMk (S := ⟨opposite S.surface⟩ ⊗ S) (T := 𝟙_ (GraphCob C)) (Bent.outCob D a)

/-- The cylinder of weight `0` is the identity. -/
theorem homMk_cyl : GraphCob.homMk (Bent.cyl D 0) = 𝟙 S :=
  (GraphCob.ofIso_eq_homMk _ (Bent.isMappingCylinder_cyl D)).symm

/-- **The zigzag identity**, for bent cylinders with opposite weights. -/
theorem coev_ev {a b : ℤ} (hab : a + b = 0) :
    (coev D a ▷ S) ≫ (α_ S ⟨opposite S.surface⟩ S).hom ≫ (S ◁ ev D b) =
      (λ_ S).hom ≫ (ρ_ S).inv := by
  have h := Bent.isGluing_zigzag D a b
  rw [hab] at h
  have e₁ : coev D a ▷ S = GraphCob.homMk (S := 𝟙_ _ ⊗ S) (T := (S ⊗ ⟨opposite S.surface⟩) ⊗ S)
      (sumCob (Bent.inCob D a) (Bent.cyl D 0)) := by
    rw [← tensorHom_id, ← homMk_cyl D]
    exact GraphCob.homMk_tensor (isDisjointUnion_sumCob _ _)
  have e₂ : S ◁ ev D b = GraphCob.homMk (S := S ⊗ ⟨opposite S.surface⟩ ⊗ S) (T := S ⊗ 𝟙_ _)
      (sumCob (Bent.cyl D 0) (Bent.outCob D b)) := by
    rw [← id_tensorHom, ← homMk_cyl D]
    exact GraphCob.homMk_tensor (isDisjointUnion_sumCob _ _)
  rw [e₁, e₂, ← Category.assoc]
  refine (eq_whisker (homMk_comp_ofIso (T := S ⊗ ⟨opposite S.surface⟩ ⊗ S) _
    (SurfaceIso.sumAssoc _ _ _)) _).trans ((GraphCob.homMk_comp h).trans ?_)
  refine (homMk_comp_ofIso (R := 𝟙_ _ ⊗ S) (S := S) (T := S ⊗ 𝟙_ _)
    ((Bent.cyl D 0).relabelIn (SurfaceIso.emptySum S.surface)) _).symm.trans ?_
  rw [← ofIso_comp_homMk (R := 𝟙_ _ ⊗ S) (S := S) (T := S) (SurfaceIso.emptySum S.surface),
    homMk_cyl, Category.comp_id]
  rfl

end Category

end FurtherTheory.GraphTheory

end
