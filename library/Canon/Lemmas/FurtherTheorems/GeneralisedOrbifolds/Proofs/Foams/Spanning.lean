/-
Graphs in one connected bordism span all linear maps.
-/
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.CGP.UnitBall.ModelHalves
import Canon.Lemmas.FurtherTheory.GraphFunctorRestriction
import Canon.Lemmas.FurtherTheory.GraphTheory.FunctorTrace
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Span.Proofs.Neck

/-!
# Graphs in one connected bordism span all linear maps

In a theory of a modular category the graphs in one connected bordism from `S` to `S'` give maps
that span all linear maps between the two spaces.  The bordism is bent to a filling of `S'` and of
`S` with the opposite orientation, where the vectors of the graphs span, and the ribbons over the
marked points of `S` bend it back.  When both surfaces are empty, a ball is cut out.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isGluing_of_isGluing`: graphs in the two pieces of a
  gluing of bordisms make a graph in the glued bordism.
* `FurtherTheorems.GeneralisedOrbifolds.exists_unbend_eq`: a graph in a bent bordism, bent back.
* `FurtherTheorems.GeneralisedOrbifolds.span_graphMaps_eq_top`
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.DecoratedCobordism DefectTQFT
open FurtherTheory.GraphTheory SkeinStructure.GraphBasis
open Functor.LaxMonoidal Functor.OplaxMonoidal
open ShortProofs.SurgeryHQFT (sphereSurface)

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- Under a monoidal functor every map between the images comes from bending and bending back. -/
theorem map_unbend_eq {𝒞 𝒟 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒟]
    [MonoidalCategory 𝒟] (F : 𝒞 ⥤ 𝒟) [F.Monoidal] {X Y Z : 𝒞} (a : 𝟙_ 𝒞 ⟶ X ⊗ Y)
    (b : Y ⊗ X ⟶ 𝟙_ 𝒞) (h : a ▷ X ≫ (α_ X Y X).hom ≫ X ◁ b = (λ_ X).hom ≫ (ρ_ X).inv)
    (f : F.obj X ⟶ F.obj Z) :
    F.map (λ_ X).inv ≫ δ F (𝟙_ 𝒞) X ≫
      (F.map a ≫ δ F X Y ≫ f ▷ F.obj Y ≫ μ F Z Y) ▷ F.obj X ≫ μ F (Z ⊗ Y) X ≫
        F.map ((α_ Z Y X).hom ≫ Z ◁ b ≫ (ρ_ Z).hom) = f := by
  have h₁ : ∀ Z : 𝒞, μ F (Z ⊗ Y) X ≫ F.map ((α_ Z Y X).hom ≫ Z ◁ b ≫ (ρ_ Z).hom) =
      δ F Z Y ▷ F.obj X ≫ (α_ _ _ _).hom ≫ F.obj Z ◁ (μ F Y X ≫ F.map b ≫ η F) ≫
        (ρ_ _).hom := fun Z => by
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_rightUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      MonoidalCategory.whiskerLeft_comp]
  have h₂ : F.map (λ_ X).inv ≫ δ F (𝟙_ 𝒞) X ≫ F.map a ▷ F.obj X ≫ μ F (X ⊗ Y) X ≫
      F.map ((α_ X Y X).hom ≫ X ◁ b ≫ (ρ_ X).hom) = 𝟙 _ := by
    have h₃ : F.map (a ▷ X) = δ F (𝟙_ 𝒞) X ≫ F.map a ▷ F.obj X ≫ μ F (X ⊗ Y) X :=
      Functor.Monoidal.map_whiskerRight F a X
    rw [← reassoc_of% h₃]
    simp only [← Functor.map_comp]
    rw [reassoc_of% h]
    simp
  rw [h₁] at h₂ ⊢
  simp only [comp_whiskerRight, Category.assoc] at h₂ ⊢
  rw [← comp_whiskerRight_assoc (μ F Z Y), Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    reassoc_of% h₂]

/-- A submodule with the whiskerings of some maps has those of their linear combinations. -/
theorem whisker_mem_of_mem_span {k : Type v} [Field k] {P Q R U V : ModuleCat.{v} k}
    (A : P ⟶ Q ⊗ V) (B : R ⊗ V ⟶ U) {s : Set (Q ⟶ R)} {K : Submodule k (P ⟶ U)}
    (h : ∀ g ∈ s, A ≫ g ▷ V ≫ B ∈ K) {g : Q ⟶ R} (hg : g ∈ Submodule.span k s) :
    A ≫ g ▷ V ≫ B ∈ K := by
  induction hg using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => simp
  | add g g' _ _ hg hg' => simpa [MonoidalPreadditive.add_whiskerRight] using K.add_mem hg hg'
  | smul c g _ hg => simpa [MonoidalLinear.smul_whiskerRight] using K.smul_mem c hg

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A decorated cobordism is diffeomorphic to one on any equivalent bordism. -/
theorem exists_isDiffeomorphic_of_mk_eq {S T : DecoratedSurface C} (M : DecoratedCobordism S T)
    {W : BordismB S.surface T.surface}
    (h : BordismB.Hom.mk M.toBordismB = BordismB.Hom.mk W) :
    ∃ G : CobordismGraph (S := S) (S' := T) W, M.IsDiffeomorphic ⟨W, G, M.weight⟩ := by
  obtain ⟨ψ, hψ⟩ := BordismB.Hom.mk_eq_mk_iff.1 h
  exact ⟨M.graph.map ψ hψ, ψ, hψ, (M.graph.figure_map ψ hψ).symm, rfl⟩

/-- **Graphs in the two pieces of a gluing** make a graph in the glued bordism. -/
theorem exists_isGluing_of_isGluing {S T U : DecoratedSurface C} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U) {W : BordismB S.surface U.surface}
    (h : ∃ j₁ j₂, BordismB.IsGluing M.toBordismB N.toBordismB W j₁ j₂) :
    ∃ (G : CobordismGraph (S := S) (S' := U) W) (n : ℤ), M.IsGluing N ⟨W, G, n⟩ := by
  obtain ⟨X, hX⟩ := exists_isGluing M N
  obtain ⟨j₁, j₂, hj, -⟩ := id hX
  obtain ⟨i₁, i₂, hi⟩ := h
  obtain ⟨G, hG⟩ := exists_isDiffeomorphic_of_mk_eq X (BordismB.Hom.mk_eq_mk (hj.equiv hi))
  exact ⟨G, _, StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hX hG⟩

variable {S S' : GraphCob C} {n : ℕ} (D : MarkTubes S.surface n)

/-- **A graph in a bent bordism, bent back** by the ribbons over the marked points, is a graph in
the bordism. -/
theorem exists_unbend_eq (W : BordismB S.surface.surface S'.surface.surface)
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := S'.surface.sum (opposite S.surface))
      W.bendIn) (a : ℤ) :
    ∃ (G' : CobordismGraph (S := S.surface) (S' := S'.surface) W) (b : ℤ),
      (λ_ S).inv ≫ (GraphCob.homMk (S := 𝟙_ (GraphCob C)) (T := S' ⊗ ⟨opposite S.surface⟩)
        ⟨W.bendIn, G, a⟩ ▷ S) ≫ (α_ S' ⟨opposite S.surface⟩ S).hom ≫ (S' ◁ ev D 0) ≫ (ρ_ S').hom =
      GraphCob.homMk (S := S) (T := S') ⟨W, G', b⟩ := by
  obtain ⟨n', ⟨D'⟩⟩ := exists_markTubes S'.surface
  let M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    (S'.surface.sum (opposite S.surface)) := ⟨W.bendIn, G, a⟩
  have e₁ : GraphCob.homMk (S := 𝟙_ (GraphCob C)) (T := S' ⊗ ⟨opposite S.surface⟩) M ▷ S =
      GraphCob.homMk (S := 𝟙_ _ ⊗ S) (T := (S' ⊗ ⟨opposite S.surface⟩) ⊗ S)
        (sumCob M (Bent.cyl D 0)) := by
    rw [← tensorHom_id, ← homMk_cyl D]
    exact GraphCob.homMk_tensor (isDisjointUnion_sumCob _ _)
  have e₂ : S' ◁ ev D 0 = GraphCob.homMk (S := S' ⊗ ⟨opposite S.surface⟩ ⊗ S) (T := S' ⊗ 𝟙_ _)
      (sumCob (Bent.cyl D' 0) (Bent.outCob D 0)) := by
    rw [← id_tensorHom, ← homMk_cyl D']
    exact GraphCob.homMk_tensor (isDisjointUnion_sumCob _ _)
  have e₃ : GraphCob.homMk (S := 𝟙_ _ ⊗ S) (T := (S' ⊗ ⟨opposite S.surface⟩) ⊗ S)
        (sumCob M (Bent.cyl D 0)) ≫ (α_ S' ⟨opposite S.surface⟩ S).hom =
      GraphCob.homMk (S := 𝟙_ _ ⊗ S) (T := S' ⊗ ⟨opposite S.surface⟩ ⊗ S)
        ((sumCob M (Bent.cyl D 0)).relabelOut
          (SurfaceIso.sumAssoc S'.surface (opposite S.surface) S.surface)) :=
    homMk_comp_ofIso _ _
  obtain ⟨_, _, h⟩ := BordismB.exists_isGluing_cylinder_self W
  obtain ⟨_, _, hC⟩ := BordismB.exists_isGluing_self_cylinder
    (BordismB.cylinder S.surface.surface)
  obtain ⟨_, _, hD⟩ := BordismB.exists_isGluing_self_cylinder W
  obtain ⟨G₁, b, hG⟩ := exists_isGluing_of_isGluing ((sumCob M (Bent.cyl D 0)).relabelOut
    (SurfaceIso.sumAssoc S'.surface (opposite S.surface) S.surface))
    (sumCob (Bent.cyl D' 0) (Bent.outCob D 0)) ⟨_, _, h.zigzag hC hD⟩
  let X : DecoratedCobordism (DecoratedSurface.empty.sum S.surface)
    (S'.surface.sum DecoratedSurface.empty) := ⟨_, G₁, b⟩
  obtain ⟨G', hG'⟩ := exists_isDiffeomorphic_of_mk_eq ((X.relabelIn
    (SurfaceIso.emptySum S.surface).symm).relabelOut (SurfaceIso.sumEmpty S'.surface)) (W := W)
    (congrArg BordismB.Hom.mk ((BordismB.relabelOut_symm_relabelOut _
      (SurfaceIso.sumEmpty S'.surface).toDiffeomorph (SurfaceIso.sumEmpty S'.surface).preserves
      (SurfaceIso.sumEmpty S'.surface).symm.preserves).trans
      (BordismB.relabelIn_relabelIn_symm W (SurfaceIso.emptySum S.surface).toDiffeomorph
        (SurfaceIso.emptySum S.surface).preserves (SurfaceIso.emptySum S.surface).symm.preserves)))
  refine ⟨G', b, ?_⟩
  rw [e₁, e₂, reassoc_of% e₃, ← Category.assoc (GraphCob.homMk _) (GraphCob.homMk _)]
  refine (congrArg (fun t => (λ_ S).inv ≫ t ≫ (ρ_ S').hom) (GraphCob.homMk_comp
    (S := 𝟙_ (GraphCob C) ⊗ S) (T := S' ⊗ ⟨opposite S.surface⟩ ⊗ S) (U := S' ⊗ 𝟙_ (GraphCob C))
    hG)).trans (Eq.trans ?_ (GraphCob.homMk_congr hG'))
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker (ofIso_comp_homMk (R := S)
    (S := 𝟙_ (GraphCob C) ⊗ S) (T := S' ⊗ 𝟙_ (GraphCob C)) _ X) _).trans ?_)
  exact homMk_comp_ofIso (R := S) (S := S' ⊗ 𝟙_ (GraphCob C)) (T := S') _ _

end Graphs

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

section Theory

variable (Z : RTTheory k θ r) {S T U : DecoratedSurface C}

/-- A change of the weight multiplies the map by a number. -/
theorem exists_map_eq_smul (M : DecoratedCobordism S T) (n : ℤ) :
    ∃ c : k, Z.map M = c • Z.map (⟨M.toBordismB, M.graph, n⟩ : DecoratedCobordism S T) := by
  obtain ⟨c, hc⟩ := DefectTQFT.MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
  exact ⟨_, hc ⟨M.toBordismB, M.graph, n⟩ M.weight⟩

/-- If the graphs in a bent bordism span, then so do those in the bordism. -/
theorem span_graphMaps_of_bendIn (W : BordismB S.surface T.surface)
    (h : Submodule.span k (Set.range fun G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := T.sum (opposite S)) W.bendIn => Z.map (⟨W.bendIn, G, 0⟩ :
        DecoratedCobordism DecoratedSurface.empty (T.sum (opposite S)))) = ⊤) (n : ℤ) :
    Submodule.span k (Set.range fun G : CobordismGraph (S := S) (S' := T) W =>
      Z.map (⟨W, G, n⟩ : DecoratedCobordism S T)) = ⊤ := by
  obtain ⟨m, ⟨D⟩⟩ := exists_markTubes S
  let F := graphFunctor Z.isGraphTQFT.1
  let _ : F.Monoidal := (graphFunctorMonoidal Z.isGraphTQFT.1).toMonoidal
  let X : GraphCob C := ⟨S⟩
  let Y : GraphCob C := ⟨T⟩
  refine eq_top_iff.2 fun f _ => ?_
  rw [← map_unbend_eq F (coev D 0) (ev D 0) (coev_ev D (add_zero 0)) (Z := Y) f, ← Category.assoc]
  refine whisker_mem_of_mem_span _ _ ?_ (h.ge Submodule.mem_top)
  rintro _ ⟨G, rfl⟩
  obtain ⟨G', b, hG⟩ := exists_unbend_eq (S := X) (S' := Y) D W G 0
  obtain ⟨c, hc⟩ := exists_map_eq_smul Z (⟨W, G', b⟩ : DecoratedCobordism S T) n
  have h := congrArg F.map hG
  rw [F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerRight, Category.assoc, Category.assoc,
    ← Category.assoc] at h
  exact Set.mem_of_eq_of_mem (h.trans hc) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨G', rfl⟩))

/-- If the graphs in the two pieces of a gluing span, then every composite is a combination of
graphs in the glued bordism. -/
theorem comp_mem_span_graphMaps {W : BordismB S.surface T.surface}
    {V : BordismB T.surface U.surface} {X : BordismB S.surface U.surface}
    (hX : ∃ j₁ j₂, BordismB.IsGluing W V X j₁ j₂)
    (hW : Submodule.span k (Set.range fun G : CobordismGraph (S := S) (S' := T) W =>
      Z.map (⟨W, G, 0⟩ : DecoratedCobordism S T)) = ⊤)
    (hV : Submodule.span k (Set.range fun G : CobordismGraph (S := T) (S' := U) V =>
      Z.map (⟨V, G, 0⟩ : DecoratedCobordism T U)) = ⊤) (n : ℤ) (f : Z.obj S ⟶ Z.obj T)
    (g : Z.obj T ⟶ Z.obj U) :
    f ≫ g ∈ Submodule.span k (Set.range fun G : CobordismGraph (S := S) (S' := U) X =>
      Z.map (⟨X, G, n⟩ : DecoratedCobordism S U)) := by
  induction hW.ge (Submodule.mem_top (x := f)) using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨G, rfl⟩ := hf
    induction hV.ge (Submodule.mem_top (x := g)) using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨G', rfl⟩ := hg
      obtain ⟨H, m, hH⟩ := exists_isGluing_of_isGluing (⟨W, G, 0⟩ : DecoratedCobordism S T)
        (⟨V, G', 0⟩ : DecoratedCobordism T U) hX
      obtain ⟨c, hc⟩ := exists_map_eq_smul Z (⟨X, H, m⟩ : DecoratedCobordism S U) n
      exact Set.mem_of_eq_of_mem ((Z.isGraphTQFT.1.map_comp _ _ _ hH).symm.trans hc)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨H, rfl⟩))
    | zero => simp
    | add g g' _ _ hg hg' => simpa using Submodule.add_mem _ hg hg'
    | smul c g _ hg => simpa using Submodule.smul_mem _ c hg
  | zero => simp
  | add f f' _ _ hf hf' => simpa using Submodule.add_mem _ hf hf'
  | smul c f _ hf => simpa using Submodule.smul_mem _ c hf

end Theory

variable [IsAlgClosed k] (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
  (Z : RTTheory k θ r)

include hθ hr

/-- The graphs in a connected filling of a surface that is not empty span. -/
theorem span_fillings_of_nonempty {S : DecoratedSurface C} [Nonempty S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] (n : ℤ) :
    Submodule.span k (Set.range fun G : CobordismGraph (S := DecoratedSurface.empty) (S' := S) B =>
      Z.map (⟨B, G, n⟩ : DecoratedCobordism DecoratedSurface.empty S)) = ⊤ := by
  let e : (Z.obj DecoratedSurface.empty ⟶ Z.obj S) →ₗ[k] Z.obj S :=
    { toFun := fun g => (Z.unit.hom ≫ g).hom (1 : k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine eq_top_iff.2 fun g _ => ?_
  have h : e g ∈ (Submodule.span k (Set.range fun G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := S) B => Z.map (⟨B, G, n⟩ : DecoratedCobordism DecoratedSurface.empty S))).map e := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact (span_graphVectors_eq_top hθ hr Z B n).ge Submodule.mem_top
  obtain ⟨g', hg', h⟩ := h
  exact (cancel_epi Z.unit.hom).1 (ModuleCat.hom_ext (LinearMap.ext_ring h)) ▸ hg'

/-- The space of the sphere is not zero. -/
theorem exists_map_sphereSurface_ne_zero :
    ∃ f : Z.obj DecoratedSurface.empty ⟶ Z.obj (sphereSurface C), f ≠ 0 := by
  obtain ⟨B, -, _, _, -, -, -, -, hB, -⟩ := CGP.UnitBall.exists_model_halves
  obtain ⟨β, hβ, -⟩ := (sphereSurface C).isLagrangian
  have h := Z.isGraphTQFT.1.map_comp _ _ _ (FurtherTheory.GraphRestriction.isGluing_plain
    (A := DecoratedSurface.empty) (B := sphereSurface C) (T := DecoratedSurface.empty) rfl rfl rfl
    (W₁ := ⟨B.W, 0⟩) (W₂ := ⟨B.W.reverse, 0⟩) (X := ⟨BordismB.sphere 2, _⟩) ⟨hB, β, hβ, rfl⟩)
  refine ⟨_, fun h0 => closedValue_sphere_ne_zero hθ hr Z _
    ((congrArg (fun f => Z.unit.inv.hom ((Z.unit.hom ≫ f).hom (1 : k)))
      (h.trans (congrArg (· ≫ _) h0))).trans ?_)⟩
  simp

open scoped Manifold in
/-- The graphs in a connected closed manifold span. -/
theorem span_fillings_of_isEmpty {S : DecoratedSurface C} [IsEmpty S.surface.carrier]
    (B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [ConnectedSpace B.carrier] (n : ℤ) :
    Submodule.span k (Set.range fun G : CobordismGraph (S := DecoratedSurface.empty) (S' := S) B =>
      Z.map (⟨B, G, n⟩ : DecoratedCobordism DecoratedSurface.empty S)) = ⊤ := by
  let x : B.carrier := Classical.arbitrary _
  have hx : (𝓡∂ (2 + 1)).IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro h
    have h' : x ∈ (𝓡∂ (2 + 1)).boundary B.carrier := h
    rw [B.boundary_eq] at h'
    rcases h' with ⟨p, -, -⟩ | ⟨p, -, -⟩ <;> exact isEmptyElim p.2
  -- cut out a ball
  obtain ⟨i, hi, -, -⟩ := ShortProofs.SurgeryHQFT.exists_isBall_subset hx Filter.univ_mem
  obtain ⟨A, V, j₁, j, hG, hj, hr₁, hrj, hin, hend⟩ := BordismB.exists_isGluing_ball two_pos hi
  have hs : Nonempty (BordismB.ClosedOrientedManifold.sphere 2).carrier := inferInstance
  have : Nonempty (sphereSurface C).surface.carrier := hs
  have : Nonempty (S.sum (opposite (sphereSurface C))).surface.carrier := hs.map Sum.inr
  have : ConnectedSpace V.bendIn.carrier :=
    BordismB.IsPuncture.connectedSpace two_pos ⟨hi, j, hj, hrj, hin, hend⟩
  have : ConnectedSpace A.carrier := by
    have : Nonempty A.carrier := hs.map A.outEnd
    refine { toPreconnectedSpace := ⟨?_⟩, toNonempty := inferInstance }
    rw [← (hG.continuous_left.isClosedEmbedding hG.injective_left).isInducing
      |>.isPreconnected_image, Set.image_univ, hr₁]
    exact ((convex_closedBall 0 1).isPreconnected).image i hi.1.contMDiff.continuous.continuousOn
  -- every map factors through the space of the sphere
  obtain ⟨f, hf⟩ := exists_map_sphereSurface_ne_zero hθ hr Z
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨g', rfl⟩ : ∃ g', f ≫ g' = g := by
    have h : Function.Injective (Z.unit.hom ≫ f).hom :=
      (LinearMap.injective_or_eq_zero (M := k) (Z.unit.hom ≫ f).hom).resolve_right fun h0 =>
        hf ((cancel_epi Z.unit.hom).1 (ModuleCat.hom_ext h0))
    obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 h)
    have e : Z.unit.hom ≫ f ≫ ModuleCat.ofHom l = 𝟙 _ := ModuleCat.hom_ext hl
    exact ⟨ModuleCat.ofHom l ≫ Z.unit.hom ≫ g, (cancel_epi Z.unit.hom).1 (by rw [reassoc_of% e])⟩
  exact comp_mem_span_graphMaps Z ⟨j₁, j, hG⟩
    (span_fillings_of_nonempty hθ hr Z (S := sphereSurface C) A 0)
    (span_graphMaps_of_bendIn Z (S := sphereSurface C) (T := S) V (span_fillings_of_nonempty hθ hr Z
      (S := S.sum (opposite (sphereSurface C))) V.bendIn 0) 0) n f g'

/-- **The graphs in one connected bordism span all linear maps.** -/
theorem span_graphMaps_eq_top {S S' : DecoratedSurface C} (W : BordismB S.surface S'.surface)
    [ConnectedSpace W.carrier] (n : ℤ) :
    Submodule.span k (Set.range fun T : CobordismGraph (S := S) (S' := S') W =>
      Z.map (⟨W, T, n⟩ : DecoratedCobordism S S')) = ⊤ := by
  have : ConnectedSpace W.bendIn.carrier := ‹ConnectedSpace W.carrier›
  refine span_graphMaps_of_bendIn Z W ?_ n
  cases isEmpty_or_nonempty (S'.sum (opposite S)).surface.carrier with
  | inl h => exact span_fillings_of_isEmpty hθ hr Z (S := S'.sum (opposite S)) W.bendIn 0
  | inr h => exact span_fillings_of_nonempty hθ hr Z (S := S'.sum (opposite S)) W.bendIn 0

end FurtherTheorems.GeneralisedOrbifolds

end
