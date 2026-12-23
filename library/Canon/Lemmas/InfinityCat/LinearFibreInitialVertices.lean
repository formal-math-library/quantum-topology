import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionRelativeAdjoint
import Canon.Lemmas.InfinityCat.LinearFibreVertices
import Canon.Lemmas.InfinityCat.RelativeAdjoint.InitialVertices

/-!
# Vertical arrows into values of a linear functor

Let `F : M ⟶ N` be a linear functor whose underlying functor has a left adjoint.  Its functors of
fibres then have left adjoints whose units give, for every object `n` of `N`, an edge `n ⟶ F x`
over a degenerate edge of `A`.  When the mates for the action are invertible these units commute
with coCartesian transport, so the edge is initial among the arrows vertical over `A` (Lurie,
*Higher algebra*, Proposition 7.3.2.11).

## Main results

* `InfinityCat.IsLinearFunctor.exists_unit_edge`: the edge.
* `InfinityCat.IsLinearFunctor.isInitialOver_of_unit_edge`: it is initial.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

open HomotopyAction CategoryTheory.SegalAction TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A} {F : M ⟶ N}

/-- The unit of a left adjoint on the fibre over `[k]` lies over an invertible edge of `A`, and
is a unit on the fibres of the homotopy categories. -/
theorem IsLinearFunctor.exists_unit_homotopy [InnerFibration p] [InnerFibration (r ≫ p)]
    [InnerFibration (r' ≫ p)] (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    (hF : IsLinearFunctor p r r' F) {L₀} (a₀ : InfinityCat.Adjunction L₀ (hF.fibreFunctor 0))
    {k : ℕ} {Lk} (ak : InfinityCat.Adjunction Lk (hF.fibreFunctor k))
    (y : (fibreQCatAt (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋k⦌)).obj _⦋0⦌) :
    IsInvertibleEdge ((component ak.unit ak.ι₀_unit ak.ι₁_unit y).map
        ((fibre (r' ≫ p) _).ι ≫ r')) ∧
    ∃ (Ld : _) (adjd : Ld ⊣ (hF.homotopyLinearHom hM hN).fibreFunctor (o := ordinal k))
      (u : Ld.obj ((fibreHo p r' k).obj (HomotopyCategory.mk y)) ≅
        (fibreHo p r k).obj (HomotopyCategory.mk (Lk.hom.app _ y))),
      (adjd.unit.app _ ≫ (hF.homotopyLinearHom hM hN).fibreFunctor.map u.hom).1 =
        HomotopyCategory.homMk
          ((component ak.unit ak.ι₀_unit ak.ι₁_unit y).map
            (fibre (r' ≫ p) _).ι).toTruncated := by
  have := hM.isIsofibration.1
  have := hN.isIsofibration.1
  have := hM.isIsofibration.2.1
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 k
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 k
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 0
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  let Fh := hF.homotopyLinearHom hM hN
  obtain ⟨L, ⟨adj⟩⟩ := Adjunction.exists_leftAdjoint_along a₀.homotopyCategoryAdjunction
    (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN 0))
  obtain ⟨Ld, ⟨adjd⟩⟩ := Adjunction.exists_leftAdjoint_along ak.homotopyCategoryAdjunction
    (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN k))
  obtain ⟨u, hu⟩ := Adjunction.exists_iso_unit_along ak.homotopyCategoryAdjunction
    (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN k)) adjd (HomotopyCategory.mk y)
  have hu' : adjd.unit.app _ ≫ Fh.fibreFunctor.map u.hom =
      (fibreHo p r' k).map (ak.homotopyCategoryAdjunction.unit.app (HomotopyCategory.mk y)) := by
    rw [hu, eqToIso.hom, eqToHom_app]
    exact Category.comp_id _
  refine ⟨?_, Ld, adjd, u, congrArg Subtype.val hu'⟩
  let n := (fibreHo p r' k).obj (HomotopyCategory.mk y)
  obtain ⟨z, c, hc⟩ := hN.isTensored_homotopy.exists_cocartesian'
    (Functor.Fiber.fiberInclusion.obj n) n.2 (vertexHom k (Fin.last k))
  let mn : (toBaseHo r' ⋙ baseFunctor p).Fiber (ordinal 0) :=
    Functor.Fiber.mk (IsHomLift.codomain_eq _ (vertexHom k (Fin.last k)) c)
  let c₀ : Functor.Fiber.fiberInclusion.obj n ⟶ Functor.Fiber.fiberInclusion.obj mn := c
  have : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (vertexHom k (Fin.last k)) c₀ := hc
  have hη : IsIso ((toBaseHo r').map (Functor.Fiber.fiberInclusion.map (adjd.unit.app n))) :=
    Fh.isIso_map_unit hM.isTensored_homotopy hN.isTensored_homotopy adj adjd _
      (isLastVertex_vertexHom k) n c₀
  have hiso : IsIso ((toBaseHo r').map (Functor.Fiber.fiberInclusion.map
      (adjd.unit.app n ≫ Fh.fibreFunctor.map u.hom))) := by
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  rw [hu'] at hiso
  exact (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 hiso)

/-- For every object `n` of `N`, an edge `n ⟶ F x` over a degenerate edge of `A` that is a unit
on the fibres of the homotopy categories. -/
theorem IsLinearFunctor.exists_unit_edge [InnerFibration p] [InnerFibration (r ≫ p)]
    [InnerFibration (r' ≫ p)] (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    (hF : IsLinearFunctor p r r' F) {L₀} (a₀ : InfinityCat.Adjunction L₀ (hF.fibreFunctor 0))
    (n : N _⦋0⦌) :
    ∃ (x : M _⦋0⦌) (e : Edge n (F.app _ x)),
      r'.app _ e.edge = A.σ 0 (r'.app _ n) ∧
      ∃ (d : _) (hd : (toBaseHo r' ⋙ baseFunctor p).obj (HomotopyCategory.mk n) = d)
        (Ld : _) (adjd : Ld ⊣ (hF.homotopyLinearHom hM hN).fibreFunctor (o := d))
        (u : Functor.Fiber.fiberInclusion.obj (Ld.obj (Functor.Fiber.mk hd)) ≅
          HomotopyCategory.mk (V := (truncation 2).obj M) x),
        (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 d) u.hom ∧
          Functor.Fiber.fiberInclusion.map (adjd.unit.app (Functor.Fiber.mk hd)) ≫
              (hF.homotopyLinearHom hM hN).toFunctor.map u.hom =
            HomotopyCategory.homMk e.toTruncated := by
  have := hM.isIsofibration.1
  have := hN.isIsofibration.1
  have := hM.isIsofibration.2.1
  have := hM.isIsofibration.2.2.1
  have := hN.isIsofibration.2.2.1
  obtain ⟨k, hk⟩ := NDelta.exists_pt_eq ((r' ≫ p).app _ n)
  obtain ⟨Lk, ⟨ak⟩⟩ := hF.exists_fibre_leftAdjoint hM hN a₀ k
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋k⦌
  let y : (fibreQCatAt (r' ≫ p) s).obj _⦋0⦌ := ⟨n, (vertex_mem_fibre_iff _ _ _).2 hk.symm⟩
  let x₁ := Lk.hom.app _ y
  let η₁ := component ak.unit ak.ι₀_unit ak.ι₁_unit y
  obtain ⟨hinv, Ld, adjd, u, hu⟩ := hF.exists_unit_homotopy hM hN a₀ ak y
  obtain ⟨hcomp, hFc⟩ := hF
  subst hcomp
  let f : Edge (r'.app _ n) ((F ≫ r').app _ x₁.1) :=
    Edge.mk (r'.app _ η₁.edge.1) ((δ_naturality_apply _ _ _).symm.trans
      (congrArg (r'.app _) (congrArg Subtype.val η₁.src_eq)))
      ((δ_naturality_apply _ _ _).symm.trans
      (congrArg (r'.app _) (congrArg Subtype.val η₁.tgt_eq)))
  have hf : IsInvertibleEdge f := isInvertibleEdge_of_edge_eq rfl hinv
  obtain ⟨J⟩ := hf.nonempty_invStruct
  obtain ⟨x, i, ⟨I⟩, hij⟩ := hM.isIsofibration.2.2.2 x₁.1 _ J.inv
    ⟨⟨f, J.invHomId, J.homInvId⟩⟩
  obtain ⟨σ, hσ₂, hσ₀, hσr⟩ := exists_triangle_over r' η₁.edge.1 (F.app _ i.edge)
    ((congrArg Subtype.val η₁.tgt_eq).trans (i.map F).src_eq.symm)
    J.homInvId.simplex (J.homInvId.d₂.trans rfl) (J.homInvId.d₀.trans hij.symm)
  let e : Edge n (F.app _ x) := Edge.mk (N.δ 1 σ)
    (by
      refine (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm.trans ?_
      change N.δ 1 (N.δ 2 σ) = _
      rw [hσ₂]
      exact congrArg Subtype.val η₁.src_eq)
    (by
      refine (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).trans ?_
      change N.δ 0 (N.δ 0 σ) = _
      rw [hσ₀]
      exact (i.map F).tgt_eq)
  have he : r'.app _ e.edge = A.σ 0 (r'.app _ n) := by
    change r'.app _ (N.δ 1 σ) = _
    rw [δ_naturality_apply, hσr]
    exact J.homInvId.d₁
  have hfk : (r' ≫ p).app _ η₁.edge.1 = (NDelta.{u} 1).σ 0 s := by
    obtain ⟨t, ht⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 η₁.edge.2
    obtain rfl := Subsingleton.elim t (SimplexCategory.σ 0)
    exact ht.symm
  let Fh := IsLinearFunctor.homotopyLinearHom (r' := r') ⟨rfl, hFc⟩ hM hN
  let iu : HomotopyCategory.mk (V := (truncation 2).obj M) x₁.1 ≅ HomotopyCategory.mk x :=
    @asIso _ _ _ _ (HomotopyCategory.homMk i.toTruncated) (isIso_homMk_of_invStruct I)
  refine ⟨x, e, he, ordinal k, ((fibreHo p r' k).obj (HomotopyCategory.mk y)).2, Ld, adjd,
    Functor.Fiber.fiberInclusion.mapIso u ≪≫ iu, ?_, ?_⟩
  · have h₁ : (toBaseHo (F ≫ r') ⋙ baseFunctor p).IsHomLift (𝟙 (ordinal.{u} k))
        (Functor.Fiber.fiberInclusion.mapIso u).hom := u.hom.2
    have h₂ : (toBaseHo (F ≫ r') ⋙ baseFunctor p).IsHomLift (𝟙 (ordinal.{u} k)) iu.hom := by
      have hfl : (baseFunctor p).IsHomLift (𝟙 (ordinal.{u} k))
          (HomotopyCategory.homMk f.toTruncated) :=
        @SegalAction.isHomLift_map _ _ _ _ _ _ (baseFunctor p) (toBaseHo r') _ _ (𝟙 (ordinal.{u} k)) _ _ _
          ((fibreHo p r' k).map (HomotopyCategory.homMk η₁.toTruncated)).2
      let fj : HomotopyCategory.mk (V := (truncation 2).obj A) (r'.app _ n) ≅
          HomotopyCategory.mk ((F ≫ r').app _ x₁.1) :=
        ⟨HomotopyCategory.homMk f.toTruncated, HomotopyCategory.homMk J.inv.toTruncated,
          ((nonempty_compStruct_iff _ _ _).1 ⟨J.homInvId⟩).trans (HomotopyCategory.homMk_id _),
          ((nonempty_compStruct_iff _ _ _).1 ⟨J.invHomId⟩).trans (HomotopyCategory.homMk_id _)⟩
      have hfl' : (baseFunctor p).IsHomLift (𝟙 (ordinal.{u} k)) fj.hom := hfl
      have hjl : (baseFunctor p).IsHomLift (𝟙 (ordinal.{u} k)) fj.inv :=
        @IsHomLift.lift_id_inv _ _ _ _ (baseFunctor p) (ordinal.{u} k) _ _ fj hfl'
      rw [toBaseHo_comp_baseFunctor]
      refine isHomLift_homMk (D := (DeltaN.{u} 1)ᵒᵖ) ((F ≫ r') ≫ p) i (𝟙 _) ?_
      refine (congrArg (p.app _) hij).trans ?_
      exact (mk₁_arrowBelow (D := (DeltaN.{u} 1)ᵒᵖ) p J.inv).symm.trans
        ((congrArg ComposableArrows.mk₁ (indexFunctor_map (D := (DeltaN.{u} 1)ᵒᵖ) p J.inv).symm).trans
          (congrArg ComposableArrows.arrowEquiv.symm (arrowMk_eq_of_isHomLift (baseFunctor p)
            (𝟙 (ordinal.{u} k)) fj.inv)))
    exact @IsHomLift.comp_of_lift_id _ _ _ _ _ (ordinal.{u} k) _ _ _ _ _ h₁ h₂
  · have h₁ : Functor.Fiber.fiberInclusion.map (adjd.unit.app _) ≫
        Fh.toFunctor.map (Functor.Fiber.fiberInclusion.map u.hom) =
          HomotopyCategory.homMk (η₁.map (fibre (r' ≫ p) s).ι).toTruncated := hu
    change Functor.Fiber.fiberInclusion.map (adjd.unit.app _) ≫
      Fh.toFunctor.map (Functor.Fiber.fiberInclusion.map u.hom ≫ iu.hom) = _
    refine ((congrArg (_ ≫ ·) (Fh.toFunctor.map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁))).trans ?_
    let σ' : Edge.CompStruct (η₁.map (fibre (r' ≫ p) s).ι) (i.map F) e :=
      Edge.CompStruct.mk σ hσ₂ hσ₀ rfl
    exact HomotopyCategory.homMk_comp_homMk σ'.toTruncated

/-- A vertical arrow that is a unit on the fibres of the homotopy categories is initial among the
arrows vertical over `A`, when the mates at the words of one letter are invertible. -/
theorem IsLinearFunctor.isInitialOver_of_unit_edge [InnerFibration p] [InnerFibration (r ≫ p)]
    [InnerFibration (r' ≫ p)] (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    (hF : IsLinearFunctor p r r' F) {L₀} (a₀ : InfinityCat.Adjunction L₀ (hF.fibreFunctor 0))
    {L} (adj : L ⊣ (hF.homotopyLinearHom hM hN).fibreFunctor (o := ordinal 0))
    (hmate : ∀ W : Word (baseFunctor p) (ordinal 0) IsLastVertex,
      (⟨(baseFunctor p).obj W.obj, W.s, W.t⟩ :
          Σ d, (d ⟶ ordinal 0) × (d ⟶ ordinal 0)) =
        ⟨ordinal 1, vertexHom 1 0, vertexHom 1 (Fin.last 1)⟩ →
      ∀ m, IsIso ((adj.homEquiv ((act hN.isTensored_homotopy W).obj m)
          ((act hM.isTensored_homotopy W).obj (L.obj m))).symm
        ((act hN.isTensored_homotopy W).map (adj.unit.app m) ≫
          ((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
            W).inv.app (L.obj m))))
    {n : N _⦋0⦌} {x : M _⦋0⦌} (e : Edge n (F.app _ x))
    (he : ∃ (d : _) (hd : (toBaseHo r' ⋙ baseFunctor p).obj (HomotopyCategory.mk n) = d)
        (Ld : _) (adjd : Ld ⊣ (hF.homotopyLinearHom hM hN).fibreFunctor (o := d))
        (u : Functor.Fiber.fiberInclusion.obj (Ld.obj (Functor.Fiber.mk hd)) ≅
          HomotopyCategory.mk (V := (truncation 2).obj M) x),
        (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 d) u.hom ∧
          Functor.Fiber.fiberInclusion.map (adjd.unit.app (Functor.Fiber.mk hd)) ≫
              (hF.homotopyLinearHom hM hN).toFunctor.map u.hom =
            HomotopyCategory.homMk e.toTruncated)
    (z : (vertArrows r' (𝟙 N) F) _⦋0⦌) (hz₀ : (vertArrows.π₀ r' (𝟙 N) F).app _ z = n)
    (hz₁ : (vertArrows.π₁ r' (𝟙 N) F).app _ z = x)
    (hza : cylinderEdge (vertArrows.arrow (SSet.const (X := Δ[0]) z))
      (stdSimplex.obj₀Equiv.symm 0) = e.edge) :
    IsInitialOver (vertArrows.π₀ r' (𝟙 N) F) z := by
  have := hM.isIsofibration.1
  have := hN.isIsofibration.1
  have := hM.isIsofibration.2.1
  have := hM.isIsofibration.2.2.1
  have := hN.isIsofibration.2.2.1
  have hr := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1
  have hr' := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1
  let Fh := hF.homotopyLinearHom hM hN
  have hL : ∀ d, ∃ Ld : (toBaseHo r' ⋙ baseFunctor p).Fiber d ⥤
      (toBaseHo r ⋙ baseFunctor p).Fiber d, Nonempty (Ld ⊣ Fh.fibreFunctor) := fun d => by
    obtain ⟨k, rfl⟩ := exists_eq_ordinal d
    obtain ⟨Lk, ⟨ak⟩⟩ := hF.exists_fibre_leftAdjoint hM hN a₀ k
    exact Adjunction.exists_leftAdjoint_along ak.homotopyCategoryAdjunction
      (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN k))
  obtain ⟨d, hd, Ld, adjd, u, hu, hue⟩ := he
  subst hd
  subst hz₀
  subst hz₁
  obtain ⟨hcomp, hFc⟩ := hF
  subst hcomp
  refine vertArrows.isInitialOver_of_toBase p ?_
  have hq := hN.isCoCartesianFibration
  have hp : IsCoCartesianFibration (F ≫ r' ≫ p) := hM.isCoCartesianFibration
  have : InnerFibration (F ≫ r' ≫ p) := hp.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have := vertArrows.innerFibration_π₀ (q := r' ≫ p) (f₀ := 𝟙 N) (f₁ := F)
  refine isInitialOver_of_isFibrewiseInitialOver
    (𝒵 := vertArrows.IsTransportEdge (IsCoCartesianEdge (r' ≫ p))
      (IsCoCartesianEdge (F ≫ r' ≫ p)))
    (by
      rw [show vertArrows.π₀ (r' ≫ p) (𝟙 N) F ≫ r' ≫ p =
          vertArrows.π₀ (r' ≫ p) (𝟙 N) F ≫ 𝟙 N ≫ r' ≫ p by rw [Category.id_comp]]
      exact vertArrows.hasForwardTransport (by rw [Category.id_comp]; exact hq.hasForwardTransport)
        hp.hasForwardTransport hq.hasForwardTransport (fun _ h => h) hFc)
    hq.hasForwardTransport
    (fun w => ⟨by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hq.1 _,
      by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hp.1 _⟩)
    (fun _ h => h.1)
    (fun z' ee hee => ?_)
  let n' := (vertArrows.π₀ (r' ≫ p) (𝟙 N) F).app _ z'
  let x' := (vertArrows.π₁ (r' ≫ p) (𝟙 N) F).app _ z'
  obtain ⟨k, hk⟩ := NDelta.exists_pt_eq ((r' ≫ p).app _ n')
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋k⦌
  obtain ⟨Lk, ⟨ak⟩⟩ :=
    IsLinearFunctor.exists_fibre_leftAdjoint hM hN ⟨rfl, hFc⟩ a₀ k
  obtain ⟨Ld', ⟨adjd'⟩⟩ := hL (ordinal k)
  -- the arrow of `z'`, in the fibre over `[k]`
  let ev := cylinderEdge (vertArrows.arrow (SSet.const (X := Δ[0]) z'))
    (stdSimplex.obj₀Equiv.symm 0)
  let a' : Edge n' (F.app _ x') := Edge.mk ev
    ((δ_one_cylinderEdge _ _).trans (by rw [vertArrows.endIncl_zero_arrow]; simp [n']))
    ((δ_zero_cylinderEdge _ _).trans (by rw [vertArrows.endIncl_one_arrow]; simp [x']))
  have hev : (r' ≫ p).app _ ev = (NDelta.{u} 1).σ 0 s := by
    rw [← cylinderEdge_comp, vertArrows.arrow_comp_proj, cylinderEdge_snd]
    refine congrArg _ ?_
    simpa [n', s] using hk.symm
  have hxs : ((F ≫ r') ≫ p).app _ x' = s := by
    refine Eq.trans ?_ hk.symm
    exact congrArg (fun φ : vertArrows (r' ≫ p) (𝟙 N) F ⟶ NDelta.{u} 1 => φ.app _ z')
      (vertArrows.π₁_comp_eq (q := r' ≫ p) (f₀ := 𝟙 N) (f₁ := F))
  let y : (fibreQCatAt (r' ≫ p) s).obj _⦋0⦌ := ⟨n', (vertex_mem_fibre_iff _ _ _).2 hk.symm⟩
  let x'' : (fibreQCatAt ((F ≫ r') ≫ p) s).obj _⦋0⦌ := ⟨x', (vertex_mem_fibre_iff _ _ _).2 hxs⟩
  let Fk := fibreMap F (Category.assoc F r' p).symm s
  let e' : Edge y (Fk.app _ x'') := Edge.mk ⟨ev, mem_fibre_of_app_eq (SimplexCategory.σ 0) hev⟩
    (Subtype.ext a'.src_eq) (Subtype.ext a'.tgt_eq)
  let ce : HomotopyCategory.mk (V := (truncation 2).obj (fibreQCatAt (r' ≫ p) s).obj) y ⟶
      (toBaseHo Fk).obj (HomotopyCategory.mk x'') := HomotopyCategory.homMk e'.toTruncated
  -- the transport of the unit
  let z₂ := (vertArrows.toBase (r := r') (f₀ := 𝟙 N) (f₁ := F) p).app _ z
  have hz₂₀ : (vertArrows.π₀ (r' ≫ p) (𝟙 N) F).app _ z₂ = (vertArrows.π₀ r' (𝟙 N) F).app _ z :=
    congrArg (fun φ : vertArrows r' (𝟙 N) F ⟶ N => φ.app _ z) (vertArrows.toBase_π₀ p)
  have hz₂₁ : (vertArrows.π₁ (r' ≫ p) (𝟙 N) F).app _ z₂ = (vertArrows.π₁ r' (𝟙 N) F).app _ z :=
    congrArg (fun φ : vertArrows r' (𝟙 N) F ⟶ M => φ.app _ z) (vertArrows.toBase_π₁ p)
  let c : Edge ((vertArrows.π₀ r' (𝟙 N) F).app _ z) n' :=
    (ee.map (vertArrows.π₀ (r' ≫ p) (𝟙 N) F)).ofEq hz₂₀ rfl
  let g : Edge ((vertArrows.π₁ r' (𝟙 N) F).app _ z) x' :=
    (ee.map (vertArrows.π₁ (r' ≫ p) (𝟙 N) F)).ofEq hz₂₁ rfl
  have hsq : HomotopyCategory.homMk c.toTruncated ≫ HomotopyCategory.homMk a'.toTruncated =
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk (g.map F).toTruncated := by
    refine homMk_square_congr ?_ ?_ ?_ ?_ (vertArrows.homMk_square_of_edge ee
      (e.ofEq hz₂₀.symm (congrArg (F.app _) hz₂₁.symm)) a' ?_ rfl)
    · rfl
    · rfl
    · rfl
    · rfl
    · refine Eq.trans ?_ hza
      rw [← SSet.const_comp, vertArrows.arrow_toBase]
  let qN := toBaseHo r' ⋙ baseFunctor p
  let qM := toBaseHo (F ≫ r') ⋙ baseFunctor p
  let Ψ := fibreHo p r' k
  let Φ := fibreHo p (F ≫ r') k
  let f := qN.map (HomotopyCategory.homMk c.toTruncated) ≫ eqToHom (Ψ.obj (HomotopyCategory.mk y)).2
  have hcf : qN.IsHomLift f (HomotopyCategory.homMk c.toTruncated) :=
    (IsHomLift.lift_comp_eqToHom_iff qN _ _ _).2 (IsHomLift.map qN _)
  have hcc := isStronglyCocartesian_homMk_of_isCoCartesianEdge (p := p) c hee.1 f hcf
  have hgl : qM.IsHomLift f (HomotopyCategory.homMk g.toTruncated) := by
    refine isHomLift_of_arrowMk_eq ?_
    rw [← arrowMk_eq_of_isHomLift qN f (HomotopyCategory.homMk c.toTruncated)]
    refine ComposableArrows.arrowEquiv.symm.injective ?_
    have hg' := mk₁_arrowBelow (D := (DeltaN.{u} 1)ᵒᵖ) p (g.map (F ≫ r'))
    have hc' := mk₁_arrowBelow (D := (DeltaN.{u} 1)ᵒᵖ) p (c.map r')
    refine ((congrArg ComposableArrows.mk₁
        (indexFunctor_map (D := (DeltaN.{u} 1)ᵒᵖ) p (g.map (F ≫ r')))).trans hg').trans
      (Eq.trans ?_ ((congrArg ComposableArrows.mk₁
        (indexFunctor_map (D := (DeltaN.{u} 1)ᵒᵖ) p (c.map r'))).trans hc').symm)
    exact congrArg (fun φ : vertArrows (r' ≫ p) (𝟙 N) F ⟶ NDelta.{u} 1 => φ.app _ ee.edge)
      (vertArrows.π₁_comp_eq (q := r' ≫ p) (f₀ := 𝟙 N) (f₁ := F))
  have hgc := isStronglyCocartesian_homMk_of_isCoCartesianEdge (r' := F ≫ r') (p := p) g hee.2 f hgl
  have huc := @Functor.IsStronglyCocartesian.of_isIso _ _ _ _ qM _ _ _ _ (𝟙 (qN.obj (HomotopyCategory.mk ((vertArrows.π₀ r' (𝟙 N) F).app _ z)))) u.hom hu inferInstance
  let w := u.hom ≫ HomotopyCategory.homMk g.toTruncated
  have hwc : qM.IsStronglyCocartesian f (b := Functor.Fiber.fiberInclusion.obj
      (Φ.obj (HomotopyCategory.mk x''))) w := by
    have h := @Functor.IsStronglyCocartesian.comp _ _ _ _ qM _ _ _ _ _ _ (𝟙 _) f _ _ huc hgc
    rw [Category.id_comp] at h
    exact h
  have hmain := Fh.isIso_of_units hM.isTensored_homotopy hN.isTensored_homotopy
    exists_isLastVertex hL adj
    (fun {d} s => by
      obtain ⟨ψ, hψ, hs⟩ := exists_factor s
      exact ⟨ordinal 1, ψ, vertexHom 1 0, vertexHom 1 (Fin.last 1), isLastVertex_vertexHom 1, hψ,
        hs, hmate⟩)
    f adjd adjd' (n' := Ψ.obj (HomotopyCategory.mk y)) (y := Φ.obj (HomotopyCategory.mk x''))
    (HomotopyCategory.homMk c.toTruncated) hcc w
    (Ψ.map ce ≫ (eqToIso (IsLinearFunctor.fibreHo_comp_fibreFunctor hM hN ⟨rfl, hFc⟩ k)).hom.app
      (HomotopyCategory.mk x''))
    (by
      rw [eqToIso.hom, eqToHom_app]
      refine ((congrArg (_ ≫ ·) (Fh.toFunctor.map_comp _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hue))).trans ?_
      refine hsq.symm.trans (congrArg (_ ≫ ·) ?_)
      exact ((congrArg Subtype.val (Category.comp_id (Ψ.map ce))).trans rfl).symm)
  have hinv := Adjunction.isIso_transpose_of_along ak.homotopyCategoryAdjunction
    (eqToIso (IsLinearFunctor.fibreHo_comp_fibreFunctor hM hN ⟨rfl, hFc⟩ k)) adjd' ce hmain
  exact vertArrows.isFibrewiseInitialOver_π₀ Lk.hom ak.unit ak.counit ak.ι₀_unit ak.ι₁_unit
    ak.ι₀_counit ak.ι₁_counit ak.right_triangle z' (x := x'') (n := y) e' rfl rfl rfl hinv

end InfinityCat
