import Canon.Lemmas.CategoryTheory.AdjunctionAlongEquivalences
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionAdjoint
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy
import Canon.Lemmas.InfinityCat.LinearConservative
import Canon.Lemmas.InfinityCat.LinearFibreAdjoint
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FromFibres
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalBaseChange

/-!
# Vertical arrows out of values of a linear functor

Let `F : M ⟶ N` be a linear functor whose underlying functor has a right adjoint.  Its functors of
fibres then have right adjoints, their counits lie over invertible edges of `A`, and moving their
sources along the inverses gives for every object `n` of `N` an edge `F x ⟶ n` over a degenerate
edge of `A` that is final among the arrows vertical over `A` and is the counit of a right adjoint
on homotopy categories of fibres (Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main results

* `InfinityCat.IsLinearFunctor.exists_final_edge`: the edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

open HomotopyAction CategoryTheory.SegalAction TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- Every object of `Δᵒᵖ` is some `[n]`. -/
theorem HomotopyAction.exists_eq_ordinal (d : (DeltaN.{u} 1)ᵒᵖ) : ∃ k : ℕ, d = ordinal k := by
  refine ⟨((d.unop.shape) 0).len, congrArg op (congrArg DeltaN.of (funext fun i => ?_))⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- Every object of `Δᵒᵖ` has a last vertex. -/
theorem HomotopyAction.exists_isLastVertex (d : (DeltaN.{u} 1)ᵒᵖ) :
    ∃ t : d ⟶ ordinal 0, IsLastVertex t := by
  obtain ⟨k, rfl⟩ := exists_eq_ordinal d
  exact ⟨_, isLastVertex_vertexHom k⟩

/-- Every vertex is the first one of an edge that ends in the last vertex. -/
theorem HomotopyAction.exists_factor {d : (DeltaN.{u} 1)ᵒᵖ} (s : d ⟶ ordinal 0) :
    ∃ ψ : d ⟶ ordinal 1, IsLastVertex (ψ ≫ vertexHom 1 (Fin.last 1)) ∧
      ψ ≫ vertexHom 1 0 = s := by
  obtain ⟨k, rfl⟩ := exists_eq_ordinal d
  let i : Fin (k + 1) := (s.unop 0).toOrderHom 0
  let ψ : ordinal.{u} k ⟶ ordinal 1 := Quiver.Hom.op
    (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ => ⦋k⦌ from
      fun _ => SimplexCategory.mkOfLe i (Fin.last k) (Fin.le_last i))
  refine ⟨ψ, ⟨k, congrArg (Sigma.mk _) ?_⟩, ?_⟩
  · refine Quiver.Hom.unop_inj (funext fun j => ?_)
    apply SimplexCategory.Hom.ext
    ext (a : Fin 1)
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rfl
  · refine Quiver.Hom.unop_inj (funext fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    apply SimplexCategory.Hom.ext
    ext (a : Fin 1)
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rfl

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A} {F : M ⟶ N}

/-- The class of a coCartesian edge is strongly cocartesian over every arrow it lies over. -/
theorem isStronglyCocartesian_homMk_of_isCoCartesianEdge [Quasicategory N] {a b : N _⦋0⦌}
    (e : Edge a b) (he : IsCoCartesianEdge (r' ≫ p) e.edge) {R S : (DeltaN.{u} 1)ᵒᵖ} (f : R ⟶ S)
    (hf : (toBaseHo r' ⋙ baseFunctor p).IsHomLift f (HomotopyCategory.homMk e.toTruncated)) :
    (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian f
      (HomotopyCategory.homMk e.toTruncated) := by
  rw [toBaseHo_comp_baseFunctor] at hf ⊢
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk (p := (show N ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r' ≫ p))
    (e := e) he f ?_
  refine (mk₁_arrowBelow (D := (DeltaN.{u} 1)ᵒᵖ) (r' ≫ p) e).symm.trans
    ((congrArg ComposableArrows.mk₁ (indexFunctor_map (D := (DeltaN.{u} 1)ᵒᵖ) (r' ≫ p) e).symm).trans ?_)
  exact congrArg ComposableArrows.arrowEquiv.symm
    (arrowMk_eq_of_isHomLift (baseFunctor (r' ≫ p)) f (HomotopyCategory.homMk e.toTruncated))

/-- The functor of fibres on homotopy categories commutes with the comparisons of fibres. -/
theorem IsLinearFunctor.fibreHo_comp_fibreFunctor (hM : IsLeftTensored p r)
    (hN : IsLeftTensored p r') (hF : IsLinearFunctor p r r' F) (k : ℕ) :
    toBaseHo (fibreMap F (show F ≫ r' ≫ p = r ≫ p by rw [← Category.assoc, hF.1])
        (NDelta.pt fun _ : Fin 1 => ⦋k⦌)) ⋙ fibreHo p r' k =
      fibreHo p r k ⋙ (hF.homotopyLinearHom hM hN).fibreFunctor := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) (fun x y e => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Functor.Fiber.hom_ext rfl

/-- The counit of a right adjoint on the fibre over `[k]` lies over an invertible edge of `A`, and
is a counit on the fibres of the homotopy categories. -/
theorem IsLinearFunctor.exists_counit_homotopy [InnerFibration p] [InnerFibration (r ≫ p)]
    [InnerFibration (r' ≫ p)] (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    (hF : IsLinearFunctor p r r' F) {G₀} (a₀ : InfinityCat.Adjunction (hF.fibreFunctor 0) G₀)
    {k : ℕ} {Gk} (ak : InfinityCat.Adjunction (hF.fibreFunctor k) Gk)
    (y : (fibreQCatAt (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋k⦌)).obj _⦋0⦌) :
    IsInvertibleEdge ((component ak.counit ak.ι₀_counit ak.ι₁_counit y).map
        ((fibre (r' ≫ p) _).ι ≫ r')) ∧
    ∃ (Gd : _) (adjd : (hF.homotopyLinearHom hM hN).fibreFunctor (o := ordinal k) ⊣ Gd)
      (u : (fibreHo p r k).obj (HomotopyCategory.mk (Gk.hom.app _ y)) ≅
        Gd.obj ((fibreHo p r' k).obj (HomotopyCategory.mk y))),
      ((hF.homotopyLinearHom hM hN).fibreFunctor.map u.hom ≫ adjd.counit.app _).1 =
        HomotopyCategory.homMk
          ((component ak.counit ak.ι₀_counit ak.ι₁_counit y).map
            (fibre (r' ≫ p) _).ι).toTruncated := by
  have := hM.isIsofibration.1
  have := hN.isIsofibration.1
  have := hM.isIsofibration.2.1
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 k
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 k
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 0
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  let Fh := hF.homotopyLinearHom hM hN
  obtain ⟨G, ⟨adj⟩⟩ := Adjunction.exists_rightAdjoint_along a₀.homotopyCategoryAdjunction
    (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN 0))
  obtain ⟨Gd, ⟨adjd⟩⟩ := Adjunction.exists_rightAdjoint_along ak.homotopyCategoryAdjunction
    (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN k))
  obtain ⟨u, hu⟩ := Adjunction.exists_iso_counit_along ak.homotopyCategoryAdjunction
    (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN k)) adjd (HomotopyCategory.mk y)
  have hu' : Fh.fibreFunctor.map u.hom ≫ adjd.counit.app _ =
      (fibreHo p r' k).map (ak.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk y)) := by
    rw [hu, eqToIso.inv, eqToHom_app]
    exact Category.id_comp _
  refine ⟨?_, Gd, adjd, u, congrArg Subtype.val hu'⟩
  let n := (fibreHo p r' k).obj (HomotopyCategory.mk y)
  obtain ⟨z, c, hc⟩ := hN.isTensored_homotopy.exists_cocartesian'
    (Functor.Fiber.fiberInclusion.obj n) n.2 (vertexHom k (Fin.last k))
  let mn : (toBaseHo r' ⋙ baseFunctor p).Fiber (ordinal 0) :=
    Functor.Fiber.mk (IsHomLift.codomain_eq _ (vertexHom k (Fin.last k)) c)
  let c₀ : Functor.Fiber.fiberInclusion.obj n ⟶ Functor.Fiber.fiberInclusion.obj mn := c
  have : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (vertexHom k (Fin.last k)) c₀ := hc
  have hε : IsIso ((toBaseHo r').map (Functor.Fiber.fiberInclusion.map (adjd.counit.app n))) :=
    Fh.isIso_map_counit hM.isTensored_homotopy hN.isTensored_homotopy adj adjd _
      (isLastVertex_vertexHom k) n c₀
  have hiso : IsIso ((toBaseHo r').map (Functor.Fiber.fiberInclusion.map
      (Fh.fibreFunctor.map u.hom ≫ adjd.counit.app n))) := by
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  rw [hu'] at hiso
  exact (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 hiso)

/-- For every object `n` of `N`, an edge `F x ⟶ n` over a degenerate edge of `A` that is final
among the arrows vertical over `A` and is a counit on the fibres of the homotopy categories. -/
theorem IsLinearFunctor.exists_final_edge [InnerFibration p] [InnerFibration (r ≫ p)]
    [InnerFibration (r' ≫ p)] (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    (hF : IsLinearFunctor p r r' F) {G₀} (a₀ : InfinityCat.Adjunction (hF.fibreFunctor 0) G₀)
    (n : N _⦋0⦌) :
    ∃ (x : M _⦋0⦌) (e : Edge (F.app _ x) n),
      r'.app _ e.edge = A.σ 0 (r'.app _ (F.app _ x)) ∧
      (∀ z : (vertArrows r' F (𝟙 N)) _⦋0⦌, (vertArrows.π₀ r' F (𝟙 N)).app _ z = x →
        (vertArrows.π₁ r' F (𝟙 N)).app _ z = n →
        cylinderEdge (vertArrows.arrow (SSet.const (X := Δ[0]) z))
          (stdSimplex.obj₀Equiv.symm 0) = e.edge →
        IsFinalOver (vertArrows.π₁ r' F (𝟙 N)) z) ∧
      ∃ (d : _) (hd : (toBaseHo r' ⋙ baseFunctor p).obj (HomotopyCategory.mk n) = d)
        (Gd : _) (adjd : (hF.homotopyLinearHom hM hN).fibreFunctor (o := d) ⊣ Gd)
        (u : HomotopyCategory.mk (V := (truncation 2).obj M) x ≅
          Functor.Fiber.fiberInclusion.obj (Gd.obj (Functor.Fiber.mk hd))),
        (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 d) u.hom ∧
          (hF.homotopyLinearHom hM hN).toFunctor.map u.hom ≫
              Functor.Fiber.fiberInclusion.map (adjd.counit.app (Functor.Fiber.mk hd)) =
            HomotopyCategory.homMk e.toTruncated := by
  have := hM.isIsofibration.1
  have := hN.isIsofibration.1
  have := hM.isIsofibration.2.1
  have := hM.isIsofibration.2.2.1
  have := hN.isIsofibration.2.2.1
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1
  obtain ⟨k, hk⟩ := NDelta.exists_pt_eq ((r' ≫ p).app _ n)
  obtain ⟨Gk, ⟨ak⟩⟩ := hF.exists_fibre_rightAdjoint hM hN a₀ k
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋k⦌
  let y : (fibreQCatAt (r' ≫ p) s).obj _⦋0⦌ := ⟨n, (vertex_mem_fibre_iff _ _ _).2 hk.symm⟩
  let x₁ := Gk.hom.app _ y
  let ε₁ := component ak.counit ak.ι₀_counit ak.ι₁_counit y
  obtain ⟨hinv, Gd, adjd, u, hu⟩ := hF.exists_counit_homotopy hM hN a₀ ak y
  obtain ⟨hcomp, hFc⟩ := hF
  subst hcomp
  let f : Edge ((F ≫ r').app _ x₁.1) (r'.app _ n) :=
    Edge.mk (r'.app _ ε₁.edge.1) ((δ_naturality_apply _ _ _).symm.trans
      (congrArg (r'.app _) (congrArg Subtype.val ε₁.src_eq)))
      ((δ_naturality_apply _ _ _).symm.trans
      (congrArg (r'.app _) (congrArg Subtype.val ε₁.tgt_eq)))
  have hf : IsInvertibleEdge f := isInvertibleEdge_of_edge_eq rfl hinv
  obtain ⟨x, i, ⟨I⟩, hif⟩ := hM.isIsofibration.2.2.2 x₁.1 _ f
    hf.nonempty_invStruct
  have hrx : r'.app _ (F.app _ x) = r'.app _ n := by
    refine (congrArg ((F ≫ r').app _) i.tgt_eq.symm).trans ?_
    rw [δ_naturality_apply, hif]
    exact f.tgt_eq
  have hτ₀ : A.δ 0 ((F ≫ r').app _ I.invHomId.simplex) = r'.app _ ε₁.edge.1 := by
    rw [← δ_naturality_apply, I.invHomId.d₀]
    exact hif
  obtain ⟨σ, hσ₂, hσ₀, hσr⟩ := exists_triangle_over r' (F.app _ I.inv.edge) ε₁.edge.1
    ((I.inv.map F).tgt_eq.trans (congrArg Subtype.val ε₁.src_eq).symm)
    ((F ≫ r').app _ I.invHomId.simplex)
    (by rw [← δ_naturality_apply, I.invHomId.d₂]; rfl) hτ₀
  let e : Edge (F.app _ x) n := Edge.mk (N.δ 1 σ)
    (by
      refine (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm.trans ?_
      change N.δ 1 (N.δ 2 σ) = _
      rw [hσ₂]
      exact (I.inv.map F).src_eq)
    (by
      refine Eq.trans ?_ (congrArg Subtype.val ε₁.tgt_eq)
      refine (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).trans ?_
      change N.δ 0 (N.δ 0 σ) = _
      rw [hσ₀]
      rfl)
  have he : r'.app _ e.edge = A.σ 0 (r'.app _ (F.app _ x)) := by
    change r'.app _ (N.δ 1 σ) = _
    rw [δ_naturality_apply, hσr, ← δ_naturality_apply, I.invHomId.d₁]
    exact σ_naturality_apply (F ≫ r') 0 x
  have hxs : ((F ≫ r') ≫ p).app _ x = s :=
    (congrArg (p.app _) hrx).trans hk.symm
  let x' : (fibreQCatAt ((F ≫ r') ≫ p) s).obj _⦋0⦌ := ⟨x, (vertex_mem_fibre_iff _ _ _).2 hxs⟩
  have hep : (r' ≫ p).app _ e.edge = (NDelta.{u} 1).σ 0 s := by
    rw [NatTrans.comp_app_apply, he, σ_naturality_apply]
    exact congrArg _ hxs
  let e' : Edge ((fibreMap F (Category.assoc F r' p).symm s).app _ x') y :=
    Edge.mk ⟨e.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hep⟩
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have hip : ((F ≫ r') ≫ p).app _ i.edge = (NDelta.{u} 1).σ 0 s := by
    rw [NatTrans.comp_app_apply, hif]
    obtain ⟨t, ht⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 ε₁.edge.2
    obtain rfl := Subsingleton.elim t (SimplexCategory.σ 0)
    exact ht.symm
  obtain ⟨i₀, hi₀, hi₀'⟩ := exists_invertible_fibre_edge (q := (F ≫ r') ≫ p) (f := i)
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ hip
  let i' : Edge x₁ x' := Edge.mk i₀ (Subtype.ext ((congrArg (M.δ 1) hi₀).trans i.src_eq))
    (Subtype.ext ((congrArg (M.δ 0) hi₀).trans i.tgt_eq))
  have : Quasicategory (fibreQCatAt ((F ≫ r') ≫ p) s).obj := (fibreQCatAt _ s).property
  have : Quasicategory (fibreQCatAt (r' ≫ p) s).obj := (fibreQCatAt _ s).property
  have hi' : IsIso (HomotopyCategory.homMk i'.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk i').1 ((isInvertibleEdge_iff_edge i').1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' i₀) (f' := i') rfl hi₀'))
  let Fk := fibreMap F (Category.assoc F r' p).symm s
  let X₀ := HomotopyCategory.mk (V := (truncation 2).obj (fibreQCatAt ((F ≫ r') ≫ p) s).obj) x₁
  let X := HomotopyCategory.mk (V := (truncation 2).obj (fibreQCatAt ((F ≫ r') ≫ p) s).obj) x'
  let Y := HomotopyCategory.mk (V := (truncation 2).obj (fibreQCatAt (r' ≫ p) s).obj) y
  let ci : X₀ ⟶ X := HomotopyCategory.homMk i'.toTruncated
  let ce : (toBaseHo Fk).obj X ⟶ Y := HomotopyCategory.homMk e'.toTruncated
  let cε : (toBaseHo Fk).obj X₀ ⟶ Y := HomotopyCategory.homMk ε₁.toTruncated
  have : IsIso ci := hi'
  -- the new edge is the counit moved along the inverse of `i`
  have hmove : (toBaseHo Fk).map ci ≫ ce = cε := by
    change HomotopyCategory.homMk (i'.map Fk).toTruncated ≫ ce = cε
    obtain ⟨g, hg⟩ := exists_homMk_eq (HomotopyCategory.homMk (i'.map Fk).toTruncated ≫ ce)
    refine hg.symm.trans ?_
    refine homMk_eq_of_map_fibre_ι (D := (DeltaN.{u} 1)ᵒᵖ) (r' ≫ p) s g ε₁ ?_
    refine ((nonempty_compStruct_iff _ _ _).1 ((((nonempty_compStruct_iff _ _ _).2 hg.symm)).map
      fun t => t.map (fibre (r' ≫ p) s).ι)).symm.trans ?_
    let σ' : Edge.CompStruct (I.inv.map F) (ε₁.map (fibre (r' ≫ p) s).ι) e :=
      Edge.CompStruct.mk σ hσ₂ hσ₀ rfl
    let a₁ : Edge (F.app _ x₁.1) (F.app _ x) := (i'.map Fk).map (fibre (r' ≫ p) s).ι
    have ha₁ : a₁ = i.map F := Edge.ext (congrArg (F.app _) hi₀)
    let b₁ : Edge (F.app _ x) n := e'.map (fibre (r' ≫ p) s).ι
    have hb₁ : b₁ = e := Edge.ext rfl
    change HomotopyCategory.homMk a₁.toTruncated ≫ HomotopyCategory.homMk b₁.toTruncated = _
    rw [ha₁, hb₁]
    refine (congrArg (_ ≫ ·) (HomotopyCategory.homMk_comp_homMk σ'.toTruncated).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((nonempty_compStruct_iff _ _ _).1 ⟨I.homInvId.map F⟩)).trans ?_)
    rw [Edge.map_id]
    exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)
  let a : toBaseHo Fk ⊣ HoCat.functor Gk := ak.homotopyCategoryAdjunction
  have hfin : IsIso (a.unit.app X ≫ (HoCat.functor Gk).map ce) := by
    exact a.isIso_transpose_of_map_comp_eq_counit ci hi' ce hmove
  refine ⟨x, e, he, fun z hz₀ hz₁ hza => ?_, ?_⟩
  · refine vertArrows.isFinalOver_of_toBase p ?_
    have hq := hN.isCoCartesianFibration
    have hp : IsCoCartesianFibration (F ≫ r' ≫ p) := hM.isCoCartesianFibration
    have : InnerFibration (F ≫ r' ≫ p) := hp.1
    have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
    have := vertArrows.innerFibration_π₁ (q := r' ≫ p) (f₀ := F) (f₁ := 𝟙 N)
    refine isFinalOver_of_isFibrewiseFinalOver
      (𝒵 := vertArrows.IsTransportEdge (IsCoCartesianEdge (F ≫ r' ≫ p))
        (IsCoCartesianEdge (r' ≫ p)))
      (by
        rw [show vertArrows.π₁ (r' ≫ p) F (𝟙 N) ≫ r' ≫ p =
            vertArrows.π₀ (r' ≫ p) F (𝟙 N) ≫ F ≫ r' ≫ p by
          simpa using vertArrows.π₁_comp_eq (q := r' ≫ p) (f₀ := F) (f₁ := 𝟙 N)]
        exact vertArrows.hasForwardTransport hp.hasForwardTransport
          (by rw [Category.id_comp]; exact hq.hasForwardTransport)
          hq.hasForwardTransport hFc fun _ h => h)
      hq.hasForwardTransport
      (fun w => ⟨by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hp.1 _,
        by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hq.1 _⟩)
      (fun _ h => h.2)
      (vertArrows.isFibrewiseFinalOver_π₁ Gk.hom ak.unit ak.counit ak.ι₀_unit ak.ι₁_unit
        ak.ι₀_counit ak.ι₁_counit ak.left_triangle _ (x := x') (n := y) e' ?_ ?_ ?_ hfin)
    · exact (congrArg (fun φ : vertArrows r' F (𝟙 N) ⟶ M => φ.app _ z)
        (vertArrows.toBase_π₀ p)).trans hz₀
    · exact (congrArg (fun φ : vertArrows r' F (𝟙 N) ⟶ N => φ.app _ z)
        (vertArrows.toBase_π₁ p)).trans hz₁
    · refine Eq.trans ?_ hza
      rw [← SSet.const_comp, vertArrows.arrow_toBase]
  · refine ⟨ordinal k, ((fibreHo p r' k).obj (HomotopyCategory.mk y)).2, Gd, adjd,
      Functor.Fiber.fiberInclusion.mapIso
        ((fibreHo p (F ≫ r') k).mapIso (asIso ci).symm ≪≫ u),
      ((fibreHo p (F ≫ r') k).map (inv ci) ≫ u.hom).2, ?_⟩
    have hinv' : (toBaseHo Fk).map (inv ci) ≫ cε = ce := by
      rw [← hmove, Functor.map_inv]
      exact IsIso.inv_hom_id_assoc _ _
    let Φ := fibreHo p (F ≫ r') k
    let Ψ := fibreHo p r' k
    let K := (IsLinearFunctor.homotopyLinearHom ⟨rfl, hFc⟩ hM hN).fibreFunctor (o := ordinal k)
    have hK : K.map (Φ.map (inv ci)) = Ψ.map ((toBaseHo Fk).map (inv ci)) := by
      obtain ⟨v, hv⟩ := exists_homMk_eq (inv ci)
      rw [← hv]
      exact Functor.Fiber.hom_ext rfl
    have hu' : K.map u.hom ≫ adjd.counit.app (Ψ.obj Y) = Ψ.map cε := Functor.Fiber.hom_ext hu
    have h : K.map (Φ.map (inv ci) ≫ u.hom) ≫ adjd.counit.app (Ψ.obj Y) = Ψ.map ce := by
      refine ((congrArg (· ≫ _) (K.map_comp _ _)).trans (Category.assoc _ _ _)).trans ?_
      rw [hu', hK]
      exact (Ψ.map_comp _ _).symm.trans (congrArg Ψ.map hinv')
    exact congrArg Subtype.val h

end InfinityCat
