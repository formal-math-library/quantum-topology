import Canon.Lemmas.FurtherTheory.LeftTensored.SelfTensored
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Transport
import Canon.Lemmas.InfinityCat.ModuleCategory.SegalProjections
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic

/-!
# The Segal conditions of a left module among presentable infinity-categories

A left module `N` over `A` in a symmetric monoidal infinity-category is a section of arrows from the
families `(A, …, A, M)` to the families `(A, …, A)`.  Its inert edges are coCartesian over the
projections to single entries, so a lax symmetric monoidal functor to presentable
infinity-categories gives products of copies of `A` and `M`.

## Main results

* `InfinityCat.IsLeftModuleObject.isEquivalence_pi_functor_cellEdge`
* `InfinityCat.IsLeftModuleObject.isEquivalence_lift_functor`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits

noncomputable section

namespace InfinityCat.IsLeftModuleObject

open coCartesianArrowsOver

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}

/-- An edge of the base change to `N(Δᵒᵖ)` that is coCartesian over a cell gives one of presentable
infinity-categories that is coCartesian over the projection to the number of the cell. -/
theorem isCoCartesianEdge_of_cell (hq : IsCoCartesianFibration q)
    (hU : IsOperadMap q PrLTensor.proj.{w, u} U) (I : Fin 1 → SimplexCategory) (c : DeltaN.Cell I)
    {s : (pullback q (NDelta.cut.{u + 1} 1)) _⦋1⦌}
    (hs : IsCoCartesianEdge (pullback.snd q (NDelta.cut.{u + 1} 1)) s)
    (hsc : (pullback.snd q (NDelta.cut.{u + 1} 1)).app _ s = (NDelta.cellEdge I c).edge) :
    IsCoCartesianEdge PrLTensor.proj.{w, u}
        ((pullback.fst q (NDelta.cut.{u + 1} 1) ≫ U).app _ s) ∧
      PrLTensor.proj.{w, u}.app _ ((pullback.fst q (NDelta.cut.{u + 1} 1) ≫ U).app _ s) =
        (NFin.rho (DeltaN.numCells I) (DeltaN.cellEquiv I c)).edge := by
  have := quasicategory_nDelta_one.{u + 1}
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u + 1} 1)
  have hρ : q.app _ ((pullback.fst q (NDelta.cut.{u + 1} 1)).app _ s) =
      (NFin.rho (DeltaN.numCells I) (DeltaN.cellEquiv I c)).edge := by
    rw [← NDelta.cut_cellEdge_edge, ← hsc]
    exact congrArg (fun φ => φ.app _ s) sq.w
  refine ⟨(hU.2 _ ⟨hρ ▸ NFin.isInertEdge_rho _ _,
    hq.isCoCartesianEdge_app_of_isPullback sq hs⟩).2, ?_⟩
  exact (congrArg (fun φ => φ.app _ ((pullback.fst q (NDelta.cut.{u + 1} 1)).app _ s))
    hU.1).trans hρ

/-- A vertex of the base change over `I` lies over the pointed set of the cells of `I`. -/
theorem proj_app_of_pt (hU : IsOperadMap q PrLTensor.proj.{w, u} U) (I : Fin 1 → SimplexCategory)
    {x : (pullback q (NDelta.cut.{u + 1} 1)) _⦋0⦌}
    (hx : (pullback.snd q (NDelta.cut.{u + 1} 1)).app _ x = NDelta.pt I) :
    PrLTensor.proj.{w, u}.app _ ((pullback.fst q (NDelta.cut.{u + 1} 1) ≫ U).app _ x) =
      NFin.pt (DeltaN.numCells I) := by
  rw [← NDelta.cut_pt, ← hx, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, Category.assoc,
    hU.1, pullback.condition]

variable [IsDeltaMonoidal 1 (pullback.snd q (NDelta.cut.{u + 1} 1))]
  {A : NDelta.{u + 1} 1 ⟶ pullback q (NDelta.cut.{u + 1} 1)}
  {N : NDelta.{u + 1} 1 ⟶ (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1})}

/-- The third side of a triangle of a nerve is the composite. -/
theorem nerve_δ_one_eq {C : Type u} [Category.{0} C] {x y z : C} {φ : x ⟶ y} {ψ : y ⟶ z}
    {s : (nerve C) _⦋2⦌} (h₂ : (nerve C).δ 2 s = (nerve.edgeMk φ).edge)
    (h₀ : (nerve C).δ 0 s = (nerve.edgeMk ψ).edge) :
    (nerve C).δ 1 s = (nerve.edgeMk (φ ≫ ψ)).edge := by
  obtain ⟨χ, hχ⟩ := nerve.edgeMk_surjective (Edge.mk (x₀ := nerveEquiv.symm x)
    (x₁ := nerveEquiv.symm z) ((nerve C).δ 1 s)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) s).trans
      ((congrArg ((nerve C).δ 1) h₂).trans (nerve.edgeMk φ).src_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) s).symm.trans
      ((congrArg ((nerve C).δ 0) h₀).trans (nerve.edgeMk ψ).tgt_eq)))
  exact (congrArg Edge.edge hχ).symm.trans (congrArg (fun ξ => (nerve.edgeMk ξ).edge)
    ((nerve.nonempty_compStruct_iff φ ψ χ).1
      ⟨Edge.CompStruct.mk s h₂ h₀ (congrArg Edge.edge hχ).symm⟩).symm)

/-- A left module is a section. -/
theorem comp_toBase (hN : IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) A N) :
    N ≫ selfTensored.toBase _ = 𝟙 _ := by
  rw [selfTensored.toBase, ← Category.assoc, hN.comp_toOperad, hN.isAlgebra.1]

/-- The arrow of a left module at `[n]` forgets the marked vertex. -/
theorem snd_app_edgeAt (hN : IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) A N)
    (n : ℕ) : (pullback.snd q (NDelta.cut.{u + 1} 1)).app _
      (edgeAt (N ≫ Subcomplex.ι _) (NDelta.pt fun _ => ⦋n⦌)).edge =
        (FurtherTheory.LeftTensored.forgetMarkedEdge n).edge := by
  refine (ihomEdge_ihomMap _ _).symm.trans ((congrArg ihomEdge ?_).trans
    (ihomEdge_markedArrow (op (DeltaN.of fun _ => ⦋n⦌))))
  have h : (N ≫ Subcomplex.ι _) ≫ (ihom _).map (pullback.snd q (NDelta.cut.{u + 1} 1)) =
      NDelta.markedArrow := by
    rw [Category.assoc, selfTensored.ι_map, ← Category.assoc, hN.comp_toBase, Category.id_comp]
  exact congrArg (fun φ => φ.app _ (NDelta.pt fun _ => ⦋n⦌)) h

/-- The algebra of a module at an edge, as the ends of the arrows of the module. -/
theorem comp_arrowEnd_one (hN : IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) A N) :
    (N ≫ Subcomplex.ι _) ≫ arrowEnd _ 1 = A := by
  rw [Category.assoc]
  exact hN.comp_toOperad

/-- The edge of the algebra of a left module at a cell is coCartesian. -/
theorem isCoCartesianEdge_algebra
    (hN : IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) A N)
    (I : Fin 1 → SimplexCategory) (c : DeltaN.Cell I) :
    IsCoCartesianEdge (pullback.snd q (NDelta.cut.{u + 1} 1))
        ((NDelta.cellEdge I c).map ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 1)).edge ∧
      (pullback.snd q (NDelta.cut.{u + 1} 1)).app _
        ((NDelta.cellEdge I c).map ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 1)).edge =
          (NDelta.cellEdge I c).edge := by
  have h : ((NDelta.cellEdge I c).map ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 1)).edge =
      A.app _ (NDelta.cellEdge I c).edge :=
    congrArg (fun φ => φ.app _ (NDelta.cellEdge I c).edge) hN.comp_arrowEnd_one
  rw [h]
  exact ⟨hN.isAlgebra.2 _ (isCoCartesianEdge_id _) (NDelta.isInertEdge_cellEdge I c),
    congrArg (fun φ => φ.app _ (NDelta.cellEdge I c).edge) hN.isAlgebra.1⟩

/-- The first `n` objects of the family of a left module at `[n]`. -/
theorem exists_edge_castSucc (hN : IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) A N)
    (n : ℕ) (j : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌) :
    ∃ h : Edge (((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 0).app _ (NDelta.pt fun _ => ⦋n⦌))
        (((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 1).app _ (NDelta.corolla 1)),
      Nonempty (Edge.CompStruct (edgeAt (N ≫ Subcomplex.ι _) (NDelta.pt fun _ => ⦋n⦌))
        ((NDelta.cellEdge _ j).map ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 1)) h) ∧
      IsCoCartesianEdge (pullback.snd q (NDelta.cut.{u + 1} 1)) h.edge ∧
      (pullback.snd q (NDelta.cut.{u + 1} 1)).app _ h.edge =
        (NDelta.cellEdge (fun _ => ⦋n + 1⦌) fun k => (j k).castSucc).edge := by
  have hp : InnerFibration (pullback.snd q (NDelta.cut.{u + 1} 1)) :=
    (IsDeltaMonoidal.isCoCartesianFibration (n := 1)).1
  have := quasicategory_nDelta_one.{u + 1}
  have : Quasicategory (pullback q (NDelta.cut.{u + 1} 1)) :=
    quasicategory_of_innerFibration (pullback.snd q (NDelta.cut.{u + 1} 1))
  obtain ⟨h, ⟨c⟩⟩ := exists_compStruct (edgeAt (N ≫ Subcomplex.ι _) (NDelta.pt fun _ => ⦋n⦌))
    ((NDelta.cellEdge _ j).map ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 1))
  obtain ⟨hA, hAp⟩ := hN.isCoCartesianEdge_algebra _ j
  refine ⟨h, ⟨c⟩, ?_, ?_⟩
  · rw [← c.d₁]
    refine IsCoCartesianEdge.long_of_triangle hp c.simplex ?_ ?_
    · rw [c.d₂]
      exact selfTensored.isCoCartesianEdge_vertex _
    · rw [c.d₀]
      exact hA
  · rw [← c.d₁, δ_naturality_apply]
    refine (nerve_δ_one_eq (φ := (DeltaN.skipMarked.{u + 1}.app (DeltaN.of fun _ => ⦋n⦌)).op)
      (ψ := (DeltaN.cellHom.{u + 1} _ j).op) ?_ ?_).trans ?_
    · exact (δ_naturality_apply _ 2 c.simplex).symm.trans
        ((congrArg _ c.d₂).trans (hN.snd_app_edgeAt n))
    · exact (δ_naturality_apply _ 0 c.simplex).symm.trans ((congrArg _ c.d₀).trans hAp)
    · refine congrArg (fun φ : DeltaN.corolla.{u + 1} 1 ⟶ DeltaN.of fun _ => ⦋n + 1⦌ =>
        (nerve.edgeMk φ.op).edge) (funext fun k => ?_)
      ext i : 3
      change (Fin.last (n + 1)).succAbove ((SimplexCategory.mkOfSucc (j k)).toOrderHom i) =
        (SimplexCategory.mkOfSucc (j k).castSucc).toOrderHom i
      rw [Fin.succAbove_last]
      fin_cases i <;> rfl

/-- The starts of the arrows of a module lie over the base with the marked vertex added. -/
theorem comp_arrowEnd_zero (hN : IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) A N) :
    ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 0) ≫ pullback.snd q (NDelta.cut.{u + 1} 1) =
      NDelta.addMarked := by
  rw [Category.assoc N]
  change (N ≫ selfTensored.source _) ≫ _ = _
  rw [Category.assoc, selfTensored.source_comp, ← Category.assoc, hN.comp_toBase,
    Category.id_comp]

/-- The last object of the family of a left module at `[n]`. -/
theorem isCoCartesianEdge_last
    (hN : IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) A N) (n : ℕ) :
    IsCoCartesianEdge (pullback.snd q (NDelta.cut.{u + 1} 1))
        ((NDelta.lastVertexEdge n).map ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 0)).edge ∧
      (pullback.snd q (NDelta.cut.{u + 1} 1)).app _
        ((NDelta.lastVertexEdge n).map ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 0)).edge =
          (NDelta.cellEdge (fun _ => ⦋n + 1⦌) fun _ => Fin.last n).edge := by
  have hp := IsDeltaMonoidal.isCoCartesianFibration (n := 1)
    (p := pullback.snd q (NDelta.cut.{u + 1} 1))
  refine ⟨selfTensored.isCoCartesianEdge_source hp
    (hN.isCoCartesianEdge _ (isLastVertexEdge_lastVertexEdge n)), ?_⟩
  refine (congrArg (fun φ => φ.app _ (NDelta.lastVertexEdge n).edge)
    hN.comp_arrowEnd_zero).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
  refine congrArg Quiver.Hom.op (funext fun k => ?_)
  ext i : 3
  fin_cases i <;> rfl

/-- A joint equivalence to a family with one more member, as one to a product. -/
theorem isEquivalence_lift_of_option {ι : Type} {X : SSet.{u}} {Z : Option ι → SSet.{u}}
    [HasProduct Z] [HasProduct fun i => Z (some i)] (F : ∀ o, X ⟶ Z o)
    (h : IsEquivalence (Pi.lift F)) :
    IsEquivalence (lift (Pi.lift fun i => F (some i)) (F none)) := by
  let e : ∏ᶜ Z ⟶ (∏ᶜ fun i => Z (some i)) ⊗ Z none :=
    lift (Pi.lift fun i => Pi.π Z (some i)) (Pi.π Z none)
  have : IsIso e := ⟨Pi.lift fun o => match o with
      | none => snd _ _
      | some i => fst _ _ ≫ Pi.π (fun i => Z (some i)) i,
    Pi.hom_ext _ _ fun o => by cases o <;> simp [e],
    CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => by simp [e]) (by simp [e])⟩
  have he : Pi.lift F ≫ e = lift (Pi.lift fun i => F (some i)) (F none) :=
    CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => by simp [e]) (by simp [e])
  obtain ⟨-, _, -⟩ := id h
  exact he ▸ h.comp (isEquivalence_of_isIso e)

section Functors

variable (hq : IsCoCartesianFibration q) (hU : IsOperadMap q PrLTensor.proj.{w, u} U)
  (hN : IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) A N)

include hq hU hN

/-- **The Segal condition of the algebra**: its value at `I` is the product of its values at the
cells of `I`. -/
theorem isEquivalence_pi_functor_cellEdge (I : Fin 1 → SimplexCategory) :
    IsEquivalence (Pi.lift fun c : DeltaN.Cell I => (CatInfty.functor
      ((((NDelta.cellEdge I c).map ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 1)).map
        (pullback.fst _ _ ≫ U)).map FurtherTheory.opValue)).hom) := by
  have hc := fun c : DeltaN.Cell I => isCoCartesianEdge_of_cell hq hU I c
    (hN.isCoCartesianEdge_algebra I c).1 (hN.isCoCartesianEdge_algebra I c).2
  refine PrLTensor.isEquivalence_pi_functor_of_rho (DeltaN.cellEquiv I) (proj_app_of_pt hU I ?_)
    (fun c => ((NDelta.cellEdge I c).map ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 1)).map
      (pullback.fst _ _ ≫ U)) (fun c => (hc c).1) fun c => (hc c).2
  rw [hN.comp_arrowEnd_one]
  exact congrArg (fun φ => φ.app _ (NDelta.pt I)) hN.isAlgebra.1

/-- **The Segal condition of the module**: its value at `[n]` is the product of the value of the
algebra there and of the underlying infinity-category. -/
theorem isEquivalence_lift_functor (n : ℕ) :
    IsEquivalence (lift
      (CatInfty.functor (((edgeAt (N ≫ Subcomplex.ι _) (NDelta.pt fun _ => ⦋n⦌)).map
        (pullback.fst _ _ ≫ U)).map FurtherTheory.opValue)).hom
      (CatInfty.functor ((((NDelta.lastVertexEdge n).map
        ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ 0)).map (pullback.fst _ _ ≫ U)).map
          FurtherTheory.opValue)).hom) := by
  let J : Fin 1 → SimplexCategory := fun _ => ⦋n⦌
  let I : Fin 1 → SimplexCategory := fun _ => ⦋n + 1⦌
  let R := pullback.fst q (NDelta.cut.{u + 1} 1) ≫ U
  let ν := N ≫ Subcomplex.ι _
  choose h hc hh hhp using hN.exists_edge_castSucc n
  -- the family at `[n]` has the objects of the algebra and the marked one
  let x := R.app _ ((ν ≫ arrowEnd _ 0).app _ (NDelta.pt J))
  let y : Option (DeltaN.Cell J) → PrLTensor.{w, u} _⦋0⦌ := fun o => match o with
    | none => R.app _ ((ν ≫ arrowEnd _ 0).app _ (NDelta.pt fun _ => ⦋0⦌))
    | some _ => R.app _ ((ν ≫ arrowEnd _ 1).app _ (NDelta.corolla 1))
  let e : ∀ o, Edge x (y o) := fun o => match o with
    | none => ((NDelta.lastVertexEdge n).map (ν ≫ arrowEnd _ 0)).map R
    | some j => (h j).map R
  let c : Option (DeltaN.Cell J) ≃ DeltaN.Cell I :=
    (Equiv.optionCongr (Equiv.funUnique (Fin 1) (Fin n))).trans
      (finSuccEquivLast.symm.trans (Equiv.funUnique (Fin 1) (Fin (n + 1))).symm)
  have hcs : ∀ j, c (some j) = fun k => (j k).castSucc := fun j => funext fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact finSuccEquivLast_symm_some _
  have he : ∀ o, IsCoCartesianEdge PrLTensor.proj.{w, u} (e o).edge ∧
      PrLTensor.proj.{w, u}.app _ (e o).edge =
        (NFin.rho (DeltaN.numCells I) ((c.trans (DeltaN.cellEquiv I)) o)).edge := fun o =>
    match o with
    | none => isCoCartesianEdge_of_cell hq hU I (fun _ => Fin.last n)
        (hN.isCoCartesianEdge_last n).1 (hN.isCoCartesianEdge_last n).2
    | some j => isCoCartesianEdge_of_cell hq hU I (c (some j)) (hh j) (by
        rw [hcs]
        exact hhp j)
  have hx : PrLTensor.proj.{w, u}.app _ x = NFin.pt (DeltaN.numCells I) :=
    proj_app_of_pt hU I ((congrArg (fun φ => φ.app _ (NDelta.pt J)) hN.comp_arrowEnd_zero).trans
      (FoundationalLemmas.SelfTensoredFibres.addMarked_pt n))
  have hE := isEquivalence_lift_of_option
    (fun o => (CatInfty.functor ((e o).map FurtherTheory.opValue)).hom)
    (PrLTensor.isEquivalence_pi_functor_of_rho (c.trans (DeltaN.cellEquiv I)) hx e
      (fun o => (he o).1) fun o => (he o).2)
  have hA := isEquivalence_pi_functor_cellEdge hq hU hN J
  have : Quasicategory (CatInfty.obj (FurtherTheory.opValue.app _
    (R.app _ ((ν ≫ arrowEnd _ 0).app _ (NDelta.pt fun _ => ⦋0⦌))))).obj := (CatInfty.obj _).property
  refine (LanglandsTheory.isEquivalence_tensorHom hA (isEquivalence_of_isIso (𝟙 _))).of_comp_right
    (hE.of_areNaturallyEquivalent ?_)
  rw [lift_map, Category.comp_id]
  have key := AreNaturallyEquivalent.pi_lift fun j =>
    CatTransfer.areNaturallyEquivalent_functor_compStruct
      (((hc j).some.map R).map FurtherTheory.opValue)
  have hpi : ∀ {X Y : SSet.{u}} {Z : DeltaN.Cell J → SSet.{u}} (g : X ⟶ Y) (f : ∀ j, Y ⟶ Z j),
      (Pi.lift fun j => g ≫ f j) = g ≫ Pi.lift f := fun g f => Pi.hom_ext _ _ fun j => by simp
  exact AreNaturallyEquivalent.lift_left
    ((congrArg (AreNaturallyEquivalent _) (hpi _ _)).mp key) _

end Functors

end InfinityCat.IsLeftModuleObject
