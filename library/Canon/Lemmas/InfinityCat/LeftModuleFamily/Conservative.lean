import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.CommutativeModules.TransformationsConservative
import Canon.Lemmas.InfinityCat.FibreOverEmptySet
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LeftModuleFamily.CoCartesian
import Canon.Lemmas.InfinityCat.LeftModuleFamilyLift
import Canon.Lemmas.InfinityCat.NervePairArrow

/-!
# The underlying object of a left module in a module is conservative

A morphism of left modules in a module over the set without points is invertible as soon as its
value at `[0]` is: at `[k]` the edge to the algebra makes its image in the algebra invertible, so
the coCartesian edge that forgets the steps makes the value invertible, and an edge with
coCartesian values is coCartesian.

See more: Lurie, *Higher algebra*, Corollary 4.2.3.2.

## Main results

* `InfinityCat.leftModuleFamily.underlyingMap`: the underlying object.
* `InfinityCat.leftModuleFamily.isConservative_underlyingMap`: it is conservative.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.LocalizationExistence (pairEdge)
open MonoidalClosed (curry uncurry uncurry_eq)

namespace InfinityCat

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

variable (q s r) in
/-- The values of the family of a left module. -/
noncomputable abbrev value : NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ M :=
  evaluation q s r A ≫ fst _ _

/-- The values lie over the sets with added steps. -/
theorem value_comp :
    value q s r A ≫ s = (NDelta.{u} 1 ◁ toBase q s r A) ≫ uncurry (NMarked.addSteps ()) :=
  (Category.assoc _ _ _).trans evaluation_fst_comp

/-- A pair of constant maps is constant. -/
theorem const_pair {K X Y : SSet.{u}} (a : X _⦋0⦌) (b : Y _⦋0⦌) :
    (SSet.const ((a, b) : (X ⊗ Y) _⦋0⦌) : K ⟶ X ⊗ Y) = lift (SSet.const a) (SSet.const b) :=
  rfl

/-- The underlying object of a left module over the set without points. -/
noncomputable def underlyingMap :
    (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ fibre s (NMarked.pt 0) :=
  Subcomplex.lift
    (lift (SSet.const (NDelta.pt fun _ => ⦋0⦌)) (fibre (toBase q s r A) (NMarked.pt 0)).ι ≫
      value q s r A)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, value_comp, lift_whiskerLeft_assoc, fibre_ι_comp]
      refine (congrArg (· ≫ uncurry (NMarked.addSteps ())) (const_pair _ _).symm).trans ?_
      refine (const_comp _ _).trans (congrArg SSet.const ?_)
      rw [uncurry_addSteps]
      exact ComposableArrows.ext₀ rfl))

/-- The two arrows of a left module at `[k]` are coCartesian, and the one to the algebra lies
over the map that keeps the steps. -/
theorem isCoCartesianEdge_toAlgebraArrow (k : (NDelta.{u} 1) _⦋0⦌)
    (x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q (arrowOf ((evaluation q s r A).app _ (k, x)).2.1).edge := by
  rw [arrowOf_edge]
  exact (vertex_mem_fullSubcomplex_iff _).1
    ((uncurry (leftModuleData.edges q s r A)).app _ (k, x.1)).1.2

/-- The sides of the two arrows of a left module, at a simplex. -/
theorem evaluation_edges_app {d : SimplexCategoryᵒᵖ}
    (z : (NDelta.{u} 1 ⊗ leftModuleFamily q s r A).obj d) :
    ((arrowEnd V 0).app d ((evaluation q s r A).app d z).2.1 =
        r.app d ((value q s r A).app d z) ∧
      ((ihom (Δ[1] : SSet.{u})).map q).app d ((evaluation q s r A).app d z).2.1 =
        (nervePairArrow (MarkedFin.keepSteps ())).app d (z.1, (toBase q s r A).app d z.2) ∧
      (arrowEnd V 1).app d ((evaluation q s r A).app d z).2.1 =
        (algebraFamily q A).app d z.1) ∧
    (arrowEnd V 0).app d ((evaluation q s r A).app d z).2.2 =
        r.app d ((value q s r A).app d z) ∧
      (arrowEnd V 1).app d ((evaluation q s r A).app d z).2.2 =
        (toAlgebra q s r A).app d z.2 := by
  have h := congrArg (fun φ : NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ _ => φ.app d z)
    (evaluation_edges (q := q) (s := s) (r := r) (A := A))
  exact ⟨⟨(congrArg (fun y => y.1.1) h :), (congrArg (fun y => y.1.2.1) h :),
    (congrArg (fun y => y.1.2.2) h :)⟩, (congrArg (fun y => y.2.1) h :),
    (congrArg (fun y => y.2.2.2) h :)⟩

/-- Keeping the steps of `[k]` added to the set without points is an isomorphism. -/
theorem isIso_keepSteps (X : (DeltaN.{u} 1)ᵒᵖ) :
    IsIso ((MarkedFin.keepSteps.{u} ()).app (MarkedFin.of 0, X)) := by
  refine ⟨fun i => some (Fin.natAdd 0 i), funext fun i => ?_, funext fun i => ?_⟩
  · change (MarkedPos.sndPart 0 _ i).bind _ = some i
    induction i using Fin.addCases with
    | left j => exact j.elim0
    | right j => exact (congrArg (fun o : Option _ => o.bind _) (Fin.addCases_right j)).trans rfl
  · change MarkedPos.sndPart 0 _ (Fin.natAdd 0 i) = some i
    exact Fin.addCases_right i

/-- The inclusion of the last vertex of `[n]` goes to the map that forgets the steps. -/
theorem addSteps_lastVertexEdge (n : ℕ) :
    (lift (snd _ _) (fst _ _) ≫ nervePair _ _ ≫
        nerveMap (MarkedFin.addSteps.{u} (() : Unit))).app (op ⦋1⦌)
        (((NDelta.lastVertexEdge.{u} n).edge, (NMarked.{u} Unit).σ 0 (NMarked.pt 0)) :
          (NDelta.{u} 1 ⊗ NMarked.{u} Unit) _⦋1⦌) =
      (NMarked.forgetEdge Unit (0 + DeltaN.numCells fun _ : Fin 1 => ⦋n⦌)).edge := by
  let X := DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌
  let Y := DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌
  let f : Y ⟶ X := fun _ => SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)
  let φ : MarkedFin.of.{u} (0 + DeltaN.numCells fun _ : Fin 1 => ⦋n⦌) ⟶ MarkedFin.of 0 :=
    (MarkedFin.addSteps.{u} ()).map
      ((𝟙 (MarkedFin.of 0), f.op) : (MarkedFin.of 0, op X) ⟶ (MarkedFin.of 0, op Y))
  have hφ : φ = fun _ => MarkedPos.base := by
    funext i
    induction i using Fin.addCases with
    | left j => exact j.elim0
    | right j =>
      change MarkedPos.sumMap () (𝟙 (MarkedFin.of.{u} 0) : MarkedFin.of 0 ⟶ _)
        (MarkedFin.cut.{u}.map f.op) (Fin.natAdd 0 j) = _
      rw [MarkedPos.sumMap]
      refine (Fin.addCases_right (m := 0) (n := DeltaN.numCells fun _ : Fin 1 => ⦋n⦌) j).trans ?_
      have hnone : ∀ c, DeltaN.cutCell f c = none := fun c => by
        cases h : DeltaN.cutCell f c with
        | none => rfl
        | some d => exact (d 0).elim0
      have hc : MarkedFin.cutPos f ((DeltaN.cellEquiv X.shape).symm j) = .base := by
        rw [MarkedFin.cutPos, hnone]
        exact if_neg (not_le.2 (Fin.castSucc_lt_last _))
      exact congrArg (fun p => (MarkedPos.relabel (fun _ => some ()) p).mapElem _) hc
  refine ComposableArrows.ext₁ rfl rfl (hφ.trans ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

variable (h : IsCommutativeModule q s r)

include h

/-- The image in the algebra of a value of a morphism over the set without points is
invertible. -/
theorem isInvertibleEdge_value_toAlgebra {x y : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌}
    (e : Edge x y) (h₀ : (toBase q s r A).app _ e.edge = (NMarked Unit).σ 0 (NMarked.pt 0))
    (k : (NDelta.{u} 1) _⦋0⦌) :
    IsInvertibleEdge (((pairEdge (Edge.id k) e).map (value q s r A)).map r) := by
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let P : NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ (ihom (Δ[1] : SSet.{u})).obj V :=
    evaluation q s r A ≫ snd _ _ ≫ fst _ _
  let ε := (pairEdge (Edge.id k) e).map P
  have hinv : ∀ z : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌,
      (toBase q s r A).app _ z = NMarked.pt 0 →
        IsInvertibleEdge (arrowOf (P.app _ (k, z))) := fun z hz => by
    refine (isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base hq.1 _
      (isCoCartesianEdge_toAlgebraArrow A k z)
      ((isInvertibleEdge_iff_edge ((arrowOf (P.app _ (k, z))).map q)).1 ?_))
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
    have := isIso_keepSteps X
    refine isInvertibleEdge_of_edge_eq
      (f := nerve.edgeMk ((MarkedFin.keepSteps.{u} ()).app (MarkedFin.of 0, X))) ?_
      (isInvertibleEdge_edgeMk_of_isIso _)
    change _ = q.app (op ⦋1⦌) (arrowOf (P.app (op ⦋0⦌)
      ((nerveEquiv.symm X, z) : (NDelta.{u} 1 ⊗ leftModuleFamily q s r A) _⦋0⦌))).edge
    refine Eq.trans ?_ (congrArg (q.app (op ⦋1⦌)) (arrowOf_edge _)).symm
    refine Eq.trans ?_ (ihomEdge_ihomMap _ _)
    refine Eq.trans ?_ (congrArg ihomEdge (evaluation_edges_app A
      ((nerveEquiv.symm X, z) : (NDelta.{u} 1 ⊗ leftModuleFamily q s r A) _⦋0⦌)).1.2.1).symm
    rw [hz]
    exact (ihomEdge_nervePairArrow (MarkedFin.keepSteps.{u} ()) (MarkedFin.of 0) X).symm
  have hx : (toBase q s r A).app _ x = NMarked.pt 0 := by
    rw [← e.src_eq, δ_naturality_apply, h₀]
    exact δ_comp_σ_succ_apply (0 : Fin 1) _
  have hy : (toBase q s r A).app _ y = NMarked.pt 0 := by
    rw [← e.tgt_eq, δ_naturality_apply, h₀]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _
  have hi₁ : IsInvertibleEdge (ε.map (arrowEnd V 1)) := by
    refine isInvertibleEdge_of_edge_eq (f := Edge.id ((algebraFamily q A).app _ k)) ?_
      (isInvertibleEdge_id _)
    exact (σ_naturality_apply (algebraFamily q A) 0 k).symm.trans
      (evaluation_edges_app A (pairEdge (Edge.id k) e).edge).1.2.2.symm
  have hsq := homMk_arrowOf_square ε
  have := (isInvertibleEdge_iff_isIso_class _).1 (hinv x hx)
  have := (isInvertibleEdge_iff_isIso_class _).1 (hinv y hy)
  have := (isInvertibleEdge_iff_isIso_class _).1 hi₁
  refine isInvertibleEdge_of_edge_eq (f := ε.map (arrowEnd V 0))
    (evaluation_edges_app A (pairEdge (Edge.id k) e).edge).1.1 ?_
  exact (isInvertibleEdge_iff_isIso_class _).2 (IsIso.of_isIso_fac_right hsq.symm)

/-- A morphism over the set without points with an invertible value at `[0]` has invertible
values. -/
theorem isInvertibleEdge_value {x y : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (h₀ : (toBase q s r A).app _ e.edge = (NMarked Unit).σ 0 (NMarked.pt 0))
    (he : IsInvertibleEdge
      ((pairEdge (Edge.id (NDelta.pt fun _ => ⦋0⦌)) e).map (value q s r A)))
    (k : (NDelta.{u} 1) _⦋0⦌) :
    IsInvertibleEdge ((pairEdge (Edge.id k) e).map (value q s r A)) := by
  have := h.isCoCartesianFibration.1
  have : Quasicategory M := h.isIsofibration.1
  obtain ⟨n, rfl⟩ : ∃ n, NDelta.pt (fun _ : Fin 1 => ⦋n⦌) = k := by
    obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective k
    exact ⟨(I 0).len, congrArg NDelta.pt (funext fun i =>
      (Subsingleton.elim i 0).symm ▸ SimplexCategory.ext rfl)⟩
  let α := NDelta.lastVertexEdge.{u} n
  let G := value q s r A
  let m := DeltaN.numCells (fun _ : Fin 1 => ⦋n⦌)
  have hs : ∀ {d : SimplexCategoryᵒᵖ} (z : (NDelta.{u} 1 ⊗ leftModuleFamily q s r A).obj d),
      s.app d (G.app d z) =
        (uncurry (NMarked.addSteps.{u} ())).app d (z.1, (toBase q s r A).app d z.2) :=
    fun z => congrArg (fun φ : _ ⟶ NMarked.{u} Unit => φ.app _ z) (value_comp A)
  have hx : ∀ z : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌,
      (toBase q s r A).app _ z = NMarked.pt 0 →
        IsCoCartesianEdge s ((pairEdge α (Edge.id z)).map G).edge ∧
          s.app _ ((pairEdge α (Edge.id z)).map G).edge =
            (NMarked.forgetEdge Unit (0 + m)).edge := fun z hz => by
    have hα : NDelta.IsLastVertexEdge α.edge := ⟨fun k i => by fin_cases i; rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · have hc := ((mem_leftModuleVertices_iff A z.1).1 z.2).2 α.edge hα
      rw [← σ_naturality_apply] at hc
      exact hc
    · change s.app (op ⦋1⦌) (G.app (op ⦋1⦌) (pairEdge α (Edge.id z)).edge) = _
      refine (hs _).trans ?_
      rw [uncurry_addSteps]
      change (lift (snd _ _) (fst _ _) ≫ nervePair _ _ ≫ nerveMap (MarkedFin.addSteps ())).app _
        (α.edge, (toBase q s r A).app _ ((leftModuleFamily q s r A : SSet.{u}).σ 0 z)) = _
      rw [σ_naturality_apply, hz]
      exact addSteps_lastVertexEdge n
  have hx₀ : (toBase q s r A).app _ x = NMarked.pt 0 := by
    rw [← e.src_eq, δ_naturality_apply, h₀]
    exact δ_comp_σ_succ_apply (0 : Fin 1) _
  have hy₀ : (toBase q s r A).app _ y = NMarked.pt 0 := by
    rw [← e.tgt_eq, δ_naturality_apply, h₀]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _
  refine h.isInvertibleEdge_of_square (n := 0 + m) (e := (pairEdge α (Edge.id x)).map G)
    (e' := (pairEdge α (Edge.id y)).map G)
    (isInvertibleEdge_value_toAlgebra A h e h₀ _) ?_ (hx x hx₀).1 (hx y hy₀).1 (hx x hx₀).2
    (hx y hy₀).2 ?_ (LocalizationExistence.homMk_square G α e) he
  · change s.app (op ⦋1⦌) (G.app (op ⦋1⦌) (pairEdge (Edge.id _) e).edge) = _
    refine (hs _).trans ?_
    change (uncurry (NMarked.addSteps.{u} ())).app _
      ((NDelta.{u} 1).σ 0 _, (toBase q s r A).app _ e.edge) = _
    rw [h₀]
    refine (σ_naturality_apply (uncurry (NMarked.addSteps.{u} ())) 0
      ((NDelta.pt fun _ => ⦋n⦌, NMarked.pt 0) : (NDelta.{u} 1 ⊗ NMarked.{u} Unit) _⦋0⦌)).trans
      (congrArg _ ?_)
    rw [uncurry_addSteps]
    exact ComposableArrows.ext₀ rfl
  · change s.app (op ⦋1⦌) (G.app (op ⦋1⦌) (pairEdge (Edge.id _) e).edge) = _
    refine (hs _).trans ?_
    change (uncurry (NMarked.addSteps.{u} ())).app _
      ((NDelta.{u} 1).σ 0 _, (toBase q s r A).app _ e.edge) = _
    rw [h₀]
    refine (σ_naturality_apply (uncurry (NMarked.addSteps.{u} ())) 0
      ((NDelta.pt fun _ => ⦋0⦌, NMarked.pt 0) : (NDelta.{u} 1 ⊗ NMarked.{u} Unit) _⦋0⦌)).trans
      (congrArg _ ?_)
    rw [uncurry_addSteps]
    exact ComposableArrows.ext₀ rfl

/-- **A morphism of left modules over the set without points with an invertible value at `[0]` is
invertible.** -/
theorem isInvertibleEdge_of_value {x y : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌}
    (e : Edge x y) (h₀ : (toBase q s r A).app _ e.edge = (NMarked Unit).σ 0 (NMarked.pt 0))
    (he : IsInvertibleEdge
      ((pairEdge (Edge.id (NDelta.pt fun _ => ⦋0⦌)) e).map (value q s r A))) :
    IsInvertibleEdge e := by
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have := h.isCoCartesianFibration.1
  have := innerFibration_pairSides q
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := (isCoCartesianFibration_toBase A h).1
  have : Quasicategory M := h.isIsofibration.1
  have hG : ∀ k, IsCoCartesianEdge s ((value q s r A).app _ ((NDelta.{u} 1).σ 0 k, e.edge)) :=
    fun k => isCoCartesianEdge_of_isInvertibleEdge inferInstance _
      ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_value A h e h₀ he k))
  have hc : IsCoCartesianEdge q ((toAlgebra q s r A).app _ e.edge) := by
    have hmem : (toAlgebra q s r A).app _ e.edge ∈ (fibre q (NFin.pt 0)).obj (op ⦋1⦌) := by
      refine mem_fibre_of_app_eq (SimplexCategory.σ 0) ?_
      refine (congrArg (fun φ : _ ⟶ NFin.{u} => φ.app _ e.edge) (toAlgebra_comp q s r A)).trans ?_
      refine (congrArg (NMarked.collapse.app _) h₀).trans ?_
      rw [σ_naturality_apply]
      exact congrArg _ (ComposableArrows.ext₀ rfl)
    exact isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _)
      ((isInvertibleEdge_iff_edge _).1 ((h.isSymmetricMonoidal.isInvertibleEdge_fibre_zero
        (Edge.mk' (X := (fibre q (NFin.pt 0) : SSet.{u})) ⟨_, hmem⟩)).map (fibre q (NFin.pt 0)).ι))
  have hA : ∀ k : (NDelta.{u} 1) _⦋0⦌, IsCoCartesianEdge q
      ((algebraFamily q A).app _ ((NDelta.{u} 1).σ 0 k)) := fun k => by
    rw [σ_naturality_apply]
    exact isCoCartesianEdge_σ inferInstance _
  have hedges : IsCoCartesianEdge ((ihom (NDelta.{u} 1)).map (pairSides q))
      ((leftModuleData.edges q s r A).app _ e.edge.1) := by
    refine isCoCartesianEdge_pairSides _ fun k i => ?_
    have hz := evaluation_edges_app A
      (((NDelta.{u} 1).σ 0 k, e.edge) : (NDelta.{u} 1 ⊗ leftModuleFamily q s r A) _⦋1⦌)
    have hr := h.isCoCartesianEdge_map _ (hG k)
    match i with
    | 0 => exact ⟨(congrArg (IsCoCartesianEdge q) hz.1.1).mpr hr,
        (congrArg (IsCoCartesianEdge q) hz.2.1).mpr hr⟩
    | 1 => exact ⟨(congrArg (IsCoCartesianEdge q) hz.1.2.2).mpr (hA k),
        (congrArg (IsCoCartesianEdge q) hz.2.2).mpr hc⟩
  have hco : IsCoCartesianEdge (toBase q s r A) e.edge :=
    isCoCartesianEdge_fullSubcomplex_ι_comp
      (leftModuleData.toSections q s r A ≫ stepSections.set q s) _ e.edge
      ((IsCoCartesianEdge.of_isPullback (leftModuleData.isPullback A h.comp_eq) hedges).comp_of_app
        (stepSections.isCoCartesianEdge_set _ hG hc))
  obtain ⟨I⟩ := hco.invStruct_of_degenerate h₀
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **The underlying object is conservative.** -/
theorem isConservative_underlyingMap :
    IsConservative (underlyingMap (q := q) (s := s) (r := r) A) :=
  fun x y e he => by
    have := (isCoCartesianFibration_toBase A h).1
    have : Quasicategory M := h.isIsofibration.1
    have h₀ : (toBase q s r A).app _ e.edge.1 = (NMarked Unit).σ 0 (NMarked.pt 0) :=
      (congrArg (fun φ : (fibre (toBase q s r A) _ : SSet.{u}) ⟶ _ => φ.app (op ⦋1⦌) e.edge)
        (fibre_ι_comp (toBase q s r A) (NMarked.pt 0))).trans
          (const_app_one (A := (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) _ _)
    let e' := e.map (fibre (toBase q s r A) (NMarked.pt 0)).ι
    have hv : IsInvertibleEdge
        ((pairEdge (Edge.id (NDelta.pt fun _ => ⦋0⦌)) e').map (value q s r A)) := by
      refine isInvertibleEdge_of_edge_eq ?_ (he.map (fibre s (NMarked.pt 0)).ι)
      refine congrArg ((value q s r A).app _) (Prod.ext ?_ rfl)
      exact const_app_one (A := (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}))
        (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) e.edge
    obtain ⟨f, hf, hfi⟩ := exists_invertible_fibre_edge
      (isInvertibleEdge_of_value A h e' h₀ hv) (s := NMarked.pt 0) h₀
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' f) (Subtype.ext hf) hfi

end leftModuleFamily

end InfinityCat
