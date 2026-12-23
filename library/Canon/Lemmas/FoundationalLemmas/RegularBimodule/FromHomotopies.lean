/-
The regular bimodule of an algebra from its pushforwards.
-/
import Canon.InfinityCat.RegularBimodule
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.CoCartesianPair
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Doubling
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# The regular bimodule from pushforwards

Let `A` be an algebra in a symmetric monoidal infinity-category.  The values of `A` at the doubles
are pushed forward along the pairing, and the result along the removal of the marked cell.  The
second family is an algebra: an inclusion of a cell is covered by the two mirrored cells of the
double, at each of which `A` is coCartesian.  So the two families form a left module, the regular
bimodule of `A`.

## Main results

* `FoundationalLemmas.RegularBimodule.exists_regularBimodule_of_homotopies`: the regular bimodule
  with given pushforwards.
-/

namespace FoundationalLemmas.RegularBimodule

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open SSet.Truncated (HomotopyCategory)

variable {V : SSet.{u}}

/-- The edge of a homotopy at a vertex is its component there. -/
theorem homotopyEdge_edge {K : SSet.{u}} (H : K ⊗ Δ[1] ⟶ V) (x : K _⦋0⦌) :
    (homotopyEdge H x).edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H) := by
  refine congrArg (H.app _) (Prod.ext ?_ rfl)
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op x) (Subsingleton.elim _ _)

/-- The image of the edge of a homotopy at a vertex is the component of the image. -/
theorem app_homotopyEdge {K W : SSet.{u}} (H : K ⊗ Δ[1] ⟶ V) (r : V ⟶ W) {H' : K ⊗ Δ[1] ⟶ W}
    (h : H ≫ r = H') (x : K _⦋0⦌) :
    r.app _ (homotopyEdge H x).edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H') := by
  subst h
  rw [homotopyEdge_edge, ← SSet.yonedaEquiv_comp, Category.assoc]

/-- An edge is also one between vertices that are equal to its ends. -/
theorem exists_edge_of_eq {a b a' b' : V _⦋0⦌} (e : Edge a b) (ha : a = a') (hb : b = b') :
    ∃ e' : Edge a' b', e'.edge = e.edge := by
  subst ha hb
  exact ⟨e, rfl⟩

/-- Two homotopies in a row carry an edge to commuting squares: the composite of its image at
the start with the composite component at its target is the composite of the composite component
at its source with its image at the end. -/
theorem exists_composite_components [Quasicategory V] {K : SSet.{u}} (G₁ G₂ : K ⊗ Δ[1] ⟶ V)
    (h : ι₀ ≫ G₂ = ι₁ ≫ G₁) {x y : K _⦋0⦌} (e : Edge x y) :
    ∃ (g : Edge ((ι₁ ≫ G₁).app _ y) ((ι₁ ≫ G₂).app _ y))
      (g' : Edge ((ι₁ ≫ G₁).app _ x) ((ι₁ ≫ G₂).app _ x))
      (c : Edge ((ι₀ ≫ G₁).app _ y) ((ι₁ ≫ G₂).app _ y))
      (c' : Edge ((ι₀ ≫ G₁).app _ x) ((ι₁ ≫ G₂).app _ x))
      (f : Edge ((ι₀ ≫ G₁).app _ x) ((ι₁ ≫ G₂).app _ y)),
      g.edge = (homotopyEdge G₂ y).edge ∧ g'.edge = (homotopyEdge G₂ x).edge ∧
        Nonempty (Edge.CompStruct (homotopyEdge G₁ y) g c) ∧
        Nonempty (Edge.CompStruct (homotopyEdge G₁ x) g' c') ∧
        Nonempty (Edge.CompStruct (e.map (ι₀ ≫ G₁)) c f) ∧
        Nonempty (Edge.CompStruct c' (e.map (ι₁ ≫ G₂)) f) := by
  obtain ⟨g, hg⟩ := exists_edge_of_eq (homotopyEdge G₂ y) (congrArg (fun φ => φ.app _ y) h) rfl
  obtain ⟨g', hg'⟩ := exists_edge_of_eq (homotopyEdge G₂ x) (congrArg (fun φ => φ.app _ x) h) rfl
  obtain ⟨d₂, hd₂⟩ := exists_edge_of_eq (homotopyDiagonal G₂ e) (congrArg (fun φ => φ.app _ x) h) rfl
  have u₂ : Edge.CompStruct (e.map (ι₁ ≫ G₁)) g d₂ :=
    (homotopyUpper G₂ e).ofEq (congrArg (fun φ => φ.app _ e.edge) h) hg.symm hd₂.symm
  have l₂ : Edge.CompStruct g' (e.map (ι₁ ≫ G₂)) d₂ :=
    (homotopyLower G₂ e).ofEq hg'.symm rfl hd₂.symm
  obtain ⟨c, hc⟩ := InfinityCat.exists_compStruct (homotopyEdge G₁ y) g
  obtain ⟨c', hc'⟩ := InfinityCat.exists_compStruct (homotopyEdge G₁ x) g'
  obtain ⟨f, hf⟩ := InfinityCat.exists_compStruct (e.map (ι₀ ≫ G₁)) c
  refine ⟨g, g', c, c', f, hg, hg', hc, hc', hf, ?_⟩
  rw [TwoCells.nonempty_compStruct_iff] at hc hc' hf ⊢
  rw [← hf, ← hc, ← hc', Category.assoc,
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨l₂⟩,
    ← (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨u₂⟩, ← Category.assoc, ← Category.assoc,
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨homotopyUpper G₁ e⟩,
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨homotopyLower G₁ e⟩]

variable (q : V ⟶ NFin.{u}) (A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1))

/-- The values of an algebra as a map to the symmetric monoidal infinity-category lie over the
cut functor. -/
theorem fst_comp_eq_cut (hA : A ≫ pullback.snd q (NDelta.cut.{u} 1) = 𝟙 _) :
    (A ≫ pullback.fst q (NDelta.cut.{u} 1)) ≫ q = NDelta.cut.{u} 1 := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, hA, Category.id_comp]

/-- An algebra carries an inclusion of intervals to a coCartesian edge. -/
theorem isCoCartesianEdge_inert [hq : IsSymmetricMonoidal q]
    (hA : IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A)
    {X Y : (DeltaN.{u} 1)ᵒᵖ} (φ : X ⟶ Y) (hφ : DeltaN.IsInert φ.unop) :
    IsCoCartesianEdge q
      ((A ≫ pullback.fst q (NDelta.cut.{u} 1)).app _ (ComposableArrows.mk₁ φ)) := by
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq.isCoCartesianFibration
    (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) _).2 (hA.2 _ ?_ hφ)
  exact fun n σ₀ τ hσ _ => ⟨τ, by simpa using hσ.symm, by simp⟩

/-- At the corolla the pushforward of the values of an algebra at the doubles is coCartesian on
the inclusions of cells. -/
theorem isCoCartesianEdge_pushforward_corolla [hq : IsSymmetricMonoidal q]
    (hA : IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A)
    (G₁ G₂ : nerve (DeltaN.{u} 1)ᵒᵖ ⊗ Δ[1] ⟶ V) (hG₁q : G₁ ≫ q = nerveHomotopy DeltaN.pairing)
    (hG₁ : ι₀ ≫ G₁ = nerveMap DeltaN.double.op ≫ A ≫ pullback.fst q (NDelta.cut.{u} 1))
    (hG₂q : G₂ ≫ q =
      nerveHomotopy (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _) ≫
        NDelta.cut.{u} 1)
    (hG : ι₀ ≫ G₂ = ι₁ ≫ G₁)
    (hc₁ : ∀ x : (NDelta.{u} 1) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G₁)))
    (hc₂ : ∀ x : (NDelta.{u} 1) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G₂)))
    {X : (DeltaN.{u} 1)ᵒᵖ} (φ : X ⟶ op (DeltaN.corolla 1)) (hφ : DeltaN.IsInert φ.unop) :
    IsCoCartesianEdge q ((ι₁ ≫ G₂).app _ (ComposableArrows.mk₁ φ)) := by
  let q' : V ⟶ nerve FinPtd.{u} := q
  have hi : InnerFibration q' := hq.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q'
  let A' : nerve (DeltaN.{u} 1)ᵒᵖ ⟶ V := A ≫ pullback.fst q (NDelta.cut.{u} 1)
  let y₀ : (nerve (DeltaN.{u} 1)ᵒᵖ) _⦋0⦌ := nerveEquiv.symm (op (DeltaN.corolla 1))
  let e : Edge (nerveEquiv.symm X) y₀ := nerve.edgeMk φ
  obtain ⟨g, g', c, c', f, hg, hg', ⟨sc⟩, ⟨sc'⟩, ⟨sf⟩, ⟨s⟩⟩ :=
    exists_composite_components G₁ G₂ hG e
  have hcomp : ∀ (H : nerve (DeltaN.{u} 1)ᵒᵖ ⊗ Δ[1] ⟶ V),
      (∀ x : (NDelta.{u} 1) _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) →
      ∀ x, IsCoCartesianEdge q' (homotopyEdge H x).edge := fun H hH x => by
    rw [homotopyEdge_edge]
    exact hH x
  have hc : IsCoCartesianEdge q' c.edge := sc.d₁ ▸ IsCoCartesianEdge.long_of_triangle hi
    sc.simplex (sc.d₂.symm ▸ hcomp G₁ hc₁ y₀) (sc.d₀.symm ▸ hg ▸ hcomp G₂ hc₂ y₀)
  have hc' : IsCoCartesianEdge q' c'.edge := sc'.d₁ ▸ IsCoCartesianEdge.long_of_triangle hi
    sc'.simplex (sc'.d₂.symm ▸ hcomp G₁ hc₁ _) (sc'.d₀.symm ▸ hg' ▸ hcomp G₂ hc₂ _)
  suffices hf : IsCoCartesianEdge q' f.edge by
    have := IsCoCartesianEdge.second_of_triangle hi s.simplex (s.d₂.symm ▸ hc') (s.d₁.symm ▸ hf)
    rw [s.d₀] at this
    exact this
  have hqc : q'.app _ c.edge =
      ComposableArrows.mk₁ (dropMiddle.{u} ≫ FinPtd.fold.{u} 2) := by
    refine (app_eq_mk₁_comp sc ?_ ?_).trans pairing_skipMarked_corolla
    · exact (app_homotopyEdge G₁ q hG₁q y₀).trans
        (component_nerveHomotopy DeltaN.pairing.{u} (op (DeltaN.corolla.{u} 1)))
    · rw [hg]
      refine (app_homotopyEdge G₂ q hG₂q y₀).trans ?_
      refine ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
        (SSet.yonedaEquiv_comp _ _)).trans ?_
      refine (congrArg ((NDelta.cut.{u} 1).app _) (component_nerveHomotopy
        (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _)
        (op (DeltaN.corolla.{u} 1)))).trans ?_
      exact InfinityCat.nerveMap_app_mk₁ (DeltaN.cut.{u} 1) _
  have hd : (e.map (ι₀ ≫ G₁)).edge =
      A'.app (op ⦋1⦌) (ComposableArrows.mk₁ (DeltaN.double.op.map φ)) := by
    exact (congrArg (fun ψ : nerve (DeltaN.{u} 1)ᵒᵖ ⟶ V => ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ))
      hG₁).trans (congrArg (A'.app _) (InfinityCat.nerveMap_app_mk₁ DeltaN.double.op φ))
  let a' : ∀ i : Fin 2, V _⦋1⦌ := fun i => A'.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (outerCell.{u} i).op)
  let T : ∀ i : Fin 2, (nerve (DeltaN.{u} 1)ᵒᵖ) _⦋2⦌ := fun i =>
    ComposableArrows.mk₂ (DeltaN.double.op.map φ) (outerCell.{u} i).op
  have T₂ : ∀ i, V.δ 2 (A'.app (op ⦋2⦌) (T i)) = (e.map (ι₀ ≫ G₁)).edge := fun i =>
    (δ_naturality_apply A' 2 (T i)).symm.trans
      ((congrArg (A'.app _) (nerve.δ₂_mk₂_eq _ _)).trans hd.symm)
  have T₀ : ∀ i, V.δ 0 (A'.app (op ⦋2⦌) (T i)) = a' i := fun i =>
    (δ_naturality_apply A' 0 (T i)).symm.trans (congrArg (A'.app _) (nerve.δ₀_mk₂_eq _ _))
  have hsrc : ∀ i, V.δ 1 (a' i) = (ι₀ ≫ G₁).app _ y₀ := fun i => by
    rw [← T₀, ← (e.map (ι₀ ≫ G₁)).tgt_eq, ← T₂ i]
    exact δ_comp_δ_apply (S := V) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) _ |>.symm
  let a : ∀ i : Fin 2, Edge ((ι₀ ≫ G₁).app _ y₀) (V.δ 0 (a' i)) := fun i =>
    Edge.mk (a' i) (hsrc i) rfl
  let h : ∀ i : Fin 2, Edge ((ι₀ ≫ G₁).app _ (nerveEquiv.symm X)) (V.δ 0 (a' i)) := fun i =>
    Edge.mk (V.δ 1 (A'.app (op ⦋2⦌) (T i)))
      (by
        rw [← (e.map (ι₀ ≫ G₁)).src_eq, ← T₂ i]
        exact δ_comp_δ_apply (S := V) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl _ |>.symm)
      (by
        rw [← T₀]
        exact δ_comp_δ_apply (S := V) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl _)
  refine isCoCartesianEdge_comp_fold_two hq (a := a) (h := h) dropMiddle.{u} hc hqc (fun i => ?_)
    (fun i => ?_) sf (fun i => Edge.CompStruct.mk (A'.app (op ⦋2⦌) (T i)) (T₂ i) (T₀ i) rfl) fun
        i => ?_
  · exact isCoCartesianEdge_inert q A hA _ (isInert_outerCell i)
  · refine ((congrArg (fun ψ : NDelta.{u} 1 ⟶ NFin.{u} => ψ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (outerCell.{u} i).op)) (fst_comp_eq_cut q A hA.1)).trans
      (InfinityCat.nerveMap_app_mk₁ (DeltaN.cut.{u} 1) _)).trans (dropMiddle_rho i)
  · exact Eq.mp (congrArg (IsCoCartesianEdge q) ((congrArg (A'.app _)
      (nerve.δ₁_mk₂_eq (DeltaN.double.op.map φ) (outerCell.{u} i).op).symm).trans
          (δ_naturality_apply A' 1 (T i))))
      (isCoCartesianEdge_inert q A hA _ (isInert_outerCell_double hφ i))

/-- The pushforward of the values of an algebra at the doubles to the pairs is coCartesian on the
inclusions of intervals. -/
theorem isCoCartesianEdge_pushforward [hq : IsSymmetricMonoidal q]
    (G₂ : nerve (DeltaN.{u} 1)ᵒᵖ ⊗ Δ[1] ⟶ V) (hb : (ι₁ ≫ G₂) ≫ q = NDelta.cut.{u} 1)
    (hcorolla : ∀ {X : (DeltaN.{u} 1)ᵒᵖ} (φ : X ⟶ op (DeltaN.corolla 1)),
      DeltaN.IsInert φ.unop → IsCoCartesianEdge q ((ι₁ ≫ G₂).app _ (ComposableArrows.mk₁ φ)))
    {X Y : (DeltaN.{u} 1)ᵒᵖ} (φ : X ⟶ Y) (hφ : DeltaN.IsInert φ.unop) :
    IsCoCartesianEdge q ((ι₁ ≫ G₂).app _ (ComposableArrows.mk₁ φ)) := by
  let B : nerve (DeltaN.{u} 1)ᵒᵖ ⟶ V := ι₁ ≫ G₂
  refine IsSymmetricMonoidal.isCoCartesianEdge_of_rho hq ((nerve.edgeMk φ).map B)
    (n := DeltaN.numCells Y.unop.shape) ?_ fun i => ?_
  · refine (congrArg (fun ψ : NDelta.{u} 1 ⟶ NFin.{u} =>
      ψ.app (op ⦋0⦌) (nerveEquiv.symm Y)) hb).trans ?_
    exact NDelta.cut_pt Y.unop.shape
  · obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv Y.unop.shape).surjective i
    let γ : Y ⟶ op (DeltaN.corolla.{u} 1) := (DeltaN.cellHom Y.unop.shape c).op
    have hγ : DeltaN.IsInert γ.unop := fun k j => by
      fin_cases j <;> simp [γ, DeltaN.corolla] <;> rfl
    refine ⟨_, (nerve.edgeMk γ).map B, (nerve.edgeMk (φ ≫ γ)).map B, hcorolla γ hγ, ?_,
      ⟨((nerve.nonempty_compStruct_iff φ γ (φ ≫ γ)).2 rfl).some.map B⟩,
      hcorolla (φ ≫ γ) (isInert_comp hγ hφ)⟩
    refine (congrArg (fun ψ : NDelta.{u} 1 ⟶ NFin.{u} => ψ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ γ)) hb).trans ?_
    exact NDelta.cut_cellEdge_edge Y.unop.shape c

/-- A homotopy over the removal of the marked cell with coCartesian components gives a family in
the infinity-category of the action, with its two ends as sources and targets. -/
theorem exists_marked_family {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1)
    (H : NDelta.{u} 1 ⊗ Δ[1] ⟶ C)
    (hH : H ≫ p =
      nerveHomotopy (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 (DeltaN.{u} 1)ᵒᵖ))
    (hc : ∀ x, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) :
    ∃ M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u}),
      MonoidalClosed.uncurry (M ≫ Subcomplex.ι _) = lift (snd _ _) (fst _ _) ≫ H ∧
        M ≫ selfTensored.source p = ι₀ ≫ H ∧ M ≫ selfTensored.toOperad p = ι₁ ≫ H := by
  let K := MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ H)
  have hend₀ : K ≫ arrowEnd _ 0 = ι₀ ≫ H := by
    rw [curry_arrowEnd, ← Category.assoc, comp_lift, lift_snd, lift_fst]
    rfl
  have hend₁ : K ≫ arrowEnd _ 1 = ι₁ ≫ H := by
    rw [curry_arrowEnd, ← Category.assoc, comp_lift, lift_snd, lift_fst]
    rfl
  have htgt : (K ≫ arrowEnd C 1 ≫ p) = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) hend₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) hH).trans ((ι₁_nerveHomotopy _).trans rfl))))
  have hle : Subcomplex.range K ≤ selfTensored p := by
    refine selfTensored.range_le K ?_ fun x => ?_
    · rw [htgt, Category.id_comp, ← MonoidalClosed.curry_natural_right, Category.assoc, hH]
      rfl
    · rw [ihomEdge_app, MonoidalClosed.uncurry_curry]
      refine Eq.mp (congrArg (fun z => IsCoCartesianEdge p (SSet.yonedaEquiv z)) ?_) (hc x)
      rw [← Category.assoc, comp_lift]
      simp
  refine ⟨Subcomplex.lift K hle, ?_, ?_, ?_⟩
  · rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
  · rw [selfTensored.source, ← Category.assoc, Subcomplex.lift_ι, hend₀]
  · rw [selfTensored.toOperad, ← Category.assoc, Subcomplex.lift_ι, hend₁]

/-- The pushforwards of an algebra along the pairing and along the removal of the marked cell make
its **regular bimodule**. -/
theorem exists_regularBimodule_of_homotopies [hq : IsSymmetricMonoidal q]
    (A : {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A})
    (G₁ G₂ : nerve (DeltaN.{u} 1)ᵒᵖ ⊗ Δ[1] ⟶ V) (hG₁q : G₁ ≫ q = nerveHomotopy DeltaN.pairing)
    (hG₁ : ι₀ ≫ G₁ = nerveMap DeltaN.double.op ≫ A.1 ≫ pullback.fst q (NDelta.cut.{u} 1))
    (hG₂q : G₂ ≫ q =
      nerveHomotopy (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _) ≫
        NDelta.cut.{u} 1)
    (hG₂ : ι₀ ≫ G₂ = ι₁ ≫ G₁)
    (hc₁ : ∀ x : (NDelta.{u} 1) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G₁)))
    (hc₂ : ∀ x : (NDelta.{u} 1) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G₂))) :
    ∃ M, IsRegularBimodule q A M ∧
      MonoidalClosed.uncurry (M.1 ≫ Subcomplex.ι _) ≫ pullback.fst q (NDelta.cut.{u} 1) =
        lift (snd _ _) (fst _ _) ≫ G₂ := by
  let sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  have hD := isDeltaMonoidal_of_isPullback_cut sq hq
  have hp := hD.isCoCartesianFibration
  let θ : DeltaN.addMarked.{u}.op ⟶ 𝟭 _ := NatTrans.op DeltaN.skipMarked
  let H : NDelta.{u} 1 ⊗ Δ[1] ⟶ pullback q (NDelta.cut.{u} 1) :=
    pullback.lift G₂ (nerveHomotopy θ) hG₂q
  obtain ⟨M, hMu, hMs, hMt⟩ := exists_marked_family (pullback.snd q (NDelta.cut.{u} 1)) H
    (pullback.lift_snd _ _ _) fun x => by
      refine IsCoCartesianEdge.of_isPullback sq ?_
      refine Eq.mp (congrArg (IsCoCartesianEdge q) ?_) (hc₂ x)
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
      exact congrArg SSet.yonedaEquiv ((congrArg (lift (SSet.const x) (𝟙 Δ[1]) ≫ ·)
        (pullback.lift_fst G₂ (nerveHomotopy θ) hG₂q).symm).trans (Category.assoc _ _ _).symm)
  have hfst : ∀ {K : SSet.{u}} (j : K ⟶ NDelta.{u} 1 ⊗ Δ[1]),
      (j ≫ H) ≫ pullback.fst q (NDelta.cut.{u} 1) = j ≫ G₂ := fun j => by
    rw [Category.assoc]
    exact congrArg (j ≫ ·) (pullback.lift_fst _ _ _)
  have hBq : (ι₁ ≫ G₂) ≫ q = NDelta.cut.{u} 1 := by
    refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hG₂q).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ NDelta.cut.{u} 1) (ι₁_nerveHomotopy θ)).trans rfl
  have hB : IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1))
      (M ≫ selfTensored.toOperad _) := by
    refine ⟨?_, fun e _ he => ?_⟩
    · refine (congrArg (· ≫ pullback.snd q (NDelta.cut.{u} 1)) hMt).trans ?_
      refine (Category.assoc _ _ _).trans
        ((congrArg (ι₁ ≫ ·) (pullback.lift_snd G₂ (nerveHomotopy θ) hG₂q)).trans ?_)
      exact (ι₁_nerveHomotopy θ).trans rfl
    obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine IsCoCartesianEdge.of_isPullback sq ?_
    rw [hMt]
    refine Eq.mp (congrArg (fun ψ : NDelta.{u} 1 ⟶ V => IsCoCartesianEdge q
      (ψ.app _ (ComposableArrows.mk₁ φ))) (hfst ι₁).symm) ?_
    exact isCoCartesianEdge_pushforward q G₂ hBq
      (fun ψ hψ => isCoCartesianEdge_pushforward_corolla q A.1 A.2 G₁ G₂ hG₁q hG₁ hG₂q hG₂
        hc₁ hc₂ ψ hψ) φ he
  have hsrc : (M ≫ selfTensored.source _) ≫ pullback.fst q (NDelta.cut.{u} 1) = ι₁ ≫ G₁ :=
    (congrArg (· ≫ pullback.fst q (NDelta.cut.{u} 1)) hMs).trans ((hfst ι₀).trans hG₂)
  have hM : IsLeftModuleObject (pullback.snd q (NDelta.cut.{u} 1))
      (M ≫ selfTensored.toOperad _) M := by
    refine ⟨hB, rfl, fun e he => selfTensored.isCoCartesianEdge_toBase hp ?_⟩
    obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine IsCoCartesianEdge.of_isPullback sq ?_
    change IsCoCartesianEdge q
      (((M ≫ selfTensored.source _) ≫ pullback.fst q (NDelta.cut.{u} 1)).app _
        (ComposableArrows.mk₁ φ))
    refine Eq.mp (congrArg (fun ψ : NDelta.{u} 1 ⟶ V => IsCoCartesianEdge q
      (ψ.app _ (ComposableArrows.mk₁ φ))) hsrc.symm) ?_
    let q' : V ⟶ nerve FinPtd.{u} := q
    refine isCoCartesianEdge_app_end (q := q') hq.isCoCartesianFibration.1 G₁ _ ?_ hc₁
    refine Eq.mp (congrArg (fun ψ : nerve (DeltaN.{u} 1)ᵒᵖ ⟶ V => IsCoCartesianEdge q
      (ψ.app _ (ComposableArrows.mk₁ φ))) hG₁.symm) ?_
    refine Eq.mp (congrArg (fun z => IsCoCartesianEdge q
      ((A.1 ≫ pullback.fst q (NDelta.cut.{u} 1)).app _ z))
      (InfinityCat.nerveMap_app_mk₁ DeltaN.double.{u}.op φ).symm) ?_
    exact isCoCartesianEdge_inert q A.1 A.2 _ (isInert_double_of_last he.1 he.2)
  refine ⟨⟨M, hM⟩, ⟨G₁, hG₁q, hG₁, hsrc.symm.trans (Category.assoc _ _ _), hc₁⟩, ?_⟩
  exact (congrArg (· ≫ pullback.fst q (NDelta.cut.{u} 1)) hMu).trans (hfst _)

end FoundationalLemmas.RegularBimodule
