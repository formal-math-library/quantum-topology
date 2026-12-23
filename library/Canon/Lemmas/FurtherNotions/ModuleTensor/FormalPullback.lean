import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.CartesianSquareReplace
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.BaseIso
import Canon.Lemmas.FurtherNotions.ModuleTensor.FormalProducts
import Canon.Lemmas.FurtherNotions.ModuleTensor.UnmarkedEdges

/-!
# Formal products pull back

The formal products of a module form a Cartesian fibration over the families: along an edge of
families that sends some members to the marked one, these are added to the part.

## Main results

* `FurtherNotions.isCartesianFibration_formalProducts`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

section starts

variable {X S W : SSet.{u}} {p : X ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}

/-- An edge of coCartesian arrows is Cartesian over the starts if its parameter is Cartesian. -/
theorem isCartesianEdge_start (hp : IsCoCartesianFibration p)
    {e : (coCartesianArrowsOver p g : SSet.{u}) _⦋1⦌}
    (he : SSet.IsCartesianEdge (g ≫ arrowEnd S 0) ((coCartesianArrowsOver.proj p g).app _ e)) :
    SSet.IsCartesianEdge (coCartesianArrowsOver.start p g) e := by
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := he n (σ ≫ coCartesianArrowsOver.proj p g) (τ ≫ p) (by rw [← hσ]; rfl)
    ⟨by rw [Category.assoc, ← coCartesianArrowsOver.start_comp, ← Category.assoc, sq.w,
      Category.assoc]⟩
  obtain ⟨σ', h₁, -, h₃⟩ := coCartesianArrowsOver.exists_extension hp _ σ l.l τ l.fac_left.symm
    l.fac_right.symm sq.w.symm
  exact ⟨⟨⟨σ', h₁, h₃⟩⟩⟩

/-- The starts form an inner fibration if those of the parameters do. -/
theorem innerFibration_start (hp : IsCoCartesianFibration p)
    (hg : InnerFibration (g ≫ arrowEnd S 0)) :
    InnerFibration (coCartesianArrowsOver.start p g) := by
  rw [innerFibration_iff]
  intro A B i hi
  refine ⟨fun {σ τ} sq => ?_⟩
  have := mem_innerFibrations (g ≫ arrowEnd S 0) i hi
  have sq' : CommSq (σ ≫ coCartesianArrowsOver.proj p g) i (g ≫ arrowEnd S 0) (τ ≫ p) :=
    ⟨by rw [Category.assoc, ← coCartesianArrowsOver.start_comp, ← Category.assoc, sq.w,
      Category.assoc]⟩
  have : Mono i := by
    obtain ⟨h0, hn⟩ := hi
    infer_instance
  obtain ⟨σ', h₁, -, h₃⟩ := coCartesianArrowsOver.exists_extension hp i σ sq'.lift τ
    sq'.fac_left.symm sq'.fac_right.symm sq.w.symm
  exact ⟨⟨⟨σ', h₁, h₃⟩⟩⟩

/-- An edge of parameters and an edge of starts over it form an edge of arrows with given end. -/
theorem exists_edge_of_start (hp : IsCoCartesianFibration p)
    (y : (coCartesianArrowsOver p g : SSet.{u}) _⦋0⦌) (f : W _⦋1⦌) (a : X _⦋1⦌)
    (hf : W.δ 0 f = (coCartesianArrowsOver.proj p g).app _ y)
    (ha : X.δ 0 a = (coCartesianArrowsOver.start p g).app _ y)
    (h : p.app _ a = (g ≫ arrowEnd S 0).app _ f) :
    ∃ e, (coCartesianArrowsOver p g : SSet.{u}).δ 0 e = y ∧
      (coCartesianArrowsOver.proj p g).app _ e = f ∧
        (coCartesianArrowsOver.start p g).app _ e = a := by
  obtain ⟨σ', h₁, h₂, h₃⟩ := coCartesianArrowsOver.exists_extension hp (stdSimplex.δ (0 : Fin 2))
    (SSet.yonedaEquiv.symm y) (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm a)
    (by rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, hf])
    (by rw [yonedaEquiv_symm_comp, h]
        exact (yonedaEquiv_symm_comp f (g ≫ arrowEnd S 0)).symm)
    (by rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, ha])
  refine ⟨SSet.yonedaEquiv σ', ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₃, Equiv.apply_symm_apply]

end starts

/-- **Composites.**  An edge with Cartesian image that is Cartesian over it is Cartesian. -/
theorem IsCartesianEdge.comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {e : X _⦋1⦌}
    (he : SSet.IsCartesianEdge f e) (hfe : SSet.IsCartesianEdge g (f.app _ e)) :
    SSet.IsCartesianEdge (f ≫ g) e := by
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := hfe n (σ ≫ f) τ (by rw [← hσ]; rfl) ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨⟨m⟩⟩ := he n σ l.l hσ ⟨l.fac_left.symm⟩
  exact ⟨⟨⟨m.l, m.fac_left, by rw [← Category.assoc, m.fac_right, l.fac_right]⟩⟩⟩

section

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ InfinityCat.NMarked.{u} Unit} {r : M ⟶ V}

/-- The exchange of the base point and the marked point in the algebra. -/
noncomputable abbrev exchangeAlgebra (q : V ⟶ NFin.{u}) :
    algebraOverMarked q Unit ⟶ algebraOverMarked q Unit :=
  exchangedToAlgebra q (pullback.snd _ _) (pullback.fst _ _) pullback.condition

/-- The exchange is an involution. -/
theorem exchangeAlgebra_exchangeAlgebra : exchangeAlgebra q ≫ exchangeAlgebra q = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, exchangedToAlgebra_fst, exchangedToAlgebra_fst, Category.id_comp]
  · rw [Category.assoc, exchangedToAlgebra_snd, ← Category.assoc, exchangedToAlgebra_snd,
      Category.assoc, NMarked.exchange_comp_exchange, Category.comp_id, Category.id_comp]

instance : IsIso (exchangeAlgebra q) :=
  ⟨_, exchangeAlgebra_exchangeAlgebra, exchangeAlgebra_exchangeAlgebra⟩

/-- The exchanged map of a module is the map followed by the exchange. -/
theorem comp_exchangeAlgebra (h : r ≫ q = s ≫ InfinityCat.NMarked.collapse) :
    pullback.lift r s h ≫ exchangeAlgebra q = exchangedToAlgebra q s r h := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, exchangedToAlgebra_fst, exchangedToAlgebra_fst, pullback.lift_fst]
  · rw [Category.assoc, exchangedToAlgebra_snd, exchangedToAlgebra_snd, pullback.lift_snd_assoc]

/-- Cartesian edges stay Cartesian after the exchange. -/
theorem isCartesianEdge_exchanged (h : IsCommutativeModule q s r) {e : M _⦋1⦌}
    (he : SSet.IsCartesianEdge h.toAlgebraOver e) :
    SSet.IsCartesianEdge (exchangedToAlgebra q s r h.comp_eq) e :=
  comp_exchangeAlgebra h.comp_eq ▸ isCartesianEdge_comp_iso _ _ he

/-- An edge of formal products is Cartesian if its factor is Cartesian and no member of the part
is forgotten. -/
theorem isCartesianEdge_toBase (h : IsCommutativeModule q s r)
    {e : (formalProducts q s r h.comp_eq) _⦋1⦌}
    (he : SSet.IsCartesianEdge h.toAlgebraOver ((formalProducts.factor q s r h.comp_eq).app _ e))
    (hs : SSet.IsCartesianEdge (nerveMap (MarkedFin.Selected.whole Unit))
      ((pullback.fst _ _ ≫ coCartesianArrowsOver.proj _ _ :
        formalProducts q s r h.comp_eq ⟶ _).app _ e)) :
    SSet.IsCartesianEdge (formalProducts.toBase q s r h.comp_eq) e := by
  refine IsCartesianEdge.comp (IsCartesianEdge.of_isPullback
    (IsPullback.of_hasPullback _ _).flip ?_) (isCartesianEdge_start
      (h.isCoCartesianFibration_algebraOver Unit) ?_)
  · exact isCartesianEdge_exchanged h he
  · rw [NMarked.selections_start]
    exact hs

/-- Formal products are an inner fibration over the families. -/
theorem innerFibration_toBase (h : IsCommutativeModule q s r) :
    InnerFibration (formalProducts.toBase q s r h.comp_eq) := by
  have := h.isIsofibration.2.2.1
  have h₁ : InnerFibration (coCartesianArrowsOver.start
      (pullback.snd q (InfinityCat.NMarked.collapse (ι := Unit))) (NMarked.selections.{u} Unit)) :=
    innerFibration_start (h.isCoCartesianFibration_algebraOver Unit) (by
      rw [NMarked.selections_start]
      exact innerFibration_nerveMap _)
  have h₂ : innerFibrations (exchangedToAlgebra q s r h.comp_eq) := by
    rw [← comp_exchangeAlgebra]
    exact MorphismProperty.comp_mem _ _ _ (mem_innerFibrations _) (mem_innerFibrations _)
  exact ⟨MorphismProperty.comp_mem _ _ _ (MorphismProperty.pullback_fst _ _ h₂)
    (mem_innerFibrations _)⟩

/-- **Lifts.**  An edge of families has a lift to formal products with given end, along which
nothing acts on the factor and no member of the part is forgotten. -/
theorem exists_edge_toBase (h : IsCommutativeModule q s r)
    (y : (formalProducts q s r h.comp_eq) _⦋0⦌) (ε : (algebraOverMarked q Unit) _⦋1⦌)
    (hy : (algebraOverMarked q Unit).δ 0 ε = (formalProducts.toBase q s r h.comp_eq).app _ y) :
    ∃ e : (formalProducts q s r h.comp_eq) _⦋1⦌, (formalProducts q s r h.comp_eq).δ 0 e = y ∧
      (formalProducts.toBase q s r h.comp_eq).app _ e = ε ∧
      SSet.IsCartesianEdge h.toAlgebraOver ((formalProducts.factor q s r h.comp_eq).app _ e) ∧
      IsUnmarkedEdge (s.app _ ((formalProducts.factor q s r h.comp_eq).app _ e)) ∧
      SSet.IsCartesianEdge (nerveMap (MarkedFin.Selected.whole Unit))
        ((pullback.fst _ _ ≫ coCartesianArrowsOver.proj _ _ :
          formalProducts q s r h.comp_eq ⟶ _).app _ e) := by
  let π := pullback.snd q (InfinityCat.NMarked.collapse (ι := Unit))
  let g := NMarked.selections.{u} Unit
  have hπ : IsCoCartesianFibration π := h.isCoCartesianFibration_algebraOver Unit
  have sq := IsPullback.of_hasPullback (coCartesianArrowsOver.finish π g)
    (exchangedToAlgebra q s r h.comp_eq)
  let w : (coCartesianArrowsOver π g) _⦋0⦌ := (pullback.fst (coCartesianArrowsOver.finish π g)
    (exchangedToAlgebra q s r h.comp_eq)).app _ y
  obtain ⟨Y, hY⟩ := nerveEquiv.symm.surjective ((coCartesianArrowsOver.proj π g).app _ w)
  obtain ⟨S, hS⟩ := nerveEquiv.symm.surjective ((InfinityCat.NMarked.{u} Unit).δ 1 (π.app _ ε))
  have hend : (InfinityCat.NMarked.{u} Unit).δ 0 (π.app _ ε) =
      nerveEquiv.symm ((MarkedFin.Selected.whole Unit).obj Y) := by
    rw [← δ_naturality_apply, hy]
    refine (congrArg (fun φ : coCartesianArrowsOver π g ⟶ _ => φ.app _ w)
      (coCartesianArrowsOver.start_comp (p := π) (g := g))).trans ?_
    rw [NMarked.selections_start]
    exact (congrArg ((nerveMap _).app _) hY.symm).trans (ComposableArrows.ext₀ rfl)
  obtain ⟨α, hα⟩ := nerve.edgeMk_surjective (Edge.mk (π.app _ ε) hS.symm hend)
  obtain ⟨A, a, ha, f, hf, hfb⟩ := MarkedFin.Selected.exists_lift Y α
  subst hf
  let d : (nerve (MarkedFin.Selected.{u} Unit)) _⦋1⦌ := ComposableArrows.mk₁ f
  have hε : π.app _ ε = (nerveMap (MarkedFin.Selected.whole Unit)).app _ d :=
    (congrArg Edge.edge hα).symm.trans (nerveMap_app_mk₁ (MarkedFin.Selected.whole Unit) f).symm
  have hd : (nerve (MarkedFin.Selected.{u} Unit)).δ 0 d = nerveEquiv.symm Y :=
    ComposableArrows.ext₀ rfl
  obtain ⟨b, hb₀, hbd, hbε⟩ := exists_edge_of_start hπ w d ε (hd.trans hY) hy (by
    rw [NMarked.selections_start, hε]
    rfl)
  let b' := (coCartesianArrowsOver.finish π g).app _ b
  have hb' : π.app _ b' = ComposableArrows.mk₁ f.hom.right := by
    refine (congrArg (fun φ => φ.app _ b) (coCartesianArrowsOver.finish_comp (p := π)
      (g := g))).trans ?_
    rw [NMarked.selections_finish]
    exact (congrArg ((nerveMap (MarkedFin.Selected.part Unit)).app _) hbd).trans
      (nerveMap_app_mk₁ (MarkedFin.Selected.part Unit) f)
  have hee : ∀ {d} (x : (algebraOverMarked q Unit).obj d),
      (exchangeAlgebra q).app _ ((exchangeAlgebra q).app _ x) = x := fun x =>
    congrArg (fun φ : algebraOverMarked q Unit ⟶ _ => φ.app _ x) exchangeAlgebra_exchangeAlgebra
  have hse : ∀ {d} (x : M.obj d), (exchangeAlgebra q).app _ (h.toAlgebraOver.app _ x) =
      (exchangedToAlgebra q s r h.comp_eq).app _ x := fun x =>
    congrArg (fun φ : M ⟶ _ => φ.app _ x) (comp_exchangeAlgebra h.comp_eq)
  have hu : IsUnmarkedEdge (π.app _ ((exchangeAlgebra q).app _ b')) := by
    have e₁ : π.app _ ((exchangeAlgebra q).app _ b') =
        ComposableArrows.mk₁ (MarkedFin.exchange.map f.hom.right) :=
      (congrArg (fun φ : algebraOverMarked q Unit ⟶ _ => φ.app _ b')
        (exchangedToAlgebra_snd q _ _ pullback.condition)).trans
        ((congrArg (NMarked.exchange.app _) hb').trans (nerveMap_app_mk₁ MarkedFin.exchange _))
    rw [e₁]
    exact fun i hi => hfb i (MarkedFin.eq_base_of_exchange _ i hi)
  obtain ⟨c, hc₀, hcb, hc⟩ := exists_isCartesianEdge_toAlgebraOver h
    ((formalProducts.factor q s r h.comp_eq).app _ y) ((exchangeAlgebra q).app _ b') (by
      rw [← δ_naturality_apply, ← δ_naturality_apply, hb₀]
      exact (congrArg ((exchangeAlgebra q).app _) ((congrArg (fun φ :
        formalProducts q s r h.comp_eq ⟶ _ => φ.app _ y) sq.w).trans (hse _).symm)).trans
          (hee _)) hu
  obtain ⟨e, he₁, he₂⟩ := exists_app_of_isPullback sq b c (by
    rw [← hse, hcb, hee])
  refine ⟨e, app_ext_of_isPullback sq ?_ ?_, ?_, ?_, ?_, ?_⟩
  · rw [δ_naturality_apply, he₁, hb₀]
  · rw [δ_naturality_apply, he₂, hc₀]
  · exact (congrArg ((coCartesianArrowsOver.start π g).app _) he₁).trans hbε
  · exact he₂ ▸ hc
  · have e₂ : s.app _ c = π.app _ ((exchangeAlgebra q).app _ b') := by
      rw [← hcb]
      exact (congrArg (fun φ : M ⟶ _ => φ.app _ c) h.toAlgebraOver_snd).symm
    exact (congrArg (fun x => IsUnmarkedEdge (s.app _ x)) he₂).mpr (e₂ ▸ hu)
  · exact (congrArg (SSet.IsCartesianEdge _)
      ((congrArg ((coCartesianArrowsOver.proj π g).app _) he₁).trans hbd)).mpr
        (MarkedFin.Selected.isCartesianEdge f hfb)

/-- **Formal products form a Cartesian fibration over the families.** -/
theorem isCartesianFibration_formalProducts (h : IsCommutativeModule q s r) :
    InfinityCat.IsCartesianFibration (formalProducts.toBase q s r h.comp_eq) :=
  ⟨innerFibration_toBase h, fun y ε hy => by
    obtain ⟨e, h₁, h₂, h₃, -, h₅⟩ := exists_edge_toBase h y ε hy
    exact ⟨e, h₁, h₂, isCoCartesianEdge_op_of_isCartesianEdge (isCartesianEdge_toBase h h₃ h₅)⟩⟩

end

end FurtherNotions
