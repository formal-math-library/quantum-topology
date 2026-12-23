/-
The action pulled back along a monad, and its chart over the maps that preserve the greatest
element.
-/
import Canon.InfinityCat.Monad
import Canon.Lemmas.InfinityCat.Monadicity.EvaluationTensored
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibration
import Canon.Lemmas.InfinityCat.Monadicity.TopDelta

/-!
# The modules over a monad as sections

A module over a monad `T` on `C` is a section over `N(Δᵒᵖ)` of the action of `Fun(C, C)` on `C`
pulled back along `T`.  Along a map of intervals that preserves the greatest element the action
does not change the marked entry, so over the nerve of these maps the pulled back action is the
product with `C`: the marked entries give a chart.

## Main definitions and results

* `InfinityCat.Monadicity.monadSection`, `InfinityCat.Monadicity.monadAction`: the monad as a
  section and the action pulled back along it.
* `InfinityCat.Monadicity.markedPart`: the marked entries over the maps that preserve the
  greatest element.
* `InfinityCat.Monadicity.monadChart`, `InfinityCat.Monadicity.isPullback_monadChart`: the chart.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)
open SmallDeltaOp (vertexMap)

noncomputable section

variable {C : SSet.{u}} {K L : SSet.{u}}

/-- The nerve of the maps that preserve the greatest element, in the small nerve of `Δᵒᵖ`. -/
def topNerve : nerve TopDelta.{u}ᵒᵖ ⟶ nerve SmallDeltaOp.{u} :=
  TopDelta.nerveForget ≫ SmallDeltaOp.fromNDelta

/-- An equality of objects preserves the greatest element. -/
theorem vertexMap_eqToHom_last {X Y : SmallDeltaOp.{u}} (h : X = Y) :
    vertexMap (eqToHom h) (Fin.last _) = Fin.last _ := by
  subst h
  rfl

/-- The transitions over the nerve of the maps that preserve the greatest element preserve it. -/
theorem vertexMap_lastTransition_last (j : K ⟶ nerve TopDelta.{u}ᵒᵖ) {k l : SimplexCategory}
    (ψ : l ⟶ k) (a : K.obj (op k)) :
    vertexMap (lastTransition (j ≫ topNerve) ψ a) (Fin.last _) = Fin.last _ := by
  rw [lastTransition, SmallDeltaOp.vertexMap_comp]
  refine (congrArg (vertexMap (eqToHom (lastObj_map (j ≫ topNerve) ψ a))) ?_).trans
    (vertexMap_eqToHom_last _)
  exact (((j.app (op k) a : ComposableArrows TopDelta.{u}ᵒᵖ k.len).map
    (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last l.len))))).unop).2

/-- The entries after the greatest element compose to the identity. -/
theorem eval_segProd_last {k : SimplexCategoryᵒᵖ} {n : ℕ}
    (U : Fin n → EndofunctorSimplex C k) {m : Fin (n + 1)} (hm : m = Fin.last n) (x : C.obj k) :
    (MonoidNerve.segProd U m n).eval x = x := by
  subst hm
  exact (congrArg (EndofunctorSimplex.eval · x) (MonoidNerve.segProd_self U n)).trans rfl

/-- Over the maps that preserve the greatest element the transitions keep the marked entry. -/
theorem map_lastTransition_snd (j : K ⟶ nerve TopDelta.{u}ᵒᵖ) {k l : SimplexCategory}
    (ψ : l ⟶ k) (a : K.obj (op k))
    (z : ((evaluationDiagram C).obj (lastObj (j ≫ topNerve) (K.map ψ.op a))).obj (op l)) :
    (((evaluationDiagram C).map (lastTransition (j ≫ topNerve) ψ a)).app (op l) z).2 = z.2 :=
  eval_segProd_last z.1 (vertexMap_lastTransition_last j ψ a) z.2

/-- The marked entries of a map into the action over the maps that preserve the greatest
element. -/
def markedPart (σ : K ⟶ evaluationTotal C) (j : K ⟶ nerve TopDelta.{u}ᵒᵖ)
    (h : σ ≫ Export.relativeNerve.proj (evaluationDiagram C) = j ≫ topNerve) : K ⟶ C where
  app k := ↾fun a => ((Family.ofHom σ h).val k.unop a).2
  naturality k l f := ConcreteCategory.hom_ext _ _ fun a => by
    refine (map_lastTransition_snd j f.unop a _).symm.trans ?_
    exact congrArg Prod.snd ((Family.ofHom σ h).compat f.unop a)

/-- Marked entries depend only on the maps. -/
theorem markedPart_congr {σ τ : K ⟶ evaluationTotal C} {i j : K ⟶ nerve TopDelta.{u}ᵒᵖ}
    (hσ : σ ≫ Export.relativeNerve.proj (evaluationDiagram C) = i ≫ topNerve)
    (hτ : τ ≫ Export.relativeNerve.proj (evaluationDiagram C) = j ≫ topNerve)
    (h₁ : σ = τ) (h₂ : i = j) : markedPart σ i hσ = markedPart τ j hτ := by
  subst h₁ h₂
  rfl

/-- Marked entries commute with restriction. -/
theorem comp_markedPart (g : L ⟶ K) (σ : K ⟶ evaluationTotal C) (j : K ⟶ nerve TopDelta.{u}ᵒᵖ)
    (h : σ ≫ Export.relativeNerve.proj (evaluationDiagram C) = j ≫ topNerve)
    (h' : (g ≫ σ) ≫ Export.relativeNerve.proj (evaluationDiagram C) = (g ≫ j) ≫ topNerve) :
    markedPart (g ≫ σ) (g ≫ j) h' = g ≫ markedPart σ j h :=
  rfl

/-- A map into the action over the maps that preserve the greatest element is determined by its
image in the composition structure and its marked entries. -/
theorem hom_ext_markedPart {σ τ : K ⟶ evaluationTotal C} (j : K ⟶ nerve TopDelta.{u}ᵒᵖ)
    (hσ : σ ≫ Export.relativeNerve.proj (evaluationDiagram C) = j ≫ topNerve)
    (hτ : τ ≫ Export.relativeNerve.proj (evaluationDiagram C) = j ≫ topNerve)
    (h₁ : σ ≫ evaluationAction C = τ ≫ evaluationAction C)
    (h₂ : markedPart σ j hσ = markedPart τ j hτ) : σ = τ := by
  refine hom_ext hσ hτ fun k a => Prod.ext ?_ ?_
  · have key : ∀ (u v : K ⟶ compositionTotal C) (hu hv), u = v →
        (Family.ofHom (b := j ≫ topNerve) u hu).val k a = (Family.ofHom v hv).val k a := by
      rintro u v hu hv rfl
      rfl
    have e₁ := Family.ofHom_nerveMapNat (forgetMarked C) σ hσ k a
    have e₂ := Family.ofHom_nerveMapNat (forgetMarked C) τ hτ k a
    have e₃ := key (σ ≫ nerveMapNat (forgetMarked C)) (τ ≫ nerveMapNat (forgetMarked C))
      ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (nerveMapNat_proj _)).trans hσ))
      ((Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) (nerveMapNat_proj _)).trans hτ)) h₁
    exact e₁.symm.trans (e₃.trans e₂)
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op k)) a
    simp only [markedPart] at e
    exact e

variable (T : (monads C) _⦋0⦌)

/-- A monad as a section of the composition structure. -/
def monadSection : NDelta.{u} 1 ⟶ compositionTotal C :=
  (homVertexEquiv (NDelta.{u} 1) (compositionTotal C)).symm T.1

/-- A monad sends inert edges to coCartesian edges. -/
theorem isDeltaAlg_monadSection :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) (compositionMonoidal C) (monadSection T) :=
  (vertex_mem_fullSubcomplex_iff _).1 T.2.2

/-- The section of a monad lies over the identity. -/
theorem monadSection_comp : monadSection T ≫ compositionMonoidal C = 𝟙 _ :=
  (isDeltaAlg_monadSection T).1

/-- The section of a monad on the small nerve of `Δᵒᵖ`. -/
theorem monadSection_proj :
    monadSection T ≫ Export.relativeNerve.proj (compositionDiagram C) =
      SmallDeltaOp.fromNDelta := by
  refine Eq.trans ?_ ((congrArg (· ≫ SmallDeltaOp.fromNDelta) (monadSection_comp T)).trans
    (Category.id_comp _))
  rw [Category.assoc, compositionMonoidal, Category.assoc, SmallDeltaOp.toNDelta_fromNDelta,
    Category.comp_id]

/-- The action of `Fun(C, C)` on `C` pulled back along a monad. -/
abbrev monadAction : SSet.{u} :=
  pullback (evaluationAction C) (monadSection T)

/-- The values of a monad over the maps that preserve the greatest element lie over their
nerve. -/
theorem chartSection_proj :
    ((fst (nerve TopDelta.{u}ᵒᵖ) C ≫ TopDelta.nerveForget) ≫ monadSection T) ≫
        Export.relativeNerve.proj (compositionDiagram C) =
      fst (nerve TopDelta.{u}ᵒᵖ) C ≫ topNerve := by
  rw [Category.assoc, monadSection_proj]
  rfl

/-- The family of the chart: the values of the monad with the given marked entry. -/
def chartFamily : Family (fst (nerve TopDelta.{u}ᵒᵖ) C ≫ topNerve) (evaluationDiagram C) where
  val k a := ((Family.ofHom ((fst (nerve TopDelta.{u}ᵒᵖ) C ≫ TopDelta.nerveForget) ≫ monadSection T)
    (chartSection_proj T)).val k a, a.2)
  compat {_ _} ψ a := Prod.ext
    ((Family.ofHom ((fst (nerve TopDelta.{u}ᵒᵖ) C ≫ TopDelta.nerveForget) ≫ monadSection T)
      (chartSection_proj T)).compat ψ a)
    (map_lastTransition_snd (fst _ _) ψ a _)

/-- The chart lies over the monad. -/
theorem chartFamily_action :
    (chartFamily T).toHom ≫ evaluationAction C =
      (fst (nerve TopDelta.{u}ᵒᵖ) C ≫ TopDelta.nerveForget) ≫ monadSection T := by
  refine hom_ext (b := fst (nerve TopDelta.{u}ᵒᵖ) C ≫ topNerve)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (nerveMapNat_proj _)).trans
      (chartFamily T).toHom_proj)) (chartSection_proj T) fun k a => ?_
  refine (Family.ofHom_nerveMapNat (forgetMarked C) _ (chartFamily T).toHom_proj k a).trans ?_
  rw [Family.ofHom_toHom]
  rfl

/-- The chart of the action pulled back along a monad. -/
def monadChart : nerve TopDelta.{u}ᵒᵖ ⊗ C ⟶ monadAction T :=
  pullback.lift (chartFamily T).toHom (fst _ _ ≫ TopDelta.nerveForget) (chartFamily_action T)

/-- A map to the action pulled back along a monad, over the maps that preserve the greatest
element, lies over them in the small nerve. -/
theorem fst_proj_eq (σ : K ⟶ monadAction T) (j : K ⟶ nerve TopDelta.{u}ᵒᵖ)
    (h : σ ≫ pullback.snd _ _ = j ≫ TopDelta.nerveForget) :
    (σ ≫ pullback.fst _ _) ≫ Export.relativeNerve.proj (evaluationDiagram C) = j ≫ topNerve := by
  refine ((congrArg (_ ≫ ·) (nerveMapNat_proj (forgetMarked C)).symm).trans
    (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (· ≫ Export.relativeNerve.proj (compositionDiagram C))
    ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm))).trans ?_
  rw [h, Category.assoc, monadSection_proj]
  rfl

/-- Over the maps that preserve the greatest element the action pulled back along a monad is the
product with `C`. -/
theorem isPullback_monadChart :
    IsPullback (monadChart T) (fst _ _) (pullback.snd _ _) TopDelta.nerveForget := by
  refine ⟨⟨pullback.lift_snd _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift s.snd (markedPart (s.fst ≫ pullback.fst _ _) s.snd
      (fst_proj_eq T s.fst s.snd s.condition))) (fun s => ?_) (fun s => lift_fst _ _)
    (fun s m h₁ h₂ => ?_)⟩⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, monadChart, pullback.lift_fst]
      refine hom_ext_markedPart s.snd ?_ (fst_proj_eq T s.fst s.snd s.condition) ?_ ?_
      · rw [Category.assoc, (chartFamily T).toHom_proj, lift_fst_assoc]
      · rw [Category.assoc, chartFamily_action, Category.assoc (s.fst), pullback.condition,
          ← Category.assoc s.fst, s.condition, ← Category.assoc, lift_fst_assoc]
      · ext k a
        change ((Family.ofHom (chartFamily T).toHom (chartFamily T).toHom_proj).val k.unop _).2 = _
        rw [Family.ofHom_toHom]
        rfl
    · rw [Category.assoc, monadChart, pullback.lift_snd, lift_fst_assoc]
      exact s.condition.symm
  · refine CartesianMonoidalCategory.hom_ext _ _ (h₂.trans (lift_fst _ _).symm) ?_
    rw [lift_snd]
    ext k a
    have e : m ≫ (chartFamily T).toHom = s.fst ≫ pullback.fst _ _ := by
      rw [← h₁, Category.assoc, monadChart, pullback.lift_fst]
    change (m.app k a).2 = _
    refine Eq.trans ?_ (congrArg (fun φ : s.pt ⟶ C => φ.app k a)
      ((comp_markedPart m (chartFamily T).toHom (fst _ _) (chartFamily T).toHom_proj
        (by rw [Category.assoc, (chartFamily T).toHom_proj, Category.assoc])).symm.trans
          (markedPart_congr _ (fst_proj_eq T s.fst s.snd s.condition) e h₂)))
    change _ = ((Family.ofHom (chartFamily T).toHom (chartFamily T).toHom_proj).val k.unop _).2
    rw [Family.ofHom_toHom]
    rfl

/-- The action pulled back along a monad is an inner fibration. -/
instance innerFibration_monadAction [Quasicategory C] :
    InnerFibration (pullback.snd (evaluationAction C) (monadSection T)) :=
  ⟨MorphismProperty.of_isPullback (P := innerHornInclusions.{u}.rlp) (IsPullback.of_hasPullback _ _)
    (innerFibration_evaluationAction (C := C)).mem⟩

/-- The action pulled back along a monad is a quasicategory. -/
instance quasicategory_monadAction [Quasicategory C] : Quasicategory (monadAction T) :=
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  quasicategory_of_innerFibration (pullback.snd (evaluationAction C) (monadSection T))

end

end InfinityCat.Monadicity
