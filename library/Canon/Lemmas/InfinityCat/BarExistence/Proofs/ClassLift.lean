import Canon.Bridge.Proofs.InfinityCat.PrLTensor.TransformationLift
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.Subcategory
import Canon.Lemmas.InfinityCat.BarExistence.Proofs.UniversalDiagram

/-!
# Diagrams of infinity-categories with classes of functors

Classes of functors out of the values of a diagram of infinity-categories make it a diagram of
infinity-categories with classes, if the functors of its edges carry the classes to each other.

## Main results

* `InfinityCat.BarExistence.exists_lift_classCategory`: the diagram with classes.
* `InfinityCat.BarExistence.exists_universal_transformation`: universal functors in the classes are
  the components of a transformation.
-/

universe w v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

noncomputable section

namespace InfinityCat.BarExistence

/-- The arrow of a transported vertex of a mapping object. -/
theorem arrow_sCast {C : Type*} [Category.{v} C] [SimplicialCategory C] {X Y X' Y' : C}
    (hX : X' = X) (hY : Y' = Y) (p : (sHom X' Y') _⦋0⦌) :
    Arrow.mk ((homEquiv' X Y).symm (sCast hX hY p)) = Arrow.mk ((homEquiv' X' Y').symm p) := by
  subst hX hY
  rfl

variable {Q : SSet.{u} → Prop} {L : SSet.{u + 1}} (χ : L ⟶ CatInfty.{u})

/-- The functors along the paths between two vertices of a simplex are naturally equivalent to the
functor of the edge between them. -/
theorem areNaturallyEquivalent_path {d : SimplexCategoryᵒᵖ} (σ : L.obj d)
    {a b : ULift.{u} (Fin (d.unop.len + 1))}
    (p : SimplicialThickening.mk a ⟶ SimplicialThickening.mk b)
    (hab : a.down ≤ b.down) {v v' : L _⦋0⦌} (e : Edge v v')
    (he : e.edge = L.map (SimplexCategory.mkOfLe a.down b.down hab).op σ)
    {F : (EnrichedFunctor.obj (χ.app (op ⦋0⦌) v) ⟨⟨0⟩⟩ : CatObj.{u}) ⟶
      EnrichedFunctor.obj (χ.app (op ⦋0⦌) v') ⟨⟨0⟩⟩}
    (hF : Arrow.mk F = Arrow.mk ((CoherentNerve.underlying (show EnrichedFunctor SSet.{u}
      (SimplicialThickening _) CatObj.{u} from χ.app d σ)).map p)) :
    AreNaturallyEquivalent (CatInfty.functor (e.map χ)).hom F := by
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    CatObj.{u} := χ.app d σ
  obtain ⟨γ, h₁, h₀⟩ := CoherentNerve.exists_edge_of_hom S (CoherentNerve.edgePathHom p)
  refine PrLTensor.areNaturallyEquivalent_of_arrow_eq ?_ hF
    (CatTransfer.areNaturallyEquivalent_of_edge γ ((Equiv.symm_apply_eq _).1 h₁)
      ((Equiv.symm_apply_eq _).1 h₀))
  refine (CatTransfer.arrowOfEdge_edge (e.map χ)).symm.trans ?_
  have h : (e.map χ).edge =
      CatInfty.{u}.map (SimplexCategory.mkOfLe a.down b.down hab).op (χ.app d σ) :=
    (congrArg (χ.app _) he).trans (NatTrans.naturality_apply χ _ σ)
  refine (congrArg (Straightening.arrowOfEdge (C := CatObj.{u})) h).trans (congrArg Arrow.mk ?_)
  refine (CoherentNerve.underlying_comp_map (SimplicialThickening.functor (SimplexCategory.mkOfLe
    a.down b.down hab).toOrderHom.uliftMap) S _).trans ?_
  exact congrArg (CoherentNerve.underlying S).map
    (CoherentNerve.underlying_functor_map_edgePath _ _ _ _)

/-- The edge between two vertices of a simplex. -/
theorem exists_edge_of_le {d : SimplexCategoryᵒᵖ} (σ : L.obj d) {i j : Fin (d.unop.len + 1)}
    (h : i ≤ j) : ∃ e : Edge (L.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)
      (L.map (SimplexCategory.const ⦋0⦌ d.unop j).op σ),
      e.edge = L.map (SimplexCategory.mkOfLe i j h).op σ := by
  refine ⟨Edge.mk _ ?_ ?_, rfl⟩
  · refine (Functor.map_comp_apply L _ _ σ).symm.trans (congrArg (fun φ => L.map φ σ) ?_)
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · refine (Functor.map_comp_apply L _ _ σ).symm.trans (congrArg (fun φ => L.map φ σ) ?_)
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- **Diagrams with classes of functors out of their values.** -/
theorem exists_lift_classCategory
    (cls : ∀ (v : L _⦋0⦌) (E : SSet.{u}), ((CatInfty.obj (χ.app (op ⦋0⦌) v)).obj ⟶ E) → Prop)
    (hcls : ∀ (v : L _⦋0⦌) {E : SSet.{u}} {F G : (CatInfty.obj (χ.app (op ⦋0⦌) v)).obj ⟶ E}, Q E →
      AreNaturallyEquivalent F G → cls v E F → cls v E G)
    (hedge : ∀ {v v' : L _⦋0⦌} (e : Edge v v') {E : SSet.{u}}
      (G : (CatInfty.obj (χ.app (op ⦋0⦌) v')).obj ⟶ E), Q E → cls v' E G →
        cls v E ((CatInfty.functor (e.map χ)).hom ≫ G)) :
    ∃ χ' : L ⟶ SimplicialNerve (classCategory Q).Obj,
      χ' ≫ mapOfEnriched (classCategory Q).inclusion = χ ∧
        ∀ v, classAt χ' v = ⟨EnrichedFunctor.obj (χ.app (op ⦋0⦌) v) ⟨⟨0⟩⟩, cls v⟩ := by
  let o : L _⦋0⦌ → ClassedCat.{u} := fun v => ⟨EnrichedFunctor.obj (χ.app (op ⦋0⦌) v) ⟨⟨0⟩⟩, cls v⟩
  have ho : ∀ (d : SimplexCategoryᵒᵖ) (σ : L.obj d) (a : ULift.{u} (Fin (d.unop.len + 1))),
      EnrichedFunctor.obj (χ.app d σ) ⟨a⟩ = (classCategory Q).obj
        (o (L.map (SimplexCategory.const ⦋0⦌ d.unop a.down).op σ)) := fun d σ a =>
    (congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      CatObj.{u} => S.obj ⟨⟨0⟩⟩) (NatTrans.naturality_apply χ
        (SimplexCategory.const ⦋0⦌ d.unop a.down).op σ)).symm
  obtain ⟨χ', h, h'⟩ := (classCategory Q).exists_comp_mapOfEnriched_eq χ o ho
      fun d σ a b e s v => by
    let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      CatObj.{u} := χ.app d σ
    let p : SimplicialThickening.mk a ⟶ SimplicialThickening.mk b :=
      (homEquiv' _ _).symm
        ((sHom (SimplicialThickening.mk a) (SimplicialThickening.mk b)).map v.op s)
    have hab : a ≤ b := SimplicialThickening.Path.le p
    obtain ⟨ε, hε⟩ := exists_edge_of_le σ hab
    have hm : (homEquiv' _ _).symm ((sHom (S.obj ⟨a⟩) (S.obj ⟨b⟩)).map v.op
        ((S.map ⟨a⟩ ⟨b⟩).app e s)) = (CoherentNerve.underlying S).map p := by
      rw [underlying_map, Equiv.apply_symm_apply, NatTrans.naturality_apply]
    have hF := areNaturallyEquivalent_path χ σ p hab ε hε
      (F := (homEquiv' _ _).symm ((sHom _ _).map v.op (sCast (ho d σ a) (ho d σ b)
        ((S.map ⟨a⟩ ⟨b⟩).app e s)))) ((congrArg (fun q => Arrow.mk ((homEquiv' _ _).symm q))
          (sCast_map _ _ v.op _)).trans ((arrow_sCast _ _ _).trans (congrArg Arrow.mk hm)))
    exact fun E G hE hG => hcls _ hE (hF.comp_right G) (hedge ε G hE hG)
  refine ⟨χ', h, fun v => (h' (op ⦋0⦌) v ⟨0⟩).trans (congrArg o ?_)⟩
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- **Universal functors out of the values of a diagram of infinity-categories** are the components
of a transformation to a diagram of functors that preserve small colimits, if the functors of the
edges of the diagram carry the classes of functors to each other. -/
theorem exists_universal_transformation
    (cls : ∀ (v : L _⦋0⦌) (E : SSet.{u}), ((CatInfty.obj (χ.app (op ⦋0⦌) v)).obj ⟶ E) → Prop)
    (hcls : ∀ (v : L _⦋0⦌) {E : SSet.{u}} {F G : (CatInfty.obj (χ.app (op ⦋0⦌) v)).obj ⟶ E}, Q E →
      AreNaturallyEquivalent F G → cls v E F → cls v E G)
    (hcomp : ∀ (v : L _⦋0⦌) {E E' : SSet.{u}} (F : (CatInfty.obj (χ.app (op ⦋0⦌) v)).obj ⟶ E)
      (G : E ⟶ E'), Q E → Q E' → cls v E F → PreservesSmallColimits.{w} G → cls v E' (F ≫ G))
    (hedge : ∀ {v v' : L _⦋0⦌} (e : Edge v v') {E : SSet.{u}}
      (G : (CatInfty.obj (χ.app (op ⦋0⦌) v')).obj ⟶ E), Q E → cls v' E G →
        cls v E ((CatInfty.functor (e.map χ)).hom ≫ G))
    (h : ∀ v, ∃ (Z : CatObj.{u}) (g : (CatInfty.obj (χ.app (op ⦋0⦌) v)).obj ⟶ Z.carrier),
      IsUniversalIn.{w} Q (cls v) g) :
    ∃ (B : L ⟶ (edgeSubcomplex CatInfty.{u}
        (BarRealization.cocontinuousEdges.{w} Q) : SSet.{u + 1}))
      (T : L ⊗ Δ[1] ⟶ CatInfty.{u}) (h₀ : ι₀ ≫ T = χ) (h₁ : ι₁ ≫ T = B ≫ Subcomplex.ι _),
      ∀ v, IsUniversalIn.{w} Q (cls v) (CatInfty.functor (MapEdge.component T h₀ h₁ v)).hom := by
  obtain ⟨χ', rfl, h'⟩ := exists_lift_classCategory χ cls hcls hedge
  have hc : ∀ v, (classAt χ' v).cls = cls v := fun v =>
    eq_of_heq (congr_arg_heq ClassedCat.cls (h' v))
  obtain ⟨B, T, h₀, h₁, hT⟩ := exists_homotopy_of_isUniversalIn.{w} χ'
    (fun v => (hc v).symm ▸ hcomp v) fun v => (hc v).symm ▸ h v
  exact ⟨B, T, h₀, h₁, fun v => (hc v) ▸ hT v⟩

end InfinityCat.BarExistence
