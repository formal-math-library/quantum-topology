import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.HigherCat.DeltaPowerMap
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.CoCartesianCones
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel

/-!
# The powers of a symmetric monoidal infinity-category are determined at the identity

With no tensor products used, the `m`-th power of a coCartesian fibration `q` over the nerve of
pointed finite sets consists of sections over the pointed finite sets under `⟨m⟩` made of
coCartesian edges.  Evaluation at the identity of `⟨m⟩` is essentially surjective and full:
every object over the identity receives a coCartesian edge, over a degenerate edge, from which
a section starts, and every edge between the values of two sections extends to an edge between
the sections.

## Main results

* `InfinityCat.exists_vertex_deltaPower_zero`: a section through a given object.
* `InfinityCat.exists_edge_deltaPower_zero`: an edge of sections through a given edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open PropFam (underInit underInitHom underInitHom_comp underInitVertex deltaPowerEval)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {m : HigherCat.SegalGamma}

/-- The section of a vertex of the `m`-th power. -/
noncomputable def deltaPowerSection (P : (deltaPower q 0 m : SSet.{u}) _⦋0⦌) :
    gammaUnder.{u}.obj (op m) ⟶ V :=
  (homVertexEquiv _ V).symm P.1.1

/-- The section of a vertex lies over the base map of the power. -/
theorem deltaPowerSection_comp (P : (deltaPower q 0 m : SSet.{u}) _⦋0⦌) :
    deltaPowerSection P ≫ q = gammaBaseMap m := by
  have h := congrArg (fun φ => lift (𝟙 (gammaUnder.{u}.obj (op m))) (SSet.const P) ≫ φ)
    (uncurry_comp_deltaPower_zero m q (𝟙 _))
  simp only [lift_fst_assoc, Category.id_comp] at h
  rw [deltaPowerSection]
  refine Eq.trans (congrArg (· ≫ q) ?_) ((Category.assoc _ _ _).trans h)
  exact homVertexEquiv_symm_app_eq_lift_comp_uncurry ((deltaPower q 0 m).ι ≫ fst _ _) P

/-- The section of a vertex sends every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_deltaPowerSection (P : (deltaPower q 0 m : SSet.{u}) _⦋0⦌)
    (e : (gammaUnder.{u}.obj (op m)) _⦋1⦌) :
    IsCoCartesianEdge q ((deltaPowerSection P).app _ e) :=
  (vertex_mem_fullSubcomplex_iff _).1 P.2.2 e

/-- A vertex of the power is determined by its section. -/
theorem deltaPowerSection_injective :
    Function.Injective (deltaPowerSection (q := q) (m := m)) := fun _ _ h =>
  Subtype.ext (Prod.ext ((homVertexEquiv _ V).symm.injective h) (Subsingleton.elim _ _))

/-- The value of a vertex at the identity of `⟨m⟩` is that of its section. -/
theorem deltaPowerEval_app_vertex (P : (deltaPower q 0 m : SSet.{u}) _⦋0⦌) :
    (deltaPowerEval m (p' := q)).app _ P =
      (deltaPowerSection P).app _ (underInitVertex.{u} m) := by
  rw [PropFam.deltaPowerEval_eq, deltaPowerSection]
  refine (lift_const_id_comp_app_eq _ _ P).trans ?_
  exact congrArg (fun φ : gammaUnder.{u}.obj (op m) ⟶ V => φ.app _ (underInitVertex.{u} m))
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry ((deltaPower q 0 m).ι ≫ fst _ _) P).symm

/-- A family of sections over the base map of the power whose members send every edge to a
coCartesian edge is a map to the power. -/
theorem exists_hom_deltaPower_zero {Z : SSet.{u}} (G : gammaUnder.{u}.obj (op m) ⊗ Z ⟶ V)
    (h₁ : G ≫ q = fst _ _ ≫ gammaBaseMap m)
    (h₂ : ∀ (z : Z _⦋0⦌) (e : (gammaUnder.{u}.obj (op m)) _⦋1⦌),
      IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const z) ≫ G).app _ e)) :
    ∃ k : Z ⟶ (deltaPower q 0 m : SSet.{u}),
      ∀ z, deltaPowerSection (k.app _ z) = lift (𝟙 _) (SSet.const z) ≫ G := by
  refine ⟨Subcomplex.lift (lift (MonoidalClosed.curry G)
      (SSet.const (NDelta.pt.{u} fun k : Fin 0 => k.elim0)))
    (range_lift_le_deltaPower_zero m q _ _ (by rw [MonoidalClosed.uncurry_curry]; exact h₁)
      (fun z e => by rw [MonoidalClosed.uncurry_curry]; exact h₂ z e)), fun z => ?_⟩
  refine Eq.trans ?_ ((homVertexEquiv_symm_app_eq_lift_comp_uncurry (MonoidalClosed.curry G) z).trans
    (congrArg (lift (𝟙 _) (SSet.const z) ≫ ·) (MonoidalClosed.uncurry_curry G)))
  rfl

/-- The value at the identity of the image of a vertex under the map induced by `f` is the value
of its section at `f`. -/
theorem deltaPowerEval_deltaPowerMap {m' : HigherCat.SegalGamma} (f : m ⟶ m')
    (P : (deltaPower q 0 m : SSet.{u}) _⦋0⦌) :
    (deltaPowerEval m' (p' := q)).app _ ((deltaPowerMap q 0 f).app _ P) =
      (deltaPowerSection P).app (op ⦋0⦌)
        (nerveEquiv.symm (Under.mk (FinPtd.ofGamma.{u}.map f)) :
          (nerve (Under (FinPtd.ofGamma.{u}.obj m))) _⦋0⦌) := by
  rw [deltaPowerEval_app_vertex]
  refine (congrArg (fun φ : gammaUnder.{u}.obj (op m') ⟶ V => φ.app _ (underInitVertex.{u} m'))
    (HigherCat.homVertexEquiv_symm_pre_app (gammaUnder.{u}.map f.op) V P.1.1)).trans ?_
  refine congrArg ((deltaPowerSection P).app (op ⦋0⦌)) (ComposableArrows.ext₀ ?_)
  exact congrArg (fun g => Under.mk g) (Category.comp_id (FinPtd.ofGamma.{u}.map f))

/-- The edge of the section of `P` from the identity of `⟨m⟩` to a map `f`: a coCartesian edge
from the value of `P` at the identity to that of its image under `f`. -/
theorem exists_edge_deltaPowerEval_deltaPowerMap {m' : HigherCat.SegalGamma} (f : m ⟶ m')
    (P : (deltaPower q 0 m : SSet.{u}) _⦋0⦌) :
    ∃ d : V _⦋1⦌, V.δ 1 d = (deltaPowerEval m (p' := q)).app _ P ∧
      V.δ 0 d = (deltaPowerEval m' (p' := q)).app _ ((deltaPowerMap q 0 f).app _ P) ∧
      q.app _ d = (gammaBaseMap m).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (underInitHom m (Under.mk (FinPtd.ofGamma.{u}.map f))) :
          (nerve (Under (FinPtd.ofGamma.{u}.obj m))) _⦋1⦌) ∧
      IsCoCartesianEdge q d := by
  refine ⟨(deltaPowerSection P).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (underInitHom m (Under.mk (FinPtd.ofGamma.{u}.map f))) :
      (nerve (Under (FinPtd.ofGamma.{u}.obj m))) _⦋1⦌), ?_, ?_,
    congrArg (fun φ : gammaUnder.{u}.obj (op m) ⟶ NFin.{u} => φ.app (op ⦋1⦌) _)
      (deltaPowerSection_comp P),
    isCoCartesianEdge_deltaPowerSection P _⟩
  · rw [deltaPowerEval_app_vertex]
    refine (δ_naturality_apply (deltaPowerSection P) (1 : Fin 2) _).symm.trans ?_
    exact congrArg ((deltaPowerSection P).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · rw [deltaPowerEval_deltaPowerMap]
    refine (δ_naturality_apply (deltaPowerSection P) (0 : Fin 2) _).symm.trans ?_
    exact congrArg ((deltaPowerSection P).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- A chain in the pointed finite sets under `⟨m⟩`, extended by the maps from the identity. -/
def initCone {k : ℕ} (σ : ComposableArrows (Under (FinPtd.ofGamma.{u}.obj m)) k) :
    ComposableArrows (Under (FinPtd.ofGamma.{u}.obj m)) (k + 1) :=
  σ.precomp (underInitHom m σ.left)

/-- The maps out of the identity of `⟨m⟩` in the pointed finite sets under `⟨m⟩` are unique. -/
theorem under_init_hom_ext {a : Under (FinPtd.ofGamma.{u}.obj m)} (f g : underInit m ⟶ a) :
    f = g :=
  Under.UnderMorphism.ext ((Category.id_comp f.right).symm.trans ((Under.w f).trans
    ((Under.w g).symm.trans (Category.id_comp g.right))))

/-- Extending by the maps from the identity is natural. -/
theorem map_consHom_initCone {a b : SimplexCategory} (φ : a ⟶ b)
    (σ : ComposableArrows (Under (FinPtd.ofGamma.{u}.obj m)) b.len) :
    (nerve (Under (FinPtd.ofGamma.{u}.obj m))).map (consHom φ).op (initCone σ) =
      initCone ((nerve (Under (FinPtd.ofGamma.{u}.obj m))).map φ.op σ) := by
  refine ComposableArrows.ext (fun i => ?_) fun i hi => ?_
  · induction i using Fin.cases <;> rfl
  · obtain _ | i := i
    · exact under_init_hom_ext _ _
    · refine Eq.symm ((Category.id_comp _).trans ((Category.comp_id _).trans ?_))
      rfl

/-- The cone of base simplices at the identity of `⟨m⟩`. -/
noncomputable def baseCone (m : HigherCat.SegalGamma) :
    gammaUnder.{u}.obj (op m) ⟶ decalage NFin.{u} where
  app Δ := ↾fun σ => (gammaBaseMap m).app (op ⦋Δ.unop.len + 1⦌)
    (initCone (show ComposableArrows (Under (FinPtd.ofGamma.{u}.obj m)) Δ.unop.len from σ))
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun σ => ?_
    exact Eq.trans (congrArg (fun τ => (gammaBaseMap m).app _ τ)
      (map_consHom_initCone f.unop σ).symm)
      (NatTrans.naturality_apply (gammaBaseMap m) (consHom f.unop).op (initCone σ))

/-- Every object over the identity of `⟨m⟩` has a coCartesian edge, over a degenerate edge, to
the value at the identity of a vertex of the power. -/
theorem exists_vertex_deltaPower_zero (hq : IsCoCartesianFibration q) (z : V _⦋0⦌)
    (hz : q.app _ z = (gammaBaseMap m).app _ (underInitVertex.{u} m)) :
    ∃ (P : (deltaPower q 0 m : SSet.{u}) _⦋0⦌) (d : V _⦋1⦌), V.δ 1 d = z ∧
      V.δ 0 d = (deltaPowerEval m (p' := q)).app _ P ∧
      q.app _ d = NFin.{u}.σ 0 (q.app _ z) ∧ IsCoCartesianEdge q d := by
  let b : gammaUnder.{u}.obj (op m) ⟶ (conesFrom (q.app _ z) : SSet.{u}) :=
    Subcomplex.lift (baseCone m) (by
      rintro Δ _ ⟨σ, rfl⟩
      refine ((NatTrans.naturality_apply (gammaBaseMap m) (apexHom Δ.unop.len).op
        (initCone σ)).symm).trans (Eq.trans ?_ hz.symm)
      exact congrArg (fun τ => (gammaBaseMap m).app _ τ) (ComposableArrows.ext₀ rfl))
  obtain ⟨l, hl⟩ := hq.exists_cone z b
  let M : gammaUnder.{u}.obj (op m) ⟶ V := l ≫ (coCartesianCones q z).ι ≫ decalageTail V
  have hM : M ≫ q = gammaBaseMap m := by
    ext Δ σ
    refine (NatTrans.naturality_apply q (SimplexCategory.δ (n := Δ.unop.len) 0).op
      (l.app Δ σ).1).trans ?_
    refine (congrArg (fun y => NFin.{u}.map _ y)
      (congrArg (fun φ => (φ.app Δ σ).1) hl)).trans ?_
    refine (NatTrans.naturality_apply (gammaBaseMap m) (SimplexCategory.δ (n := Δ.unop.len) 0).op
      (initCone σ)).symm.trans (congrArg (fun τ => (gammaBaseMap m).app Δ τ) ?_)
    exact nerve.δ₀_eq.trans rfl
  have hco : ∀ e : (gammaUnder.{u}.obj (op m)) _⦋1⦌, IsCoCartesianEdge q (M.app _ e) := fun e =>
    IsCoCartesianEdge.of_triangle hq.1 (l.app _ e).1
      (by
        have h := (l.app _ e).2.2 0
        have : coneEdgeHom (n := 1) 0 = SimplexCategory.δ (2 : Fin 3) :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by fin_cases c <;> rfl))
        rwa [this] at h)
      (by
        have h := (l.app _ e).2.2 1
        have : coneEdgeHom (n := 1) 1 = SimplexCategory.δ (1 : Fin 3) :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by fin_cases c <;> rfl))
        rwa [this] at h)
  obtain ⟨k, hk⟩ := exists_hom_deltaPower_zero (Z := Δ[0]) (fst _ _ ≫ M)
    (by rw [Category.assoc, hM])
    (fun z e => by rw [lift_fst_assoc, Category.id_comp]; exact hco e)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨k.app _ pt, (l.app _ (underInitVertex.{u} m)).1, ?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (l.app _ (underInitVertex.{u} m)).2.1
    exact congrArg (fun φ => V.map (Quiver.Hom.op φ) (l.app _ (underInitVertex.{u} m)).1)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by fin_cases c; rfl)))
  · rw [deltaPowerEval_app_vertex, hk, lift_fst_assoc, Category.id_comp]
    rfl
  · refine (congrArg (fun φ => (φ.app _ (underInitVertex.{u} m)).1) hl).trans ?_
    refine Eq.trans ?_ (congrArg (fun y => NFin.{u}.σ 0 y) hz).symm
    refine Eq.trans ?_ (σ_naturality_apply (gammaBaseMap m) 0 (underInitVertex.{u} m))
    refine congrArg (fun τ => (gammaBaseMap m).app _ τ) ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact under_init_hom_ext _ _
  · have h := (l.app _ (underInitVertex.{u} m)).2.2 0
    have : coneEdgeHom (n := 0) 0 = 𝟙 ⦋1⦌ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by fin_cases c <;> rfl))
    rw [this, op_id, V.map_id] at h
    exact h

/-- The transformation from the constant functor at the identity of `⟨m⟩` to the identity. -/
def underInitTransformation (m : HigherCat.SegalGamma) :
    (Functor.const (Under (FinPtd.ofGamma.{u}.obj m))).obj (underInit m) ⟶ 𝟭 _ where
  app a := underInitHom m a
  naturality _ _ _ := under_init_hom_ext _ _

/-- Two maps on a cylinder over a point each give a map on the cylinder over `∂Δ[1]`. -/
theorem exists_hom_boundary_one_pair {K X : SSet.{u}} (F₀ F₁ : K ⊗ Δ[1] ⟶ X) :
    ∃ g : (K ⊗ (∂Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ X,
      lift (𝟙 K) (SSet.const (boundaryVertex 0 0)) ▷ Δ[1] ≫ g = F₀ ∧
      lift (𝟙 K) (SSet.const (boundaryVertex 0 1)) ▷ Δ[1] ≫ g = F₁ ∧
      ∀ (j : SimplexCategoryᵒᵖ) (k : K.obj j) (x : (∂Δ[1] : SSet.{u}).obj j)
        (t : (Δ[1] : SSet.{u}).obj j),
        (x = (SSet.const (boundaryVertex 0 0) : K ⟶ _).app j k ∧
            g.app j ((k, x), t) = F₀.app j (k, t)) ∨
          (x = (SSet.const (boundaryVertex 0 1) : K ⟶ _).app j k ∧
            g.app j ((k, x), t) = F₁.app j (k, t)) := by
  classical
  have hconst : ∀ {j : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{u}).obj j) (i : Fin _),
      stdSimplex.asOrderHom x.1 i = stdSimplex.asOrderHom x.1 0 := fun x i => by
    have h : ¬ Function.Surjective (stdSimplex.asOrderHom x.1) := x.2
    by_contra hne
    refine h fun b => ?_
    generalize hi : stdSimplex.asOrderHom x.1 i = a at hne
    generalize h0 : stdSimplex.asOrderHom x.1 0 = c at hne
    fin_cases a <;> fin_cases c <;> fin_cases b <;>
      first
        | exact absurd rfl hne
        | exact ⟨i, hi⟩
        | exact ⟨0, h0⟩
  have heq : ∀ {j : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{u}).obj j) (k : K.obj j) (c : Fin 2),
      stdSimplex.asOrderHom x.1 0 = c →
        x = (SSet.const (boundaryVertex 0 c) : K ⟶ _).app j k := fun x k c hc => by
    apply Subtype.ext
    refine stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    exact (hconst x i).trans hc
  let g : (K ⊗ (∂Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ X :=
    { app := fun j => ↾fun y => if stdSimplex.asOrderHom y.1.2.1 0 = 0
        then (fst K _ ▷ Δ[1] ≫ F₀).app j y else (fst K _ ▷ Δ[1] ≫ F₁).app j y
      naturality := fun j j' φ => ConcreteCategory.hom_ext _ _ fun y => by
        have h : stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map φ y.1.2).1 0 =
            stdSimplex.asOrderHom y.1.2.1 0 := hconst y.1.2 _
        change (if stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map φ y.1.2).1 0 = 0 then _ else _) =
          X.map φ (if _ then _ else _)
        rw [h]
        split_ifs
        · exact NatTrans.naturality_apply (fst K _ ▷ Δ[1] ≫ F₀) φ y
        · exact NatTrans.naturality_apply (fst K _ ▷ Δ[1] ≫ F₁) φ y }
  have hgapp : ∀ j (y : ((K ⊗ (∂Δ[1] : SSet.{u})) ⊗ Δ[1] : SSet.{u}).obj j),
      g.app j y = if stdSimplex.asOrderHom y.1.2.1 0 = 0
        then (fst K _ ▷ Δ[1] ≫ F₀).app j y else (fst K _ ▷ Δ[1] ≫ F₁).app j y := fun _ _ => rfl
  refine ⟨g, ?_, ?_, fun j k x t => ?_⟩
  · ext j y
    refine (hgapp j ((lift (𝟙 K) (SSet.const (boundaryVertex 0 0)) ▷ Δ[1]).app j y)).trans ?_
    rw [if_pos (show stdSimplex.asOrderHom (((lift (𝟙 K) (SSet.const (boundaryVertex 0 0)) ▷
      Δ[1]).app j y).1.2.1) 0 = 0 from rfl)]
    rfl
  · ext j y
    refine (hgapp j ((lift (𝟙 K) (SSet.const (boundaryVertex 0 1)) ▷ Δ[1]).app j y)).trans ?_
    rw [if_neg (show ¬ stdSimplex.asOrderHom (((lift (𝟙 K) (SSet.const (boundaryVertex 0 1)) ▷
      Δ[1]).app j y).1.2.1) 0 = 0 from (by decide : ¬ (1 : Fin 2) = 0))]
    rfl
  · by_cases h : stdSimplex.asOrderHom x.1 0 = 0
    · exact Or.inl ⟨heq x k 0 h, if_pos h⟩
    · refine Or.inr ⟨heq x k 1 ?_, if_neg h⟩
      generalize stdSimplex.asOrderHom x.1 0 = c at h
      fin_cases c
      · exact absurd rfl h
      · rfl

/-- An edge over a degenerate edge between the values at the identity of two vertices of the
power extends to an edge between the vertices. -/
theorem exists_edge_deltaPower_zero (hq : IsCoCartesianFibration q)
    (P P' : (deltaPower q 0 m : SSet.{u}) _⦋0⦌) (g : V _⦋1⦌)
    (h₁ : V.δ 1 g = (deltaPowerEval m (p' := q)).app _ P)
    (h₀ : V.δ 0 g = (deltaPowerEval m (p' := q)).app _ P')
    (hg : q.app _ g = NFin.{u}.σ 0 ((gammaBaseMap m).app _ (underInitVertex.{u} m))) :
    ∃ d : (deltaPower q 0 m : SSet.{u}) _⦋1⦌,
      (deltaPower q 0 m : SSet.{u}).δ 1 d = P ∧ (deltaPower q 0 m : SSet.{u}).δ 0 d = P' := by
  let K := gammaUnder.{u}.obj (op m)
  let H₀ : K ⊗ Δ[1] ⟶ K := nerveHomotopy (underInitTransformation m)
  have hH₀ : ι₀ ≫ H₀ = SSet.const (underInitVertex.{u} m) :=
    (ι₀_nerveHomotopy _).trans (nerveMap_const _)
  have hH₁ : ι₁ ≫ H₀ = 𝟙 K := (ι₁_nerveHomotopy _).trans rfl
  let H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ NFin.{u} := (fst K Δ[1] ▷ Δ[1]) ≫ H₀ ≫ gammaBaseMap m
  let a : K ⊗ Δ[1] ⟶ V := snd K Δ[1] ≫ SSet.yonedaEquiv.symm g
  have hH : ι₀ ≫ H = a ≫ q := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, hH₀, const_comp, comp_const, Category.assoc,
      yonedaEquiv_symm_comp, hg, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      comp_const, comp_const]
  obtain ⟨G', hG₀, hG₁, hG⟩ :=
    exists_hom_boundary_one_pair (H₀ ≫ deltaPowerSection P) (H₀ ≫ deltaPowerSection P')
  have hg' : G' ≫ q = (K ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) ▷ Δ[1] ≫ H := by
    ext j ⟨⟨k, x⟩, t⟩
    change q.app j (G'.app j ((k, x), t)) = (H₀ ≫ gammaBaseMap m).app j (k, t)
    rcases hG j k x t with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact congrArg (fun φ : K ⊗ Δ[1] ⟶ _ => φ.app j (k, t))
        ((Category.assoc _ _ _).trans (congrArg (H₀ ≫ ·) (deltaPowerSection_comp P)))
    · exact congrArg (fun φ : K ⊗ Δ[1] ⟶ _ => φ.app j (k, t))
        ((Category.assoc _ _ _).trans (congrArg (H₀ ≫ ·) (deltaPowerSection_comp P')))
  have hval : ∀ (Q : (deltaPower q 0 m : SSet.{u}) _⦋0⦌) (c : Fin 2),
      SSet.const (V.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op g) =
        ι₀ ≫ H₀ ≫ deltaPowerSection Q →
      ι₀ ≫ H₀ ≫ deltaPowerSection Q = lift (𝟙 K) (SSet.const (boundaryVertex 0 c)) ≫
        (K ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) ≫ a := fun Q c h => by
    rw [lift_whiskerLeft_assoc, const_comp, lift_snd_assoc, const_comp, ← h]
    rfl
  have hd : ∀ (Q : (deltaPower q 0 m : SSet.{u}) _⦋0⦌) (x : V _⦋0⦌),
      x = (deltaPowerEval m (p' := q)).app _ Q →
      SSet.const x = ι₀ ≫ H₀ ≫ deltaPowerSection Q := fun Q x hx => by
    rw [← Category.assoc, hH₀, const_comp, hx, deltaPowerEval_app_vertex]
  have hg₀' : ι₀ ≫ G' = (K ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) ≫ a := by
    ext j ⟨k, x⟩
    rcases hG j k x ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app j k) with
      ⟨hx, h⟩ | ⟨hx, h⟩
    · refine h.trans (Eq.trans ?_ (congrArg (fun y => ((K ◁ (∂Δ[1] :
        (Δ[1] : SSet.{u}).Subcomplex).ι) ≫ a).app j (k, y)) hx).symm)
      exact congrArg (fun φ : K ⟶ V => φ.app j k)
        (hval P 0 (hd P _ (Eq.trans (congrArg (fun φ => V.map (Quiver.Hom.op φ) g)
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by fin_cases c; rfl))))
          h₁)))
    · refine h.trans (Eq.trans ?_ (congrArg (fun y => ((K ◁ (∂Δ[1] :
        (Δ[1] : SSet.{u}).Subcomplex).ι) ≫ a).app j (k, y)) hx).symm)
      exact congrArg (fun φ : K ⟶ V => φ.app j k)
        (hval P' 1 (hd P' _ (Eq.trans (congrArg (fun φ => V.map (Quiver.Hom.op φ) g)
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by fin_cases c; rfl))))
          h₀)))
  have hedge : ∀ y : (K ⊗ (∂Δ[1] : SSet.{u})) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ G')) := by
    rintro ⟨k, x⟩
    obtain ⟨c, rfl⟩ : ∃ c, x = boundaryVertex 0 c :=
      ⟨stdSimplex.obj₀Equiv x.1, Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply x.1).symm⟩
    have hy : lift (SSet.const ((k, boundaryVertex 0 c) : (K ⊗ (∂Δ[1] : SSet.{u})) _⦋0⦌))
        (𝟙 Δ[1]) = lift (SSet.const k) (𝟙 Δ[1]) ≫
          lift (𝟙 K) (SSet.const (boundaryVertex 0 c)) ▷ Δ[1] := by
      rw [lift_whiskerRight, comp_lift, Category.comp_id, comp_const]
      rfl
    rw [hy, Category.assoc]
    fin_cases c
    · erw [hG₀]; rw [ ← Category.assoc, SSet.yonedaEquiv_comp]
      exact isCoCartesianEdge_deltaPowerSection P _
    · erw [hG₁]; rw [ ← Category.assoc, SSet.yonedaEquiv_comp]
      exact isCoCartesianEdge_deltaPowerSection P' _
  have : Mono (K ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) := by
    refine ⟨fun φ ψ h => CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · simpa using congrArg (· ≫ fst K Δ[1]) h
    · rw [← cancel_mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι]
      simpa using congrArg (· ≫ snd K Δ[1]) h
  obtain ⟨G, hGq, hGA, -, -⟩ := hq.exists_coCartesian_homotopy_of_mono
    (K ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) a H G' hH hg' hg₀' hedge
  -- the family at the end of the homotopy
  have hend : ∀ (Q : (deltaPower q 0 m : SSet.{u}) _⦋0⦌) (c : Fin 2),
      lift (𝟙 K) (SSet.const (boundaryVertex 0 c)) ▷ Δ[1] ≫ G' = H₀ ≫ deltaPowerSection Q →
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm c)) ≫ ι₁ ≫ G = deltaPowerSection Q :=
    fun Q c h => by
    have hc : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm c : (Δ[1] : SSet.{u}) _⦋0⦌)) =
        lift (𝟙 K) (SSet.const (boundaryVertex 0 c)) ≫
          (K ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) := by
      rw [lift_whiskerLeft, const_comp]
      rfl
    rw [← ι₁_comp_assoc, hc, comp_whiskerRight, Category.assoc, hGA, h, ← Category.assoc, hH₁,
      Category.id_comp]
  obtain ⟨k, hk⟩ := exists_hom_deltaPower_zero (Z := Δ[1]) (ι₁ ≫ G)
    (by rw [Category.assoc, hGq, ι₁_comp_assoc, ← Category.assoc ι₁, hH₁, Category.id_comp])
    (fun z e => by
      obtain ⟨c, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
      fin_cases c
      · erw [hend P 0 hG₀]
        exact isCoCartesianEdge_deltaPowerSection P e
      · erw [hend P' 1 hG₁]
        exact isCoCartesianEdge_deltaPowerSection P' e)
  refine ⟨SSet.yonedaEquiv k, deltaPowerSection_injective ?_, deltaPowerSection_injective ?_⟩
  · refine (congrArg deltaPowerSection (δ_naturality_apply k (1 : Fin 2)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm).trans ?_
    refine Eq.trans (congrArg (fun z => deltaPowerSection (k.app _ z)) ?_) ((hk _).trans
      (hend P 0 hG₀))
    decide
  · refine (congrArg deltaPowerSection (δ_naturality_apply k (0 : Fin 2)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm).trans ?_
    refine Eq.trans (congrArg (fun z => deltaPowerSection (k.app _ z)) ?_) ((hk _).trans
      (hend P' 1 hG₁))
    decide

end InfinityCat
