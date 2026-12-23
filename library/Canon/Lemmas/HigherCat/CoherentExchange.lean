import Canon.Lemmas.HigherCat.CoherentBarTranspose
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar

/-!
# Coherent transformations into the maps out of a bimodule

Let `N` be a diagram of simplicial sets on `M` that depends contravariantly on an object of `O`, and
let `G` be a diagram on `M × K`.  The homotopy coherent transformations from `N(o, -)` to `G(-, k)`
form a diagram on `O × K`.  Coherent transformations into it from a diagram `X` of sets on `O × K`
are those from the bar construction of `X` and `N`, a diagram on `M × K`, to `G`.

## Main definitions

* `HigherCat.coherentMaps N G`: the diagram of coherent transformations out of `N`.
* `HigherCat.bimoduleBar X N`: the bar construction.
* `HigherCat.coherentExchange X N G`: the isomorphism.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SatakeTheory.AnimatedEquivalence CobordismProgram.Bisimplicial

noncomputable section

namespace HigherCat

variable {O M K : Type} [SmallCategory O] [SmallCategory M] [SmallCategory K]

/-- A diagram on a product, as a functor of the second variable. -/
abbrev currySecond {C : Type*} [Category C] (G : M × K ⥤ C) : K ⥤ M ⥤ C :=
  Functor.curry.obj (CategoryTheory.Prod.swap K M ⋙ G)

/-- The homotopy coherent transformations from the values of a bimodule `N` to the values of a
diagram `G` with a parameter: at `(o, k)` those from `N(o, -)` to `G(-, k)`. -/
def coherentMaps (N : Oᵒᵖ ⥤ M ⥤ SSet.{0}) (G : M × K ⥤ SSet.{0}) : O × K ⥤ SSet.{0} where
  obj p := coherentNat (N.obj (op p.1)) ((currySecond G).obj p.2)
  map f := coherentNat.precomp (N.map f.1.op) _ ≫ coherentNat.postcomp _ ((currySecond G).map f.2)
  map_id p := by
    have h1 : N.map (𝟙 p : p ⟶ p).1.op = 𝟙 _ := N.map_id _
    have h2 : (currySecond G).map (𝟙 p : p ⟶ p).2 = 𝟙 _ := (currySecond G).map_id _
    rw [h1, h2, coherentNat.precomp_id, coherentNat.postcomp_id, Category.comp_id]
  map_comp f g := by
    have h1 : N.map (f ≫ g).1.op = N.map g.1.op ≫ N.map f.1.op := N.map_comp g.1.op f.1.op
    have h2 : (currySecond G).map (f ≫ g).2 = (currySecond G).map f.2 ≫ (currySecond G).map g.2 :=
      (currySecond G).map_comp f.2 g.2
    rw [h1, h2, coherentNat.precomp_comp, coherentNat.postcomp_comp, Category.assoc, Category.assoc]
    refine congrArg (coherentNat.precomp (N.map f.1.op) _ ≫ ·) ?_
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (coherentNat.precomp_postcomp _ _).symm

/-- The bar construction of a diagram of sets and a bimodule: at `(a, k)` the chains in `O` with an
element of `X(-, k)` at the first object and a simplex of `N(-, a)` at the last. -/
def bimoduleBar (X : O × K ⥤ Type) (N : Oᵒᵖ ⥤ M ⥤ SSet.{0}) : M × K ⥤ SSet.{0} where
  obj p := diag.obj (coefficientBar (N.flip.obj p.1) ((currySecond X).obj p.2))
  map f := diag.map (coefficientBarMap (𝟭 O) (N.flip.map f.1) ((currySecond X).map f.2))
  map_id p := by
    ext Δ ⟨⟨c, x⟩, y⟩
    refine barSimplex_ext (P := N.flip.obj p.1) ?_ ?_
    · exact Functor.map_id_apply X _ x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        ((N.obj (op (c.obj (Fin.last _)))).map_id p.1) Δ) y
  map_comp {p q r} f g := by
    ext Δ ⟨⟨c, x⟩, y⟩
    refine barSimplex_ext (P := N.flip.obj r.1) ?_ ?_
    · refine Eq.trans (congrArg (fun h => X.map h x) ?_) (Functor.map_comp_apply X _ _ x)
      exact CategoryTheory.Prod.hom_ext (Category.comp_id _).symm rfl
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        ((N.obj (op (c.obj (Fin.last _)))).map_comp f.1 g.1) Δ) y

namespace bimoduleBar

variable {X : O × K ⥤ Type} {N : Oᵒᵖ ⥤ M ⥤ SSet.{0}}

/-- The action of a bimodule on both variables. -/
abbrev act (N : Oᵒᵖ ⥤ M ⥤ SSet.{0}) {o o' : O} {a a' : M} (f : o ⟶ o') (g : a ⟶ a')
    {Δ : SimplexCategoryᵒᵖ} (y : ((N.obj (op o')).obj a).obj Δ) : ((N.obj (op o)).obj a').obj Δ :=
  ((N.map f.op).app a').app Δ (((N.obj (op o')).map g).app Δ y)

section act

variable {o o' o'' : O} {a a' a'' : M} {Δ Δ' : SimplexCategoryᵒᵖ}

/-- The contravariant variable acts on the action of both. -/
theorem op_act (e : o ⟶ o') (f : o' ⟶ o'') (g : a ⟶ a') (y : ((N.obj (op o'')).obj a).obj Δ) :
    ((N.map e.op).app a').app Δ (act N f g y) = act N (e ≫ f) g y :=
  (presheafMap_comp_app (N.flip.obj a') e f rfl _).symm

/-- Identities act trivially. -/
theorem act_id {f : o ⟶ o} {g : a ⟶ a} (hf : f = 𝟙 o) (hg : g = 𝟙 a)
    (y : ((N.obj (op o)).obj a).obj Δ) : act N f g y = y := by
  subst hf hg
  exact (presheafMap_id_app (N.flip.obj a) _ rfl).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((N.obj (op o)).map_id a) Δ) y)

/-- The action of both variables on the action of the contravariant one. -/
theorem act_op (e : o ⟶ o') (f : o' ⟶ o'') (g : a ⟶ a') (y : ((N.obj (op o'')).obj a).obj Δ) :
    act N e g (((N.map f.op).app a).app Δ y) = act N (e ≫ f) g y :=
  (congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app ((N.map f.op).naturality g) Δ)
    y).symm).trans (op_act e f g y)

/-- The covariant variable acts on the action of both. -/
theorem map_app_act (f : o ⟶ o') (g : a ⟶ a') (h : a' ⟶ a'')
    (y : ((N.obj (op o')).obj a).obj Δ) :
    ((N.obj (op o)).map h).app Δ (act N f g y) = act N f (g ≫ h) y :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app ((N.map f.op).naturality h) Δ) _).symm.trans
    (congrArg _ (coherentBar.map_app_map_app (N.obj (op o')) g h y))

/-- Simplicial operators commute with the action. -/
theorem map_act (θ : Δ ⟶ Δ') (f : o ⟶ o') (g : a ⟶ a') (y : ((N.obj (op o')).obj a).obj Δ) :
    ((N.obj (op o)).obj a').map θ (act N f g y) =
      act N f g (((N.obj (op o')).obj a).map θ y) :=
  (NatTrans.naturality_apply ((N.map f.op).app a') θ _).symm.trans
    (congrArg _ (NatTrans.naturality_apply ((N.obj (op o')).map g) θ y).symm)

end act

/-- The simplex of the bar resolution cut out of a chain `σ` of `O × K` and a chain `τ` of `M` by
simplices of their bases. -/
def square {n p : ℕ} (σ : ComposableArrows (O × K) n) (τ : ComposableArrows M p)
    {Δ : SimplexCategoryᵒᵖ} (x : X.obj σ.left) (y : ((N.obj (op σ.right.1)).obj τ.left).obj Δ)
    (t : (Δ[n] : SSet.{0}).obj Δ) (u : (Δ[p] : SSet.{0}).obj Δ) :
    coherentBar.Simplex (bimoduleBar X N) (τ.right, σ.right.2) Δ where
  chain := Functor.prod' ((SSet.stdSimplex.objEquiv u).toOrderHom.monotone.functor ⋙ τ)
    ((SSet.stdSimplex.objEquiv t).toOrderHom.monotone.functor ⋙ σ ⋙ CategoryTheory.Prod.snd O K)
  val := (⟨⟨(SSet.stdSimplex.objEquiv t).toOrderHom.monotone.functor ⋙ σ ⋙
      CategoryTheory.Prod.fst O K,
    X.map (σ.map (homOfLE (Fin.zero_le ((SSet.stdSimplex.objEquiv t).toOrderHom 0)))) x⟩,
    act N (σ.map (homOfLE (Fin.le_last
      ((SSet.stdSimplex.objEquiv t).toOrderHom (Fin.last _))))).1
        (τ.map (homOfLE (Fin.zero_le ((SSet.stdSimplex.objEquiv u).toOrderHom 0)))) y⟩ :
    BarSimplex (N.flip.obj (τ.obj ((SSet.stdSimplex.objEquiv u).toOrderHom 0)))
      ((currySecond X).obj (σ.obj ((SSet.stdSimplex.objEquiv t).toOrderHom 0)).2) Δ.unop.len Δ)
  arrow := (τ.map (homOfLE (Fin.le_last ((SSet.stdSimplex.objEquiv u).toOrderHom (Fin.last _)))),
    (σ.map (homOfLE (Fin.le_last ((SSet.stdSimplex.objEquiv t).toOrderHom (Fin.last _))))).2)

/-- Simplicial operators on the simplices cut out of two chains. -/
theorem pullback_square {n p : ℕ} (σ : ComposableArrows (O × K) n) (τ : ComposableArrows M p)
    {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (x : X.obj σ.left)
    (y : ((N.obj (op σ.right.1)).obj τ.left).obj Δ)
    (t : (Δ[n] : SSet.{0}).obj Δ) (u : (Δ[p] : SSet.{0}).obj Δ) :
    (square (X := X) (N := N) σ τ x y t u).pullback θ =
      square σ τ x (((N.obj (op σ.right.1)).obj τ.left).map θ y) ((Δ[n] : SSet.{0}).map θ t)
        ((Δ[p] : SSet.{0}).map θ u) := by
  refine coherentBar.Simplex.ext' rfl ?_ ?_
  · refine (coherentBar.map_app_map_app (bimoduleBar X N) _ _ _).trans ?_
    refine barSimplex_ext (P := N.flip.obj _) ?_ ?_
    · refine (Functor.map_comp_apply X _ _ _).symm.trans
        ((Functor.map_comp_apply X _ _ x).symm.trans (congrArg (fun f => X.map f x) ?_))
      refine CategoryTheory.Prod.hom_ext ?_ ?_
      · exact (congrArg _ (Category.comp_id _)).trans
          (coherentBar.map_comp_map (σ ⋙ CategoryTheory.Prod.fst O K) _ _ _)
      · exact (congrArg _ ((Category.id_comp _).trans (Category.comp_id _))).trans
          (coherentBar.map_comp_map (σ ⋙ CategoryTheory.Prod.snd O K) _ _ _)
    · refine (congrArg _ ((congrArg _ (op_act _ _ _ y)).trans (map_act θ _ _ y))).trans
        ((map_app_act _ _ _ _).trans ?_)
      refine congrArg₂ (fun f g => act N f g _) ?_ ?_
      · exact coherentBar.map_comp_map (σ ⋙ CategoryTheory.Prod.fst O K) _ _ _
      · exact (congrArg _ (Category.comp_id _)).trans (coherentBar.map_comp_map τ _ _ _)
  · refine Eq.trans ?_ (Category.id_comp _).symm
    refine CategoryTheory.Prod.hom_ext ?_ ?_
    · exact coherentBar.map_comp_map τ _ _ _
    · exact coherentBar.map_comp_map (σ ⋙ CategoryTheory.Prod.snd O K) _ _ _

/-- Simplices cut out of a face of the first chain are cut out of that chain. -/
theorem push_square_left {k n p : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows (O × K) n)
    (τ : ComposableArrows M p) {Δ : SimplexCategoryᵒᵖ} (x : X.obj σ.left)
    (y : ((N.obj (op σ.right.1)).obj τ.left).obj Δ) (t : (Δ[k] : SSet.{0}).obj Δ)
    (u : (Δ[p] : SSet.{0}).obj Δ) :
    coherentBar.Simplex.push
        (𝟙 τ.right, (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))).2)
        (square (X := X) (N := N) ((nerve (O × K)).map θ.op σ) τ
          (X.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) x)
          (((N.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))).1.op).app
            τ.left).app Δ y) t u) =
      square σ τ x y ((SSet.stdSimplex.map θ).app Δ t) u := by
  refine coherentBar.Simplex.ext' rfl ?_ ?_
  · refine barSimplex_ext (P := N.flip.obj _) ?_ ?_
    · refine (Functor.map_comp_apply X _ _ _).symm.trans
        ((Functor.map_comp_apply X _ _ x).symm.trans (congrArg (fun f => X.map f x) ?_))
      refine CategoryTheory.Prod.hom_ext ?_ ?_
      · exact (congrArg _ (Category.comp_id _)).trans
          (coherentBar.map_comp_map (σ ⋙ CategoryTheory.Prod.fst O K) _ _ _)
      · exact (congrArg _ (Category.comp_id _)).trans
          (coherentBar.map_comp_map (σ ⋙ CategoryTheory.Prod.snd O K) _ _ _)
    · refine (map_app_act _ _ _ _).trans ?_
      refine (act_op _ _ _ y).trans (congrArg₂ (fun f g => act N f g y) ?_ (Category.comp_id _))
      exact coherentBar.map_comp_map (σ ⋙ CategoryTheory.Prod.fst O K) _ _ _
  · refine Eq.trans ?_ (Category.id_comp _).symm
    refine CategoryTheory.Prod.hom_ext ?_ ?_
    · exact Category.comp_id _
    · exact coherentBar.map_comp_map (σ ⋙ CategoryTheory.Prod.snd O K) _ _ _

/-- Simplices cut out of a face of the second chain are cut out of that chain. -/
theorem push_square_right {k n p : ℕ} (θ : ⦋k⦌ ⟶ ⦋p⦌) (σ : ComposableArrows (O × K) n)
    (τ : ComposableArrows M p) {Δ : SimplexCategoryᵒᵖ} (x : X.obj σ.left)
    (y : ((N.obj (op σ.right.1)).obj τ.left).obj Δ) (t : (Δ[n] : SSet.{0}).obj Δ)
    (u : (Δ[k] : SSet.{0}).obj Δ) :
    coherentBar.Simplex.push
        (τ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))), 𝟙 σ.right.2)
        (square (X := X) (N := N) σ ((nerve M).map θ.op τ) x
          (((N.obj (op σ.right.1)).map (τ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app Δ y)
          t u) =
      square σ τ x y t ((SSet.stdSimplex.map θ).app Δ u) := by
  refine coherentBar.Simplex.ext' rfl ?_ ?_
  · refine barSimplex_ext (P := N.flip.obj _) ?_ ?_
    · exact Functor.map_id_apply X _ _
    · refine (map_app_act _ _ _ _).trans ?_
      refine congrArg _ ((coherentBar.map_app_map_app (N.obj (op σ.right.1)) _ _ y).trans ?_)
      exact congrArg (fun f => ((N.obj (op σ.right.1)).map f).app Δ y)
        ((congrArg _ (Category.comp_id _)).trans (coherentBar.map_comp_map τ _ _ _))
  · refine Eq.trans ?_ (Category.id_comp _).symm
    refine CategoryTheory.Prod.hom_ext ?_ ?_
    · exact coherentBar.map_comp_map τ _ _ _
    · exact Category.comp_id _

/-- Every simplex is cut out of its own chains by the generic simplices. -/
theorem push_square_genericSimplex {e : M × K} {Δ : SimplexCategoryᵒᵖ}
    (a : coherentBar.Simplex (bimoduleBar X N) e Δ) :
    let s : BarSimplex (N.flip.obj a.chain.left.1) ((currySecond X).obj a.chain.left.2)
      Δ.unop.len Δ := a.val
    coherentBar.Simplex.push a.arrow (square (X := X) (N := N)
      (Functor.prod' s.1.1 (a.chain ⋙ CategoryTheory.Prod.snd M K))
      (a.chain ⋙ CategoryTheory.Prod.fst M K) s.1.2 s.2 (genericSimplex Δ) (genericSimplex Δ)) =
    a := by
  obtain ⟨c, ⟨⟨b, x⟩, y⟩, f⟩ := a
  refine coherentBar.Simplex.ext' rfl ?_ ?_
  · refine barSimplex_ext (P := N.flip.obj _) ?_ ?_
    · refine (Functor.map_comp_apply X _ _ x).symm.trans
        ((congrArg (fun f => X.map f x) ?_).trans (Functor.map_id_apply X _ x))
      exact (Category.comp_id _).trans
        ((Functor.prod' b (c ⋙ CategoryTheory.Prod.snd M K)).map_id 0)
    · refine (map_app_act _ _ _ _).trans (act_id (b.map_id _) ?_ y)
      exact (Category.comp_id _).trans ((c ⋙ CategoryTheory.Prod.fst M K).map_id 0)
  · exact congrArg (· ≫ f) (c.map_id _)

variable {G : M × K ⥤ SSet.{0}} {P : SSet.{0}}

/-- The family out of the bimodule that a transformation out of the bar resolution gives at an
element of a chain. -/
def familyAt (ψ : coherentBar (bimoduleBar X N) ⊗ (Functor.const (M × K)).obj P ⟶ G) {n : ℕ}
    (σ : ComposableArrows (O × K) n) {Δ : SimplexCategoryᵒᵖ} (x : X.obj σ.left)
    (t : (Δ[n] : SSet.{0}).obj Δ) (κ : P.obj Δ) :
    CoherentFamily (N.obj (op σ.right.1)) ((currySecond G).obj σ.right.2)
      (SSet.stdSimplex.obj Δ.unop) := fun p τ =>
  { app := fun Δ' => ↾fun z => (ψ.app (τ.right, σ.right.2)).app Δ'
      ⟨square σ τ x z.1 ((Δ[n] : SSet.{0}).map (SSet.stdSimplex.objEquiv z.2.2).op t) z.2.1,
        P.map (SSet.stdSimplex.objEquiv z.2.2).op κ⟩
    naturality := fun Δ' Δ'' θ => by
      refine ConcreteCategory.hom_ext _ _ fun ⟨y, u, v⟩ => ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply (ψ.app (τ.right, σ.right.2)) θ _)
      refine congrArg (fun z => (ψ.app (τ.right, σ.right.2)).app Δ'' z) (Prod.ext ?_ ?_)
      · refine Eq.trans ?_ (pullback_square σ τ θ x y _ u).symm
        exact congrArg (fun t => square σ τ x _ t _) (ConcreteCategory.congr_hom
          ((Δ[n] : SSet.{0}).map_comp (SSet.stdSimplex.objEquiv v).op θ) t)
      · exact ConcreteCategory.congr_hom (P.map_comp (SSet.stdSimplex.objEquiv v).op θ) κ }

theorem familyAt_isCoherent
    (ψ : coherentBar (bimoduleBar X N) ⊗ (Functor.const (M × K)).obj P ⟶ G) {n : ℕ}
    (σ : ComposableArrows (O × K) n) {Δ : SimplexCategoryᵒᵖ} (x : X.obj σ.left)
    (t : (Δ[n] : SSet.{0}).obj Δ) (κ : P.obj Δ) : (familyAt ψ σ x t κ).IsCoherent :=
  fun k m θ τ => by
  refine SSet.hom_ext fun Δ' => ConcreteCategory.hom_ext _ _ fun ⟨y, u, v⟩ => ?_
  refine Eq.trans ?_ (congrArg (fun a => (ψ.app (τ.right, σ.right.2)).app Δ'
    ⟨a, P.map (SSet.stdSimplex.objEquiv v).op κ⟩) (push_square_right θ σ τ x y _ u))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality
    (X := (((nerve M).map θ.op τ).right, σ.right.2)) (Y := (τ.right, σ.right.2))
      (τ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))), 𝟙 σ.right.2)) Δ') _).symm

/-- The family into the maps out of the bimodule that a transformation out of the bar resolution
gives. -/
def toFamily (ψ : coherentBar (bimoduleBar X N) ⊗ (Functor.const (M × K)).obj P ⟶ G) :
    CoherentFamily (X ⋙ discrete) (coherentMaps N G) P := fun n σ =>
  { app := fun Δ => ↾fun z => ⟨familyAt ψ σ z.1 z.2.1 z.2.2, familyAt_isCoherent ψ σ _ _ _⟩
    naturality := fun Δ Δ' θ => by
      refine ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => Subtype.ext ?_
      refine funext fun p => funext fun τ => SSet.hom_ext fun Δ'' =>
        ConcreteCategory.hom_ext _ _ fun ⟨y, u, v⟩ => ?_
      refine congrArg (fun z => (ψ.app (τ.right, σ.right.2)).app Δ'' z) (Prod.ext ?_ ?_)
      · exact congrArg (fun t => square σ τ x y t u) (ConcreteCategory.congr_hom
          ((Δ[n] : SSet.{0}).map_comp θ (SSet.stdSimplex.objEquiv v).op) t).symm
      · exact (ConcreteCategory.congr_hom (P.map_comp θ
          (SSet.stdSimplex.objEquiv v).op) κ).symm }

theorem toFamily_isCoherent
    (ψ : coherentBar (bimoduleBar X N) ⊗ (Functor.const (M × K)).obj P ⟶ G) :
    (toFamily ψ).IsCoherent := fun k n θ σ => by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => Subtype.ext ?_
  refine funext fun p => funext fun τ => SSet.hom_ext fun Δ' =>
    ConcreteCategory.hom_ext _ _ fun ⟨y, u, v⟩ => ?_
  refine Eq.trans ?_ (congrArg (fun a => (ψ.app (τ.right, σ.right.2)).app Δ'
    ⟨a, P.map (SSet.stdSimplex.objEquiv v).op κ⟩) ((push_square_left θ σ τ x y _ u).trans
      (congrArg (fun t => square σ τ x y t u)
        (NatTrans.naturality_apply (SSet.stdSimplex.map θ) (SSet.stdSimplex.objEquiv v).op t))))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality
    (X := (τ.right, ((nerve (O × K)).map θ.op σ).right.2)) (Y := (τ.right, σ.right.2))
      (𝟙 τ.right, (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))).2)) Δ') _).symm

section value

variable {φ : CoherentFamily (X ⋙ discrete) (coherentMaps N G) P} {n p : ℕ}
  (σ : ComposableArrows (O × K) n) (τ : ComposableArrows M p) {Δ Δ' : SimplexCategoryᵒᵖ}
  (x : X.obj σ.left) (y : ((N.obj (op σ.right.1)).obj τ.left).obj Δ)

variable (φ) in
/-- The value of a family into the maps out of the bimodule at a chain in each variable. -/
abbrev value (t : (Δ[n] : SSet.{0}).obj Δ) (u : (Δ[p] : SSet.{0}).obj Δ) (κ : P.obj Δ) :
    (G.obj (τ.right, σ.right.2)).obj Δ :=
  (((φ n σ).app Δ ⟨x, t, κ⟩).1 p τ).app Δ ⟨y, u, genericSimplex Δ⟩

/-- Simplicial operators on the generic simplices. -/
theorem map_genericSimplex (θ : Δ ⟶ Δ') :
    (SSet.stdSimplex.obj Δ.unop).map θ (genericSimplex Δ) =
      (SSet.stdSimplex.map θ.unop).app Δ' (genericSimplex Δ') :=
  (SSet.stdSimplex.map_objEquiv_symm (𝟙 Δ.unop) θ).trans
    ((congrArg _ ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
      (SSet.stdSimplex.objEquiv_symm_comp (𝟙 Δ'.unop) θ.unop))

/-- The values are natural. -/
theorem map_value (θ : Δ ⟶ Δ') (t : (Δ[n] : SSet.{0}).obj Δ) (u : (Δ[p] : SSet.{0}).obj Δ)
    (κ : P.obj Δ) :
    (G.obj (τ.right, σ.right.2)).map θ (value φ σ τ x y t u κ) =
      value φ σ τ x (((N.obj (op σ.right.1)).obj τ.left).map θ y) ((Δ[n] : SSet.{0}).map θ t)
        ((Δ[p] : SSet.{0}).map θ u) (P.map θ κ) := by
  refine (NatTrans.naturality_apply (((φ n σ).app Δ ⟨x, t, κ⟩).1 p τ) θ
    (⟨y, u, genericSimplex Δ⟩ : ((N.obj (op σ.right.1)).obj τ.left ⊗ Δ[p] ⊗
      SSet.stdSimplex.obj Δ.unop).obj Δ)).symm.trans ?_
  refine Eq.trans ?_ (congrArg (fun r => (r.1 p τ).app Δ' (⟨((N.obj (op σ.right.1)).obj
    τ.left).map θ y, (Δ[p] : SSet.{0}).map θ u, genericSimplex Δ'⟩ : ((N.obj (op σ.right.1)).obj
      τ.left ⊗ Δ[p] ⊗ SSet.stdSimplex.obj Δ'.unop).obj Δ')) (NatTrans.naturality_apply (φ n σ) θ
        (⟨x, t, κ⟩ : ((X ⋙ discrete).obj σ.left ⊗ Δ[n] ⊗ P).obj Δ))).symm
  exact congrArg (fun v => (((φ n σ).app Δ ⟨x, t, κ⟩).1 p τ).app Δ'
    ⟨((N.obj (op σ.right.1)).obj τ.left).map θ y, (Δ[p] : SSet.{0}).map θ u, v⟩)
      (map_genericSimplex θ)

/-- The values at a face of the first chain. -/
theorem value_left (hφ : φ.IsCoherent) {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (t : (Δ[k] : SSet.{0}).obj Δ)
    (u : (Δ[p] : SSet.{0}).obj Δ) (κ : P.obj Δ) :
    (G.map ((𝟙 τ.right, (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))).2) :
      (τ.right, ((nerve (O × K)).map θ.op σ).right.2) ⟶ (τ.right, σ.right.2))).app Δ
        (value φ ((nerve (O × K)).map θ.op σ) τ
          (X.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) x)
          (((N.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))).1.op).app
            τ.left).app Δ y) t u κ) =
      value φ σ τ x y ((SSet.stdSimplex.map θ).app Δ t) u κ :=
  congrArg (fun r => (r.1 p τ).app Δ (⟨y, u, genericSimplex Δ⟩ : ((N.obj (op σ.right.1)).obj
    τ.left ⊗ Δ[p] ⊗ SSet.stdSimplex.obj Δ.unop).obj Δ)) (hφ.app_apply θ σ x t κ)

/-- The values at a face of the second chain. -/
theorem value_right {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋p⦌) (t : (Δ[n] : SSet.{0}).obj Δ)
    (u : (Δ[k] : SSet.{0}).obj Δ) (κ : P.obj Δ) :
    (G.map ((τ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))), 𝟙 σ.right.2) :
      (((nerve M).map θ.op τ).right, σ.right.2) ⟶ (τ.right, σ.right.2))).app Δ
        (value φ σ ((nerve M).map θ.op τ) x
          (((N.obj (op σ.right.1)).map (τ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app Δ y)
          t u κ) =
      value φ σ τ x y t ((SSet.stdSimplex.map θ).app Δ u) κ :=
  ((φ n σ).app Δ ⟨x, t, κ⟩).2.app_apply θ τ y u (genericSimplex Δ)

end value

/-- The transformation out of the bar resolution that a family into the maps out of the bimodule
gives. -/
def toNatTrans {φ : CoherentFamily (X ⋙ discrete) (coherentMaps N G) P} (hφ : φ.IsCoherent) :
    coherentBar (bimoduleBar X N) ⊗ (Functor.const (M × K)).obj P ⟶ G where
  app e :=
    { app := fun Δ => ↾fun z =>
        let a : coherentBar.Simplex (bimoduleBar X N) e Δ := z.1
        let s : BarSimplex (N.flip.obj a.chain.left.1) ((currySecond X).obj a.chain.left.2)
          Δ.unop.len Δ := a.val
        (G.map a.arrow).app Δ (value φ
          (Functor.prod' s.1.1 (a.chain ⋙ CategoryTheory.Prod.snd M K))
          (a.chain ⋙ CategoryTheory.Prod.fst M K) s.1.2 s.2 (genericSimplex Δ) (genericSimplex Δ)
          z.2)
      naturality := fun Δ Δ' θ => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨c, ⟨⟨b, x⟩, y⟩, f⟩, κ⟩ => ?_
        let σ : ComposableArrows (O × K) Δ.unop.len :=
          Functor.prod' b (c ⋙ CategoryTheory.Prod.snd M K)
        let τ : ComposableArrows M Δ.unop.len := c ⋙ CategoryTheory.Prod.fst M K
        let y' := ((N.obj (op σ.right.1)).obj τ.left).map θ y
        refine Eq.trans ?_ (NatTrans.naturality_apply (G.map f) θ
          (value φ σ τ x y (genericSimplex Δ) (genericSimplex Δ) κ))
        refine Eq.trans ?_ (congrArg ((G.map f).app Δ') (map_value σ τ x y θ _ _ κ).symm)
        refine Eq.trans ?_ (congrArg₂ (fun t u => (G.map f).app Δ' (value φ σ τ x y' t u
          (P.map θ κ))) (map_genericSimplex θ) (map_genericSimplex θ)).symm
        refine Eq.trans ?_ (congrArg ((G.map f).app Δ') ((value_left σ τ x y' hφ θ.unop
          (genericSimplex Δ') ((SSet.stdSimplex.map θ.unop).app Δ' (genericSimplex Δ'))
            (P.map θ κ)).symm.trans (congrArg _ (value_right _ τ _ _ θ.unop _ _ _).symm))).symm
        refine Eq.trans ?_ ((congrArg _ (coherentBar.map_app_map_app G _ _ _)).trans
          (coherentBar.map_app_map_app G _ _ _)).symm
        refine congrArg₂ (fun h z => (G.map h).app Δ' z) ?_ ?_
        · exact congrArg (· ≫ f)
            (CategoryTheory.Prod.hom_ext (Category.comp_id _).symm (Category.id_comp _).symm)
        · refine congrArg₂ (fun x y => value φ ((nerve (O × K)).map θ σ) ((nerve M).map θ τ) x y
            (genericSimplex Δ') (genericSimplex Δ') (P.map θ κ)) ?_ ?_
          · exact (Functor.map_comp_apply X _ _ x).symm.trans (congrArg (fun h => X.map h x)
              (CategoryTheory.Prod.hom_ext (Category.comp_id _) (Category.id_comp _)))
          · have h := NatTrans.naturality_apply ((N.map (lastMap θ b).op).app τ.left) θ y
            exact congrArg (((N.obj (op ((pullChain θ b).obj (Fin.last _)))).map
              (firstMap θ τ)).app Δ') h.symm }
  naturality e e' g := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨a, κ⟩ => ?_
    exact (coherentBar.map_app_map_app G _ _ _).symm

/-- Every simplex is the image of the generic one. -/
theorem map_objEquiv_genericSimplex {n : ℕ} {Δ : SimplexCategoryᵒᵖ}
    (t : (Δ[n] : SSet.{0}).obj Δ) :
    (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv t)).app Δ (genericSimplex Δ) = t :=
  (SSet.stdSimplex.objEquiv_symm_comp (𝟙 Δ.unop) _).symm.trans
    ((congrArg _ (Category.id_comp _)).trans (Equiv.symm_apply_apply _ t))

/-- The transformation of a family has the values of the family. -/
theorem toNatTrans_square {φ : CoherentFamily (X ⋙ discrete) (coherentMaps N G) P}
    (hφ : φ.IsCoherent) {n p : ℕ} (σ : ComposableArrows (O × K) n) (τ : ComposableArrows M p)
    {Δ : SimplexCategoryᵒᵖ} (x : X.obj σ.left) (y : ((N.obj (op σ.right.1)).obj τ.left).obj Δ)
    (t : (Δ[n] : SSet.{0}).obj Δ) (u : (Δ[p] : SSet.{0}).obj Δ) (κ : P.obj Δ) :
    ((toNatTrans hφ).app (τ.right, σ.right.2)).app Δ ⟨square σ τ x y t u, κ⟩ =
      value φ σ τ x y t u κ := by
  refine Eq.trans ?_ (congrArg₂ (fun t u => value φ σ τ x y t u κ)
    (map_objEquiv_genericSimplex t) (map_objEquiv_genericSimplex u))
  refine Eq.trans ?_ ((value_left σ τ x y hφ (SSet.stdSimplex.objEquiv t) (genericSimplex Δ) _
    κ).symm.trans (congrArg _ (value_right _ τ _ _ (SSet.stdSimplex.objEquiv u) _ _ _).symm)).symm
  refine Eq.trans ?_ (coherentBar.map_app_map_app G _ _ _).symm
  refine congrArg₂ (fun h z => (G.map h).app Δ z)
    (CategoryTheory.Prod.hom_ext (Category.comp_id _).symm (Category.id_comp _).symm) ?_
  refine congrArg (fun y => value φ ((nerve (O × K)).map (SSet.stdSimplex.objEquiv t).op σ)
    ((nerve M).map (SSet.stdSimplex.objEquiv u).op τ) (X.map (σ.map (homOfLE (Fin.zero_le
      ((SSet.stdSimplex.objEquiv t).toOrderHom 0)))) x) y (genericSimplex Δ) (genericSimplex Δ)
        κ) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((N.map _).naturality _) Δ) y

/-- Coherent families into the maps out of the bimodule are the transformations out of the bar
resolution of the bar construction. -/
def natTransEquiv (X : O × K ⥤ Type) (N : Oᵒᵖ ⥤ M ⥤ SSet.{0}) (G : M × K ⥤ SSet.{0})
    (P : SSet.{0}) :
    (coherentBar (bimoduleBar X N) ⊗ (Functor.const (M × K)).obj P ⟶ G) ≃
      {φ : CoherentFamily (X ⋙ discrete) (coherentMaps N G) P // φ.IsCoherent} where
  toFun ψ := ⟨toFamily ψ, toFamily_isCoherent ψ⟩
  invFun φ := toNatTrans φ.2
  left_inv ψ := by
    refine NatTrans.ext (funext fun e => SSet.hom_ext fun Δ =>
      ConcreteCategory.hom_ext _ _ fun ⟨a, κ⟩ => ?_)
    let a : coherentBar.Simplex (bimoduleBar X N) e Δ := a
    let s : BarSimplex (N.flip.obj a.chain.left.1) ((currySecond X).obj a.chain.left.2)
      Δ.unop.len Δ := a.val
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality a.arrow) Δ) _).symm.trans
      (congrArg (fun z => (ψ.app e).app Δ z) (Prod.ext ?_ ?_))
    · refine Eq.trans ?_ (push_square_genericSimplex a)
      exact congrArg (fun t => coherentBar.Simplex.push a.arrow (square (X := X) (N := N)
        (Functor.prod' s.1.1 (a.chain ⋙ CategoryTheory.Prod.snd M K))
        (a.chain ⋙ CategoryTheory.Prod.fst M K) s.1.2 s.2 t (genericSimplex Δ)))
          (Functor.map_id_apply (Δ[Δ.unop.len] : SSet.{0}) Δ (genericSimplex Δ))
    · exact ConcreteCategory.congr_hom (P.map_id Δ) κ
  right_inv φ := by
    refine Subtype.ext (funext fun n => funext fun σ => SSet.hom_ext fun Δ =>
      ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => Subtype.ext ?_)
    refine funext fun p => funext fun τ => SSet.hom_ext fun Δ' =>
      ConcreteCategory.hom_ext _ _ fun ⟨y, u, v⟩ => ?_
    refine (toNatTrans_square φ.2 σ τ x y _ u _).trans ?_
    let θ : Δ ⟶ Δ' := (SSet.stdSimplex.objEquiv v).op
    refine (congrArg (fun r => (r.1 p τ).app Δ' (⟨y, u, genericSimplex Δ'⟩ :
      ((N.obj (op σ.right.1)).obj τ.left ⊗ Δ[p] ⊗ SSet.stdSimplex.obj Δ'.unop).obj Δ'))
        (NatTrans.naturality_apply (φ.1 n σ) θ
          (⟨x, t, κ⟩ : ((X ⋙ discrete).obj σ.left ⊗ Δ[n] ⊗ P).obj Δ))).trans ?_
    exact congrArg (fun v => (((φ.1 n σ).app Δ ⟨x, t, κ⟩).1 p τ).app Δ' ⟨y, u, v⟩)
      (map_objEquiv_genericSimplex v)

/-- The map of bar constructions of a map of the diagrams of sets. -/
def mapLeft {X X' : O × K ⥤ Type} (β : X' ⟶ X) (N : Oᵒᵖ ⥤ M ⥤ SSet.{0}) :
    bimoduleBar X' N ⟶ bimoduleBar X N where
  app e := diag.map (coefficientBarMap (𝟭 O) (𝟙 (N.flip.obj e.1))
    ((Functor.curry.map (Functor.whiskerLeft (CategoryTheory.Prod.swap K O) β)).app e.2))
  naturality e e' g := by
    ext Δ ⟨⟨c, x⟩, y⟩
    exact barSimplex_ext (P := N.flip.obj e'.1)
      (NatTrans.naturality_apply β ((𝟙 (c.obj 0), g.2) : (c.obj 0, e.2) ⟶ (c.obj 0, e'.2)) x) rfl

end bimoduleBar

variable (X : O × K ⥤ Type) (N : Oᵒᵖ ⥤ M ⥤ SSet.{0}) (G : M × K ⥤ SSet.{0})

/-- Coherent transformations out of the bar construction of `X` and `N` are those of `X` into the
maps out of `N`. -/
def coherentExchange :
    coherentNat (bimoduleBar X N) G ⟶ coherentNat (X ⋙ discrete) (coherentMaps N G) where
  app Δ := ↾(coherentBar.familyEquiv (bimoduleBar X N) G (SSet.stdSimplex.obj Δ.unop)).trans
    (bimoduleBar.natTransEquiv X N G (SSet.stdSimplex.obj Δ.unop))
  naturality Δ Δ' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ψ => Subtype.ext ?_
    refine funext fun n => funext fun σ => SSet.hom_ext fun Δ₁ =>
      ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => Subtype.ext ?_
    refine funext fun p => funext fun τ => SSet.hom_ext fun Δ₂ =>
      ConcreteCategory.hom_ext _ _ fun ⟨y, u, v⟩ => ?_
    let a := bimoduleBar.square (X := X) (N := N) σ τ x y
      ((Δ[n] : SSet.{0}).map (SSet.stdSimplex.objEquiv v).op t) u
    exact congrArg (fun κ => (G.map a.arrow).app Δ₂ ((ψ.1 _ a.chain).app Δ₂
      ⟨a.val, genericSimplex Δ₂, κ⟩))
        (NatTrans.naturality_apply (SSet.stdSimplex.map θ.unop) (SSet.stdSimplex.objEquiv v).op κ)

/-- The exchange is an isomorphism. -/
theorem isIso_coherentExchange : IsIso (coherentExchange X N G) := by
  have : ∀ Δ, IsIso ((coherentExchange X N G).app Δ) := fun Δ =>
    (isIso_iff_bijective _).2 (Equiv.bijective _)
  exact NatIso.isIso_of_isIso_app _

variable {X N G} in
/-- The exchange is natural in the diagram of sets. -/
theorem precomp_coherentExchange {X' : O × K ⥤ Type} (β : X' ⟶ X) :
    coherentNat.precomp (bimoduleBar.mapLeft β N) G ≫ coherentExchange X' N G =
      coherentExchange X N G ≫
        coherentNat.precomp (Functor.whiskerRight β discrete) (coherentMaps N G) := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ψ => Subtype.ext ?_
  refine funext fun n => funext fun σ => SSet.hom_ext fun Δ₁ =>
    ConcreteCategory.hom_ext _ _ fun ⟨x, t, κ⟩ => Subtype.ext ?_
  refine funext fun p => funext fun τ => SSet.hom_ext fun Δ₂ =>
    ConcreteCategory.hom_ext _ _ fun ⟨y, u, v⟩ => ?_
  let a := bimoduleBar.square (X := X) (N := N) σ τ (β.app σ.left x) y
    ((Δ[n] : SSet.{0}).map (SSet.stdSimplex.objEquiv v).op t) u
  refine congrArg (fun b => (G.map a.arrow).app Δ₂ ((ψ.1 _ a.chain).app Δ₂
    ⟨b, genericSimplex Δ₂, (SSet.stdSimplex.obj Δ.unop).map (SSet.stdSimplex.objEquiv v).op κ⟩)) ?_
  exact barSimplex_ext (P := N.flip.obj _) (NatTrans.naturality_apply β _ x) rfl

end HigherCat
