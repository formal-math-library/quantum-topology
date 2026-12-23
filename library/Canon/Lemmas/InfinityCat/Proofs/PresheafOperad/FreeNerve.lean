import Canon.Lemmas.InfinityCat.CoherentUniverse
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.FreeFamily
import Canon.Lemmas.InfinityCat.PrLTensor.Members

/-!
# The homotopy from families of infinity-categories to presentable ones

In the coherent nerve of the families on both sides, free morphisms from left to right are
coCartesian.  So the inclusion of the left side moves along them to the right side.

## Main definition and results

* `InfinityCat.FreeFamily.Total L o`: the coherent nerve.
* `InfinityCat.FreeFamily.isCoCartesianEdge_of_isFreeHom`
* `InfinityCat.FreeFamily.exists_free_homotopy`
-/

universe w u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat.FreeFamily

open PresentableFamily (named subcategoryOf)
open CoherentNerve.FunctorAcross (full)

variable {A J : Type u} (L : A → CatFamily.{u}) (o : J → PresentableObj.{w, u})

/-- The coherent nerve of the families on both sides. -/
abbrev Total : SSet.{u} := SimplicialNerve (subcategory L (named o)).Obj

/-- The projection to pointed finite sets and sides. -/
def proj : Total L o ⟶ nerve (FinPtd.{u} × Fin 2) where
  app d := ↾fun S => CoherentNerve.toNerveApp (isConstantOnEdges_base L (named o)) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality (isConstantOnEdges_base L (named o)) g.unop S

instance : Quasicategory (Total L o) :=
  inferInstance

instance : InnerFibration (proj L o) :=
  innerFibration_of_quasicategory_nerve _

variable {L o}

/-- **Free morphisms from left to right are coCartesian.** -/
theorem isCoCartesianEdge_of_isFreeHom {a : A} {y : Σ n : ℕ, Fin n → J}
    {e : onLeft L (named o) a ⟶ onRight L (named o) y}
    (he : PresentableFamily.IsFreeHom.{w} (Y := named o y) e.1) :
    IsCoCartesianEdge (proj L o) (CoherentNerve.nerveEdge e).edge :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian (base L (named o))
    (isConstantOnEdges_base L (named o)) (proj L o) (fun _ _ => rfl) e
    (isHomotopyCoCartesian_of_isFreeHom he)

variable (L o)

/-- The inclusion of the right side. -/
def right : EnrichedFunctor SSet.{u} (subcategoryOf o).Obj (subcategory L (named o)).Obj where
  obj := .inr
  map X Y := 𝟙 (PresentableFamily.subcategory.hom (named o X) (named o Y) : SSet.{u})
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The inclusion of the left side. -/
def left : EnrichedFunctor SSet.{u} (full L).Obj (subcategory L (named o)).Obj where
  obj := .inl
  map x y := 𝟙 ((⊤ : (sHom (L x) (L y)).Subcomplex) : SSet.{u})
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The inclusion of the simplices on the left. -/
def ofLeft : SimplicialNerve (full L).Obj ⟶ Total L o :=
  CoherentNerve.mapOfEnriched (left L o)

/-- The inclusion of the simplices on the right. -/
def ofRight : PrLTensorOf o ⟶ Total L o :=
  CoherentNerve.mapOfEnriched (right L o)

variable {L o}

/-- The side of a vertex of a simplex, by its projection. -/
theorem side_eq {d : SimplexCategoryᵒᵖ} (S : (Total L o).obj d) (i : Fin (d.unop.len + 1)) :
    sideOf ((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (subcategory L (named o)).Obj from S).obj ⟨⟨i⟩⟩) =
        (((proj L o).app d S : ComposableArrows (FinPtd.{u} × Fin 2) d.unop.len).obj i).2 :=
  rfl

/-- A simplex all of whose vertices are on the right comes from the right side. -/
theorem exists_comp_right {d : SimplexCategoryᵒᵖ} (S : (Total L o).obj d)
    (h : ∀ i : Fin (d.unop.len + 1),
      (((proj L o).app d S : ComposableArrows (FinPtd.{u} × Fin 2) d.unop.len).obj i).2 = 1) :
    ∃ T : (PrLTensorOf o).obj d, (ofRight L o).app d T = S := by
  have key (z : A ⊕ Σ n : ℕ, Fin n → J) (hz : sideOf z = 1) : ∃ y, z = .inr y := by
    rcases z with z | z
    · exact absurd (show (0 : Fin 2) = 1 from hz) (by decide)
    · exact ⟨z, rfl⟩
  choose y hy using fun i : ULift.{u} (Fin (d.unop.len + 1)) =>
    key _ ((side_eq S i.down).trans (h i.down))
  exact CoherentNerve.exists_comp_eq (G := right L o) (fun _ _ _ => Function.injective_id) S y hy
    fun _ _ _ _ => ⟨_, rfl⟩

/-- The map from simplices on the right to all simplices is injective. -/
theorem right_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((ofRight L o).app d) :=
  CoherentNerve.comp_injective (G := right L o)
    (fun _ _ => Sum.inr.inj) fun _ _ _ => Function.injective_id

/-- A map whose values are on the right factors through the right side. -/
theorem exists_factor_right {B : SSet.{u}} (G : B ⟶ Total L o)
    (h : ∀ (d : SimplexCategoryᵒᵖ) (b : B.obj d) (i : Fin (d.unop.len + 1)),
      (((proj L o).app d (G.app d b) :
        ComposableArrows (FinPtd.{u} × Fin 2) d.unop.len).obj i).2 = 1) :
    ∃ P : B ⟶ PrLTensorOf o, P ≫ ofRight L o = G := by
  choose P hP using fun d b => exists_comp_right (G.app d b) (h d b)
  refine ⟨{ app := fun d => ↾P d, naturality := fun d d' g => ?_ }, ?_⟩
  · ext b
    refine right_injective (L := L) d' ((hP d' (B.map g b)).trans ?_)
    refine (NatTrans.naturality_apply G g b).trans ?_
    refine (congrArg ((Total L o).map g) (hP d b)).symm.trans ?_
    exact (NatTrans.naturality_apply (ofRight L o) g (P d b)).symm
  · ext d b
    exact hP d b

/-- The homotopy of the base from one side to the other. -/
def sides {B : SSet.{v}} (t : B ⟶ nerve FinPtd.{v}) :
    B ⊗ Δ[1] ⟶ nerve (FinPtd.{v} × Fin 2) where
  app d := ↾fun z => Functor.prod' (t.app d z.1) (stdSimplex.asOrderHom z.2).monotone.functor
  naturality d d' g := by
    ext z
    exact congrArg (fun f : ComposableArrows FinPtd.{v} d'.unop.len => Functor.prod' f
      (stdSimplex.asOrderHom ((Δ[1] : SSet.{v}).map g z.2)).monotone.functor)
        (NatTrans.naturality_apply t g z.1)

variable (L o) in
/-- The projection of the left side to pointed finite sets. -/
def leftProj : SimplicialNerve (full L).Obj ⟶ nerve FinPtd.{u} :=
  ofLeft L o ≫ proj L o ≫ nerveMap (CategoryTheory.Prod.fst FinPtd.{u} (Fin 2))

/-- The left side lies at the start of the homotopy of the base. -/
theorem left_comp_proj : ofLeft L o ≫ proj L o = ι₀ ≫ sides (leftProj L o) := by
  ext d S
  let F : ComposableArrows (FinPtd.{u} × Fin 2) d.unop.len :=
    (ofLeft L o ≫ proj L o).app d S
  exact congrArg (Functor.prod' (F ⋙ CategoryTheory.Prod.fst _ _)) (CategoryTheory.Functor.ext
    (F := F ⋙ CategoryTheory.Prod.snd _ _) (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)

/-- The edge of the base at a vertex of the left side. -/
theorem component_sides {B : SSet.{v}} (t : B ⟶ nerve FinPtd.{v}) (b : B _⦋0⦌) (n : FinPtd.{v})
    (hn : t.app _ b = nerveEquiv.symm n) :
    SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ sides t) =
      ComposableArrows.mk₁ (X₀ := (n, (0 : Fin 2))) (X₁ := (n, 1))
        (𝟙 n, homOfLE (Fin.zero_le 1)) := by
  have h : t.app _ (B.σ 0 b) = (nerve FinPtd.{v}).σ 0 (nerveEquiv.symm n) := by
    rw [← hn]
    exact SSet.σ_naturality_apply t 0 b
  refine (component_eq_app_σ (sides t) b).trans ((congrArg (fun f : ComposableArrows FinPtd.{v} 1 =>
    Functor.prod' f (stdSimplex.asOrderHom
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v})))).monotone.functor) h).trans ?_)
  exact ComposableArrows.ext₁ rfl rfl (Prod.ext
    (congrArg Prod.fst ((Category.id_comp _).trans (Category.comp_id _))).symm
    (Subsingleton.elim _ _))

variable (P : A → Σ n : ℕ, Fin n → J) (e : ∀ x, onLeft L (named o) x ⟶ onRight L (named o) (P x))

/-- **The inclusion of the left side moves along free morphisms to the right side.** -/
theorem exists_free_homotopy
    (he : ∀ x, PresentableFamily.IsFreeHom.{w} (Y := named o (P x)) (e x).1)
    (hb : ∀ x, ComposableArrows.mk₁ ((base L (named o)).map (e x)) =
      ComposableArrows.mk₁ (X₀ := (FinPtd.of.{u} (L x).card, (0 : Fin 2)))
        (X₁ := (FinPtd.of.{u} (L x).card, 1)) (𝟙 _, homOfLE (Fin.zero_le 1))) :
    ∃ G : SimplicialNerve (full L).Obj ⊗ Δ[1] ⟶ Total L o,
      ι₀ ≫ G = ofLeft L o ∧ G ≫ proj L o = sides (leftProj L o) ∧
        ∀ x : A, SSet.yonedaEquiv (lift (SSet.const
          (CoherentNerve.vertexOf (C := (full L).Obj) x)) (𝟙 Δ[1]) ≫ G) =
            (CoherentNerve.nerveEdge (e x)).edge := by
  let x (b : (SimplicialNerve (full L).Obj) _⦋0⦌) : A := b.obj ⟨⟨0⟩⟩
  obtain ⟨G, h₀, hp, hG⟩ := exists_homotopy_lifting_edges (ofLeft L o)
    (sides (leftProj L o)) left_comp_proj
    (fun b => (CoherentNerve.nerveEdge (e (x b))).edge)
    (fun b => (CoherentNerve.nerveEdge (e (x b))).src_eq.trans (CoherentNerve.eq_vertexOf_obj
      ((ofLeft L o).app _ b)).symm)
    (fun b => (CoherentNerve.toNerveApp_ofNerve_mk₁ (isConstantOnEdges_base L (named o))
      (e (x b))).trans ((hb (x b)).trans (component_sides (leftProj L o) b
        (FinPtd.of (L (x b)).card) (ComposableArrows.ext₀ rfl)).symm))
    fun b => isCoCartesianEdge_of_isFreeHom (he (x b))
  exact ⟨G, h₀, hp, fun x => hG _⟩

end InfinityCat.FreeFamily
