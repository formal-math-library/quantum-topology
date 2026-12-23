import Canon.Lemmas.InfinityCat.AbelianCones.ConeComplex
import Canon.Lemmas.InfinityCat.JoinChains

/-!
# The cone of the value at an initial object

A coherent diagram of simplicial abelian groups on a category with an initial object adjoined
sends a simplex of its value at that object to a cone on the rest of the diagram: the apex of a
chain is put at the initial object and the chains of paths from the apex act.  This is natural in
the simplex and in the diagram, so a complex of diagrams gives a chain map from the values at
the initial object to the cones.

## Main definitions

* `CoherentNerve.apexChain σ`: a chain preceded by the initial object;
* `CoherentNerve.AbDiagram.apexCone D`: the maps to the cones;
* `CoherentNerve.AbComplex.comap` and `CoherentNerve.AbComplex.apexConeMap`: the chain map.
-/

universe v

open CategoryTheory SSet Simplicial Opposite DerivedGeometry InfinityCat.ConeCylinder

namespace CoherentNerve

variable {P Q : Type v} [Category.{v} P] [Category.{v} Q]

/-- A chain preceded by the initial object. -/
def apexChain {n : ℕ} (σ : ComposableArrows P n) :
    ComposableArrows (WithInitial P) (n + 1) :=
  conePointFunctor n ⋙ WithInitial.map σ

/-- The chain without the apex. -/
theorem whiskerLeft_apexChain {n : ℕ} (σ : ComposableArrows P n) :
    (apexChain σ).whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ 0)).toFunctor =
      σ ⋙ WithInitial.incl := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  obtain ⟨⟨hab⟩⟩ := f
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The map on the vertices of cones given by a map of simplices. -/
def coneSimplexMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom
    ⟨fun x => (coneMap.{0} f ⟨x⟩).down, fun _ _ h => (coneMap.{0} f).monotone h⟩

/-- Preceding by the initial object is natural. -/
theorem apexChain_whiskerLeft {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : ComposableArrows P n) :
    (apexChain σ).whiskerLeft (SimplexCategory.toCat.map (coneSimplexMap f)).toFunctor =
      apexChain (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) := by
  refine CategoryTheory.Functor.ext (fun x => Fin.cases rfl (fun _ => rfl) x) fun a b g => ?_
  induction a using Fin.cases with
  | zero => exact WithInitial.starInitial.hom_ext _ _
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd (le_antisymm (leOfHom g) (Fin.zero_le _)) (Fin.succ_ne_zero a)
    | succ b =>
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

namespace AbDiagram

variable (D : AbDiagram (WithInitial P))

/-- Actions along equal chains agree. -/
theorem act_heq {E : AbDiagram Q} {n : ℕ} {σ σ' : ComposableArrows Q n} (e : σ = σ')
    (i j : Level.{v} n) (d : SimplexCategoryᵒᵖ) (s : (Chains i j).obj d)
    {x : (E.obj (σ.obj i.down)).obj d} {x' : (E.obj (σ'.obj i.down)).obj d} (hx : HEq x x') :
    HEq (E.act σ i j d s x) (E.act σ' i j d s x') := by
  subst e
  obtain rfl := eq_of_heq hx
  rfl

/-- The cone of a simplex of the value at the initial object. -/
noncomputable def apexConeApp (d₀ : SimplexCategoryᵒᵖ) :
    (D.obj .star).obj d₀ →+
      (D.comap WithInitial.incl).cones (⊤ : (nerve P).Subcomplex)
        (stdSimplex.obj d₀.unop : SSet.{v}) where
  toFun x :=
    ⟨fun n σ j d b s => D.act (apexChain σ.1) (apex n) (aboveApex n j) d s
        ((D.obj .star).map (stdSimplex.objEquiv b).op x),
      fun n σ j d d' θ b s => by
        refine Eq.trans ?_ (D.act_map (apexChain σ.1) (apex n) (aboveApex n j) θ s
          ((D.obj .star).map (stdSimplex.objEquiv b).op x))
        refine congrArg (D.act (apexChain σ.1) (apex n) (aboveApex n j) d'
          ((Chains _ _).map θ s)) ?_
        have e : (stdSimplex.objEquiv.{v} ((stdSimplex.obj d₀.unop : SSet.{v}).map θ b)).op =
            (stdSimplex.objEquiv b).op ≫ θ := rfl
        exact (congrArg (fun g => (D.obj .star).map g x) e).trans
          (ConcreteCategory.congr_hom ((D.obj .star).map_comp _ θ) x),
      fun m n f σ j d b s => by
        exact (DFunLike.congr_fun (D.act_comap (coneSimplexMap f) (apexChain σ.1) (apex m)
          (aboveApex m j) d s) _).trans
            (eq_of_heq (act_heq (apexChain_whiskerLeft f σ.1) _ _ d s HEq.rfl)),
      fun n σ i j d b s t => by
        refine (DFunLike.congr_fun (D.act_comp (apexChain σ.1) (apex n) (aboveApex n i)
          (aboveApex n j) d s (Chains.push (aboveApex n) t)) _).trans ?_
        exact (DFunLike.congr_fun (D.act_comap (SimplexCategory.δ 0) (apexChain σ.1) i j d t)
          _).trans (eq_of_heq (act_heq (whiskerLeft_apexChain σ.1) i j d t HEq.rfl))⟩
  map_zero' := Subtype.ext (funext fun n => funext fun σ => funext fun j => funext fun d =>
    funext fun b => funext fun s =>
      (congrArg (D.act (apexChain σ.1) (apex n) (aboveApex n j) d s) (map_zero _)).trans
        (map_zero _))
  map_add' x y := Subtype.ext (funext fun n => funext fun σ => funext fun j => funext fun d =>
    funext fun b => funext fun s =>
      (congrArg (D.act (apexChain σ.1) (apex n) (aboveApex n j) d s) (map_add _ x y)).trans
        (map_add _ _ _))

/-- The value at the initial object maps to the cones on the rest of the diagram. -/
noncomputable def apexCone :
    D.obj .star ⟶ (D.comap WithInitial.incl).coneObj (⊤ : (nerve P).Subcomplex) where
  app d₀ := AddCommGrpCat.ofHom (D.apexConeApp d₀)
  naturality d₀ d₁ θ := by
    ext x
    refine Subtype.ext ?_
    funext n σ j d b s
    refine congrArg (D.act (apexChain σ.1) (apex n) (aboveApex n j) d s) ?_
    exact (ConcreteCategory.congr_hom ((D.obj .star).map_comp θ _) x).symm

/-- The maps to the cones are natural in the diagram. -/
theorem apexCone_naturality {D' : AbDiagram (WithInitial P)} (f : Hom D D') :
    D.apexCone ≫ coneObj.map (f.comap WithInitial.incl) = f.app .star ≫ D'.apexCone := by
  ext d₀ x
  refine Subtype.ext ?_
  funext n σ j d b s
  refine (f.act_app (apexChain σ.1) (apex n) (aboveApex n j) d s _).trans ?_
  exact congrArg (D'.act (apexChain σ.1) (apex n) (aboveApex n j) d s)
    (NatTrans.naturality_apply (f.app .star) (stdSimplex.objEquiv b).op x)

end AbDiagram

namespace AbComplex

/-- A complex pulled back along a functor. -/
noncomputable def comap (V : AbComplex P) (u : Q ⥤ P) : AbComplex Q where
  obj e := (V.obj e).comap u
  d e e' := (V.d e e').comap u
  shape e e' h q := V.shape e e' h (u.obj q)
  d_comp_d e e' e'' q := V.d_comp_d e e' e'' (u.obj q)

/-- The chain map from the values at the initial object to the cones. -/
noncomputable def apexConeMap (V : AbComplex (WithInitial P)) :
    V.valueComplex .star ⟶ (V.comap WithInitial.incl).coneComplex (⊤ : (nerve P).Subcomplex) where
  f e := (V.obj e).apexCone
  comm' e e' _ := (V.obj e).apexCone_naturality (V.d e e')

end AbComplex

end CoherentNerve
