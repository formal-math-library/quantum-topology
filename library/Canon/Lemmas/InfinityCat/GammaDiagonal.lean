import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.Lemmas.InfinityCat.GammaFinPointed

/-!
# The diagonal of a `Γ`-object of simplicial spaces over pointed finite sets

A functor `F` from Segal's category `Γ` to simplicial spaces gives, level by level, a functor
from pointed finite sets to simplicial sets, the diagonals.  Its covariant mapping simplex lies
over the nerve of pointed finite sets: an `n`-simplex is a chain `a₀ → ⋯ → aₙ` with an element of
`F a₀` of bidegree `(n, n)`; a map of simplices pulls the element back in both directions and
pushes it forward along `a₀ → a_{g 0}`.

## Main definitions

* `InfinityCat.firstVertexSimplex G`: the covariant mapping simplex of a diagram `G`.
* `InfinityCat.diagonal`: the diagonal of a simplicial space indexed by one direction.
* `InfinityCat.gammaDiagonal F`: the simplicial set over `N(Fin_*)` of `F`.
* `InfinityCat.gammaDiagonal.under F m`: the pointed maps out of `⟨m⟩` times the diagonal of
  `F⟨m⟩`, mapped to it by pushing forward to the source of the chain, natural in `⟨m⟩`.
-/

universe w v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

section Covariant

variable {C : Type u} [Category.{v} C] (G : C ⥤ SSet.{max u v})

/-- A simplex of the covariant mapping simplex: a chain and a simplex at its first object. -/
def FirstVertexCell (d : SimplexCategoryᵒᵖ) : Type (max u v) :=
  Σ c : ComposableArrows C d.unop.len, (G.obj (c.obj 0)).obj d

variable {G} in
/-- Faces and degeneracies: the chain is reindexed and the simplex restricted and pushed forward
to the new first object. -/
def FirstVertexCell.map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : FirstVertexCell G d) : FirstVertexCell G d' :=
  ⟨(nerve C).map θ x.1,
    (G.map (x.1.map (homOfLE (Fin.zero_le _)))).app d' ((G.obj (x.1.obj 0)).map θ x.2)⟩

theorem FirstVertexCell.map_id {d : SimplexCategoryᵒᵖ} (x : FirstVertexCell G d) :
    x.map (𝟙 d) = x := by
  obtain ⟨c, σ⟩ := x
  refine Sigma.ext rfl (heq_of_eq ?_)
  show (G.map (c.map (homOfLE _))).app d ((G.obj _).map (𝟙 d) σ) = σ
  rw [show c.map (homOfLE _) = 𝟙 _ from c.map_id _]
  simp

/-- Pushing forward along a composite, around a restriction. -/
theorem push_map_push {a b e : C} (p : a ⟶ b) (q : b ⟶ e) (r : a ⟶ e) (hr : p ≫ q = r)
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (z : (G.obj a).obj d) :
    (G.map q).app d' ((G.obj b).map θ ((G.map p).app d z)) =
      (G.map r).app d' ((G.obj a).map θ z) := by
  subst hr
  rw [← NatTrans.naturality_apply, G.map_comp]
  rfl

theorem FirstVertexCell.map_comp {d d' d'' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (θ' : d' ⟶ d'')
    (x : FirstVertexCell G d) : x.map (θ ≫ θ') = (x.map θ).map θ' := by
  obtain ⟨c, σ⟩ := x
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine (congrArg ((G.map _).app d'')
    (ConcreteCategory.congr_hom ((G.obj _).map_comp θ θ') σ)).trans (push_map_push G _ _ _ ?_ θ'
      ((G.obj (c.obj 0)).map θ σ)).symm
  exact (c.map_comp (homOfLE (Fin.zero_le _)) (homOfLE _)).symm.trans
    (congrArg c.map (Subsingleton.elim _ _))

/-- The covariant mapping simplex of a diagram `G` of simplicial sets on `C`: an `n`-simplex is a
chain in `C` and an `n`-simplex of the value of `G` at its first object. -/
def firstVertexSimplex : SSet.{max u v} where
  obj := FirstVertexCell G
  map θ := ↾FirstVertexCell.map θ
  map_id _ := by ext x; exact FirstVertexCell.map_id G x
  map_comp θ θ' := by ext x; exact FirstVertexCell.map_comp G θ θ' x

/-- The chain of a simplex. -/
def firstVertexSimplex.base : firstVertexSimplex G ⟶ nerve C where
  app _ := ↾fun x => x.1
  naturality _ _ _ := rfl

end Covariant

/-- The morphism of multi-indices of length one given by a morphism at its only place. -/
def indexHom {n : SimplexCategory} {K : Fin 1 → SimplexCategory} (α : n ⟶ K 0) :
    (fun _ => n) ⟶ K :=
  fun i => Fin.cases (motive := fun i => n ⟶ K i) α (fun j => j.elim0) i

theorem indexHom_comp {n n' : SimplexCategory} {K : Fin 1 → SimplexCategory} (θ : n' ⟶ n)
    (α : n ⟶ K 0) : indexHom (θ ≫ α) = (fun _ => θ) ≫ indexHom α :=
  funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => exact j.elim0

theorem indexHom_comp_right {n : SimplexCategory} {K K' : Fin 1 → SimplexCategory}
    (α : n ⟶ K 0) (γ : K ⟶ K') : indexHom (α ≫ γ 0) = indexHom α ≫ γ :=
  funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => exact j.elim0

/-- The diagonal of a simplicial space indexed by one direction. -/
def diagonal : HigherCat.NUpleSimplicialSpace.{w} 1 ⥤ SSet.{w} :=
  (Functor.whiskeringLeft _ _ _).obj (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op ⋙
    Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

section Gamma

variable (F : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{w} 1)

/-- The diagonals of the values of `F`, on pointed finite sets. -/
def gammaDiagonalDiagram : FinPtd.{w} ⥤ SSet.{w} :=
  FinPtd.toGamma ⋙ F ⋙ diagonal

/-- The simplicial set over `N(Fin_*)` of a `Γ`-object in simplicial spaces: an `n`-simplex is a
chain of pointed finite sets and an element of bidegree `(n, n)` at its first set. -/
def gammaDiagonal : SSet.{w} :=
  firstVertexSimplex (gammaDiagonalDiagram F)

/-- The chain of a simplex. -/
def gammaDiagonal.base : gammaDiagonal F ⟶ NFin.{w} :=
  firstVertexSimplex.base (gammaDiagonalDiagram F)

/-- A chain of pointed maps out of `⟨m⟩` and an element of `F⟨m⟩` give a simplex: the chain of
the targets and the element pushed forward to the first of them. -/
def gammaDiagonal.under (m : HigherCat.SegalGamma) :
    gammaUnder.{w}.obj (op m) ⊗ (F ⋙ diagonal).obj m ⟶ gammaDiagonal F where
  app d := ↾fun x => ⟨(gammaUnderForget m).app d x.1,
    ((gammaDiagonalDiagram F).map (x.1.obj 0).hom).app d x.2⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨c, z⟩ => ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (push_map_push (gammaDiagonalDiagram F) (c.obj 0).hom
      ((c.map (homOfLE (Fin.zero_le _))).right) _ (Under.w _) θ z).symm

/-- The simplices that pointed maps out of `⟨m⟩` give lie over their targets. -/
theorem gammaDiagonal.under_base (m : HigherCat.SegalGamma) :
    gammaDiagonal.under F m ≫ gammaDiagonal.base F = fst _ _ ≫ gammaUnderForget m :=
  rfl

/-- The simplices that pointed maps give are natural in the source. -/
theorem gammaDiagonal.under_natural {m m' : HigherCat.SegalGamma} (f : m ⟶ m') :
    gammaUnder.{w}.map f.op ▷ _ ≫ gammaDiagonal.under F m =
      gammaUnder.{w}.obj (op m') ◁ (F ⋙ diagonal).map f ≫ gammaDiagonal.under F m' := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨c, z⟩ => ?_)
  refine Sigma.ext rfl (heq_of_eq ?_)
  have h : FinPtd.toGamma.map (FinPtd.ofGamma.map f ≫ (c.obj 0).hom) =
      f ≫ FinPtd.toGamma.map (c.obj 0).hom :=
    (FinPtd.toGamma.map_comp _ _).trans (congrArg (· ≫ FinPtd.toGamma.map (c.obj 0).hom)
      (eq_of_heq (Functor.hcongr_hom FinPtd.ofGamma_comp_toGamma.{w} f)))
  exact (congrArg (fun g => ((F ⋙ diagonal).map g).app d z) h).trans
    (congrArg (fun g : (F ⋙ diagonal).obj m ⟶ _ => g.app d z) ((F ⋙ diagonal).map_comp f _))

end Gamma

end InfinityCat
