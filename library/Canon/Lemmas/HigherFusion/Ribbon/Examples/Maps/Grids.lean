import Canon.Lemmas.HigherCat.BicharacterDelooping
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Splitting

/-!
# The double delooping of a double loop space

For a pointed space `(X, o)` the value at a pair of simplices is the fundamental groupoid of the
maps of their product that are `o` over the vertices of either factor: for two intervals this is
the fundamental groupoid of the double loop space.  With a constant third direction this is a
triple Segal space, connected in the first two directions: the double delooping of the braided
monoidal groupoid of double loops.

## Main definitions and results

* `HigherFusion.MapsExample.gridGroupoids X o`: the groupoids.
* `HigherFusion.MapsExample.delooping X o`: the triple simplicial space.
* `HigherFusion.MapsExample.isKMonoidal_delooping`: it is a 2-monoidal category.
-/

open CategoryTheory Simplicial Opposite Set HigherCat
open scoped FundamentalGroupoid ContinuousMap

noncomputable section

namespace HigherFusion.MapsExample

variable {X : Type} [TopologicalSpace X] (o : X)

variable (X) in
/-- The maps of a grid of simplices. -/
abbrev GridMaps (a b : SimplexCategory) : Type :=
  PointedMaps (X := X) o (overVertices a.len (vertices b.len))

variable {o}

/-- The map of products of simplices under a pair of operators. -/
def gridSpan {a b a' b' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b) :
    C(Simplex a'.len × Simplex b'.len, Simplex a.len × Simplex b.len) :=
  ContinuousMap.prodMap ⟨stdSimplex.map f.toOrderHom, stdSimplex.continuous_map _⟩
    ⟨stdSimplex.map g.toOrderHom, stdSimplex.continuous_map _⟩

variable (o) in
/-- Restriction along a pair of operators. -/
def restrictGrid {a b a' b' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b) :
    C(GridMaps X o a b, GridMaps X o a' b') :=
  PointedMaps.pre (gridSpan f g)
    fun _ hp => hp.imp (fun h => mapsTo_vertices _ h) fun h => mapsTo_vertices _ h

/-- Restriction along identities does nothing. -/
theorem restrictGrid_id (a b : SimplexCategory) :
    restrictGrid (X := X) o (𝟙 a) (𝟙 b) = ContinuousMap.id (GridMaps X o a b) := by
  refine ContinuousMap.ext fun w => PointedMaps.ext fun p => ?_
  exact congrArg w.eval (Prod.ext (stdSimplex.map_id_apply _) (stdSimplex.map_id_apply _))

/-- Restriction along composites. -/
theorem restrictGrid_comp {a b a' b' a'' b'' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b)
    (f' : a'' ⟶ a') (g' : b'' ⟶ b') :
    restrictGrid (X := X) o (f' ≫ f) (g' ≫ g) =
      (restrictGrid o f' g').comp (restrictGrid o f g) := by
  refine ContinuousMap.ext fun w => PointedMaps.ext fun p => ?_
  change w.eval (gridSpan (f' ≫ f) (g' ≫ g) p) = w.eval (gridSpan f g (gridSpan f' g' p))
  refine congrArg w.eval (Prod.ext ?_ ?_)
  · exact (stdSimplex.map_comp_apply (f'.toOrderHom : Fin (a''.len + 1) → Fin (a'.len + 1))
      (f.toOrderHom : Fin (a'.len + 1) → Fin (a.len + 1)) p.1).symm
  · exact (stdSimplex.map_comp_apply (g'.toOrderHom : Fin (b''.len + 1) → Fin (b'.len + 1))
      (g.toOrderHom : Fin (b'.len + 1) → Fin (b.len + 1)) p.2).symm

variable (X o) in
/-- The fundamental groupoids of the maps of grids. -/
def gridGroupoids : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0} where
  obj m := Cat.of (FundamentalGroupoid (GridMaps X o (m.unop 0) (m.unop 1)))
  map θ := (FundamentalGroupoid.map (restrictGrid o (θ.unop 0) (θ.unop 1))).toCatHom
  map_id _ := Cat.Hom.ext ((congrArg FundamentalGroupoid.map (restrictGrid_id _ _)).trans
    FundamentalGroupoid.map_id)
  map_comp θ θ' := Cat.Hom.ext ((congrArg FundamentalGroupoid.map
    (restrictGrid_comp (θ.unop 0) (θ.unop 1) (θ'.unop 0) (θ'.unop 1))).trans
      (FundamentalGroupoid.map_comp _ _))

variable (X o) in
/-- The double delooping of the groupoid of double loops. -/
def delooping : NUpleSimplicialSpace.{0} (2 + 1) :=
  NUpleSimplicialSpace.extension (gridGroupoids X o ⋙ nerveFunctor)

/-- The nerves of the groupoids are Kan complexes. -/
theorem kanComplex_gridGroupoids (m : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((gridGroupoids X o ⋙ nerveFunctor).obj m) :=
  kanComplex_nerve_of_groupoid (FundamentalGroupoid (GridMaps X o (m.unop 0) (m.unop 1)))

/-- A grid with no step in some direction has only the constant map. -/
theorem subsingleton_gridMaps {a b : SimplexCategory} (h : a.len = 0 ∨ b.len = 0) :
    Subsingleton (GridMaps X o a b) := by
  have hv : ∀ {n : ℕ}, n = 0 → ∀ p : Simplex n, p ∈ vertices n := by
    rintro _ rfl p
    have : Subsingleton (Fin (0 + 1)) := ⟨fun i j => Fin.ext (by omega)⟩
    exact ⟨0, Subsingleton.elim _ _⟩
  have hp : ∀ p : Simplex a.len × Simplex b.len, p ∈ overVertices a.len (vertices b.len) :=
    fun p => h.imp (fun e => hv e p.1) fun e => hv e p.2
  exact ⟨fun g g' => PointedMaps.ext fun p =>
    (g.eval_of_mem (hp p)).trans (g'.eval_of_mem (hp p)).symm⟩

/-- The fundamental groupoid of a one-point space has a point as nerve. -/
theorem isIso_toUnit_point (S : Type) [TopologicalSpace S] [Subsingleton S] [Nonempty S] :
    IsIso (CartesianMonoidalCategory.toUnit (nerve (FundamentalGroupoid S))) :=
  have : Nonempty (FundamentalGroupoid S) := ⟨⟨Classical.arbitrary S⟩⟩
  isIso_toUnit_nerve _
    (fun _ _ => ((FundamentalGroupoid.subsingleton_iff S).2 inferInstance).elim _ _) fun x y =>
      ⟨fun p q => Quotient.inductionOn₂ p q fun _ _ =>
        congrArg Quotient.mk'' (Path.ext (Subsingleton.elim _ _))⟩

/-- Exchanging the factors of the simplices. -/
def exchange (a b : SimplexCategory) : C(GridMaps X o a b, GridMaps X o b a) :=
  PointedMaps.pre ⟨Prod.swap, continuous_swap⟩ fun _ h => h.symm

/-- Exchanging twice does nothing, so exchanging is an equivalence of fundamental groupoids. -/
theorem isEquivalence_exchange (a b : SimplexCategory) :
    (FundamentalGroupoid.map (exchange (X := X) (o := o) a b)).IsEquivalence :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    ({ toFun := exchange a b
       invFun := exchange b a
       left_inv := ⟨ContinuousMap.Homotopy.refl _⟩
       right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ } :
      GridMaps X o a b ≃ₕ GridMaps X o b a)).isEquivalence_functor

/-- The two restrictions to the parts of `m + l` steps. -/
theorem subinterval_coe (m l : ℕ) :
    ((SimplexCategory.subinterval (n := m + l) 0 m (by omega)).toOrderHom :
        Fin (m + 1) → Fin (m + l + 1)) = lowFace m l ∧
      ((SimplexCategory.subinterval (n := m + l) m l le_rfl).toOrderHom :
        Fin (l + 1) → Fin (m + l + 1)) = highFace m l := by
  constructor <;> refine funext fun i => Fin.ext ?_ <;>
    simp [SimplexCategory.subinterval, lowFace, highFace, SimplexCategory.Hom.toOrderHom_mk]
  exact Nat.add_comm _ _

/-- The groupoids form a double Segal space. -/
theorem isNUpleSegal_gridGroupoids : IsNUpleSegal (gridGroupoids X o ⋙ nerveFunctor) := by
  intro i x
  have h0 : IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      (nerve (((sliceFunctor i x).op ⋙ gridGroupoids X o).obj (op ⦋0⦌) : Cat))) := by
    have : Subsingleton (GridMaps X o ((sliceFunctor i x).obj ⦋0⦌ 0)
        ((sliceFunctor i x).obj ⦋0⦌ 1)) := subsingleton_gridMaps (by
      fin_cases i
      exacts [Or.inl rfl, Or.inr rfl])
    have : Nonempty (GridMaps X o ((sliceFunctor i x).obj ⦋0⦌ 0)
        ((sliceFunctor i x).obj ⦋0⦌ 1)) := ⟨PointedMaps.base o _⟩
    exact @isWeakEquivalence_of_isIso _ _ _ (isIso_toUnit_point
      (GridMaps X o ((sliceFunctor i x).obj ⦋0⦌ 0) ((sliceFunctor i x).obj ⦋0⦌ 1)))
  refine isSegalSpace_nerve_of_isEquivalence ((sliceFunctor i x).op ⋙ gridGroupoids X o)
    (fun _ => kanComplex_gridGroupoids _) h0 fun m l => ?_
  obtain ⟨hlo, hhi⟩ := subinterval_coe m l
  have hcut := isEquivalence_cut (o := o) m l (vertices (x 1).len)
  fin_cases i
  · change ((FundamentalGroupoid.map (restrictGrid (X := X) o
      (SimplexCategory.subinterval (n := m + l) 0 m (by omega)) (𝟙 (x 1)))).prod'
      (FundamentalGroupoid.map (restrictGrid o
        (SimplexCategory.subinterval (n := m + l) m l le_rfl) (𝟙 (x 1))))).IsEquivalence
    have e : ∀ {a : ℕ} (f : ⦋a⦌ ⟶ ⦋m + l⦌), restrictGrid (X := X) o f (𝟙 (x 1)) =
        operate (vertices (x 1).len) (f.toOrderHom : Fin (a + 1) → Fin (m + l + 1)) :=
      fun f => ContinuousMap.ext fun w => PointedMaps.ext fun p =>
        congrArg w.eval (Prod.ext rfl (stdSimplex.map_id_apply _))
    rw [e, e, hlo, hhi]
    exact hcut
  · change ((FundamentalGroupoid.map (restrictGrid (X := X) o (𝟙 (x 0))
      (SimplexCategory.subinterval (n := m + l) 0 m (by omega)))).prod'
      (FundamentalGroupoid.map (restrictGrid o (𝟙 (x 0))
        (SimplexCategory.subinterval (n := m + l) m l le_rfl)))).IsEquivalence
    let s {a : ℕ} : C(GridMaps X o ⦋a⦌ (x 0), GridMaps X o (x 0) ⦋a⦌) := exchange ⦋a⦌ (x 0)
    let s' {a : ℕ} : C(GridMaps X o (x 0) ⦋a⦌, GridMaps X o ⦋a⦌ (x 0)) := exchange (x 0) ⦋a⦌
    have e : ∀ {a : ℕ} (f : ⦋a⦌ ⟶ ⦋m + l⦌), restrictGrid (X := X) o (𝟙 (x 0)) f =
        (s.comp (operate (vertices (x 0).len)
          (f.toOrderHom : Fin (a + 1) → Fin (m + l + 1)))).comp s' :=
      fun f => ContinuousMap.ext fun w => PointedMaps.ext fun p =>
        congrArg w.eval (Prod.ext (stdSimplex.map_id_apply _) rfl)
    rw [e, e, hlo, hhi, FundamentalGroupoid.map_comp, FundamentalGroupoid.map_comp,
      FundamentalGroupoid.map_comp, FundamentalGroupoid.map_comp]
    have := isEquivalence_exchange (o := o) (x 0) ⦋m + l⦌
    have := isEquivalence_exchange (o := o) ⦋m⦌ (x 0)
    have := isEquivalence_exchange (o := o) ⦋l⦌ (x 0)
    have := isEquivalence_cut (o := o) m l (vertices (x 0).len)
    let F₁ := FundamentalGroupoid.map
      (operate (o := o) (vertices (x 0).len) (lowFace m l))
    let F₂ := FundamentalGroupoid.map
      (operate (o := o) (vertices (x 0).len) (highFace m l))
    let S₁ := FundamentalGroupoid.map (exchange (X := X) (o := o) ⦋m⦌ (x 0))
    let S₂ := FundamentalGroupoid.map (exchange (X := X) (o := o) ⦋l⦌ (x 0))
    let T := FundamentalGroupoid.map (exchange (X := X) (o := o) (x 0) ⦋m + l⦌)
    have hF : (F₁.prod' F₂).IsEquivalence := by assumption
    have hS : (S₁.prod S₂).IsEquivalence :=
      (S₁.asEquivalence.prod S₂.asEquivalence).isEquivalence_functor
    exact (inferInstance : (T ⋙ (F₁.prod' F₂) ⋙ S₁.prod S₂).IsEquivalence)

variable (X o) in
/-- It is a double delooping. -/
theorem isKMonoidal_delooping : IsKMonoidal 2 0 (delooping X o) :=
  isKMonoidal_extension isNUpleSegal_gridGroupoids (fun _ => kanComplex_gridGroupoids _)
    fun x i h => by
      have : Subsingleton (GridMaps X o (x 0) (x 1)) := subsingleton_gridMaps (by
        fin_cases i
        · exact Or.inl (congrArg SimplexCategory.len h)
        · exact Or.inr (congrArg SimplexCategory.len h))
      have : Nonempty (GridMaps X o (x 0) (x 1)) := ⟨PointedMaps.base o _⟩
      exact isIso_toUnit_point (GridMaps X o (x 0) (x 1))

end HigherFusion.MapsExample

end
