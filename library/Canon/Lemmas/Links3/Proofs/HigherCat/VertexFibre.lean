import Canon.Lemmas.Checks.HigherCat.ArrowSpaces
import Canon.Other.Proofs.HigherCategory.SegalSpace.VertexFibre
import Canon.Published3.SegalSpace.HomotopyChainSpace

/-!
# Homotopy fibres over tuples of objects

The proofs and the official library both take the homotopy fibre of the map that sends a chain of a
simplicial space to its vertices.  A point of it is a chain with a path between each vertex and the
given object.  In the proofs the paths start at the objects, officially they end there.  So the
homotopy fibre of the proofs is the official one with the two sides exchanged, and for spaces whose
levels are Kan complexes the two are weakly equivalent over the space of chains.

## Main definitions and results

* `Published3.Links.HomotopyChains.fibreIso`: the homotopy fibre of the proofs as a homotopy fibre
  product.
* `Published3.Links.HomotopyChains.exists_isWeakEquivalence_vertexFibre`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace Published3.Links.HomotopyChains

section Power

variable {n : ℕ} {T : SSet.{u}} {Z : NUpleSimplicialSpace.{u} n} (k : (Fin n → SimplexCategory)ᵒᵖ)

/-- The map to a level of a power given by its components. -/
def powerLift : (m : ℕ) → (Fin (m + 1) → (T ⟶ Z.obj k)) → (T ⟶ (nestedPower m Z).obj k)
  | 0, f => f 0
  | m + 1, f => lift (f 0) (powerLift m fun i => f i.succ)

/-- The map to a level of a power has the given components. -/
theorem powerLift_proj : ∀ (m : ℕ) (f : Fin (m + 1) → (T ⟶ Z.obj k)) (i : Fin (m + 1)),
    powerLift k m f ≫ (nestedPower.proj m i).app k = f i
  | 0, f, i => by
    obtain rfl : i = 0 := Fin.ext (by omega)
    exact Category.comp_id _
  | m + 1, f, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact lift_fst _ _
    · exact (lift_snd_assoc (f 0) _ ((nestedPower.proj m j).app k)).trans
        (powerLift_proj m (fun i => f i.succ) j)

/-- Maps to a level of a power are equal when their components are. -/
theorem power_hom_ext : ∀ (m : ℕ) {f g : T ⟶ (nestedPower m Z).obj k},
    (∀ i, f ≫ (nestedPower.proj m i).app k = g ≫ (nestedPower.proj m i).app k) → f = g
  | 0, f, g, h => (Category.comp_id f).symm.trans ((h 0).trans (Category.comp_id g))
  | m + 1, f, g, h => by
    refine CartesianMonoidalCategory.hom_ext f g (h 0) (power_hom_ext m fun j => ?_)
    exact (Category.assoc _ _ _).trans ((h j.succ).trans (Category.assoc _ _ _).symm)

/-- The levels of the powers of a space with Kan complexes as levels are Kan complexes. -/
theorem kanComplex_power [h : SSet.KanComplex (Z.obj k)] :
    ∀ m : ℕ, SSet.KanComplex ((nestedPower m Z).obj k)
  | 0 => h
  | m + 1 =>
    have := kanComplex_power m
    kanComplex_tensor (Z.obj k) ((nestedPower m Z).obj k)

end Power

variable {X : Canon.SimplicialSpace.{0}} {m : ℕ} (x : Fin (m + 1) → (X _⦋0⦌) _⦋0⦌)

/-- The only level of a 0-uple simplicial space. -/
abbrev top : (Fin 0 → SimplexCategory)ᵒᵖ := op (zeroIndex 0)

/-- The point of the power given by the objects `x`. -/
abbrev objects : Δ[0] ⟶ (nestedPower m ((ofSimplicial.obj X).curry _⦋0⦌)).obj top :=
  ((ofSimplicial.obj X).vertexPoint x).app top

/-- The vertices of a simplex. -/
abbrev vertices (X : Canon.SimplicialSpace.{0}) (m : ℕ) :
    X _⦋m⦌ ⟶ (nestedPower m ((ofSimplicial.obj X).curry _⦋0⦌)).obj top :=
  ((ofSimplicial.obj X).vertices m).app top

/-- The components of the point. -/
theorem objects_proj (i : Fin (m + 1)) :
    objects x ≫ (nestedPower.proj m i).app top = SSet.const (x i) := by
  have h := congrArg (fun α => α.app top)
    (nestedPower.lift_proj m (fun i => (ofSimplicial.obj X).objPoint (x i)) i)
  exact h.trans (congrArg SSet.const (ofSimplicial_objZero X (x i)))

/-- The components of the vertices. -/
theorem vertices_proj (i : Fin (m + 1)) : vertices X m ≫ (nestedPower.proj m i).app top =
    X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op :=
  congrArg (fun α => α.app top) (nestedPower.lift_proj m
    (fun i => (ofSimplicial.obj X).curry.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) i)

/-- The homotopy fibre of the vertices with the paths from the objects to the vertices. -/
abbrev fibre : SSet.{0} :=
  hoPullback (objects x) (vertices X m)

section Paths

variable {T A C N B : SSet.{0}} {f : C ⟶ N} {g : A ⟶ N} (φ : T ⟶ hoPullback f g) (π : N ⟶ B)

/-- The image in `B` of the paths of a family of points of a homotopy fibre product. -/
abbrev imagePath : T ⊗ Δ[1] ⟶ B :=
  (β_ T Δ[1]).hom ≫ uncurry (φ ≫ hoPullback.path f g) ≫ π

/-- The ends of a family of paths. -/
theorem end_comp_uncurry (p : T ⟶ pathSpace N) (i : Fin 2) :
    lift (𝟙 T) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
        (β_ T Δ[1]).hom ≫ uncurry p ≫ π = (p ≫ pathSpace.ev N i) ≫ π := by
  rw [pathSpace.comp_ev, ← Category.assoc, ← Category.assoc]
  congr 2

/-- The paths start at the first of the two points. -/
theorem ι₀_imagePath : SSet.ι₀ ≫ imagePath φ π = φ ≫ hoPullback.fst f g ≫ f ≫ π :=
  (end_comp_uncurry π _ 0).trans (by
    simp only [Category.assoc, hoPullback.condition₀_assoc])

/-- The paths end at the second of the two points. -/
theorem ι₁_imagePath : SSet.ι₁ ≫ imagePath φ π = φ ≫ hoPullback.snd f g ≫ g ≫ π :=
  (end_comp_uncurry π _ 1).trans (by
    simp only [Category.assoc, hoPullback.condition₁_assoc])

/-- The paths of a restricted family. -/
theorem imagePath_comp {S : SSet.{0}} (h : S ⟶ T) :
    imagePath (h ≫ φ) π = h ▷ Δ[1] ≫ imagePath φ π := by
  rw [imagePath, Category.assoc, uncurry_natural_left, Category.assoc,
    ← BraidedCategory.braiding_naturality_left_assoc]

end Paths

/-- A family of points of the homotopy fibre as a simplex of the homotopy fibre of the proofs. -/
def toSimplex {l : SimplexCategory} (φ : SSet.stdSimplex.obj l ⟶ fibre x) :
    X.VertexFibreSimplex (a := ⦋m⦌) x (op l) where
  simplex := SSet.yonedaEquiv (φ ≫ hoPullback.snd _ _)
  path i := imagePath φ ((nestedPower.proj m i).app top)
  path_zero i := (ι₀_imagePath φ _).trans ((congrArg (fun t => φ ≫ hoPullback.fst _ _ ≫ t)
    (objects_proj x i)).trans ((congrArg (φ ≫ ·) (SSet.comp_const _ _)).trans
      (SSet.comp_const _ _)))
  path_one i := (ι₁_imagePath φ _).trans ((congrArg (fun t => φ ≫ hoPullback.snd _ _ ≫ t)
    (vertices_proj i)).trans ((Category.assoc _ _ _).symm.trans
      (SSet.yonedaEquiv.eq_symm_apply.2 rfl)))

/-- The family of paths in the power that a simplex of the homotopy fibre of the proofs has. -/
abbrev powerPath {l : SimplexCategory} (s : X.VertexFibreSimplex (a := ⦋m⦌) x (op l)) :
    SSet.stdSimplex.obj l ⟶ pathSpace ((nestedPower m ((ofSimplicial.obj X).curry _⦋0⦌)).obj top) :=
  curry ((β_ _ _).hom ≫ powerLift top m s.path)

/-- The components of the family of paths. -/
theorem powerPath_proj {l : SimplexCategory} (s : X.VertexFibreSimplex (a := ⦋m⦌) x (op l))
    (i : Fin (m + 1)) :
    (β_ _ _).hom ≫ uncurry (powerPath x s) ≫ (nestedPower.proj m i).app top = s.path i := by
  rw [powerPath, uncurry_curry]
  have h := powerLift_proj (Z := (ofSimplicial.obj X).curry _⦋0⦌) top m s.path i
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ s.path i) (SymmetricCategory.symmetry _ _)).trans (Category.id_comp _))

/-- The family of points of the homotopy fibre given by a simplex of that of the proofs. -/
def ofSimplex {l : SimplexCategory} (s : X.VertexFibreSimplex (a := ⦋m⦌) x (op l)) :
    SSet.stdSimplex.obj l ⟶ fibre x :=
  hoPullback.mk (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.yonedaEquiv.symm s.simplex)
    (powerPath x s)
    (power_hom_ext top m fun i => by
      refine Eq.trans ?_ (end_comp_uncurry ((nestedPower.proj m i).app top) (powerPath x s) 0)
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (objects_proj x i))).trans ?_
      exact (SSet.comp_const _ _).trans ((congrArg (SSet.ι₀ ≫ ·) (powerPath_proj x s i)).trans
        (s.path_zero i)).symm)
    (power_hom_ext top m fun i => by
      refine Eq.trans ?_ (end_comp_uncurry ((nestedPower.proj m i).app top) (powerPath x s) 1)
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (vertices_proj i))).trans ?_
      exact (SSet.yonedaEquiv_symm_comp _ _).trans
        ((congrArg (SSet.ι₁ ≫ ·) (powerPath_proj x s i)).trans (s.path_one i)).symm)

/-- The simplices of the two homotopy fibres correspond. -/
def simplexEquiv (l : SimplexCategory) :
    (SSet.stdSimplex.obj l ⟶ fibre x) ≃ X.VertexFibreSimplex (a := ⦋m⦌) x (op l) where
  toFun := toSimplex x
  invFun := ofSimplex x
  left_inv φ := hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    ((hoPullback.mk_snd _ _ _ _ _).trans (SSet.yonedaEquiv.symm_apply_apply _))
    ((hoPullback.mk_path _ _ _ _ _).trans (uncurry_injective (power_hom_ext top m fun i =>
      (cancel_epi (β_ _ _).hom).1 (powerPath_proj x (toSimplex x φ) i))))
  right_inv s := Canon.SimplicialSpace.VertexFibreSimplex.ext
    ((congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _)).trans
      (SSet.yonedaEquiv.apply_symm_apply _))
    (funext fun i => (congrArg (fun p => (β_ _ _).hom ≫ uncurry p ≫
      (nestedPower.proj m i).app top) (hoPullback.mk_path _ _ _ _ _)).trans (powerPath_proj x s i))

/-- The homotopy fibre of the proofs is the homotopy fibre of the vertices with the paths from the
objects to the vertices. -/
def fibreIso : fibre x ≅ X.vertexFibre (a := ⦋m⦌) x :=
  NatIso.ofComponents (fun l => (SSet.yonedaEquiv.symm.trans (simplexEquiv x l.unop)).toIso)
    fun {l l'} θ => ConcreteCategory.hom_ext _ _ fun h => by
      let φ : SSet.stdSimplex.obj l.unop ⟶ fibre x := SSet.yonedaEquiv.symm h
      have hφ : SSet.yonedaEquiv.symm ((fibre x).map θ h) = SSet.stdSimplex.map θ.unop ≫ φ :=
        (SSet.yonedaEquiv_symm_naturality_left θ.unop h).symm
      refine (congrArg (toSimplex x) hφ).trans (Canon.SimplicialSpace.VertexFibreSimplex.ext ?_
        (funext fun i => ?_))
      · exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans
          (SSet.yonedaEquiv_naturality θ.unop (φ ≫ hoPullback.snd _ _)).symm
      · exact imagePath_comp φ ((nestedPower.proj m i).app top) (SSet.stdSimplex.map θ.unop)

/-- **Homotopy fibres over tuples of objects.** If the spaces of objects and of chains are Kan
complexes, the official homotopy fibre is weakly equivalent to that of the proofs, by a map that
keeps the chains. -/
theorem exists_isWeakEquivalence_vertexFibre [SSet.KanComplex (X _⦋0⦌)] [SSet.KanComplex (X _⦋m⦌)] :
    ∃ e : (SegalSpace.homotopyChainSpace (ofSimplicial.obj X) x).obj top ⟶
        X.vertexFibre (a := ⦋m⦌) x,
      IsWeakEquivalence e ∧ ∀ {l : SimplexCategoryᵒᵖ} s, (e.app l s).simplex =
        (hoPullback.fst (vertices X m) (objects x)).app l s := by
  have h₀ : SSet.KanComplex (((ofSimplicial.obj X).curry _⦋0⦌).obj top) :=
    inferInstanceAs (SSet.KanComplex (X _⦋0⦌))
  have := kanComplex_power top (Z := (ofSimplicial.obj X).curry _⦋0⦌) m
  have := kanComplex_stdSimplex_zero.{0}
  obtain ⟨e, he, -, h⟩ := Checks.ArrowSpaces.exists_swap (vertices X m) (objects x)
  refine ⟨e ≫ (fibreIso x).hom, he.comp (isWeakEquivalence_of_isIso _), fun {l} s => ?_⟩
  exact (congrArg ((hoPullback.snd (objects x) (vertices X m)).app l)
    (SSet.yonedaEquiv.apply_symm_apply (e.app l s))).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h l) s)

end Published3.Links.HomotopyChains
