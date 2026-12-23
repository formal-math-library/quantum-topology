import Canon.AlgebraicTopology.Quasicategory.JoinSlice

/-!
# The slice under a simplex

A simplex of the slice under a map `r : Δ[m] ⟶ C` is a simplex of `C` on the ordinal sum of
`[m]` and its own dimension whose first face is that of `r`.  The restriction along a map of
simplices and the composition with a map out of `C` are computed on these simplices.

## Main definitions and results

* `FoundationalLemmas.CoCartesianSlice.simplex`, `ofSimplex`: the two directions.
* `restrict`, `push`: the functoriality of the slice in the simplex and in `C`.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl inr
  inl_comp_tensorHom inr_comp_tensorHom inl' inr' tensorObjOf)

universe u

noncomputable section

namespace FoundationalLemmas.CoCartesianSlice

/-- A simplicial set with the terminal augmentation, as a presheaf on `Δ₊`. -/
abbrev aug (X : SSet.{u}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  equivAugmentedSimplicialObject.inverse.obj ((SimplicialObject.trivAugmentation _).obj X)

/-- A map with the terminal augmentations, as a map of presheaves on `Δ₊`. -/
abbrev augMap {X Y : SSet.{u}} (p : X ⟶ Y) : aug X ⟶ aug Y :=
  equivAugmentedSimplicialObject.inverse.map ((SimplicialObject.trivAugmentation _).map p)

/-- The ordinal sum of two maps of simplices. -/
def joinHom {a b x y : SimplexCategory} (f : a ⟶ b) (g : x ⟶ y) :
    tensorObjOf a x ⟶ tensorObjOf b y :=
  WithInitial.down (inclusion.map f ⊗ₘ inclusion.map g)

/-- An ordinal sum of maps on the first summand. -/
theorem joinHom_inl {a b x y : SimplexCategory} (f : a ⟶ b) (g : x ⟶ y)
    (i : Fin (a.len + 1)) (j : Fin (a.len + x.len + 1 + 1)) (hj : (j : ℕ) = i) :
    ((joinHom f g).toOrderHom j : ℕ) = f.toOrderHom i := by
  have h : inl' a x ≫ joinHom f g = f ≫ inl' b y :=
    inl_comp_tensorHom (inclusion.map f) (inclusion.map g)
  have := congrArg (fun k : a ⟶ tensorObjOf b y => ((k.toOrderHom i : Fin _) : ℕ)) h
  obtain rfl : j = (inl' a x).toOrderHom i :=
    Fin.ext (hj.trans (by rw [AugmentedSimplexCategory.inl'_eval]; rfl))
  exact this.trans (by
    change (((inl' b y).toOrderHom (f.toOrderHom i) : Fin _) : ℕ) = _
    rw [AugmentedSimplexCategory.inl'_eval]; rfl)

/-- An ordinal sum of maps on the second summand. -/
theorem joinHom_inr {a b x y : SimplexCategory} (f : a ⟶ b) (g : x ⟶ y)
    (i : Fin (x.len + 1)) (j : Fin (a.len + x.len + 1 + 1)) (hj : (j : ℕ) = a.len + 1 + i) :
    ((joinHom f g).toOrderHom j : ℕ) = b.len + 1 + g.toOrderHom i := by
  have h : inr' a x ≫ joinHom f g = g ≫ inr' b y :=
    inr_comp_tensorHom (inclusion.map f) (inclusion.map g)
  have := congrArg (fun k : x ⟶ tensorObjOf b y => ((k.toOrderHom i : Fin _) : ℕ)) h
  obtain rfl : j = (inr' a x).toOrderHom i :=
    Fin.ext (hj.trans (by rw [AugmentedSimplexCategory.inr'_eval]; rfl))
  exact this.trans (by
    change (((inr' b y).toOrderHom (g.toOrderHom i) : Fin _) : ℕ) = _
    rw [AugmentedSimplexCategory.inr'_eval]; rfl)

variable {m : ℕ}

/-- The top element of a standard simplex with its augmentation. -/
def top (m : ℕ) : (aug (Δ[m] : SSet.{u})).obj (op (WithInitial.of ⦋m⦌)) :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)

/-- The map classified by an element of a standard simplex with its augmentation. -/
def toTop (b : AugmentedSimplexCategory) (σ : (aug (Δ[m] : SSet.{u})).obj (op b)) :
    b ⟶ WithInitial.of ⦋m⦌ :=
  match b, σ with
  | WithInitial.of y, σ => inclusion.map (SSet.stdSimplex.objEquiv σ : y ⟶ ⦋m⦌)
  | WithInitial.star, _ => WithInitial.starInitial.to _

/-- Every element is pulled back from the top element. -/
theorem map_toTop (b : AugmentedSimplexCategory) (σ : (aug (Δ[m] : SSet.{u})).obj (op b)) :
    (aug (Δ[m] : SSet.{u})).map (toTop b σ).op (top m) = σ := by
  cases b with
  | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  | of y =>
    exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv σ :
      y ⟶ ⦋m⦌))

/-- The classifying maps are natural. -/
theorem toTop_map {b b' : AugmentedSimplexCategory} (g : b' ⟶ b)
    (σ : (aug (Δ[m] : SSet.{u})).obj (op b)) :
    toTop b' ((aug (Δ[m] : SSet.{u})).map g.op σ) = g ≫ toTop b σ := by
  cases b' with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of y' =>
    cases b with
    | star => exact (PEmpty.elim g)
    | of y => rfl

/-- The classifying map of the top element is the identity. -/
theorem toTop_top : toTop (WithInitial.of ⦋m⦌) (top.{u} m) = 𝟙 _ := rfl

variable {C : SSet.{u}} (r : Δ[m] ⟶ C)

/-- The simplex of `C` of a simplex of the slice. -/
def simplex {n : SimplexCategory} (η : (SSet.sliceUnder r).obj (op n)) :
    C.obj (op (tensorObjOf ⦋m⦌ n)) :=
  η.1.app (op (WithInitial.of ⦋m⦌)) (top m)

/-- The first face of the simplex of a simplex of the slice. -/
theorem map_inl_simplex {n : SimplexCategory} (η : (SSet.sliceUnder r).obj (op n)) :
    C.map (inl' ⦋m⦌ n).op (simplex r η) = SSet.yonedaEquiv r :=
  η.2 (op (WithInitial.of ⦋m⦌)) (top m)

/-- A simplex of the slice is fixed by its simplex of `C`. -/
theorem simplex_injective {n : SimplexCategory} :
    Function.Injective (simplex r : (SSet.sliceUnder r).obj (op n) → _) := by
  intro η η' h
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_))
  obtain ⟨b⟩ := b
  rw [← map_toTop b σ]
  refine (NatTrans.naturality_apply η.1 (toTop b σ).op (top m)).trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply η'.1 (toTop b σ).op (top m)).symm
  exact congrArg (fun z : C.obj (op (tensorObjOf ⦋m⦌ n)) =>
    (aug C).map (toTop b σ ▷ WithInitial.of n).op z) h

/-- A simplex of `C` with the first face of `r` gives a simplex of the slice. -/
def ofSimplex {n : SimplexCategory} (s : C.obj (op (tensorObjOf ⦋m⦌ n)))
    (hs : C.map (inl' ⦋m⦌ n).op s = SSet.yonedaEquiv r) : (SSet.sliceUnder r).obj (op n) :=
  ⟨{ app := fun b ↦ ↾fun σ ↦ (aug C).map (toTop b.unop σ ▷ WithInitial.of n).op s
     naturality := fun b b' g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
       show (aug C).map (toTop b'.unop ((aug (Δ[m] : SSet.{u})).map g σ) ▷ WithInitial.of n).op s =
         (aug C).map (g.unop ▷ WithInitial.of n).op
           ((aug C).map (toTop b.unop σ ▷ WithInitial.of n).op s)
       rw [show toTop b'.unop ((aug (Δ[m] : SSet.{u})).map g σ) = g.unop ≫ toTop b.unop σ from
         toTop_map g.unop σ, MonoidalCategory.comp_whiskerRight, op_comp]
       exact Functor.map_comp_apply (aug C) _ _ _ },
   by
    rintro ⟨b⟩ σ
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of y =>
      change (aug C).map (inl (WithInitial.of y) (WithInitial.of n)).op
        ((aug C).map (toTop (WithInitial.of y) σ ▷ WithInitial.of n).op s) = _
      have key : inl (WithInitial.of y) (WithInitial.of n) ≫
          toTop (WithInitial.of y) σ ▷ WithInitial.of n =
            toTop (WithInitial.of y) σ ≫ inl (WithInitial.of ⦋m⦌) (WithInitial.of n) := by
        rw [← MonoidalCategory.tensorHom_id, inl_comp_tensorHom]
      refine (Functor.map_comp_apply (aug C) _ _ _).symm.trans ?_
      rw [← op_comp, key, op_comp]
      refine (Functor.map_comp_apply (aug C) _ _ _).trans ?_
      change C.map (SSet.stdSimplex.objEquiv σ).op (C.map (inl' ⦋m⦌ n).op s) = r.app _ σ
      rw [hs]
      refine (NatTrans.naturality_apply r (SSet.stdSimplex.objEquiv σ).op _).symm.trans ?_
      exact congrArg (r.app _) (map_toTop (WithInitial.of y) σ)⟩

/-- The simplex of `C` of the simplex of the slice made from it. -/
theorem simplex_ofSimplex {n : SimplexCategory} (s : C.obj (op (tensorObjOf ⦋m⦌ n)))
    (hs : C.map (inl' ⦋m⦌ n).op s = SSet.yonedaEquiv r) : simplex r (ofSimplex r s hs) = s := by
  change (aug C).map (toTop (WithInitial.of ⦋m⦌) (top m) ▷ WithInitial.of n).op s = s
  rw [toTop_top, MonoidalCategory.id_whiskerRight, op_id]
  exact Functor.map_id_apply (aug C) (op (WithInitial.of ⦋m⦌ ⊗ WithInitial.of n)) s

/-- The simplices of `C` of the slice are natural. -/
theorem simplex_map {n n' : SimplexCategory} (θ : n' ⟶ n) (η : (SSet.sliceUnder r).obj (op n)) :
    simplex r ((SSet.sliceUnder r).map θ.op η) = C.map (joinHom (𝟙 ⦋m⦌) θ).op (simplex r η) :=
  rfl

variable {k : ℕ} (a : ⦋k⦌ ⟶ ⦋m⦌) {r' : Δ[k] ⟶ C}

/-- The map of slices that restricts along a map of simplices. -/
def restrict (e : SSet.stdSimplex.map a ≫ r = r') : SSet.sliceUnder r ⟶ SSet.sliceUnder r' where
  app _ := ↾fun η ↦ ⟨augMap (SSet.stdSimplex.map a) ≫ η.1, by
    subst e
    intro b σ
    refine (η.2 b ((augMap (SSet.stdSimplex.map a)).app b σ)).trans ?_
    obtain ⟨_ | _⟩ := b
    · rfl
    · exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)⟩
  naturality _ _ _ := rfl

/-- The simplex of a restricted simplex of the slice. -/
theorem simplex_restrict (e : SSet.stdSimplex.map a ≫ r = r') {n : SimplexCategory}
    (η : (SSet.sliceUnder r).obj (op n)) :
    simplex r' ((restrict r a e).app (op n) η) = C.map (joinHom a (𝟙 n)).op (simplex r η) := by
  change η.1.app (op (WithInitial.of ⦋k⦌))
    ((augMap (SSet.stdSimplex.map a)).app (op (WithInitial.of ⦋k⦌)) (top k)) = _
  have h : (augMap (SSet.stdSimplex.map a)).app (op (WithInitial.of ⦋k⦌)) (top k) =
      (aug (Δ[m] : SSet.{u})).map (inclusion.map a).op (top m) :=
    SSet.stdSimplex.objEquiv.injective ((Category.id_comp a).trans (Category.comp_id a).symm)
  rw [h]
  exact NatTrans.naturality_apply η.1 (inclusion.map a).op (top m)

variable {D : SSet.{u}} (p : C ⟶ D) {r'' : Δ[m] ⟶ D}

/-- The map of slices that composes with a map out of `C`. -/
def push (e : r ≫ p = r'') : SSet.sliceUnder r ⟶ SSet.sliceUnder r'' where
  app n := ↾fun η ↦ ⟨η.1 ≫ Functor.whiskerLeft
    ((curriedTensor AugmentedSimplexCategory).flip.obj (inclusion.obj n.unop)).op (augMap p), by
    subst e
    intro b σ
    refine (NatTrans.naturality_apply (augMap p) (inl b.unop (inclusion.obj n.unop)).op
      (η.1.app b σ)).symm.trans ((congrArg ((augMap p).app b) (η.2 b σ)).trans ?_)
    obtain ⟨_ | _⟩ := b
    · rfl
    · exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)⟩
  naturality n n' θ := by
    ext η
    refine Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_))
    exact NatTrans.naturality_apply (augMap p) _ (η.1.app b σ)

end FoundationalLemmas.CoCartesianSlice
