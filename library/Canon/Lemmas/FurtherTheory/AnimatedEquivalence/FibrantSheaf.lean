import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Fibrant sheaves of simplicial sets on simplicial sets

A presheaf `E` of simplicial sets on simplicial sets is a fibrant sheaf if its simplices at `K`
are the compatible families of simplices at the simplices of `K`, and simplices at `Δ[n]` extend
from the boundary and their first vertex.  The values at the simplices form a bisimplicial set,
with rows that are all weakly equivalent to the row of vertices.  So for homotopy invariant
presheaves a map that is bijective on vertices is a weak equivalence at the point.

## Main definitions and results

* `FurtherTheory.AnimatedEquivalence.IsFibrantSheaf`
* `FurtherTheory.AnimatedEquivalence.IsFibrantSheaf.isWeakEquivalence_point`
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace FurtherTheory.AnimatedEquivalence

variable (E : SSet.{v}ᵒᵖ ⥤ SSet.{w})

/-- The values of a presheaf of simplicial sets at the simplices. -/
abbrev atSimplices : SimplexCategoryᵒᵖ ⥤ SSet.{w} :=
  Functor.op (SSet.stdSimplex.{v} : SimplexCategory ⥤ SSet.{v}) ⋙ E

/-- Simplices of the value at `K` are compatible families of simplices of the values at the
simplices of `K`, and simplices at `Δ[n]` extend from the boundary and the first vertex. -/
structure IsFibrantSheaf : Prop where
  glue : ∀ (K : SSet.{v}) (m : SimplexCategoryᵒᵖ)
    (e : ∀ (c : SimplexCategoryᵒᵖ), K.obj c → (E.obj (op (SSet.stdSimplex.obj c.unop))).obj m),
    (∀ {c c' : SimplexCategoryᵒᵖ} (f : c ⟶ c') (x : K.obj c), e c' (K.map f x) =
      (E.map (SSet.stdSimplex.map f.unop).op).app m (e c x)) →
    ∃ y : (E.obj (op K)).obj m, ∀ (c : SimplexCategoryᵒᵖ) (x : K.obj c),
      (E.map (SSet.yonedaEquiv (n := c.unop).symm x).op).app m y = e c x
  ext : ∀ (K : SSet.{v}) (m : SimplexCategoryᵒᵖ) (y y' : (E.obj (op K)).obj m),
    (∀ (c : SimplexCategoryᵒᵖ) (x : K.obj c),
      (E.map (SSet.yonedaEquiv (n := c.unop).symm x).op).app m y =
        (E.map (SSet.yonedaEquiv (n := c.unop).symm x).op).app m y') → y = y'
  lift : ∀ (n m : ℕ) (y : (E.obj (op (∂Δ[n] : SSet.{v}))) _⦋m⦌) (z : (E.obj (op Δ[n])) _⦋0⦌),
    (E.map (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι.op).app _ z =
      (E.obj (op (∂Δ[n] : SSet.{v}))).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op y →
    ∃ x : (E.obj (op Δ[n])) _⦋m⦌,
      (E.map (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι.op).app _ x = y ∧
        (E.obj (op Δ[n])).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op x = z

variable {E}

/-- Evaluation of the rows at the first vertex is a trivial fibration. -/
theorem IsFibrantSheaf.isWeakEquivalence_row (hE : IsFibrantSheaf E) (m : ℕ) :
    HigherCat.IsWeakEquivalence (X := (atSimplices E).flip.obj (op ⦋m⦌))
      (Y := (atSimplices E).flip.obj (op ⦋0⦌))
      ((atSimplices E).flip.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op) := by
  refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u t} sq => ?_⟩
  let up : ∀ (c : SimplexCategoryᵒᵖ), (∂Δ[n] : SSet.{v}).obj c → (∂Δ[n] : SSet.{w}).obj c :=
    fun c x => ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩
  obtain ⟨y, hy⟩ := hE.glue ∂Δ[n] (op ⦋m⦌) (fun c x => u.app c (up c x))
    (fun f x => NatTrans.naturality_apply u f (up _ x))
  have hι : ∀ (c : SimplexCategoryᵒᵖ) (x : (∂Δ[n] : SSet.{v}).obj c),
      SSet.yonedaEquiv (n := c.unop).symm x ≫ (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι =
        SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x.1) := fun c x =>
    (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 (by
      rw [SSet.yonedaEquiv_map, Equiv.symm_apply_apply]
      rfl))
  have hE' : ∀ (l : SimplexCategoryᵒᵖ) (c : SimplexCategoryᵒᵖ) (x : (∂Δ[n] : SSet.{v}).obj c)
      (z : (E.obj (op Δ[n])).obj l),
      (E.map (SSet.yonedaEquiv (n := c.unop).symm x).op).app l
        ((E.map (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι.op).app l z) =
      (E.map (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x.1)).op).app l z := fun l c x z => by
    rw [← hι c x, op_comp, E.map_comp]
    rfl
  let R (l : ℕ) : SSet.{w} := (atSimplices E).flip.obj (op ⦋l⦌)
  let pt (l : ℕ) (f : Δ[n] ⟶ R l) : (E.obj (op Δ[n])) _⦋l⦌ :=
    f.app (op ⦋n⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have hR : ∀ (l : ℕ) (f : (Δ[n] : SSet.{w}) ⟶ R l) (c : SimplexCategoryᵒᵖ)
      (s : (Δ[n] : SSet.{w}).obj c), f.app c s =
        (E.map (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv s)).op).app (op ⦋l⦌) (pt l f) :=
    fun l f c s => by
      refine Eq.trans (congrArg (f.app c) ?_) (NatTrans.naturality_apply f
        (SSet.stdSimplex.objEquiv s).op (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      exact SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm
  obtain ⟨x, hxy, hxz⟩ := hE.lift n m y (pt 0 t) (hE.ext _ _ _ _ fun c x => by
    refine (hE' _ c x _).trans (Eq.trans ?_ (NatTrans.naturality_apply
      (E.map (SSet.yonedaEquiv (n := c.unop).symm x).op) _ y).symm)
    refine Eq.trans ?_ (congrArg _ (hy c x).symm)
    refine (hR 0 t c (up c x).1).symm.trans ?_
    exact (congrArg (fun φ => φ.app c (up c x)) sq.w).symm)
  let l : Δ[n] ⟶ R m := SSet.yonedaEquiv.symm (show (R m) _⦋n⦌ from x)
  have hl : pt m l = x := by
    refine (SSet.yonedaEquiv_symm_app_objEquiv_symm _ (𝟙 _)).trans ?_
    exact (R m).map_id_apply _ x
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · ext c s
    refine (hR m l c s.1).trans ?_
    rw [hl]
    let s' : (∂Δ[n] : SSet.{v}).obj c :=
      ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s.1), s.2⟩
    exact (hE' _ c s' x).symm.trans ((congrArg _ hxy).trans (hy c s'))
  · ext c s
    refine Eq.trans ?_ (hR 0 t c s).symm
    rw [← hxz]
    refine Eq.trans ?_ (NatTrans.naturality_apply
      (E.map (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv s)).op) _ x).symm
    refine congrArg ((E.obj _).map _) ?_
    exact (hR m l c s).trans (congrArg _ hl)

open CobordismProgram.Bisimplicial

/-- The diagonal of a bisimplicial set does not see which direction comes first. -/
def diagFlip (W : SimplexCategoryᵒᵖ ⥤ SSet.{w}) : diag.obj W.flip ≅ diag.obj W :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun θ =>
    ConcreteCategory.hom_ext _ _ fun x => NatTrans.naturality_apply (W.map θ) θ x

/-- The diagonal of a constant simplicial object. -/
def diagConst (X : SSet.{w}) : diag.obj ((Functor.const SimplexCategoryᵒᵖ).obj X) ≅ X :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl

variable {E' : SSet.{v}ᵒᵖ ⥤ SSet.{w}} (φ : E ⟶ E')

/-- The value at the point, in the values at all simplices. -/
def fromPoint (E : SSet.{v}ᵒᵖ ⥤ SSet.{w}) :
    (Functor.const SimplexCategoryᵒᵖ).obj (E.obj (op Δ[0])) ⟶ atSimplices E where
  app c := E.map (SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj c.unop)).op
  naturality c c' f := by
    refine (Category.id_comp _).trans ?_
    refine Eq.trans (congrArg (fun g => E.map (Quiver.Hom.op g)) ?_) (E.map_comp _ _)
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A map of presheaves of simplicial sets that are fibrant sheaves and homotopy invariant is a
weak equivalence at the point as soon as it is bijective on vertices. -/
theorem IsFibrantSheaf.isWeakEquivalence_point (hE : IsFibrantSheaf E) (hE' : IsFibrantSheaf E')
    (hv : ∀ n : ℕ, HigherCat.IsWeakEquivalence
      (E.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).op))
    (hv' : ∀ n : ℕ, HigherCat.IsWeakEquivalence
      (E'.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).op))
    (h₀ : ∀ n : ℕ, Function.Bijective ((φ.app (op Δ[n])).app (op ⦋0⦌))) :
    HigherCat.IsWeakEquivalence (φ.app (op Δ[0])) := by
  let α : atSimplices E ⟶ atSimplices E' := Functor.whiskerLeft _ φ
  -- the rows
  have hrow : ∀ r, HigherCat.IsWeakEquivalence (X := (atSimplices E).flip.obj r)
      (Y := (atSimplices E').flip.obj r) (((flipFunctor _ _ _).map α).app r) := by
    rintro ⟨m⟩
    induction m using SimplexCategory.rec with | _ m => ?_
    have h : IsIso (C := SSet.{w}) (((flipFunctor _ _ _).map α).app (op ⦋0⦌)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      rintro ⟨n⟩
      induction n using SimplexCategory.rec with | _ n => ?_
      exact (isIso_iff_bijective _).2 (h₀ n)
    refine (hE'.isWeakEquivalence_row m).of_comp_right ?_
    refine (congrArg HigherCat.IsWeakEquivalence (((flipFunctor _ _ _).map α).naturality
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op)).mp ?_
    exact (hE.isWeakEquivalence_row m).comp (HigherCat.isWeakEquivalence_of_isIso _)
  have hα : HigherCat.IsWeakEquivalence (diag.map α) := by
    have e : diag.map α = (diagFlip _).inv ≫ diag.map ((flipFunctor _ _ _).map α) ≫
        (diagFlip _).hom := SSet.hom_ext fun _ => rfl
    rw [e]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((isWeakEquivalence_diag_map _ hrow).comp (HigherCat.isWeakEquivalence_of_isIso _))
  -- the columns
  have hcol : ∀ {F : SSet.{v}ᵒᵖ ⥤ SSet.{w}}, (∀ n : ℕ, HigherCat.IsWeakEquivalence
      (F.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).op)) →
      HigherCat.IsWeakEquivalence (diag.map (fromPoint F)) := fun {F} hF => by
    refine isWeakEquivalence_diag_map _ ?_
    rintro ⟨n⟩
    induction n using SimplexCategory.rec with | _ n => ?_
    refine (hF n).of_comp_right ?_
    refine (congrArg HigherCat.IsWeakEquivalence (?_ : 𝟙 _ = _)).mp
      (HigherCat.isWeakEquivalence_id _)
    refine (F.map_id _).symm.trans (Eq.trans (congrArg (fun g => F.map (Quiver.Hom.op g)) ?_)
      (F.map_comp _ _))
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hsq : (Functor.const SimplexCategoryᵒᵖ).map (φ.app (op Δ[0])) ≫ fromPoint E' =
      fromPoint E ≫ α := NatTrans.ext (funext fun _ => (φ.naturality _).symm)
  have h := (hcol hv).comp hα
  rw [← Functor.map_comp, ← hsq, Functor.map_comp] at h
  have h' := (hcol hv').of_comp_right h
  have e : φ.app (op Δ[0]) = (diagConst _).inv ≫
      diag.map ((Functor.const SimplexCategoryᵒᵖ).map (φ.app (op Δ[0]))) ≫ (diagConst _).hom :=
    SSet.hom_ext fun _ => rfl
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (h'.comp (HigherCat.isWeakEquivalence_of_isIso _))

end FurtherTheory.AnimatedEquivalence
