import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.CornersCategory
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder

/-!
# Pushout squares of spaces

Let a square of simplicial sets be a pushout of two monomorphisms, and let anodyne extensions of
its corners map it to a square of Kan complexes.  Then that square has the corners of a pushout
square of the infinity-category of spaces: the square is a pushout in the coherent nerve of its
corners and the Kan complexes, a trivial fibration reflects it to that of the square of Kan
complexes, and sending each corner to its Kan complex is left adjoint to the inclusion of spaces.

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_isPushoutSquare_spaces`: the pushout square of spaces.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet Limits
  HomotopicalAlgebra CoherentNerve

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

attribute [local instance 2000] Preorder.smallCategory

variable (T : Fin 2 × Fin 2 ⥤ InfinityCat.Kan.{u})

/-- The square of underlying simplicial sets. -/
abbrev underlyingSquare : Fin 2 × Fin 2 ⥤ SSet.{u} :=
  T ⋙ ObjectProperty.ι _

/-- The Kan complex of a corner or a Kan complex. -/
abbrev cornerSpace (x : (cornersCategory (underlyingSquare T)).Obj) : InfinityCat.Kan.{u} :=
  match x with
  | .inl c => T.obj c
  | .inr K => K

/-- Sending each corner to its Kan complex. -/
def toSpaces :
    EnrichedFunctor SSet.{u} (cornersCategory (underlyingSquare T)).Obj InfinityCat.Kan.{u} where
  obj := cornerSpace T
  map x y :=
    match x, y with
    | .inl _, .inl _ => Subcomplex.ι _
    | .inl _, .inr _ => Subcomplex.ι _
    | .inr _, .inr _ => Subcomplex.ι _
    | .inr _, .inl _ =>
      { app := fun _ => ↾fun s => s.2.elim
        naturality := fun _ _ _ => by ext s; exact s.2.elim }
  map_id x := by rcases x with c | K <;> ext d ⟨⟩ <;> rfl
  map_comp x y z := by
    rcases x with c | K <;> rcases y with c' | K' <;> rcases z with c'' | K'' <;>
      ext d ⟨a, b⟩
    all_goals first
      | rfl
      | exact (a.2 : False).elim
      | exact (b.2 : False).elim

/-- A Kan complex as an object beside the corners. -/
def ofSpaces :
    EnrichedFunctor SSet.{u} InfinityCat.Kan.{u} (cornersCategory (underlyingSquare T)).Obj where
  obj K := Sum.inr K
  map _ _ := (Subcomplex.topIso _).inv
  map_id _ := by ext d ⟨⟩; rfl
  map_comp _ _ _ := by ext d ⟨a, b⟩; rfl

/-- The map of a corner to its Kan complex, and the identity of a Kan complex. -/
def cornerUnit (x : (cornersCategory (underlyingSquare T)).Obj) :
    x ⟶ Sum.inr (cornerSpace T x) :=
  match x with
  | .inl c => ⟨𝟙 (T.obj c).obj, trivial⟩
  | .inr K => ⟨𝟙 K.obj, trivial⟩

/-- **Sending each corner to its Kan complex carries pushout squares to pushout squares.** -/
theorem isPushoutSquare_comp_toSpaces
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ SimplicialNerve (cornersCategory (underlyingSquare T)).Obj}
    (hs : IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (s ≫ mapOfEnriched (toSpaces T)))
      ((unitSquareTriangle 1 0).map (s ≫ mapOfEnriched (toSpaces T))) := by
  have := CoherentNerve.quasicategory_simplicialNerve
    (C := (cornersCategory (underlyingSquare T)).Obj)
  have : ∀ A B : InfinityCat.Kan.{u}, SSet.KanComplex (sHom A B) := fun A B =>
    have : SSet.KanComplex B.obj := B.property
    inferInstanceAs (SSet.KanComplex ((ihom A.obj).obj B.obj))
  have := CoherentNerve.quasicategory_simplicialNerve (C := InfinityCat.Kan.{u})
  obtain ⟨adj, -⟩ := exists_adjunction_unit (toSpaces T) (ofSpaces T) (cornerUnit T)
    (by
      intro x y d a
      refine Subtype.ext ?_
      rcases x with c | K <;> rcases y with c' | K'
      all_goals first
        | exact (sId_comp (C := SSet.{u}) _).trans (sComp_id (C := SSet.{u}) _).symm
        | exact (congrArg (fun w => sComp w _) (constSimplex_id (C := SSet.{u}) _ d)).trans
            ((sId_comp (C := SSet.{u}) _).trans ((sComp_id (C := SSet.{u}) _).symm.trans
              (congrArg (sComp _) (constSimplex_id (C := SSet.{u}) _ d).symm)))
        | exact (a.2 : False).elim)
    (fun K => 𝟙 K) (isNatural_id _)
    (fun x => by
      refine (Category.comp_id _).trans ?_
      refine (CoherentNerve.underlying_map (S := toSpaces T) (cornerUnit T x)).trans ?_
      rcases x with c | K <;> exact (homEquiv' _ _).symm_apply_eq.2 rfl)
    (fun K => by
      refine (congrArg (_ ≫ ·) ((CoherentNerve.underlying (ofSpaces T)).map_id K)).trans ?_
      exact Category.comp_id _)
  rw [InfinityCat.isPushoutSquare_iff_isColimitCocone] at hs ⊢
  rw [← Category.assoc]
  exact adj.isColimitCocone_comp hs

/-- **Pushout squares of spaces from pushouts of monomorphisms.** -/
theorem exists_isPushoutSquare_spaces {T₀ : Fin 2 × Fin 2 ⥤ SSet.{u}}
    [Mono (cornerMap T₀ (0, 0) (0, 1))] [Mono (cornerMap T₀ (0, 0) (1, 0))]
    (hT₀ : IsPushout (cornerMap T₀ (0, 0) (0, 1)) (cornerMap T₀ (0, 0) (1, 0))
      (cornerMap T₀ (0, 1) (1, 1)) (cornerMap T₀ (1, 0) (1, 1)))
    (τ : T₀ ⟶ underlyingSquare T) (hτ : ∀ c, anodyneExtensions (τ.app c)) :
    ∃ s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u},
      IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        ∀ a b : Fin 2, s.app _ (unitSquareVertex a b) = vertexOf (T.obj (a, b)) := by
  have := CoherentNerve.quasicategory_simplicialNerve (C := (cornersCategory T₀).Obj)
  have := CoherentNerve.quasicategory_simplicialNerve
    (C := (cornersCategory (underlyingSquare T)).Obj)
  obtain ⟨s₀, hs₀, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_isPushoutSquare_cornersNerve T₀ hT₀
  let G := mapOfEnriched (cornersRestriction τ)
  have hG := trivialFibrations_cornersRestriction τ hτ
  have hinj : ∀ v : (SimplicialNerve (cornersCategory (underlyingSquare T)).Obj) _⦋0⦌,
      ∀ c, G.app _ v = vertexOf (corner T₀ c) → v = vertexOf (corner (underlyingSquare T) c) := by
    intro v c hv
    have hv' : v.obj ⟨⟨0⟩⟩ = corner (underlyingSquare T) c :=
      congrArg (fun w : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
        (cornersCategory T₀).Obj => w.obj ⟨⟨0⟩⟩) hv
    rw [CoherentNerve.eq_vertexOf_obj v, hv']
  have := hG (initial.to ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]))
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (initial.to _) (initial.to ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])) G s₀ :=
    ⟨initial.hom_ext _ _⟩
  let s := sq.lift
  have hsG : s ≫ G = s₀ := sq.fac_right
  have hv : ∀ a b : Fin 2,
      s.app _ (unitSquareVertex a b) = vertexOf (corner (underlyingSquare T) (a, b)) := by
    intro a b
    refine hinj _ _ ?_
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hsG]
    fin_cases a <;> fin_cases b
    exacts [h₀₀, h₀₁, h₁₀, h₁₁]
  have hs : IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) := by
    rw [InfinityCat.isPushoutSquare_iff_isColimitCocone] at hs₀ ⊢
    rw [← hsG, ← Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply] at hs₀
    exact (InfinityCat.isColimitCocone_comp_iff_of_trivialFibration hG
      (InfinityCat.ι₁_spanCollapse_comp s)).1 hs₀
  refine ⟨s ≫ mapOfEnriched (toSpaces T), isPushoutSquare_comp_toSpaces T hs, fun a b => ?_⟩
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hv]
  exact CoherentNerve.eq_vertexOf_obj _

end FoundationalLemmas.SigmaInfinity

end
