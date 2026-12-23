import Canon.Lemmas.InfinityCat.Stable.ConeConverse
import Canon.Lemmas.InfinityCat.Stable.ConeSquare
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.SquaresOpposite
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Pullback squares are final over their cospans

The two sides of the square into its last corner form a cospan. Reversal of simplices, with the
exchange of the two coordinates of the square, carries the cospan to the span, so a pullback square
is final over the restriction of diagrams to the cospan, and a quasicategory whose opposite has
finite colimits has a pullback square over every cospan.

## Main results

* `FoundationalLemmas.Spectrification.isFinalOver_pre_squareCospan`: pullback squares are final
  over cospans.
* `FoundationalLemmas.Spectrification.exists_pullbackSquare_extension`: every cospan extends to one.
* `FoundationalLemmas.Spectrification.isPullbackSquare_snd`, `isPullbackSquare_fst`: degenerate
  squares.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat

noncomputable section

namespace FoundationalLemmas.Spectrification

open SSet

variable {C : SSet.{u}}

/-- The two sides of the square into its last corner. -/
def squareCospan : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj _ := {x | (∀ l, stdSimplex.asOrderHom x.1 l = 1) ∨ ∀ l, stdSimplex.asOrderHom x.2 l = 1}
  map φ _ hx := hx.imp (fun h l => h (φ.unop.toOrderHom l)) fun h l => h (φ.unop.toOrderHom l)

/-- A map to an opposite, restricted to simplicial subsets. -/
def opRestrict {X Y : SSet.{u}} (R : X ⟶ Y.op) (A : X.Subcomplex) (B : Y.Subcomplex)
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d), x ∈ A.obj d →
      opObjEquiv (R.app d x) ∈ B.obj (op (SimplexCategory.rev.obj d.unop))) :
    (A : SSet.{u}) ⟶ (B : SSet.{u}).op where
  app d := ↾fun x => opObjEquiv.symm ⟨opObjEquiv (R.app d x.1), h d x.1 x.2⟩
  naturality d d' φ := ConcreteCategory.hom_ext _ _ fun x => by
    refine congrArg opObjEquiv.symm (Subtype.ext ?_)
    exact congrArg opObjEquiv (NatTrans.naturality_apply R φ x.1)

/-- Reversal carries the span to the cospan. -/
theorem squareReverse_mem_squareCospan (d : SimplexCategoryᵒᵖ)
    (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d) (hx : x ∈ squareSpan.obj d) :
    opObjEquiv (squareReverse.app d x) ∈
      squareCospan.obj (op (SimplexCategory.rev.obj d.unop)) := by
  rcases hx with h | h
  · exact Or.inr fun l => congrArg Fin.rev (h l.rev)
  · exact Or.inl fun l => congrArg Fin.rev (h l.rev)

/-- Reversal carries the cospan to the span. -/
theorem squareReverse_mem_squareSpan (d : SimplexCategoryᵒᵖ)
    (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d) (hx : x ∈ squareCospan.obj d) :
    opObjEquiv (squareReverse.app d x) ∈
      squareSpan.obj (op (SimplexCategory.rev.obj d.unop)) := by
  rcases hx with h | h
  · exact Or.inr fun l => congrArg Fin.rev (h l.rev)
  · exact Or.inl fun l => congrArg Fin.rev (h l.rev)

/-- Reversing a square twice gives it back. -/
theorem squareReverse_reverse (d : SimplexCategoryᵒᵖ)
    (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d) :
    opObjEquiv (squareReverse.app _ (opObjEquiv (squareReverse.app d x))) = x := by
  refine Prod.ext ?_ ?_ <;>
  · refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))

/-- The reversal of a square times a simplex, the coordinates of the square exchanged. -/
def squareFamilyReverse (m : ℕ) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[m] ⟶
    (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[m]).op :=
  lift (fst _ _ ≫ squareReverse) (snd _ _ ≫ (stdSimplexOpIso m).inv) ≫ opPair _ _

/-- Reversal of families keeps the boundary and carries `S` into `S'` when that of squares
does. -/
theorem squareFamilyReverse_mem {S S' : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex}
    (hS : ∀ d x, x ∈ S.obj d →
      opObjEquiv (squareReverse.app d x) ∈ S'.obj (op (SimplexCategory.rev.obj d.unop)))
    {m : ℕ} (d : SimplexCategoryᵒᵖ) (x : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[m]).obj d)
    (hx : x ∈ (S.unionProd (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)).obj d) :
    opObjEquiv ((squareFamilyReverse m).app d x) ∈
      (S'.unionProd (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)).obj
        (op (SimplexCategory.rev.obj d.unop)) := by
  rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
  · refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl fun hs => h fun i => ?_)
    obtain ⟨l, hl⟩ := hs i.rev
    exact ⟨l.rev, Fin.rev_injective hl⟩
  · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hS d x.1 h))

/-- Reversing a family of squares twice gives it back. -/
theorem squareFamilyReverse_reverse {m : ℕ} (d : SimplexCategoryᵒᵖ)
    (x : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[m]).obj d) :
    opObjEquiv ((squareFamilyReverse m).app _ (opObjEquiv ((squareFamilyReverse m).app d x))) =
      x := by
  refine Prod.ext (squareReverse_reverse d x.1) (SSet.stdSimplex.ext _ _ fun l => ?_)
  exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))

/-- A family of squares given on the cospan and over a boundary extends when the square at the
last vertex is a pullback square. -/
theorem exists_extension_squareCospan [Quasicategory C] {n : ℕ}
    (f : (squareCospan.unionProd (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C)
    {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hf : lift (𝟙 _) (const (boundaryVertex n (Fin.last _))) ≫
      Subcomplex.unionProd.ι₁ _ _ ≫ f = z)
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] ⟶ C,
      (squareCospan.unionProd (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).ι ≫ F = f := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  let g := opRestrict (squareFamilyReverse (n + 1)) _ _
    (squareFamilyReverse_mem squareReverse_mem_squareCospan) ≫ opFunctor.map f
  obtain ⟨G, hG⟩ := isInitialExtension_iff_unionProd.1
    ((isPushoutSquare_iff_isInitialExtension _).1 ((isPullbackSquare_iff_opSquare z).1 hz)) n g
    (by
      subst hf
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
      refine congrArg opObjEquiv.symm (congrArg (f.app _) (Subtype.ext (Prod.ext rfl ?_)))
      exact SSet.stdSimplex.ext _ _ fun _ => Fin.rev_zero _)
  refine ⟨squareFamilyReverse (n + 1) ≫ opFunctor.map G ≫
    opFunctorCompOpFunctorIso.hom.app C, ?_⟩
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have e := congrArg (fun φ => φ.app _
    ⟨_, squareFamilyReverse_mem squareReverse_mem_squareSpan d x.1 x.2⟩) hG
  refine (congrArg (fun v => opObjEquiv (opObjEquiv v)) e).trans ?_
  exact congrArg (f.app d) (Subtype.ext (squareFamilyReverse_reverse d x.1))

/-- **A pullback square is final over the restriction of diagrams to its cospan.** -/
theorem isFinalOver_pre_squareCospan [Quasicategory C] (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsFinalOver ((MonoidalClosed.pre squareCospan.ι).app C) (homVertexEquiv _ C z) := by
  intro n σ τ hστ hlast
  obtain ⟨f, h₁, h₂⟩ := exists_uncurried_pair _ σ τ hστ
  obtain ⟨F, hF⟩ := exists_extension_squareCospan f (z := z) (by
    rw [homVertexEquiv_symm_app_of_unionProd h₁, hlast, Equiv.symm_apply_apply]) hz
  exact ⟨MonoidalClosed.curry F, lift_of_uncurried_extension h₁ h₂ hF⟩

/-- A square that does not depend on its first coordinate is a pullback square. -/
theorem isPullbackSquare_snd [Quasicategory C] (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (snd (Δ[1] : SSet.{u}) Δ[1] ≫ e))
      ((unitSquareTriangle 1 0).map (snd (Δ[1] : SSet.{u}) Δ[1] ≫ e)) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  rw [isPullbackSquare_iff_opSquare]
  have h : opSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ e) =
      fst _ _ ≫ intervalReverse ≫ opFunctor.map e := by
    ext d x
    rfl
  rw [h]
  exact (isPushoutSquareMap_iff _).1 (isPushoutSquareMap_fst _)

/-- A square that does not depend on its second coordinate is a pullback square. -/
theorem isPullbackSquare_fst [Quasicategory C] (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e))
      ((unitSquareTriangle 1 0).map (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e)) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  rw [isPullbackSquare_iff_opSquare]
  have h : opSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) =
      snd _ _ ≫ intervalReverse ≫ opFunctor.map e := by
    ext d x
    rfl
  rw [h]
  exact (isPushoutSquareMap_iff _).1 (isPushoutSquareMap_snd _)

/-- **A quasicategory whose opposite has finite colimits has a pullback square over every
cospan.** -/
theorem exists_pullbackSquare_extension [Quasicategory C] (hC : HasFiniteColimits C.op)
    (c : (squareCospan : SSet.{u}) ⟶ C) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, squareCospan.ι ≫ z = c ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨h, x, hp, hh⟩ := hasColimitsOfShape_of_hasFiniteColimits hC (squareSpan : SSet.{u})
    (opRestrict squareReverse _ _ squareReverse_mem_squareCospan ≫ opFunctor.map c)
  obtain ⟨w, hw, -, hpush⟩ := exists_pushoutSquare hh
  have hww := opSquare_comp_opFunctorCompOpFunctorIso w
  refine ⟨opSquare w ≫ opFunctorCompOpFunctorIso.hom.app C, ?_,
    (isPullbackSquare_iff_opSquare _).2 (by rwa [hww])⟩
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_)
  have e := congrArg (fun φ => φ.app _ ⟨_, squareReverse_mem_squareSpan d a.1 a.2⟩) (hw.trans hp)
  refine (congrArg (fun v => opObjEquiv (opObjEquiv v)) e).trans ?_
  exact congrArg (c.app d) (Subtype.ext (squareReverse_reverse d a.1))

end FoundationalLemmas.Spectrification
