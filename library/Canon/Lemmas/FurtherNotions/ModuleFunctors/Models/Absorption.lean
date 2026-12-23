import Canon.Lemmas.FurtherNotions.ModuleFunctors.CutSteps
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Models.FirstObject

/-!
# The steps at which the points of a marked set are absorbed

Along a chain `S₀ → ⋯ → Sₙ` of sets with a marked point every point of `S₀` is sent to the marked
point from some step on, or never.  This is a map from `S₀` to the set of steps of `[n]`, natural in
the chain, and no point of `S₀` goes to the marked one.

## Main definitions and results

* `FurtherNotions.absorption`: the step at which a point is absorbed.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace FurtherNotions

/-- The dimension of a simplex, with the order of the vertices reversed, as a functor. -/
def reversedShape (X : SSet.{u}) : X.Elements ⥤ (DeltaN.{u} 1)ᵒᵖ where
  obj c := op (DeltaN.of fun _ => c.1.unop)
  map {c c'} f := Quiver.Hom.op (X := DeltaN.of fun _ => c'.1.unop)
    (Y := DeltaN.of fun _ => c.1.unop) fun _ => SimplexCategory.rev.map f.1.unop
  map_id c := congrArg Quiver.Hom.op (funext fun _ => SimplexCategory.rev.map_id c.1.unop)
  map_comp f g := congrArg Quiver.Hom.op
    (funext fun _ => SimplexCategory.rev.map_comp g.1.unop f.1.unop)

/-- A point of the first set of a chain is absorbed at `i` if it is sent to the marked point
there. -/
def IsAbsorbed {n : ℕ} (F : ComposableArrows (MarkedFin.{u} Unit) n) (p : Fin (F.obj 0).card)
    (i : Fin (n + 1)) : Prop :=
  F.map (homOfLE (Fin.zero_le i)) p = MarkedPos.marked ()

/-- Once absorbed a point stays absorbed. -/
theorem IsAbsorbed.mono {n : ℕ} {F : ComposableArrows (MarkedFin.{u} Unit) n}
    {p : Fin (F.obj 0).card} {i j : Fin (n + 1)} (h : IsAbsorbed F p i) (hij : i ≤ j) :
    IsAbsorbed F p j := by
  rw [IsAbsorbed, show homOfLE (Fin.zero_le j) = homOfLE (Fin.zero_le i) ≫ homOfLE hij from rfl,
    F.map_comp, MarkedFin.comp_apply, h]
  rfl

/-- No point is absorbed at the beginning. -/
theorem not_isAbsorbed_zero {n : ℕ} {F : ComposableArrows (MarkedFin.{u} Unit) n}
    {p : Fin (F.obj 0).card} : ¬ IsAbsorbed F p 0 := fun h =>
  nomatch (congrFun (F.map_id 0) p).symm.trans h

/-- The step after which a point is absorbed exists. -/
theorem exists_absorption (c : (nerve (MarkedFin.{u} Unit)).Elements) (p : Fin (c.2.obj 0).card) :
    ∃ x, ∀ v : Fin (c.1.unop.len + 1), IsAfter (DeltaN.of.{u} fun _ => c.1.unop) x v ↔
      IsAbsorbed c.2 p v.rev :=
  exists_isAfter (DeltaN.of fun _ => c.1.unop) fun _ _ hvw h => h.mono (Fin.rev_le_rev.2 hvw)

/-- **The step at which a point of the first set of a chain is absorbed**, natural in the chain. -/
def absorption : firstObject (MarkedFin.{u} Unit) ⟶ reversedShape _ ⋙ MarkedFin.cut where
  app c := fun p => (exists_absorption c p).choose
  naturality {c c'} f := by
    obtain ⟨l, F⟩ := c'
    obtain ⟨θ, hθ⟩ := f
    dsimp only at θ hθ
    change (nerve _).map θ c.2 = F at hθ
    subst hθ
    funext p
    refine isAfter_ext (X := DeltaN.of.{u} fun _ => l.unop) fun v => ?_
    let c' : (nerve (MarkedFin.{u} Unit)).Elements := ⟨l, (nerve _).map θ c.2⟩
    let ψ := (reversedShape.{u} _).map (⟨θ, rfl⟩ : c ⟶ c')
    have hv : ((ψ.unop 0).toOrderHom v).rev = θ.unop.toOrderHom v.rev := Fin.rev_rev _
    refine Iff.trans ?_ ((Iff.of_eq (congrArg (IsAbsorbed c.2 p) hv)).symm.trans
      (((exists_absorption c p).choose_spec _).symm.trans (isAfter_cut_map ψ.unop _ v).symm))
    let g : c'.2.obj 0 ⟶ MarkedFin.cut.obj (op (DeltaN.of fun _ => l.unop)) :=
      fun p => (exists_absorption c' p).choose
    have h₁ : ((firstObject _).map (⟨θ, rfl⟩ : c ⟶ c') ≫ g) p =
        MarkedPos.bind (c.2.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) p) g :=
      congrArg (fun m => (m ≫ g) p) (Category.comp_id _)
    refine (Iff.of_eq (congrArg (fun x => IsAfter (DeltaN.of fun _ => l.unop) x v) h₁)).trans ?_
    have h₂ : IsAbsorbed c.2 p (θ.unop.toOrderHom v.rev) ↔
        MarkedPos.bind (c.2.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) p)
          (c'.2.map (homOfLE (Fin.zero_le v.rev))) = MarkedPos.marked () := by
      refine Iff.of_eq (congrArg (· = MarkedPos.marked ()) ?_)
      exact congrFun (c.2.map_comp (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))
        (homOfLE (θ.unop.toOrderHom.monotone (Fin.zero_le v.rev)))) p
    refine Iff.trans ?_ h₂.symm
    generalize c.2.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) p = x
    match x with
    | .base => exact iff_of_false id nofun
    | .marked _ => exact iff_of_true trivial rfl
    | .elem j => exact (exists_absorption c' j).choose_spec v

/-- The vertices before the step at which a point is absorbed. -/
theorem isAfter_absorption (c : (nerve (MarkedFin.{u} Unit)).Elements) (p : Fin (c.2.obj 0).card)
    (v : Fin (c.1.unop.len + 1)) :
    IsAfter (DeltaN.of.{u} fun _ => c.1.unop) (absorption.app c p) v ↔ IsAbsorbed c.2 p v.rev :=
  (exists_absorption c p).choose_spec v

/-- No point is sent to the marked one. -/
theorem absorption_ne_marked (c : (nerve (MarkedFin.{u} Unit)).Elements)
    (p : Fin (c.2.obj 0).card) : absorption.app c p ≠ MarkedPos.marked () := fun h =>
  not_isAbsorbed_zero (Fin.rev_last c.1.unop.len ▸
    (isAfter_absorption c p (Fin.last _)).1 (isAfter_last_iff.2 h))

/-- The image in the first interval of a chain of the last vertex of the `i`-th one. -/
def lastVertex {n : ℕ} (F : ComposableArrows (DeltaN.{u} 1)ᵒᵖ n) (i : Fin (n + 1)) :
    Fin (((F.obj 0).unop.shape 0).len + 1) :=
  ((F.map (homOfLE (Fin.zero_le i))).unop 0).toOrderHom (Fin.last _)

/-- The last vertices move down along the chain. -/
theorem lastVertex_le {n : ℕ} (F : ComposableArrows (DeltaN.{u} 1)ᵒᵖ n) {i j : Fin (n + 1)}
    (hij : i ≤ j) : lastVertex F j ≤ lastVertex F i := by
  have h : F.map (homOfLE (Fin.zero_le j)) =
      F.map (homOfLE (Fin.zero_le i)) ≫ F.map (homOfLE hij) :=
    F.map_comp (homOfLE (Fin.zero_le i)) (homOfLE hij)
  rw [lastVertex, h]
  exact ((F.map (homOfLE (Fin.zero_le i))).unop 0).toOrderHom.monotone (Fin.le_last _)

/-- Along a chain of intervals, the images of the last vertices in the first interval: a map to it
from the interval of the chain reversed. -/
def lastVertices : firstObject (DeltaN.{u} 1)ᵒᵖ ⟶ reversedShape _ where
  app c := Quiver.Hom.op (X := DeltaN.of fun _ => c.1.unop) (Y := (c.2.obj 0).unop) fun k =>
    SimplexCategory.Hom.mk
      { toFun := fun v => Fin.cast (by rw [Subsingleton.elim k 0]) (lastVertex c.2 v.rev)
        monotone' := fun v w hvw => lastVertex_le c.2 (Fin.rev_le_rev.2 hvw) }
  naturality {c c'} f := by
    obtain ⟨l, F⟩ := c'
    obtain ⟨θ, hθ⟩ := f
    dsimp only at θ hθ
    change (nerve _).map θ c.2 = F at hθ
    subst hθ
    refine (congrArg (· ≫ _) (Category.comp_id _)).trans (Quiver.Hom.unop_inj (funext fun k =>
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => ?_))))
    obtain rfl : k = 0 := Subsingleton.elim _ _
    have h := c.2.map_comp (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))
      (homOfLE (θ.unop.toOrderHom.monotone (Fin.zero_le v.rev)))
    have hv : θ.unop.toOrderHom v.rev = ((SimplexCategory.rev.map θ.unop).toOrderHom v).rev :=
      (Fin.rev_rev _).symm
    refine (congrArg (fun m => (Quiver.Hom.unop m 0).toOrderHom (Fin.last _)) h.symm).trans ?_
    exact congrArg (lastVertex c.2) hv

end FurtherNotions
