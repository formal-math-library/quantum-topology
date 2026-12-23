import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.HigherFusion.Ribbon.DirectionLevels

/-!
# The levels of a connected triple Segal space as families over the colours

A triple Segal space that is connected in its first two directions has at the index `(a, b, c)`
the `a * b` copies of its level at `(1, 1, c)`, one for each pair of an edge of the first and an
edge of the second direction.  In pictures the pairs are the gaps in which strands may lie.

## Main definitions

* `HigherFusion.colourEdge k s`: the operator of the pair of edges `s` into the index `k`.
* `HigherFusion.toColourLevels Y k`: the restriction to all pairs.

## Main results

* `HigherFusion.isWeakEquivalence_toColourLevels`
* `HigherFusion.isWeakEquivalence_pi_lift_mkOfSucc`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat

noncomputable section

namespace HigherFusion

/-- In a Segal space whose level of points is weakly contractible a chain is the family of its
edges. -/
theorem isWeakEquivalence_pi_lift_mkOfSucc {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    (h₀ : IsWeakEquivalence (toUnit (Z _⦋0⦌))) :
    ∀ m, IsWeakEquivalence (Pi.lift fun i : Fin m => Z.map (SimplexCategory.mkOfSucc i).op)
  | 0 => by
    let T := ∏ᶜ fun _ : Fin 0 => Z _⦋1⦌
    have : IsIso (toUnit T) :=
      ⟨Pi.lift finZeroElim, Limits.Pi.hom_ext _ _ finZeroElim, toUnit_unique _ _⟩
    refine (isWeakEquivalence_of_isIso (toUnit T)).of_comp_right ?_
    rwa [toUnit_unique (_ ≫ toUnit T) (toUnit _)]
  | m + 1 => by
    have := hZ.1 m
    have := hZ.1 1
    have := hZ.1 0
    have := kanComplex_pi fun _ : Fin m => Z _⦋1⦌
    have h := (isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit h₀
      (hZ.2 m 1)).comp (isWeakEquivalence_tensorHom_of_kanComplex
        (isWeakEquivalence_pi_lift_mkOfSucc hZ h₀ m) (isWeakEquivalence_id (Z _⦋1⦌)))
    let L := fun _ : Fin (m + 1) => Z _⦋1⦌
    let e : (∏ᶜ fun _ : Fin m => Z _⦋1⦌) ⊗ Z _⦋1⦌ ⟶ ∏ᶜ L :=
      Pi.lift (Fin.lastCases (snd _ _) fun i => fst _ _ ≫ Pi.π _ i)
    have : IsIso e := by
      refine ⟨lift (Pi.lift fun i : Fin m => Pi.π L i.castSucc) (Pi.π L (Fin.last m)),
        CartesianMonoidalCategory.hom_ext _ _ (Limits.Pi.hom_ext _ _ fun i => ?_) ?_,
        Limits.Pi.hom_ext _ _ fun i => ?_⟩
      · simp [e, L]
      · simp [e, L]
      · induction i using Fin.lastCases <;> simp [e, L]
    refine (congrArg IsWeakEquivalence ?_).mp (h.comp (isWeakEquivalence_of_isIso e))
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [e, L, Category.assoc, Pi.lift_π, Fin.lastCases_last, tensorHom_snd, lift_snd,
        Category.comp_id]
      refine congrArg (fun f : ⦋1⦌ ⟶ ⦋m + 1⦌ => Z.map f.op)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
      exact funext fun j => Fin.ext (by fin_cases j <;> simp [SimplexCategory.subinterval,
        SimplexCategory.mkOfSucc] <;> first | exact Nat.zero_add m | exact Nat.add_comm 1 m)
    | cast i =>
      simp only [e, L, Category.assoc, Pi.lift_π, Fin.lastCases_castSucc, tensorHom_fst_assoc,
        lift_fst_assoc, ← Functor.map_comp, ← op_comp]
      refine congrArg (fun f : ⦋1⦌ ⟶ ⦋m + 1⦌ => Z.map f.op)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
      exact funext fun j => Fin.ext (by fin_cases j <;> simp [SimplexCategory.subinterval,
        SimplexCategory.mkOfSucc] <;> rfl)

/-- The index `(1, 1, c)` of one colour. -/
abbrev colourIndex (c : SimplexCategory) : Fin 3 → SimplexCategory :=
  ![⦋1⦌, ⦋1⦌, c]

/-- The operator of a pair of edges of the first two directions. -/
def colourEdge (k : Fin 3 → SimplexCategory) (s : Fin (k 0).len × Fin (k 1).len) :
    colourIndex (k 2) ⟶ k :=
  Fin.cases (SimplexCategory.mkOfSucc s.1)
    (Fin.cases (SimplexCategory.mkOfSucc s.2) (Fin.cases (𝟙 (k 2)) fun i => i.elim0))

variable (Y : NUpleSimplicialSpace.{u} 3)

/-- The restriction of a level to the pairs of edges. -/
def toColourLevels (k : Fin 3 → SimplexCategory) :
    Y.obj (op k) ⟶ ∏ᶜ fun _ : Fin (k 0).len × Fin (k 1).len => Y.obj (op (colourIndex (k 2))) :=
  Pi.lift fun s => Y.map (colourEdge k s).op

variable {Y} (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)

/-- A multi-index is its slice at its own entry. -/
def sliceSelf (i : Fin 3) (k : Fin 3 → SimplexCategory) :
    (sliceFunctor i k).obj ⦋(k i).len⦌ ≅ k :=
  Pi.isoMk fun j => eqToIso (by
    by_cases h : j = i
    · subst h
      simp [sliceFunctor]
    · simp [sliceFunctor, h])

include hY hc

/-- **A level of a connected triple Segal space is the family of its colours.** -/
theorem isWeakEquivalence_toColourLevels (k : Fin 3 → SimplexCategory) :
    IsWeakEquivalence (toColourLevels Y k) := by
  let k' : Fin 3 → SimplexCategory := (sliceFunctor 0 k).obj ⦋1⦌
  have hK : ∀ L, SSet.KanComplex (Y.obj (op L)) := fun L => hY.1.kanComplex_obj 0 L
  have h₁ := isWeakEquivalence_pi_lift_mkOfSucc (hY.1 0 k)
    (isWeakEquivalence_toUnit_zero hY hc (k := (sliceFunctor 0 k).obj ⦋0⦌) rfl) (k 0).len
  have h₂ := isWeakEquivalence_pi_lift_mkOfSucc (hY.1 1 k')
    (isWeakEquivalence_toUnit_one_zero hc (k := (sliceFunctor 1 k').obj ⦋0⦌) rfl rfl) (k 1).len
  let l : colourIndex (k 2) ⟶ (sliceFunctor 1 k').obj ⦋1⦌ :=
    Fin.cases (𝟙 ⦋1⦌) (Fin.cases (𝟙 ⦋1⦌) (Fin.cases (𝟙 (k 2)) fun i => i.elim0))
  have : IsIso l := (isIso_pi_iff l).2 fun j => by
    fin_cases j
    · exact inferInstanceAs (IsIso (𝟙 ⦋1⦌))
    · exact inferInstanceAs (IsIso (𝟙 ⦋1⦌))
    · exact inferInstanceAs (IsIso (𝟙 (k 2)))
  let u : Y.obj (op k) ⟶ ∏ᶜ fun _ : Fin (k 0).len => Y.obj (op k') :=
    Pi.lift fun i =>
      Y.map ((sliceFunctor 0 k).map (SimplexCategory.mkOfSucc i) ≫ (sliceSelf 0 k).hom).op
  let v : Y.obj (op k') ⟶ ∏ᶜ fun _ : Fin (k 1).len => Y.obj (op (colourIndex (k 2))) :=
    Pi.lift fun j =>
      Y.map (l ≫ (sliceFunctor 1 k').map (SimplexCategory.mkOfSucc j) ≫ (sliceSelf 1 k').hom).op
  have hu : IsWeakEquivalence u := by
    refine (congrArg IsWeakEquivalence ?_).mp
      ((isWeakEquivalence_of_isIso (Y.map (sliceSelf 0 k).hom.op)).comp h₁)
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ i)).trans ?_)
    exact (Y.map_comp _ _).symm.trans (Pi.lift_π (fun i => Y.map
      ((sliceFunctor 0 k).map (SimplexCategory.mkOfSucc i) ≫ (sliceSelf 0 k).hom).op) i).symm
  have hv : IsWeakEquivalence v := by
    have hZ₁ : ∀ _ : Fin (k 1).len, SSet.KanComplex ((Y.slice 1 k').obj (op ⦋1⦌)) :=
      fun _ => (hY.1 1 k').1 1
    refine (congrArg IsWeakEquivalence ?_).mp
      ((isWeakEquivalence_of_isIso (Y.map (sliceSelf 1 k').hom.op)).comp (h₂.comp
        (@isWeakEquivalence_pi_map _ _ _ _ hZ₁ (fun _ => hK _) _ fun _ : Fin (k 1).len =>
          isWeakEquivalence_of_isIso (Y.map l.op : (Y.slice 1 k').obj (op ⦋1⦌) ⟶ _))))
    refine Limits.Pi.hom_ext _ _ fun j => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Pi.map_π _ j)).trans (Pi.lift_π_assoc _ j _)))).trans ?_)
    refine ((congrArg (_ ≫ ·) (Y.map_comp _ _).symm).trans (Y.map_comp _ _).symm).trans
      (Eq.trans ?_ (Pi.lift_π (fun j => Y.map (l ≫
        (sliceFunctor 1 k').map (SimplexCategory.mkOfSucc j) ≫ (sliceSelf 1 k').hom).op) j).symm)
    exact congrArg Y.map (Category.assoc _ _ _).symm
  let X := fun s : Fin (k 0).len × Fin (k 1).len => Y.obj (op (colourIndex (k 2)))
  let g : (∏ᶜ fun _ : Fin (k 0).len => ∏ᶜ fun _ : Fin (k 1).len => Y.obj (op (colourIndex (k 2))))
      ⟶ ∏ᶜ X :=
    Pi.lift fun s => Pi.π _ s.1 ≫ Pi.π _ s.2
  have : IsIso g := ⟨Pi.lift fun i => Pi.lift fun j => Pi.π X (i, j),
    Limits.Pi.hom_ext _ _ fun i => Limits.Pi.hom_ext _ _ fun j => by simp [g, X],
    Limits.Pi.hom_ext _ _ fun s => by simp [g, X]⟩
  have := fun _ : Fin (k 1).len => hK (colourIndex (k 2))
  refine (congrArg IsWeakEquivalence ?_).mp
    ((hu.comp (@isWeakEquivalence_pi_map _ _ _ _ (fun _ => hK k')
      (fun _ => kanComplex_pi _) _ fun _ => hv)).comp (isWeakEquivalence_of_isIso g))
  refine Limits.Pi.hom_ext _ _ fun s => ?_
  simp only [u, v, g, X, toColourLevels, Category.assoc, Pi.lift_π, Pi.map_π_assoc,
    Pi.lift_π_assoc, ← Functor.map_comp, ← op_comp]
  refine congrArg (fun f : colourIndex (k 2) ⟶ k => Y.map f.op) (funext fun j => ?_)
  fin_cases j <;> rfl

end HigherFusion

end
