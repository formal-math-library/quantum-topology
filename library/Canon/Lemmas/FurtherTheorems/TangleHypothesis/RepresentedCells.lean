import Canon.CobordismLurie.FunctorCategory
import Canon.CobordismLurie.UncollapsedFun
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.FunctorsToNatDelooping

/-!
# Maps out of the products with the represented multi-simplicial sets

The levels of the functor category are the coherent maps out of the products with the walking
cells.  With the represented `n`-uple simplicial sets in their place one gets the category of
functors of `n`-uple categories, which is not constant in the directions after a `0`: for the
walking arrow in the first of two directions and the double delooping of the natural numbers there
is one functor, but the squares between it and itself are the natural numbers.

## Main definitions and results

* `FurtherTheorems.TangleHypothesis.representedHom A C`.
* `FurtherTheorems.TangleHypothesis.not_isNFoldSegal_representedHom`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

universe u

namespace FurtherTheorems.TangleHypothesis

/-- The coherent maps from the products of `A` with the represented `n`-uple simplicial sets to
`C`. -/
def representedHom {n : ℕ} (A C : NUpleSimplicialSpace.{u} n) : NUpleSimplicialSpace.{u} n where
  obj k := coherentNat (A ⊗ (CobordismLurie.representableFunctor.{u} n).obj k.unop) C
  map f := coherentNat.precomp (A ◁ (CobordismLurie.representableFunctor.{u} n).map f.unop) C
  map_id k := by
    rw [unop_id, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
      coherentNat.precomp_id]
  map_comp f g := by
    rw [unop_comp, CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
      coherentNat.precomp_comp]

/-- The shape of an arrow in the first of two directions. -/
abbrev firstArrow : Fin 2 → SimplexCategory
  | 0 => ⦋1⦌
  | 1 => ⦋0⦌

/-- The shape of an arrow in the second of two directions. -/
abbrev secondArrow : Fin 2 → SimplexCategory
  | 0 => ⦋0⦌
  | 1 => ⦋1⦌

/-- The shape of a square. -/
abbrev square : Fin 2 → SimplexCategory := fun _ => ⦋1⦌

/-- A cell of the square with the given sides. -/
def join {l : Fin 2 → SimplexCategory} (f : l ⟶ firstArrow) (g : l ⟶ secondArrow) : l ⟶ square
  | 0 => f 0
  | 1 => g 1

/-- Cells of the square restrict as their sides do. -/
theorem join_comp {l l' : Fin 2 → SimplexCategory} (u : l' ⟶ l) (f : l ⟶ firstArrow)
    (g : l ⟶ secondArrow) : join (u ≫ f) (u ≫ g) = u ≫ join f g := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

/-- The cells of the square. -/
def joinMap : (CobordismLurie.representableFunctor.{0} 2).obj firstArrow ⊗
    (CobordismLurie.representableFunctor.{0} 2).obj secondArrow ⟶
      (CobordismLurie.representableFunctor.{0} 2).obj square where
  app l :=
    { app := fun q => ↾fun c => ULift.up (join c.1.down c.2.down)
      naturality := fun _ _ _ => rfl }
  naturality l l' u := by
    ext q ⟨⟨a⟩, ⟨b⟩⟩
    exact congrArg ULift.up (join_comp u.unop a b)

/-- The first side of the square. -/
def firstSide : square ⟶ firstArrow
  | 0 => 𝟙 _
  | 1 => SimplexCategory.isTerminalZero.from _

/-- The second side of the square. -/
def secondSide : square ⟶ secondArrow
  | 0 => SimplexCategory.isTerminalZero.from _
  | 1 => 𝟙 _

/-- The square has its two sides. -/
theorem join_sides : join firstSide secondSide = 𝟙 square := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

/-- The endomorphism of the square that forgets the second direction. -/
def collapse : square ⟶ square
  | 0 => 𝟙 _
  | 1 => SimplexCategory.const _ _ 0

/-- The first side forgets the second direction. -/
theorem collapse_firstSide : collapse ≫ firstSide = firstSide := by
  funext i
  match i with
  | 0 => exact Category.comp_id (𝟙 (⦋1⦌ : SimplexCategory))
  | 1 => exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- A square of functors to the delooping that is not degenerate in its second direction, given by a
map `j` from the product of two represented multi-simplicial sets to the cube. -/
theorem not_isWeakEquivalence_map {n : ℕ} {F K : Fin n → SimplexCategory}
    (j : (CobordismLurie.representableFunctor.{0} n).obj F ⊗
      (CobordismLurie.representableFunctor.{0} n).obj K ⟶
        (CobordismLurie.representableFunctor.{0} n).obj fun _ => ⦋1⦌)
    (a : (fun _ => ⦋1⦌) ⟶ F) (b : (fun _ => ⦋1⦌) ⟶ K)
    (hj : (j.app (op fun _ => ⦋1⦌)).app (op ⦋0⦌) (ULift.up a, ULift.up b) = ULift.up (𝟙 _))
    (i : Fin n) (c : (fun _ : Fin n => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋1⦌)
    (hc : c i = SimplexCategory.const _ _ 0) (hca : c ≫ a = a) (g : K ⟶ zeroIndex n) :
    ¬ IsWeakEquivalence ((representedHom
      ((CobordismLurie.representableFunctor.{0} n).obj F) (natDelooping n)).map g.op) := by
  let R := CobordismLurie.representableFunctor.{0} n
  intro h
  let W : ((representedHom (R.obj F) (natDelooping n)).obj (op K)) _⦋0⦌ :=
    coherentNat.ofNatTrans (j ≫ (CobordismLurie.cellQuotient.{0} n).app _ ≫ oneCell n)
  obtain ⟨Z, hZ⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk W)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective Z
  let v : ((R.obj F ⊗ R.obj K).obj (op fun _ => ⦋1⦌)) _⦋0⦌ := ⟨ULift.up a, ULift.up b⟩
  let v₀ : ((R.obj F ⊗ R.obj (zeroIndex n)).obj (op fun _ => ⦋1⦌)) _⦋0⦌ :=
    ⟨ULift.up a, ULift.up (toZero _)⟩
  let ev : (representedHom (R.obj F) (natDelooping n)).obj (op K) ⟶
      (natDelooping n).obj (op fun _ => ⦋1⦌) := coherentNat.evalAt (op fun _ => ⦋1⦌) v
  have h1 : ev.app _ W = fun _ => (1 : ℕ) := by
    refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_
    refine (congrArg (fun t => ((CobordismLurie.cellQuotient.{0} n).app (fun _ => ⦋1⦌) ≫
      oneCell n).app (op fun _ => ⦋1⦌) |>.app (op ⦋0⦌) t) hj).trans ?_
    exact Functor.map_id_apply (cellTuples (𝟭 (Fin n → SimplexCategory))) (op fun _ => ⦋1⦌) _
  have h2 : (representedHom (R.obj F) (natDelooping n)).map g.op ≫ ev =
      coherentNat.evalAt (op fun _ => ⦋1⦌) v₀ ≫ (natDelooping n).map c.op := by
    refine (coherentNat.precomp_evalAt _ _ _).trans (Eq.trans ?_
      (coherentNat.evalAt_map c.op (hasConstantPaths_discrete _) _))
    refine congrArg (coherentNat.evalAt (op fun _ => ⦋1⦌)) (Prod.ext ?_ ?_)
    · exact congrArg ULift.up hca.symm
    · exact congrArg ULift.up (funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _)
  have h3 : ev.app _ W = ((natDelooping n).map c.op).app _
      ((coherentNat.evalAt _ v₀).app _ Z) :=
    (congrArg (discreteHomEquiv ev) hZ).symm.trans
      (congrArg (fun g => g.app (op ⦋0⦌) Z) h2)
  exact oneTuple_ne_zeroTuple n (h1.symm.trans (h3.trans (map_eq_zeroTuple c (i := i) hc _)))

/-- Out of the represented multi-simplicial sets the functors to an `(∞, n)`-category need not form
one. -/
theorem not_isNFoldSegal_representedHom : ¬ IsNFoldSegal (representedHom
    ((CobordismLurie.representableFunctor.{0} 2).obj firstArrow) (natDelooping 2)) := by
  intro h
  have key : ∀ {K K₀ : Fin 2 → SimplexCategory} (_ : K = secondArrow) (_ : K₀ = zeroIndex 2)
      (g : K ⟶ K₀), ¬ IsWeakEquivalence ((representedHom
        ((CobordismLurie.representableFunctor.{0} 2).obj firstArrow)
          (natDelooping 2)).map g.op) := by
    rintro _ _ rfl rfl g
    exact not_isWeakEquivalence_map joinMap firstSide secondSide (congrArg ULift.up join_sides) 1
      collapse rfl collapse_firstSide g
  refine key ?_ ?_ _ (h.2 0 (fun _ => ⦋0⦌) secondArrow)
  · funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  · funext i
    match i with
    | 0 => rfl
    | 1 => rfl

end FurtherTheorems.TangleHypothesis
