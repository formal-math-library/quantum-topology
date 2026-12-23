import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor

/-!
# Universal arrows between tuples

Let `R` be a map of categories of operators and `G` a class of colours of the target, closed
under tensor products, on which tensor products of universal arrows to `R` are universal.  An
arrow from a tuple of colours in `G` to a value of `R` is universal among vertical arrows as soon
as its components are universal, and then so are its transports along coCartesian arrows.  This
is what makes the left adjoints of `R` on the fibres a left adjoint relative to pointed finite
sets (Lurie, *Higher algebra*, Proposition 7.3.2.6 and Example 7.3.2.8).

## Main definitions and results

* `LanglandsSpectral.IsMonoidalClass`: such classes.
* `LanglandsSpectral.HasTargetsIn`, `LanglandsSpectral.hasTargetsIn_of_tuple`: tuples in a class.
* `LanglandsSpectral.IsVerticallyUniversal.transport`: universality is kept by transport.
-/

universe w u u' v v'

open CategoryTheory
open InfinityCat InfinityCat.Operators

namespace LanglandsSpectral

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {P' : E' ⥤ FinPtd.{w}}

section Selections

variable {n : ℕ}

/-- The selection of the points of a set. -/
def pointsSelection (T : Finset (Fin n)) : FinPtd.of.{w} n ⟶ FinPtd.of 1 :=
  fun k => if k ∈ T then some (0 : Fin 1) else none

/-- Every selection is that of a set of points. -/
theorem exists_pointsSelection_eq (φ : FinPtd.of.{w} n ⟶ FinPtd.of 1) :
    ∃ T, pointsSelection T = φ := by
  classical
  refine ⟨(Finset.univ : Finset (Fin n)).filter fun k : Fin n => φ k ≠ none,
    funext fun (k : Fin n) => ?_⟩
  show (if k ∈ _ then _ else _) = φ k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split
  · rename_i h
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
    rw [hj]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  · rename_i h
    exact (not_not.1 h).symm

/-- The selection of no point is that of the empty set. -/
theorem pointsSelection_empty : pointsSelection (∅ : Finset (Fin n)) = noPoint (FinPtd.of.{w} n) :=
  funext fun k : Fin n => if_neg (Finset.notMem_empty k)

/-- A point joined to a set joins the selections. -/
theorem pointsSelection_insert (i : Fin n) (T : Finset (Fin n)) :
    pointsSelection.{w} (insert i T) = union (FinPtd.rho n i) (pointsSelection T) := by
  funext (k : Fin n)
  show (if k ∈ insert i T then some (0 : Fin 1) else none) =
    (if k = i then some (0 : Fin 1) else none).or (if k ∈ T then some (0 : Fin 1) else none)
  by_cases hk : k = i <;> simp [hk]

/-- A point outside a set meets it nowhere. -/
theorem disjoint_rho_pointsSelection {i : Fin n} {T : Finset (Fin n)} (hi : i ∉ T) :
    InfinityCat.Operators.Disjoint (FinPtd.rho.{w} n i) (pointsSelection T) := by
  intro (k : Fin n)
  show (if k = i then some (0 : Fin 1) else none) = none ∨
    (if k ∈ T then some (0 : Fin 1) else none) = none
  by_cases hk : k = i <;> simp [hk, hi]

/-- An operation with a given selection lifts it. -/
theorem isHomLift_of_selection {a : E} {x : Colour P} {f : a ⟶ x.1} {m : FinPtd.{w}}
    (ha : P.obj a = m) {φ : m ⟶ FinPtd.of 1} (h : selection f = eqToHom ha ≫ φ) :
    P.IsHomLift φ f := by
  refine IsHomLift.of_fac' P _ _ ha x.2 ?_
  rw [← Category.assoc, ← h]
  simp [selection]

/-- An object over `{*, 1, …, n}` is a tuple of colours. -/
theorem exists_projections (hP : IsOperatorCategory P) {a : E} (ha : P.obj a = FinPtd.of n) :
    ∃ (c : Fin n → Colour P) (π : ∀ i, a ⟶ (c i).1), IsOperatorTuple P π :=
  ⟨_, fun i => liftOp hP a (eqToHom ha ≫ FinPtd.rho n i), fun _ =>
    (isUniversalArrow_liftOp hP a _).isStronglyCocartesian
      (isHomLift_of_selection ha (selection_liftOp hP a _))⟩

/-- The image of a tuple is a tuple. -/
theorem isOperatorTuple_op (R : OperatorMap P P') {a : E} {c : Fin n → Colour P}
    {π : ∀ i, a ⟶ (c i).1} (hπ : IsOperatorTuple P π) (ha : P.obj a = FinPtd.of n) :
    IsOperatorTuple P' (x := fun i => (R.colour (c i)).1) fun i => R.op (π i) := fun i =>
  (R.preservesUniversal _ (hπ.isUniversalArrow i)).isStronglyCocartesian
    (isHomLift_of_selection ((R.obj_eq a).trans ha) (by
      rw [selection_op, selection_proj hπ ha i, eqToHom_trans_assoc]))

end Selections

/-- An arrow of colours to a value of a map of categories of operators through which all such
arrows factor uniquely. -/
def IsUniversalColourArrow (R : OperatorMap P P') {A : Colour P'} {X : Colour P}
    (η : A ⟶ R.colour X) : Prop :=
  ∀ (W : Colour P) (g : A ⟶ R.colour W), ∃! κ : X ⟶ W, η.1 ≫ R.functor.map κ.1 = g.1

/-- It is a universal arrow to the functor of colours. -/
theorem isUniversalArrowTo_colourFunctor_iff (hP : IsOperatorCategory P)
    (hP' : IsOperatorCategory P') (R : OperatorMap P P') {A : Colours hP'} {X : Colours hP}
    (η : A ⟶ (colourFunctor hP hP' R).obj X) :
    (colourFunctor hP hP' R).IsUniversalArrowTo η ↔ IsUniversalColourArrow R (A := A)
      (X := X) η := by
  refine forall_congr' fun W => ?_
  rw [Function.bijective_iff_existsUnique]
  refine forall_congr' fun g => ⟨fun ⟨κ, h₁, h₂⟩ => ⟨κ, congrArg Subtype.val h₁,
    fun κ' h => h₂ κ' (Subtype.ext h)⟩, fun ⟨κ, h₁, h₂⟩ => ⟨κ, Subtype.ext h₁,
    fun κ' h => h₂ κ' (congrArg Subtype.val h)⟩⟩

/-- Universality of arrows of colours does not change along isomorphisms. -/
theorem IsUniversalColourArrow.of_iso {R : OperatorMap P P'} {A A' : Colour P'} {X X' : Colour P}
    {η : A ⟶ R.colour X} (hη : IsUniversalColourArrow R η) {η' : A' ⟶ R.colour X'} (i : A ≅ A')
    (j : X ≅ X') (h : η.1 ≫ R.functor.map j.hom.1 = i.hom.1 ≫ η'.1) :
    IsUniversalColourArrow R η' := by
  intro W g
  have hi : i.inv.1 ≫ i.hom.1 = 𝟙 A'.1 := congrArg Subtype.val i.inv_hom_id
  have hj : ∀ {V : Colour P} (κ : X ⟶ V), j.hom.1 ≫ (j.inv ≫ κ).1 = κ.1 := fun κ =>
    congrArg Subtype.val (j.hom_inv_id_assoc κ)
  have hη' : η'.1 = i.inv.1 ≫ η.1 ≫ R.functor.map j.hom.1 := by
    rw [h, reassoc_of% hi]
  obtain ⟨κ, hκ, huniq⟩ := hη W (i.hom ≫ g)
  refine ⟨j.inv ≫ κ, ?_, fun κ' hκ' => ?_⟩
  · show η'.1 ≫ R.functor.map (j.inv ≫ κ).1 = g.1
    rw [hη', Category.assoc, Category.assoc, ← R.functor.map_comp, hj, hκ, colourHom_comp_val,
      reassoc_of% hi]
  · rw [← huniq (j.hom ≫ κ') ?_, Iso.inv_hom_id_assoc]
    show η.1 ≫ R.functor.map (j.hom ≫ κ').1 = (i.hom ≫ g).1
    rw [colourHom_comp_val, R.functor.map_comp, reassoc_of% h, hκ', colourHom_comp_val]

variable (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P') (R : OperatorMap P P')

/-- A class of colours of the target that contains the unit and the values of the functor and is
closed under isomorphisms and tensor products, on which universal arrows exist and their tensor
products are universal. -/
structure IsMonoidalClass (G : Colour P' → Prop) : Prop where
  /-- It is closed under isomorphisms. -/
  of_iso : ∀ {A B : Colour P'}, G A → (A ≅ B) → G B
  /-- It contains the unit. -/
  unit : G (unitColour hP')
  /-- It is closed under tensor products. -/
  tensor : ∀ {A B : Colour P'}, G A → G B → G (tensorColour hP' A B)
  /-- It contains the values of the functor. -/
  image : ∀ X : Colour P, G (R.colour X)
  /-- Its members have universal arrows to the functor. -/
  exists_universal : ∀ {A : Colour P'}, G A →
    ∃ (X : Colour P) (η : A ⟶ R.colour X), IsUniversalColourArrow R η
  /-- The comparison of units is universal. -/
  universal_ε : IsUniversalColourArrow R (unitComparison hP hP' R).hom
  /-- Tensor products of universal arrows are universal. -/
  universal_μ : ∀ {A B : Colour P'}, G A → G B → ∀ {X Y : Colour P}
    {η : A ⟶ R.colour X} {θ : B ⟶ R.colour Y},
    IsUniversalColourArrow R η → IsUniversalColourArrow R θ →
      IsUniversalColourArrow R (tensorMap hP' η θ ≫ (tensorComparison hP hP' R X Y).hom)

/-- The targets of the universal operations out of an object lie in a class. -/
def HasTargetsIn (G : Colour P' → Prop) (y : E') : Prop :=
  ∀ (z : Colour P') (f : y ⟶ z.1), IsUniversalArrow P' f → G z

/-- A vertical arrow to a value of the functor through which all vertical arrows to values
factor uniquely by vertical arrows. -/
def IsVerticallyUniversal {y : E'} {x : E} (a : y ⟶ R.functor.obj x) : Prop :=
  ∀ (x'' : E) (g : y ⟶ R.functor.obj x'') (hx : P.obj x = P.obj x''),
    P'.map g = P'.map a ≫ eqToHom ((R.obj_eq x).trans (hx.trans (R.obj_eq x'').symm)) →
      ∃! h : x ⟶ x'', P.map h = eqToHom hx ∧ a ≫ R.functor.map h = g

variable {hP hP' R}

omit R in
/-- The targets of universal operations out of the end of a universal arrow. -/
theorem HasTargetsIn.comp {G : Colour P' → Prop} {y y' : E'} (hy : HasTargetsIn G y)
    {e : y ⟶ y'} (he : IsUniversalArrow P' e) : HasTargetsIn G y' :=
  fun z f hf => hy z (e ≫ f) (he.comp hf)

variable {G : Colour P' → Prop} (hG : IsMonoidalClass hP hP' R G)
include hG

/-- The values of the functor have their targets in the class. -/
theorem hasTargetsIn_obj (x : E) : HasTargetsIn G (R.functor.obj x) := by
  intro z f hf
  let φ : P.obj x ⟶ FinPtd.of 1 := eqToHom (R.obj_eq x).symm ≫ selection f
  exact hG.of_iso (hG.image (liftColour hP x φ))
    (descIso (f := R.op (liftOp hP x φ)) (R.preservesUniversal _ (isUniversalArrow_liftOp hP x φ))
      hf (by rw [selection_op, selection_liftOp, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]))

variable {n : ℕ} {y : E'} {x : E} (hy : P'.obj y = FinPtd.of n) (hx : P.obj x = FinPtd.of n)
  {d : Fin n → Colour P'} {π' : ∀ i, y ⟶ (d i).1} (hπ' : IsOperatorTuple P' π')
  {c : Fin n → Colour P} {π : ∀ i, x ⟶ (c i).1} (hπ : IsOperatorTuple P π)

include hy hπ' in
/-- **A tuple of members of the class has its targets in the class.** -/
theorem hasTargetsIn_of_tuple (hd : ∀ i, G (d i)) : HasTargetsIn G y := by
  intro z f hf
  obtain ⟨T, hT⟩ := exists_pointsSelection_eq (eqToHom hy.symm ≫ selection f)
  have hsel : selection f = eqToHom hy ≫ pointsSelection T := by
    rw [hT, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  clear hT
  suffices ∀ T : Finset (Fin n), ∃ (z : Colour P') (u : y ⟶ z.1),
      IsUniversalArrow P' u ∧ selection u = eqToHom hy ≫ pointsSelection.{w} T ∧ G z by
    obtain ⟨z₀, u, hu, husel, hz⟩ := this T
    exact hG.of_iso hz (descIso hu hf (husel.trans hsel.symm))
  intro T
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨unitColour hP', unitOp hP' y, isUniversalArrow_unitOp hP' y, ?_, hG.unit⟩
    rw [selection_unitOp, pointsSelection_empty.{w}]
    funext k
    change none = Option.bind _ (fun _ => none)
    simp
  | insert i T hi ih =>
    obtain ⟨z₀, u, hu, husel, hz⟩ := ih
    have hdis : InfinityCat.Operators.Disjoint (selection (π' i)) (selection u) := by
      rw [husel, selection_proj hπ' hy i]
      exact (disjoint_rho_pointsSelection hi).comp _
    refine ⟨_, combine hP' (π' i) u hdis,
      isUniversalArrow_combine hP' _ (hπ'.isUniversalArrow i) hu, ?_, hG.tensor (hd i) hz⟩
    rw [selection_combine, husel, selection_proj hπ' hy i, ← comp_union, pointsSelection_insert]

variable {a : y ⟶ R.functor.obj x} {h : ∀ i, d i ⟶ R.colour (c i)}
  (hcomp : ∀ i, π' i ≫ (h i).1 = a ≫ R.op (π i))

include hy hx hπ' hπ hcomp in
/-- **Universal components give universal arrows between all universal operations.** -/
theorem isUniversalArrowTo_of_components (hd : ∀ i, G (d i))
    (hh : ∀ i, IsUniversalColourArrow R (h i))
    {z : Colour P'} {w : Colour P} {u : y ⟶ z.1} {v : x ⟶ w.1}
    (hu : IsUniversalArrow P' u) (hv : IsUniversalArrow P v)
    (hsel : selection u = eqToHom (hy.trans hx.symm) ≫ selection v)
    {g : z ⟶ R.colour w} (hg : u ≫ g.1 = a ≫ R.op v) :
    IsUniversalColourArrow R g := by
  obtain ⟨T, hT⟩ := exists_pointsSelection_eq (eqToHom hx.symm ≫ selection v)
  have hvsel : selection v = eqToHom hx ≫ pointsSelection T := by
    rw [hT, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  clear hT
  suffices ∀ T : Finset (Fin n), ∃ (z₀ : Colour P') (w₀ : Colour P) (u₀ : y ⟶ z₀.1)
      (v₀ : x ⟶ w₀.1) (g₀ : z₀ ⟶ R.colour w₀),
      IsUniversalArrow P' u₀ ∧ IsUniversalArrow P v₀ ∧
      selection u₀ = eqToHom hy ≫ pointsSelection.{w} T ∧
      selection v₀ = eqToHom hx ≫ pointsSelection.{w} T ∧ G z₀ ∧
      u₀ ≫ g₀.1 = a ≫ R.op v₀ ∧ IsUniversalColourArrow R g₀ by
    obtain ⟨z₀, w₀, u₀, v₀, g₀, hu₀, hv₀, husel₀, hvsel₀, -, hg₀, hg₀u⟩ := this T
    let i' := descIso hu₀ hu (husel₀.trans (by rw [hsel, hvsel, eqToHom_trans_assoc]))
    let j' := descIso hv₀ hv (hvsel₀.trans hvsel.symm)
    refine hg₀u.of_iso i' j' ?_
    refine hu₀.hom_ext ?_ ?_
    · rw [P'.map_comp, P'.map_comp, map_colourHom, map_colourHom, map_colourHom]
      rw [R.map_eq, map_colourHom]
      simp
    · rw [fac_descIso_assoc, hg, reassoc_of% hg₀]
      exact congrArg (a ≫ ·) ((R.functor.map_comp _ _).symm.trans
        (congrArg R.functor.map fac_descIso))
  intro T
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨_, _, unitOp hP' y, unitOp hP x, (unitComparison hP hP' R).hom,
      isUniversalArrow_unitOp hP' y, isUniversalArrow_unitOp hP x, ?_, ?_, hG.unit, ?_,
      hG.universal_ε⟩
    · rw [selection_unitOp, pointsSelection_empty.{w}]
      funext k
      change none = Option.bind _ (fun _ => none)
      simp
    · rw [selection_unitOp, pointsSelection_empty.{w}]
      funext k
      change none = Option.bind _ (fun _ => none)
      simp
    · rw [← comp_unitOp hP' a, Category.assoc]
      exact congrArg (a ≫ ·) (unitOp_unitComparison hP hP' R x)
  | insert i T hi ih =>
    obtain ⟨z₀, w₀, u₀, v₀, g₀, hu₀, hv₀, husel₀, hvsel₀, hz₀, hg₀, hg₀u⟩ := ih
    have hdisu : InfinityCat.Operators.Disjoint (selection (π' i)) (selection u₀) := by
      rw [husel₀, selection_proj hπ' hy i]
      exact (disjoint_rho_pointsSelection hi).comp _
    have hdisv : InfinityCat.Operators.Disjoint (selection (π i)) (selection v₀) := by
      rw [hvsel₀, selection_proj hπ hx i]
      exact (disjoint_rho_pointsSelection hi).comp _
    refine ⟨_, _, combine hP' (π' i) u₀ hdisu, combine hP (π i) v₀ hdisv,
      tensorMap hP' (h i) g₀ ≫ (tensorComparison hP hP' R (c i) w₀).hom,
      isUniversalArrow_combine hP' _ (hπ'.isUniversalArrow i) hu₀,
      isUniversalArrow_combine hP _ (hπ.isUniversalArrow i) hv₀, ?_, ?_,
      hG.tensor (hd i) hz₀, ?_, hG.universal_μ (hd i) hz₀ (hh i) hg₀u⟩
    · rw [selection_combine, husel₀, selection_proj hπ' hy i, ← comp_union,
        pointsSelection_insert]
    · rw [selection_combine, hvsel₀, selection_proj hπ hx i, ← comp_union,
        pointsSelection_insert]
    · refine (combine_tensorMap_assoc hP' _ _ hdisu (h i) g₀
        (tensorComparison hP hP' R (c i) w₀).hom.1).trans ?_
      refine (congrArg (· ≫ _) ((combine_congr hP' (hcomp i) hg₀ _).trans
        (comp_combine hP' a (R.op (π i)) (R.op v₀) (disjoint_op R hdisv)).symm)).trans ?_
      exact (Category.assoc _ _ _).trans
        (congrArg (a ≫ ·) (combine_tensorComparison hP hP' R _ _ hdisv))

omit hG

include hy hx hπ' hπ hcomp in
/-- An arrow with components between tuples is vertical. -/
theorem map_eq_of_components : P'.map a = eqToHom (hy.trans ((R.obj_eq x).trans hx).symm) := by
  refine (cancel_mono (eqToHom ((R.obj_eq x).trans hx))).1 ?_
  rw [eqToHom_trans]
  refine FinPtd.hom_ext_rho fun i => ?_
  rw [Category.assoc, ← selection_proj hπ' hy i]
  have h₁ := congrArg selection (hcomp i)
  rw [selection_comp_colourHom, selection_comp, selection_op, selection_proj hπ hx i,
    eqToHom_trans_assoc] at h₁
  exact h₁.symm

include hy hx hπ' hπ hcomp in
/-- **Universal components give a vertically universal arrow.** -/
theorem isVerticallyUniversal_of_components (hP : IsOperatorCategory P)
    (hP' : IsOperatorCategory P')
    (hh : ∀ i, IsUniversalColourArrow R (h i)) :
    IsVerticallyUniversal R a := by
  intro x'' g hxx hg
  rw [map_eq_of_components hy hx hπ' hπ hcomp, eqToHom_trans] at hg
  have hx'' : P.obj x'' = FinPtd.of n := hxx.symm.trans hx
  obtain ⟨c'', π'', hπ''⟩ := exists_projections hP hx''
  have hsel : ∀ i, selection (π' i) = selection (g ≫ R.op (π'' i)) := fun i => by
    rw [selection_comp, hg, selection_op, selection_proj hπ'' hx'' i, eqToHom_trans_assoc,
      eqToHom_trans_assoc, selection_proj hπ' hy i]
  let gi := fun i => desc (hπ'.isUniversalArrow i) (g ≫ R.op (π'' i)) (hsel i)
  choose κ hκ hκu using fun i => hh i (c'' i) (gi i)
  have hκ' : ∀ i, a ≫ R.op (π i ≫ (κ i).1) = g ≫ R.op (π'' i) := fun i => by
    refine Eq.trans ?_ (fac_desc (hf := hπ'.isUniversalArrow i) (h := hsel i))
    refine Eq.trans ?_ (congrArg (π' i ≫ ·) (hκ i))
    refine ((congrArg (a ≫ ·) (R.functor.map_comp _ _)).trans
      (Category.assoc _ _ _).symm).trans ?_
    exact ((congrArg (· ≫ R.functor.map (κ i).1) (hcomp i)).symm).trans (Category.assoc _ _ _)
  obtain ⟨k, hk⟩ := exists_into_tuple hP hπ'' hx'' (fun i => π i ≫ (κ i).1) fun i j hij => by
    rw [selection_comp_colourHom, selection_comp_colourHom, selection_proj hπ hx i,
      selection_proj hπ hx j]
    exact (disjoint_rho hij).comp _
  have hkmap : P.map k = eqToHom hxx := by
    refine (cancel_mono (eqToHom hx'')).1 ?_
    rw [eqToHom_trans]
    refine FinPtd.hom_ext_rho fun i => ?_
    have h₁ := congrArg selection (hk i)
    rw [selection_comp, selection_comp_colourHom, selection_proj hπ'' hx'' i,
      selection_proj hπ hx i] at h₁
    rw [Category.assoc]
    exact h₁
  refine ⟨k, ⟨hkmap, (isOperatorTuple_op R hπ'' hx'').hom_ext hP' ((R.obj_eq x'').trans hx'')
    fun i => ?_⟩, fun k' ⟨hk'map, hk'⟩ => hπ''.hom_ext hP hx'' fun i => ?_⟩
  · rw [Category.assoc]
    exact (congrArg (a ≫ ·) ((R.functor.map_comp _ _).symm.trans
      (congrArg R.functor.map (hk i)))).trans (hκ' i)
  · have hsel' : selection (π i) = selection (k' ≫ π'' i) := by
      rw [selection_comp, hk'map, selection_proj hπ'' hx'' i, eqToHom_trans_assoc,
        selection_proj hπ hx i]
    let κ' := desc (hπ.isUniversalArrow i) (k' ≫ π'' i) hsel'
    have hκκ : κ' = κ i := by
      refine hκu i κ' (hπ'.isUniversalArrow i |>.hom_ext ?_ ?_)
      · rw [P'.map_comp, map_colourHom, R.map_eq, map_colourHom, map_colourHom]
        simp
      · refine Eq.trans ?_ (fac_desc (hf := hπ'.isUniversalArrow i) (h := hsel i)).symm
        rw [← Category.assoc, hcomp i, Category.assoc]
        refine (congrArg (a ≫ ·) ((R.functor.map_comp _ _).symm.trans
          ((congrArg R.functor.map fac_desc).trans (R.functor.map_comp _ _)))).trans ?_
        rw [← Category.assoc, hk']
    rw [hk i, ← hκκ]
    exact fac_desc.symm

include hy hx hπ' hπ hcomp hG in
/-- **The components of a vertically universal arrow are universal.** -/
theorem IsVerticallyUniversal.components (ha : IsVerticallyUniversal R a) (hd : ∀ i, G (d i))
    (i : Fin n) : IsUniversalColourArrow R (h i) := by
  choose c₀ η hη using fun i => hG.exists_universal (hd i)
  obtain ⟨x₀, π₀, hx₀, hπ₀⟩ := hP.exists_tuple (fun i => (c₀ i).1) fun i => (c₀ i).2
  obtain ⟨a₀, ha₀⟩ := exists_into_tuple hP' (isOperatorTuple_op R hπ₀ hx₀)
    ((R.obj_eq x₀).trans hx₀) (fun i => π' i ≫ (η i).1) fun i j hij => by
    rw [selection_comp_colourHom, selection_comp_colourHom, selection_proj hπ' hy i,
      selection_proj hπ' hy j]
    exact (disjoint_rho hij).comp _
  have ha₀u := isVerticallyUniversal_of_components hy hx₀ hπ' hπ₀ (fun i => (ha₀ i).symm) hP hP' hη
  have hamap := map_eq_of_components hy hx hπ' hπ hcomp
  have ha₀map := map_eq_of_components hy hx₀ hπ' hπ₀ fun i => (ha₀ i).symm
  obtain ⟨χ, ⟨hχ, hχa⟩, -⟩ := ha x₀ a₀ (hx.trans hx₀.symm)
    (by rw [hamap, ha₀map, eqToHom_trans])
  obtain ⟨χ', ⟨hχ', hχ'a⟩, -⟩ := ha₀u x a (hx₀.trans hx.symm)
    (by rw [hamap, ha₀map, eqToHom_trans])
  have h₁ : χ ≫ χ' = 𝟙 x := by
    obtain ⟨_, -, huniq⟩ := ha x a rfl (by simp)
    exact (huniq (χ ≫ χ') ⟨by simp [hχ, hχ'], by rw [R.functor.map_comp, reassoc_of% hχa, hχ'a]⟩
      ).trans (huniq (𝟙 x) ⟨by simp, by simp⟩).symm
  have h₂ : χ' ≫ χ = 𝟙 x₀ := by
    obtain ⟨_, -, huniq⟩ := ha₀u x₀ a₀ rfl (by simp)
    exact (huniq (χ' ≫ χ) ⟨by simp [hχ, hχ'], by rw [R.functor.map_comp, reassoc_of% hχ'a, hχa]⟩
      ).trans (huniq (𝟙 x₀) ⟨by simp, by simp⟩).symm
  have : IsIso χ' := ⟨χ, h₂, h₁⟩
  let j := descIso (hπ₀.isUniversalArrow i) (f := π₀ i) (g := χ' ≫ π i)
    ((isUniversalArrow_of_isIso χ').comp (hπ.isUniversalArrow i)) (by
      rw [selection_comp, hχ', selection_proj hπ₀ hx₀ i, selection_proj hπ hx i,
        eqToHom_trans_assoc])
  refine (hη i).of_iso (Iso.refl _) j ?_
  rw [Iso.refl_hom]
  refine ((hπ'.isUniversalArrow i).hom_ext ?_ ?_).trans (Category.id_comp _).symm
  · rw [P'.map_comp, map_colourHom, R.map_eq, map_colourHom, map_colourHom]
    simp
  · rw [hcomp i, ← Category.assoc, ← ha₀ i, Category.assoc, ← R.functor.map_comp, fac_descIso,
      R.functor.map_comp, reassoc_of% hχ'a]

omit hy hx hπ' hπ

include hG in
/-- **Transport keeps vertical universality.** -/
theorem IsVerticallyUniversal.transport {n m : ℕ} {y y' : E'} {x x' : E}
    (hy : P'.obj y = FinPtd.of n) (hx : P.obj x = FinPtd.of n) (hy' : P'.obj y' = FinPtd.of m)
    (hx' : P.obj x' = FinPtd.of m) (hyG : HasTargetsIn G y) {a : y ⟶ R.functor.obj x}
    (hamap : P'.map a = eqToHom (hy.trans ((R.obj_eq x).trans hx).symm))
    (ha : IsVerticallyUniversal R a) {a' : y' ⟶ R.functor.obj x'}
    (ha'map : P'.map a' = eqToHom (hy'.trans ((R.obj_eq x').trans hx').symm))
    {e : y ⟶ y'} (he : IsUniversalArrow P' e) {f : x ⟶ x'} (hf : IsUniversalArrow P f)
    (hef : e ≫ a' = a ≫ R.functor.map f) : IsVerticallyUniversal R a' := by
  obtain ⟨d, π', hπ'⟩ := exists_projections hP' hy
  obtain ⟨c, π, hπ⟩ := exists_projections hP hx
  have hd : ∀ i, G (d i) := fun i => hyG _ _ (hπ'.isUniversalArrow i)
  have hseli : ∀ i, selection (π' i) = selection (a ≫ R.op (π i)) := fun i => by
    rw [selection_comp, hamap, selection_op, selection_proj hπ hx i, eqToHom_trans_assoc,
      eqToHom_trans_assoc, selection_proj hπ' hy i]
  let h : ∀ i, d i ⟶ R.colour (c i) :=
    fun i => desc (hπ'.isUniversalArrow i) (a ≫ R.op (π i)) (hseli i)
  have hcomp : ∀ i, π' i ≫ (h i).1 = a ≫ R.op (π i) := fun i => fac_desc
  have hh := ha.components hG hy hx hπ' hπ hcomp hd
  obtain ⟨d', ρ', hρ'⟩ := exists_projections hP' hy'
  obtain ⟨c', ρ, hρ⟩ := exists_projections hP hx'
  have hsel' : ∀ i, selection (ρ' i) = selection (a' ≫ R.op (ρ i)) := fun i => by
    rw [selection_comp, ha'map, selection_op, selection_proj hρ hx' i, eqToHom_trans_assoc,
      eqToHom_trans_assoc, selection_proj hρ' hy' i]
  let h' : ∀ i, d' i ⟶ R.colour (c' i) :=
    fun i => desc (hρ'.isUniversalArrow i) (a' ≫ R.op (ρ i)) (hsel' i)
  have hbase : P'.map e = eqToHom (hy.trans hx.symm) ≫ P.map f ≫
      eqToHom (hx'.trans hy'.symm) := by
    have h₀ := congrArg P'.map hef
    rw [P'.map_comp, P'.map_comp, hamap, ha'map, R.map_eq] at h₀
    refine (cancel_mono (eqToHom (hy'.trans ((R.obj_eq x').trans hx').symm))).1 (h₀.trans ?_)
    simp
  refine isVerticallyUniversal_of_components hy' hx' hρ' hρ (h := h') (fun i => fac_desc) hP hP'
    fun i => ?_
  refine isUniversalArrowTo_of_components hG hy hx hπ' hπ hcomp hd hh
    (he.comp (hρ'.isUniversalArrow i)) (hf.comp (hρ.isUniversalArrow i)) ?_ ?_
  · rw [selection_comp, selection_comp, hbase, selection_proj hρ' hy' i,
      selection_proj hρ hx' i]
    simp
  · rw [Category.assoc, fac_desc, reassoc_of% hef]
    exact congrArg (a ≫ ·) (R.functor.map_comp _ _).symm

end LanglandsSpectral
