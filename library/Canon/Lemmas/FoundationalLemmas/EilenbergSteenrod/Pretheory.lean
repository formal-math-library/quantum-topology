import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.Naturality
import Mathlib.AlgebraicTopology.EilenbergSteenrod
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.Topology.UnitInterval

/-!
# A cohomology theory as a Mathlib pretheory, and two values that every theory has

An Eilenberg–Steenrod cohomology theory is a `TopPair.HomologyPretheory` in the opposite of the
category of modules, graded downwards, that is homotopy invariant: the connecting homomorphisms
form a natural transformation.  Every theory also gives zero to the empty space, and reversing
the interval negates `H^1([0, 1], {0, 1})`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace FoundationalLemmas.EilenbergSteenrodValues

open TopPair

variable {R : Type u} [Ring R] (T : EilenbergSteenrodCohomology.{u} R)

/-- The connecting homomorphisms from `H^q(A)` to `H^{q+1}(X, A)`, as one natural transformation
in the opposite category of modules. -/
def deltaNat (q : ℕ) :
    (T.H (q + 1)).rightOp ⟶ proj₂ ⋙ incl ⋙ (T.H q).rightOp where
  app P := (T.δ q P.map P.isEmbedding_map).op
  naturality P Q f := congrArg Quiver.Hom.op
    (T.δ_naturality q P.isEmbedding_map Q.isEmbedding_map (Hom.snd f) (Hom.fst f) (Hom.w f)).symm

/-- The boundary of a theory between two degrees, zero unless the first is one above the second. -/
def boundary (i j : ℕ) : (T.H i).rightOp ⟶ proj₂ ⋙ incl ⋙ (T.H j).rightOp :=
  if h : j + 1 = i then eqToHom (by rw [h]) ≫ deltaNat T j else 0

/-- A cohomology theory is a homotopy invariant pretheory in Mathlib's sense, with values in the
opposite of the category of modules: its functors are the `H^q`, and its boundary from degree
`q + 1` to degree `q` is the connecting homomorphism. -/
theorem exists_homologyPretheory :
    ∃ (P : HomologyPretheory.{u} (ModuleCat.{u} R)ᵒᵖ (ComplexShape.down ℕ))
      (eₚ : ∀ q, P.Hₚ q ≅ (T.H q).rightOp) (e : ∀ q, P.H q ≅ incl ⋙ (T.H q).rightOp),
      P.IsHomotopyInvariant ∧ ∀ (q : ℕ) (X : TopPair.{u}),
        (P.δ (q + 1) q).app X ≫ (e q).hom.app X.snd =
          (eₚ (q + 1)).hom.app X ≫ (T.δ q X.map X.isEmbedding_map).op := by
  refine ⟨{
      Hₚ := fun q => (T.H q).rightOp
      H := fun q => incl ⋙ (T.H q).rightOp
      iso := fun _ => Iso.refl _
      δ := boundary T
      shape_δ := fun i j h => dif_neg fun e => h e },
    fun _ => Iso.refl _, fun _ => Iso.refl _, ⟨fun {X Y f g} F q => ?_⟩, fun q X => ?_⟩
  · exact congrArg Quiver.Hom.op (T.homotopy q (hi := X.isEmbedding_map)
      (hk := Y.isEmbedding_map) (f := f) (g := g) F.fst
      fun t a => ⟨F.snd (t, a), (Homotopy.w_apply' F a t).symm⟩)
  · dsimp only [boundary]
    rw [dif_pos rfl]
    simp only [eqToHom_refl, Category.id_comp, deltaNat]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The empty space has no cohomology in any degree: excise all of it. -/
theorem subsingleton_absolute_of_isEmpty (X : TopCat.{u}) [IsEmpty X] (q : ℕ) :
    Subsingleton (absolute T q X) := by
  have : DiscreteTopology X := ⟨eq_bot_of_singletons_open fun x => isEmptyElim x⟩
  have left_inverse (B : Set X) (z : absolute T q X) :
      restrict T q (TopCat.ofHom ⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩ :
        X ⟶ TopCat.of B) (restrict T q (subsetIncl B) z) = z := by
    rw [← restrict_comp_apply, show _ ≫ subsetIncl B = 𝟙 X from
      TopCat.ext fun x => isEmptyElim x]
    exact restrict_id_apply T q X z
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx⟩ := (restrict_prod_bijective_of_isClopen T (Set.univ : Set X) isClopen_univ q).2
    (restrict T q (subsetIncl Set.univ) a, restrict T q (subsetIncl (Set.univ : Set X)ᶜ) b)
  have ha : x = a := (left_inverse Set.univ x).symm.trans
    ((congrArg _ (congrArg Prod.fst hx)).trans (left_inverse Set.univ a))
  have hb : x = b := (left_inverse Set.univᶜ x).symm.trans
    ((congrArg _ (congrArg Prod.snd hx)).trans (left_inverse Set.univᶜ b))
  exact ha.symm.trans hb

/-- The inclusion of a point. -/
abbrev pointMap {X : TopCat.{u}} (x : X) : point.{u} ⟶ X :=
  TopCat.ofHom (ContinuousMap.const _ x)

/-- A class of a two-point space that restricts to zero at both points is zero. -/
theorem eq_zero_of_two_points (q : ℕ) {A : TopCat.{u}} [DiscreteTopology A] (a b : A)
    (hab : ∀ x, x = a ∨ x = b) (z : absolute T q A) (ha : restrict T q (pointMap a) z = 0)
    (hb : restrict T q (pointMap b) z = 0) : z = 0 := by
  have h1 : subsetIncl ({a} : Set A) = toPoint _ ≫ pointMap a := TopCat.ext fun x => x.2
  have h2 : subsetIncl ({a} : Set A)ᶜ = toPoint _ ≫ pointMap b :=
    TopCat.ext fun x => (hab x.1).resolve_left fun h => x.2 h
  refine (restrict_prod_bijective_of_isClopen T ({a} : Set A) (isClopen_discrete _) q).1
    (Eq.trans ?_ (map_zero _).symm)
  refine Prod.ext ?_ ?_
  · show restrict T q (subsetIncl ({a} : Set A)) z = 0
    rw [h1, restrict_comp_apply, ha, map_zero]
  · show restrict T q (subsetIncl ({a} : Set A)ᶜ) z = 0
    rw [h2, restrict_comp_apply, hb, map_zero]

/-- A map of a pair that exchanges the two points of `A` negates every class that comes from
`H^0(A)`: naturality of the connecting homomorphism. -/
theorem relativeMap_delta_of_swap {P : TopPair.{u}} [DiscreteTopology P.snd] (f : P ⟶ P)
    (a b : P.snd) (hab : ∀ x, x = a ∨ x = b) (ha : Hom.snd f a = b) (hb : Hom.snd f b = a)
    (y : absolute T 0 P.snd) :
    relativeMap T 1 f (delta T 0 P y) = -delta T 0 P y := by
  rw [← delta_restrict]
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← map_add]
  have e : restrict T 0 (Hom.snd f) y + y =
      restrict T 0 P.map (restrict T 0 (toPoint P.fst)
        (restrict T 0 (pointMap a) y + restrict T 0 (pointMap b) y)) := by
    refine sub_eq_zero.1 (eq_zero_of_two_points T 0 a b hab _ ?_ ?_)
    · rw [map_sub, map_add, ← restrict_comp_apply, ← restrict_comp_apply T 0 P.map,
        ← restrict_comp_apply,
        show pointMap a ≫ Hom.snd f = pointMap b from TopCat.ext fun _ => ha,
        show pointMap a ≫ P.map ≫ toPoint P.fst = 𝟙 point from TopCat.ext fun _ => rfl,
        restrict_id_apply]
      abel
    · rw [map_sub, map_add, ← restrict_comp_apply, ← restrict_comp_apply T 0 P.map,
        ← restrict_comp_apply,
        show pointMap b ≫ Hom.snd f = pointMap a from TopCat.ext fun _ => hb,
        show pointMap b ≫ P.map ≫ toPoint P.fst = 𝟙 point from TopCat.ext fun _ => rfl,
        restrict_id_apply]
      abel
  rw [e]
  exact (exact_restrict_delta T 0 P).apply_apply_eq_zero _

/-- The interval with its two ends. -/
abbrev intervalEnds : TopPair.{0} :=
  ofSubset (X := TopCat.of unitInterval) ({0, 1} : Set unitInterval)

/-- Reversal keeps the two ends. -/
theorem mapsTo_symm_ends :
    Set.MapsTo unitInterval.symm ({0, 1} : Set unitInterval) ({0, 1} : Set unitInterval) := by
  intro x hx
  rcases hx with rfl | rfl <;> simp

/-- The reversal `t ↦ 1 - t` of the interval with its two ends. -/
def reverseEnds : intervalEnds ⟶ intervalEnds :=
  TopPair.ofHom (TopCat.ofHom ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
    (TopCat.ofHom ⟨mapsTo_symm_ends.restrict,
      unitInterval.continuous_symm.restrict mapsTo_symm_ends⟩)
    (by ext x; rfl)

/-- In every theory, reversing the interval negates `H^1([0, 1], {0, 1})`. -/
theorem reverseEnds_map_eq_neg {S : Type} [Ring S] (T : EilenbergSteenrodCohomology.{0} S)
    (z : (T.H 1).obj (op intervalEnds)) :
    ((T.H 1).map reverseEnds.op).hom z = -z := by
  let F : ContinuousMap.Homotopy (ContinuousMap.id unitInterval)
      (ContinuousMap.const unitInterval 0) :=
    { toFun := fun p => ⟨(unitInterval.symm p.1 : ℝ) * p.2,
        unitInterval.mul_mem (unitInterval.symm p.1).2 p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (by simp)
      map_one_left := fun x => Subtype.ext (by simp) }
  have := subsingleton_point T (q := 1) one_ne_zero
  have :=
    (restrict_toPoint_bijective T 1 (X := intervalEnds.fst) (0 : unitInterval) F).2.subsingleton
  obtain ⟨y, rfl⟩ := (exact_delta_jStar T 0 intervalEnds z).1 (Subsingleton.elim _ _)
  have : Finite intervalEnds.snd := Set.Finite.to_subtype (Set.toFinite _)
  have : DiscreteTopology intervalEnds.snd :=
    inferInstanceAs (DiscreteTopology ↥({0, 1} : Set unitInterval))
  exact relativeMap_delta_of_swap T reverseEnds ⟨0, Or.inl rfl⟩ ⟨1, Or.inr rfl⟩
    (fun x => x.2.imp (fun h => Subtype.ext h) fun h => Subtype.ext h)
    (Subtype.ext (show unitInterval.symm 0 = 1 from unitInterval.symm_zero))
    (Subtype.ext (show unitInterval.symm 1 = 0 from unitInterval.symm_one)) y

end FoundationalLemmas.EilenbergSteenrodValues
