import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeloopedSquares

/-!
# Exact squares of complexes with zero differential

Complexes with zero differential, the acyclic cone between a family of modules and its shift, and
two kinds of exact squares of complexes: the splitting of a family into two and the loops of a
connective family in the shifted one.

## Main definitions

* `LanglandsSpectral.zeroDiffComplex`: the complex of a family of modules, without differential.
* `LanglandsSpectral.formalCone`: the acyclic complex between a family and its shift.
* `LanglandsSpectral.complexSquare`: a commutative square as a diagram.
* `LanglandsSpectral.splitSquare`, `LanglandsSpectral.loopSquare`.

## Main results

* `LanglandsSpectral.isExactComplexSquare_splitSquare`.
* `LanglandsSpectral.isExactComplexSquare_loopSquare`.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace LanglandsSpectral

variable {R : Type u} [CommRing R]

/-- The complex of a family of modules, without differential. -/
def zeroDiffComplex (V : ℤ → ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℤ where
  X := V
  d _ _ := 0

/-- The map of complexes of a family of maps. -/
abbrev formalMap {V U : ℤ → ModuleCat.{u} R} (f : ∀ n, V n ⟶ U n) :
    zeroDiffComplex V ⟶ zeroDiffComplex U where
  f := f
  comm' _ _ _ := comp_zero.trans zero_comp.symm

/-- The family shifted down by one. -/
abbrev formalShift (V : ℤ → ModuleCat.{u} R) : ℤ → ModuleCat.{u} R := fun n => V (n + 1)

/-- The terms of the cone. -/
abbrev formalConeX (V : ℤ → ModuleCat.{u} R) (n : ℤ) : ModuleCat.{u} R :=
  ModuleCat.of R (V (n + 1) × V n)

/-- The differential of the cone. -/
abbrev formalConeD (V : ℤ → ModuleCat.{u} R) (n : ℤ) :
    formalConeX V (n + 1) ⟶ formalConeX V n :=
  ModuleCat.ofHom ((LinearMap.snd R (V (n + 1 + 1)) (V (n + 1))).prod 0)

/-- The acyclic complex between a family and its shift. -/
def formalCone (V : ℤ → ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℤ :=
  ChainComplex.of (formalConeX V) (formalConeD V) fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The differential of the cone in successive degrees. -/
theorem formalCone_d (V : ℤ → ModuleCat.{u} R) (n : ℤ) :
    (formalCone V).d (n + 1) n = formalConeD V n :=
  ChainComplex.of_d (formalConeX V) (formalConeD V) n

/-- The shift goes into the cone. -/
def formalConeStart (V : ℤ → ModuleCat.{u} R) : zeroDiffComplex (formalShift V) ⟶ formalCone V where
  f n := ModuleCat.ofHom (LinearMap.inl R (V (n + 1)) (V n))
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [formalCone_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

/-- The cone maps onto the family. -/
def formalConeEnd (V : ℤ → ModuleCat.{u} R) : formalCone V ⟶ zeroDiffComplex V where
  f n := ModuleCat.ofHom (LinearMap.snd R (V (n + 1)) (V n))
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [formalCone_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

/-- The cone is acyclic. -/
theorem exactAt_formalCone (V : ℤ → ModuleCat.{u} R) (n : ℤ) : (formalCone V).ExactAt n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change ((formalCone V).d (n + 1) n).hom x = 0 at hx
  rw [formalCone_d] at hx
  refine ⟨((0 : V (n + 1 + 1 + 1)), (x : V (n + 1 + 1) × V (n + 1)).1), ?_⟩
  change ((formalCone V).d (n + 1 + 1) (n + 1)).hom _ = _
  rw [formalCone_d]
  exact Prod.ext rfl (congrArg Prod.fst hx).symm

/-- The square of two maps out of the corner and two maps to the common end. -/
abbrev complexSquare {P X Y Z : ChainComplex (ModuleCat.{u} R) ℤ} (l : P ⟶ X) (r : P ⟶ Y)
    (i : X ⟶ Z) (j : Y ⟶ Z) (w : l ≫ i = r ≫ j) :
    WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} R) ℤ :=
  WithInitial.lift (cospan i j) (Z := P)
    (fun c => match c with
      | none => l ≫ i
      | some WalkingPair.left => l
      | some WalkingPair.right => r)
    (fun a b f => by
      rcases f with _ | h
      · simp
      · cases h
        · rfl
        · exact w.symm)

/-- The square of the splitting of a family into two. -/
abbrev splitSquare {U A B : ℤ → ModuleCat.{u} R} (l : ∀ n, U n ⟶ A n) (r : ∀ n, U n ⟶ B n) :
    WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} R) ℤ :=
  complexSquare (Z := zeroDiffComplex fun _ => ModuleCat.of R PUnit.{u + 1}) (formalMap l)
    (formalMap r) (formalMap fun _ => 0) (formalMap fun _ => 0)
    (HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun _ =>
      Subsingleton.elim (α := PUnit.{u + 1}) _ _))

/-- The square of the loops of a family in the shifted one. -/
abbrev loopSquare (V : ℤ → ModuleCat.{u} R) :
    WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} R) ℤ :=
  complexSquare (Y := zeroDiffComplex fun _ => ModuleCat.of R PUnit.{u + 1}) (formalConeStart V)
    (formalMap fun _ => 0) (formalConeEnd V) (formalMap fun _ => 0)
    (HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- **Splittings are exact squares.** -/
theorem isExactComplexSquare_splitSquare {U A B : ℤ → ModuleCat.{u} K} (l : ∀ n, U n ⟶ A n)
    (r : ∀ n, U n ⟶ B n) (h : ∀ n, Function.Bijective fun z => ((l n).hom z, (r n).hom z)) :
    IsExactComplexSquare (splitSquare l r) where
  existsUnique m x y _ := by
    obtain ⟨z, hz⟩ := (h m).2 (x, y)
    exact ⟨z, ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩, fun z' hz' =>
      (h m).1 ((Prod.ext hz'.1 hz'.2).trans hz.symm)⟩
  surjective n y := ⟨0, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩
  surjective_cycles y := ⟨0, Subtype.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩

/-- **The loop square of a connective family is exact.** -/
theorem isExactComplexSquare_loopSquare (V : ℤ → ModuleCat.{u} K)
    (h : Subsingleton (V (-1))) : IsExactComplexSquare (loopSquare V) where
  existsUnique m x y hxy := by
    refine ⟨(x : V (m + 1) × V m).1, ⟨Prod.ext rfl hxy.symm, Subsingleton.elim (α := PUnit) _ _⟩,
      fun z hz => ?_⟩
    exact congrArg Prod.fst hz.1
  surjective n y := ⟨((0 : V ((n : ℤ) + 1)), y), rfl⟩
  surjective_cycles y := ⟨0, Subtype.ext (h.elim _ _)⟩

end LanglandsSpectral

end
