import Canon.Bridge.Proofs.HigherCat.Tower.Cocone
import Canon.Lemmas.InfinityCat.TowerSections

/-!
# Sections over the tower index as families of coefficients

A map of towers of Kan fibrations that is a weak equivalence at every stage is one on the limits.
So if compatible coefficient maps identify the maps from each stage of the tower index with a
finite power of a Kan complex, they identify the maps from the whole index with the countable
power.

## Main results

* `InfinityCat.TowerSections.isWeakEquivalence_limit_of_levelwise`: limits of towers of Kan
  fibrations.
* `InfinityCat.TowerSections.isWeakEquivalence_coefficients`: sections as families of
  coefficients.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.TowerSections

/-- A map of towers of Kan fibrations that is a weak equivalence at every stage is one on the
limits. -/
theorem isWeakEquivalence_limit_of_levelwise {Y Y' : ℕᵒᵖ ⥤ SSet.{u}}
    (hY : ∀ m, KanComplex (Y.obj m))
    (hp : ∀ m : ℕ, Fibration (Y.map (homOfLE (Nat.le_succ m)).op))
    (hY' : ∀ m, KanComplex (Y'.obj m))
    (hp' : ∀ m : ℕ, Fibration (Y'.map (homOfLE (Nat.le_succ m)).op)) (g : Y ⟶ Y')
    (hg : ∀ m, HigherCat.IsWeakEquivalence (g.app m)) {c : Cone Y} (hc : IsLimit c) {c' : Cone Y'}
    (hc' : IsLimit c') (f : c.pt ⟶ c'.pt) (hf : ∀ m, f ≫ c'.π.app m = c.π.app m ≫ g.app m) :
    HigherCat.IsWeakEquivalence f := by
  have := Canon.mapSpace.isIso_coneMap hc
  have := Canon.mapSpace.isIso_coneMap hc'
  refine (HigherCat.isWeakEquivalence_of_isIso (Canon.mapSpace.coneMap c')).of_comp_right ?_
  rw [Canon.mapSpace.comp_coneMap (c := (Cone.postcompose g).obj c) (c' := c') f hf,
    ← Canon.mapSpace.coneMap_postcomp]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (fun m => (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hg m))
      (Canon.isInjectivelyFibrant_of_fibrations hY hp)
      (Canon.isInjectivelyFibrant_of_fibrations hY' hp') _))

variable (A : SSet.{u})

/-- The finite powers of a simplicial set with their projections. -/
def powers : ℕᵒᵖ ⥤ SSet.{u} where
  obj m := ∏ᶜ fun _ : Fin m.unop => A
  map f := Pi.lift fun i => Pi.π _ (Fin.castLE (leOfHom f.unop) i)
  map_id m := Pi.hom_ext _ _ fun i => by simp
  map_comp f g := Pi.hom_ext _ _ fun i => by simp [Fin.castLE_castLE]

/-- The countable power over the finite ones. -/
def powersCone : Cone (powers A) where
  pt := ∏ᶜ fun _ : ℕ => A
  π :=
    { app := fun m => Pi.lift fun i : Fin m.unop => Pi.π (fun _ : ℕ => A) i
      naturality := fun m n f => Pi.hom_ext _ _ fun i => by simp [powers] }

/-- The countable power is the limit of the finite ones. -/
def isLimitPowersCone : IsLimit (powersCone A) where
  lift s := Pi.lift fun i => s.π.app (op (i + 1)) ≫ Pi.π (fun _ : Fin (i + 1) => A) (Fin.last i)
  fac s := fun ⟨m⟩ => Pi.hom_ext _ _ fun i => by
    have e := s.w (homOfLE (Nat.succ_le_of_lt i.2) : i.1 + 1 ⟶ m).op
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ i)).trans
      (Pi.lift_π _ i.1))).trans ?_
    exact (congrArg (· ≫ Pi.π (fun _ : Fin (i.1 + 1) => A) (Fin.last i.1)) e.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ (Fin.last i.1))))
  uniq s f hf := Pi.hom_ext _ _ fun i => by
    have h₁ := congrArg (· ≫ Pi.π (fun _ : Fin (i + 1) => A) (Fin.last i)) (hf (op (i + 1)))
    have h₂ : (f ≫ (powersCone A).π.app (op (i + 1))) ≫
        Pi.π (fun _ : Fin (i + 1) => A) (Fin.last i) = f ≫ Pi.π (fun _ : ℕ => A) i :=
      (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (Pi.lift_π _ _))
    exact h₂.symm.trans (h₁.trans (Pi.lift_π
      (fun i => s.π.app (op (i + 1)) ≫ Pi.π (fun _ : Fin (i + 1) => A) (Fin.last i)) i).symm)

variable {A}

/-- Powers of a Kan complex are Kan complexes. -/
theorem kanComplex_pi [KanComplex A] (J : Type) : KanComplex (∏ᶜ fun _ : J => A) := by
  have hA := (modelCategoryQuillen.fibration_iff (terminal.from A)).1 ((isFibrant_iff A).1 inferInstance)
  refine ⟨((modelCategoryQuillen.fibration_iff _).2 fun Z W j hj => ⟨fun {t b} sq => ?_⟩).mem⟩
  have := hA j hj
  have sqi : ∀ i, CommSq (t ≫ Pi.π (fun _ : J => A) i) j (terminal.from A) (terminal.from _) :=
    fun _ => ⟨terminal.hom_ext _ _⟩
  exact ⟨⟨⟨Pi.lift fun i => (sqi i).lift, Pi.hom_ext _ _ fun i => by simp,
    terminal.hom_ext _ _⟩⟩⟩

/-- The projection of a power of a Kan complex forgetting the last factor is a Kan fibration. -/
theorem fibration_powers [KanComplex A] (m : ℕ) :
    Fibration ((powers A).map (homOfLE (Nat.le_succ m)).op) := by
  have hA := (modelCategoryQuillen.fibration_iff (terminal.from A)).1 ((isFibrant_iff A).1 inferInstance)
  refine (modelCategoryQuillen.fibration_iff _).2 fun Z W j hj => ⟨fun {t b} sq => ?_⟩
  have := hA j hj
  have sqA : CommSq (t ≫ Pi.π (fun _ : Fin (m + 1) => A) (Fin.last m)) j (terminal.from A)
    (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine ⟨⟨⟨Pi.lift fun i => Fin.lastCases sqA.lift
    (fun i => b ≫ Pi.π (fun _ : Fin m => A) i) i, Pi.hom_ext _ _ fun i => ?_, ?_⟩⟩⟩
  · refine ((Category.assoc _ _ _).trans (congrArg (j ≫ ·) (Pi.lift_π _ i))).trans ?_
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact sqA.fac_left
    | cast i =>
      rw [Fin.lastCases_castSucc]
      have e := congrArg (· ≫ Pi.π (fun _ : Fin m => A) i) sq.w
      exact ((Category.assoc _ _ _).symm.trans (e.symm.trans ((Category.assoc _ _ _).trans
        (congrArg (t ≫ ·) (Pi.lift_π _ i))))).trans rfl
  · refine Pi.hom_ext _ _ fun i => ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ i))).trans
      ((Pi.lift_π _ (Fin.castSucc i)).trans ?_)
    exact Fin.lastCases_castSucc i

variable {X T : SSet.{u}} (h : index ⟶ T) {q : X ⟶ T}

/-- Coefficient maps that identify the maps from every stage with a finite power of a Kan complex
identify the maps from the whole index with the countable power. -/
theorem isWeakEquivalence_coefficients (hq : leftFibrations q) [KanComplex A]
    (c : ∀ i : ℕ, stageSections h q (i + 1) ⟶ A)
    (hc : ∀ m, HigherCat.IsWeakEquivalence
      (Pi.lift fun i : Fin m => restrict h q (m := i + 1) (n := m) i.2 ≫ c i)) :
    HigherCat.IsWeakEquivalence
      (Pi.lift fun i : ℕ => mapOver.precomp (stage (i + 1)).ι rfl q ≫ c i :
        mapOver h q ⟶ ∏ᶜ fun _ : ℕ => A) := by
  let g : tower h q ⟶ powers A :=
    { app := fun m => Pi.lift fun i : Fin m.unop => restrict h q i.2 ≫ c i
      naturality := fun m n f => Pi.hom_ext _ _ fun i => by
        simp only [powers, Category.assoc, Pi.lift_π]
        rfl }
  exact isWeakEquivalence_limit_of_levelwise (kanComplex_tower hq) (fibration_tower hq)
    (fun m => kanComplex_pi _) fibration_powers g (fun m => hc m.unop) (isLimitCone h q)
    (isLimitPowersCone A) _ fun m => Pi.hom_ext _ _ fun i => by
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ i)).trans
        (Pi.lift_π _ i.1))).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg ((cone h q).π.app m ≫ ·)
        (Pi.lift_π (fun i : Fin m.unop => restrict h q i.2 ≫ c i) i).symm)
      exact (congrArg (· ≫ c i) ((cone h q).w (homOfLE (Nat.succ_le_of_lt i.2) :
        i.1 + 1 ⟶ m.unop).op).symm).trans (Category.assoc _ _ _)

end InfinityCat.TowerSections

end
