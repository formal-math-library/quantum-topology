/-
Surfaces made of spheres with holes.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Tight

/-!
# Spherical surfaces

A surface without dots is spherical if each of its components is a sphere with at least one hole,
read from the whole surface: with discs on the circles of both ends its Euler characteristic is
twice the number of its components.  A surface of Euler characteristic zero that connects its ends
is cylinders, and gluing it to a surface changes the components and their ends by a bijection only.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSurface.IsSpherical`, `IsTight.isSpherical`.
* `ClarkMorrisonWalker.DisorientedSurface.Connects.cycleEquiv`: the circles at the two ends of
  cylinders.
* `ClarkMorrisonWalker.DisorientedSurface.IsSpherical.comp_left`, `IsSpherical.comp`: gluing
  cylinders from below and from above.
-/

namespace ClarkMorrisonWalker.DisorientedSurface

open Sum

variable {S T U : DisorientedSmoothing}

/-- The surface has no dots and consists of spheres with holes, at least one hole each. -/
structure IsSpherical (Y : DisorientedSurface S T) : Prop where
  /-- There are no dots. -/
  dots : ∀ r, Y.dots r = 0
  /-- Every component meets an end. -/
  ends : Function.Surjective Y.endComp
  /-- With discs on the circles of the ends, the Euler characteristic is that of spheres. -/
  euler : Y.eulerChar + Nat.card S.EndCycle + Nat.card T.EndCycle = 2 * (Nat.card Y.Component : ℤ)

/-- Tight surfaces are spherical. -/
theorem IsTight.isSpherical {Y : DisorientedSurface S T} (hY : Y.IsTight) : Y.IsSpherical where
  dots := hY.dots
  ends k := (hY.lower k).imp' inl fun _ h => h
  euler := by
    have h₁ := Nat.card_le_card_of_surjective _ hY.lower
    have h₂ := Nat.card_le_card_of_surjective _ hY.upper
    have h := Y.eulerChar_add_le
    have he := hY.euler
    rcases abs_cases ((Nat.card S.EndCycle : ℤ) - Nat.card T.EndCycle) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [e] at he <;> omega

/-- Surfaces of Euler characteristic zero that connect their ends are cylinders. -/
theorem Connects.bijective {f : DisorientedSurface S T} (hf : f.Connects) (hχ : f.eulerChar = 0) :
    Function.Bijective f.lowerComp ∧ Function.Bijective f.upperComp := by
  have h₁ := Nat.card_le_card_of_surjective _ hf.lower
  have h₂ := Nat.card_le_card_of_surjective _ hf.upper
  have h := f.eulerChar_add_le
  exact ⟨hf.lower.bijective_of_nat_card_le (by omega),
    hf.upper.bijective_of_nat_card_le (by omega)⟩

/-- The circles at the two ends of cylinders. -/
noncomputable def Connects.cycleEquiv {f : DisorientedSurface S T} (hf : f.Connects)
    (hχ : f.eulerChar = 0) : S.EndCycle ≃ T.EndCycle :=
  (Equiv.ofBijective _ (hf.bijective hχ).1).trans (Equiv.ofBijective _ (hf.bijective hχ).2).symm

section below

variable {f : DisorientedSurface S T} (g : DisorientedSurface T U) (hf : f.Connects)
  (hχ : f.eulerChar = 0)

/-- The components of a surface with cylinders glued to its lower end are those of the surface. -/
noncomputable def Connects.componentEquiv : (f.comp g).Component ≃ g.Component :=
  (f.componentComp g).trans
    { toFun := Quot.lift
        (Sum.elim (fun k => g.lowerComp ((Equiv.ofBijective _ (hf.bijective hχ).2).symm k)) id) (by
          rintro _ _ ⟨e, rfl, rfl⟩
          exact congrArg g.lowerComp
            ((Equiv.ofBijective _ (hf.bijective hχ).2).symm_apply_apply e))
      invFun := fun k => Quot.mk _ (inr k)
      left_inv := Quot.ind fun k => by
        rcases k with k | k
        · exact (Quot.sound ⟨_, congrArg inl
            ((Equiv.ofBijective _ (hf.bijective hχ).2).apply_symm_apply k).symm, rfl⟩).symm
        · rfl
      right_inv := fun _ => rfl }

/-- The component at a circle of an end. -/
theorem Connects.componentEquiv_endComp (c : S.EndCycle ⊕ U.EndCycle) :
    hf.componentEquiv g hχ ((f.comp g).endComp c) =
      g.endComp (Sum.map (hf.cycleEquiv hχ) id c) := by
  rcases c with c | c <;> induction c using Quot.ind with | mk p => ?_
  · rcases p with p | p <;> rfl
  · rcases p with p | p <;> rfl

/-- Circles of the ends are in one component after gluing if they were before. -/
theorem Connects.endComp_comp_eq_iff (c c' : S.EndCycle ⊕ U.EndCycle) :
    (f.comp g).endComp c = (f.comp g).endComp c' ↔
      g.endComp (Sum.map (hf.cycleEquiv hχ) id c) =
        g.endComp (Sum.map (hf.cycleEquiv hχ) id c') := by
  rw [← hf.componentEquiv_endComp, ← hf.componentEquiv_endComp, Equiv.apply_eq_iff_eq]

variable {g}

include hf hχ in
/-- Spherical surfaces stay so when cylinders are glued to the lower end. -/
theorem IsSpherical.comp_left (hg : g.IsSpherical) (hd : ∀ r, f.dots r = 0) :
    (f.comp g).IsSpherical where
  dots := dots_comp hd hg.dots
  ends k := by
    obtain ⟨c, hc⟩ := hg.ends (hf.componentEquiv g hχ k)
    refine ⟨Sum.map (hf.cycleEquiv hχ).symm id c, (hf.componentEquiv g hχ).injective ?_⟩
    rw [hf.componentEquiv_endComp, ← hc]
    rcases c with c | c <;> simp
  euler := by
    rw [eulerChar_comp, hχ, zero_add, hf.natCard_eq hχ, Nat.card_congr (hf.componentEquiv g hχ)]
    exact hg.euler

end below

section above

variable {f : DisorientedSurface T U} (g : DisorientedSurface S T) (hf : f.Connects)
  (hχ : f.eulerChar = 0)

/-- The components of a surface with cylinders glued to its upper end are those of the surface. -/
noncomputable def Connects.componentEquivAbove : (g.comp f).Component ≃ g.Component :=
  (g.componentComp f).trans
    { toFun := Quot.lift
        (Sum.elim id fun k => g.upperComp ((Equiv.ofBijective _ (hf.bijective hχ).1).symm k)) (by
          rintro _ _ ⟨e, rfl, rfl⟩
          exact congrArg g.upperComp
            ((Equiv.ofBijective _ (hf.bijective hχ).1).symm_apply_apply e).symm)
      invFun := fun k => Quot.mk _ (inl k)
      left_inv := Quot.ind fun k => by
        rcases k with k | k
        · rfl
        · exact Quot.sound ⟨_, rfl, congrArg inr
            ((Equiv.ofBijective _ (hf.bijective hχ).1).apply_symm_apply k).symm⟩
      right_inv := fun _ => rfl }

/-- The component at a circle of an end. -/
theorem Connects.componentEquivAbove_endComp (c : S.EndCycle ⊕ U.EndCycle) :
    hf.componentEquivAbove g hχ ((g.comp f).endComp c) =
      g.endComp (Sum.map id (hf.cycleEquiv hχ).symm c) := by
  rcases c with c | c <;> induction c using Quot.ind with | mk p => ?_
  · rcases p with p | p <;> rfl
  · rcases p with p | p <;> rfl

/-- Circles of the ends are in one component after gluing if they were before. -/
theorem Connects.endComp_comp_eq_iff_above (c c' : S.EndCycle ⊕ U.EndCycle) :
    (g.comp f).endComp c = (g.comp f).endComp c' ↔
      g.endComp (Sum.map id (hf.cycleEquiv hχ).symm c) =
        g.endComp (Sum.map id (hf.cycleEquiv hχ).symm c') := by
  rw [← hf.componentEquivAbove_endComp, ← hf.componentEquivAbove_endComp, Equiv.apply_eq_iff_eq]

variable {g}

include hf hχ in
/-- Spherical surfaces stay so when cylinders are glued to the upper end. -/
theorem IsSpherical.comp (hg : g.IsSpherical) (hd : ∀ r, f.dots r = 0) :
    (g.comp f).IsSpherical where
  dots := dots_comp hg.dots hd
  ends k := by
    obtain ⟨c, hc⟩ := hg.ends (hf.componentEquivAbove g hχ k)
    refine ⟨Sum.map id (hf.cycleEquiv hχ) c, (hf.componentEquivAbove g hχ).injective ?_⟩
    rw [hf.componentEquivAbove_endComp, ← hc]
    rcases c with c | c <;> simp
  euler := by
    rw [eulerChar_comp, hχ, add_zero, ← hf.natCard_eq hχ,
      Nat.card_congr (hf.componentEquivAbove g hχ)]
    exact hg.euler

end above

end ClarkMorrisonWalker.DisorientedSurface
