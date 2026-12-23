/-
Chain maps of diagrams from maps of local families.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.FamilyComponents
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationDiagram

/-!
# Chain maps from maps of local families

Two diagrams are read as families of local complexes over common outer crossings.  A natural map of
these families has components between the states of the diagrams, and these form a map of chains
with a formula: over an outer choice the components are those of the map, with the two signs that
bring the crossings into the order outer before local.

* `FoamCat.chainComponent`: the components.
* `FoamCat.chainComponent_apply`, `FoamCat.chainComponent_eq_zero`: their values.
* `FoamCat.componentMap_chainComponent_differential`: a chain map.
* `FoamCat.componentMap_chainComponent_mem`: it keeps the degree `j`.
* `FoamCat.componentMap_chainComponent_homotopy`: homotopies.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.StateFamily

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

variable {p q q' : ℕ} {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
  (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) {D' : DrawnDiagram} (hD' : ∀ x, D'.colour x = 1)
  (e' : Fin p ⊕ Fin q' ≃ Fin D'.numCrossings) {N : ℕ} {k : Type} [CommRing k]

/-- The component from the state `r` of `D` to the state `r'` of `D'` of a map of local
families. -/
noncomputable def chainComponent
    (w : ∀ o, (∀ l, StateSpace N k (D.resolution (splitState hD e (o, l)))) →ₗ[SymPoly N k]
      ∀ l, StateSpace N k (D'.resolution (splitState hD' e' (o, l))))
    (r : D.State) (r' : D'.State) :
    StateSpace N k (D.resolution r) →ₗ[SymPoly N k] StateSpace N k (D'.resolution r') := by
  exact StateFamily.component (E := splitState hD e) (E' := splitState hD' e')
    (X := fun r => StateSpace N k (D.resolution r))
    (X' := fun r => StateSpace N k (D'.resolution r))
    (splitSign_mul_self hD e) (splitSign_mul_self hD' e') w r r'

variable {w : ∀ o, (∀ l, StateSpace N k (D.resolution (splitState hD e (o, l)))) →ₗ[SymPoly N k]
  ∀ l, StateSpace N k (D'.resolution (splitState hD' e' (o, l)))}

/-- **Over one outer choice** the components are those of the map, with the two signs. -/
theorem chainComponent_apply (o : Fin p → Fin 2) (l : Fin q → Fin 2) (l' : Fin q' → Fin 2)
    (a : StateSpace N k (D.resolution (splitState hD e (o, l)))) :
    chainComponent hD e hD' e' w (splitState hD e (o, l)) (splitState hD' e' (o, l')) a =
      (splitSign hD e (o, l) * splitSign hD' e' (o, l')) •
        w o (Pi.single (M := fun l => StateSpace N k (D.resolution (splitState hD e (o, l)))) l a)
          l' := by
  refine (StateFamily.component_apply (E := splitState hD e) (E' := splitState hD' e')
    (X := fun r => StateSpace N k (D.resolution r))
    (X' := fun r => StateSpace N k (D'.resolution r)) (splitSign_mul_self hD e)
    (splitSign_mul_self hD' e') o l l' a).trans ?_
  congr!

/-- **Between different outer choices** the components vanish. -/
theorem chainComponent_eq_zero {o o' : Fin p → Fin 2} (h : o' ≠ o) (l : Fin q → Fin 2)
    (l' : Fin q' → Fin 2) :
    chainComponent hD e hD' e' w (splitState hD e (o, l)) (splitState hD' e' (o', l')) = 0 := by
  exact StateFamily.component_eq_zero (E := splitState hD e) (E' := splitState hD' e')
    (X := fun r => StateSpace N k (D.resolution r))
    (X' := fun r => StateSpace N k (D'.resolution r)) (splitSign_mul_self hD e)
    (splitSign_mul_self hD' e') h l l'

variable (hsign : ∀ c, D'.IsPositive (e' (.inl c)) ↔ D.IsPositive (e (.inl c)))
include hsign

/-- Components of a natural map of degree `n` raise the homological degree by `n`. -/
theorem chainComponent_support {n : ℤ}
    (hw : IsNaturalMap (localFamily hD e N k) (localFamily hD' e' N k) n w) (r : D.State)
    (r' : D'.State) (hne : chainComponent hD e hD' e' w r r' ≠ 0) :
    D'.stateDegree r' = D.stateDegree r + n := by
  exact StateFamily.component_support (k := k) (R := SymPoly N k)
    (E := splitState hD e) (E' := splitState hD' e')
    (X := fun r => StateSpace N k (D.resolution r))
    (X' := fun r => StateSpace N k (D'.resolution r)) (splitSign_mul_self hD e)
    (splitSign_mul_self hD' e') (F := localFamily hD e N k) (F' := localFamily hD' e' N k) hw
    (outerDegree e) (stateDegree_splitState hD e N k)
    (fun x => by
      rw [stateDegree_splitState hD' e' N k]
      congr 1
      refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ => ?_)
      simp only [crossingSign]
      by_cases h : D.IsPositive (e (.inl c))
      · rw [if_pos h, if_pos ((hsign c).2 h)]
      · rw [if_neg h, if_neg fun h' => h ((hsign c).1 h')]) r r' hne

omit hsign in
/-- Components of a natural map have the degree of the difference of the shifts. -/
theorem chainComponent_mem {n : ℤ}
    (hw : IsNaturalMap (localFamily hD e N k) (localFamily hD' e' N k) n w) (r : D.State)
    (r' : D'.State) (j : ℤ) (x : StateSpace N k (D.resolution r))
    (hx : x ∈ StateSpace.part N k (D.resolution r) j) :
    chainComponent hD e hD' e' w r r' x ∈ StateSpace.part N k (D'.resolution r')
      (j + D.stateShift N r - D'.stateShift N r') := by
  exact StateFamily.component_mem (k := k) (R := SymPoly N k)
    (E := splitState hD e) (E' := splitState hD' e')
    (X := fun r => StateSpace N k (D.resolution r))
    (X' := fun r => StateSpace N k (D'.resolution r)) (splitSign_mul_self hD e)
    (splitSign_mul_self hD' e') (F := localFamily hD e N k) (F' := localFamily hD' e' N k) hw
    (P := fun r j => StateSpace.part N k (D.resolution r) (j - D.stateShift N r))
    (P' := fun r j => StateSpace.part N k (D'.resolution r) (j - D'.stateShift N r))
    (fun _ _ => rfl) (fun _ _ => rfl) r r' (j + D.stateShift N r) x
    (by rwa [add_sub_cancel_right])

omit hsign in
/-- **The map of chains keeps the degree `j`.** -/
theorem componentMap_chainComponent_mem {n : ℤ}
    (hw : IsNaturalMap (localFamily hD e N k) (localFamily hD' e' N k) n w) (i i' j : ℤ)
    {x : D.Chain N k i} (hx : x ∈ D.chainPart N k i j) :
    componentMap (chainComponent hD e hD' e' w) i i' x ∈ D'.chainPart N k i' j :=
  componentMap_mem_chainPart _ (chainComponent_mem hD e hD' e' hw) i i' j hx

/-- **A natural map of degree zero that commutes with the local differentials gives a chain
map.** -/
theorem componentMap_chainComponent_differential
    (hw : IsNaturalMap (localFamily hD e N k) (localFamily hD' e' N k) 0 w)
    (cw : ∀ o a, w o ((localFamily hD e N k).diff o a) = (localFamily hD' e' N k).diff o (w o a))
    (i i' : ℤ) (hi : i + 1 = i') (x : D.Chain N k i) :
    componentMap (chainComponent hD e hD' e' w) i' i' (D.differential N k i i' x) =
      D'.differential N k i i' (componentMap (chainComponent hD e hD' e' w) i i x) := by
  refine componentMap_differential _
    (fun r r' h => by simpa using chainComponent_support hD e hD' e' hsign hw r r' h)
    (fun r r'' _ a => ?_) i i' hi x
  have key := StateFamily.component_comm (k := k) (R := SymPoly N k)
    (E := splitState hD e) (E' := splitState hD' e')
    (X := fun r => StateSpace N k (D.resolution r))
    (X' := fun r => StateSpace N k (D'.resolution r)) (splitSign_mul_self hD e)
    (splitSign_mul_self hD' e') outerParity (F := localFamily hD e N k) (F' := localFamily hD' e' N k)
    (T := D.transition N k) (T' := D'.transition N k)
    (by exact totalDiff_localFamily hD e) (by exact totalDiff_localFamily hD' e') hw cw r r'' a
  exact key

/-- The homotopy of chains of a homotopy `u` of families: its components with the outer
parities. -/
theorem componentMap_chainComponent_homotopy
    {f : ∀ o, (∀ l, StateSpace N k (D.resolution (splitState hD e (o, l)))) →ₗ[SymPoly N k]
      ∀ l, StateSpace N k (D'.resolution (splitState hD' e' (o, l)))}
    {g : ∀ o, (∀ l, StateSpace N k (D'.resolution (splitState hD' e' (o, l)))) →ₗ[SymPoly N k]
      ∀ l, StateSpace N k (D.resolution (splitState hD e (o, l)))}
    {u : ∀ o, (∀ l, StateSpace N k (D.resolution (splitState hD e (o, l)))) →ₗ[SymPoly N k]
      ∀ l, StateSpace N k (D.resolution (splitState hD e (o, l)))}
    (hf : IsNaturalMap (localFamily hD e N k) (localFamily hD' e' N k) 0 f)
    (hu : IsNaturalMap (localFamily hD e N k) (localFamily hD e N k) (-1) u)
    (hgf : ∀ o a, g o (f o a) = a + (localFamily hD e N k).diff o (u o a) +
      u o ((localFamily hD e N k).diff o a))
    (i₀ i i₁ : ℤ) (h₀ : i₀ + 1 = i) (h₁ : i + 1 = i₁) (x : D.Chain N k i) :
    componentMap (chainComponent hD' e' hD e g) i i
        (componentMap (chainComponent hD e hD' e' f) i i x) = x +
      D.differential N k i₀ i
        (componentMap (chainComponent hD e hD e fun o => outerParity o • u o) i i₀ x) +
      componentMap (chainComponent hD e hD e fun o => outerParity o • u o) i₁ i
        (D.differential N k i i₁ x) := by
  have hu' : IsNaturalMap (localFamily hD e N k) (localFamily hD e N k) (-1) u := hu
  refine componentMap_homotopy _ _ _
    (fun r r' h => by simpa using chainComponent_support hD e hD' e' hsign hf r r' h)
    (fun r r' h => ?_) (fun r r'' _ a => ?_) i₀ i i₁ h₀ h₁ x
  · obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hD e).surjective r
    obtain ⟨⟨o', l'⟩, rfl⟩ := (splitState hD e).surjective r'
    by_contra hdeg
    refine h (LinearMap.ext fun a => ?_)
    by_cases ho : o' = o
    · subst ho
      rw [chainComponent_apply hD e hD e (w := fun o => outerParity o • u o)]
      rw [stateDegree_splitState hD e N k, stateDegree_splitState hD e N k] at hdeg
      have hz := (hu'.1 o' l l' a).1 fun hh => hdeg (by
        dsimp only at hh ⊢
        rw [hh]
        ring)
      rw [LinearMap.smul_apply, Pi.smul_apply, hz, smul_zero, smul_zero]
      rfl
    · rw [chainComponent_eq_zero hD e hD e ho]
  · have key := StateFamily.component_homotopy (k := k) (R := SymPoly N k)
      (E := splitState hD e) (E' := splitState hD' e')
      (X := fun r => StateSpace N k (D.resolution r))
      (X' := fun r => StateSpace N k (D'.resolution r)) (splitSign_mul_self hD e)
      (splitSign_mul_self hD' e') outerParity (F := localFamily hD e N k)
      (T := D.transition N k) (by exact totalDiff_localFamily hD e) outerParity_mul_self
      (by exact outerParity_or_step hD e) hu (by exact hgf) r r'' a
    exact key

end FoamCat
