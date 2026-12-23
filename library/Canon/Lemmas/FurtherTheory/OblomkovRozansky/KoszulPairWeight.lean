import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FibreCycle
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FibreDivision
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.KoszulPair

/-!
# Weights of the factorizations for two strands

Over a point `(0, g, 0)` of the reduced space the differential of `[-y₂, x̃₂]` vanishes, and that
of `[x̃₁, y₁] ⊗ [-y₂, x̃₂]` is the multiplication with the coordinate of the fibre.  The elements of
the torus that fix the point and the fibre act on the cycles.

## Main results

* `FurtherTheory.KnorrerPair.exists_cycle`: the cycles of a factorization isomorphic to the second.
* `FurtherTheory.KnorrerPair.eq_zero_of_cycle`: a cycle of the first on the fibre is determined by
  two coordinates, whose parities and weights are known.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky
open OblomkovRozansky.PairFactorization (pairRep pairRep_apply pairSign pairMap pairMap_apply
  strandCharacter)
open scoped TensorProduct

namespace FurtherTheory.KnorrerPair

/-- The point `(0, g, 0)`. -/
def basePoint (g : GL (Fin 2) ℂ) : (reducedSpace 2).Point :=
  ReducedPoint.mk 0 g 0 blockTriangular_zero fun _ _ _ => rfl

theorem basePoint_X (g : GL (Fin 2) ℂ) : (basePoint g).X = 0 :=
  rfl

theorem basePoint_g (g : GL (Fin 2) ℂ) : (basePoint g).g = g :=
  rfl

theorem basePoint_Y (g : GL (Fin 2) ℂ) : (basePoint g).Y = 0 :=
  rfl

/-- The differential of the reduced pair vanishes at the point. -/
theorem pairMap_basePoint (g : GL (Fin 2) ℂ) (q : ℂ × ℂ) :
    pairMap (-(basePoint g).Y 0 1) (conjEntry (basePoint g)) q = 0 := by
  simp [pairMap_apply, conjEntry, basePoint_X, basePoint_Y]

/-- The element of the group that belongs to an element of the torus. -/
abbrev torusElement (s : StrongGroup Unit 2 2) : EquivGroup Unit 2 2 :=
  strongIncl Unit 2 2 s

/-- The value of the character of a copy on an element of the torus. -/
def weight (k : Fin 2) (s : StrongGroup Unit 2 2) : ℂ :=
  strandCharacter k (sliceHom 2 (torusElement s))

/-- The weight in coordinates. -/
theorem weight_eq (k : Fin 2) (s : StrongGroup Unit 2 2) : weight k s =
    (s.2.1 k 1 : ℂ) * (s.2.1 k 0 : ℂ)⁻¹ * ((s.2.2.1 : ℂ)⁻¹ ^ 2 * (s.2.2.2 : ℂ)⁻¹) := by
  simp [weight, strandCharacter, sliceHom, torusElement, strongIncl]

/-- An element fixes the fibre if its character on the fibre is one. -/
theorem torusElement_smul_fibre {s : StrongGroup Unit 2 2}
    (h : (s.2.2.1 : ℂ) ^ 2 * (s.2.2.2 : ℂ) ^ 2 * ((s.2.1 0 0 : ℂ) * (s.2.1 0 1 : ℂ)⁻¹) = 1)
    (A : strictUpper 2) : torusElement s • A = A := by
  have h01 : (torusElement s • A : strictUpper 2).1 0 1 = A.1 0 1 := by
    rw [coe_smul_strictUpper]
    simp [torusElement, strongIncl, ← Subgroup.coe_inv, ← map_inv]
    linear_combination A.1 0 1 * h
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  by_cases hij : i < j
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact h01
  · exact ((torusElement s • A : strictUpper 2).2 i j (not_lt.1 hij)).trans
      (A.2 i j (not_lt.1 hij)).symm

/-- The point is fixed if the two torus elements are conjugate by `g`. -/
theorem torusElement_smul_basePoint {s : StrongGroup Unit 2 2} {g : GL (Fin 2) ℂ}
    (h : (borelDiag (s.2.1 0) : GL (Fin 2) ℂ) * g = g * borelDiag (s.2.1 1)) :
    torusElement s • basePoint g = basePoint g :=
  ReducedPoint.ext ((ReducedPoint.smul_X _ _).trans (by simp [basePoint_X]))
    ((ReducedPoint.smul_g _ _).trans (mul_inv_eq_of_eq_mul h))
    ((ReducedPoint.smul_Y _ _).trans (by simp [basePoint_Y]))

/-- A factorization isomorphic to the reduced pair has an even cycle of weight `1` and an odd one
whose weight is the character of the second copy. -/
theorem exists_cycle {X : MixedFactorization (reducedSpace 2) fun r => -reducedPotential 2 r}
    (e : (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj reducedPair)
    {s : StrongGroup Unit 2 2} {g : GL (Fin 2) ℂ}
    (h : (borelDiag (s.2.1 0) : GL (Fin 2) ℂ) * g = g * borelDiag (s.2.1 1)) :
    (∃ u : X.carrier, u ≠ 0 ∧ X.diff ∅ (basePoint g) u = 0 ∧ X.sign u = (1 : ℂ) • u ∧
        X.rep (torusElement s) u = (1 : ℂ) • u) ∧
      ∃ u : X.carrier, u ≠ 0 ∧ X.diff ∅ (basePoint g) u = 0 ∧ X.sign u = (-1 : ℂ) • u ∧
        X.rep (torusElement s) u = weight 1 s • u := by
  have hz : reducedPair.diff ∅ (basePoint g) = 0 :=
    LinearMap.ext fun q => (reducedPair_diff _ q).trans (pairMap_basePoint g q)
  have hs := torusElement_smul_basePoint h
  constructor
  · have hw : ((1, 0) : ℂ × ℂ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
    obtain ⟨u, hu, hd, hσ, hρ⟩ := EquivariantFactorization.exists_cycle_of_iso e hz hw
    have h₁ : pairSign ((1, 0) : ℂ × ℂ) = (1 : ℂ) • (1, 0) := by simp [pairSign]
    have h₂ : pairRep ((strandCharacter 1).comp (sliceHom 2)) (torusElement s) (1, 0) =
      (1 : ℂ) • ((1, 0) : ℂ × ℂ) := by simp [pairRep_apply]
    exact ⟨u, hu, hd, hσ 1 h₁, hρ s hs 1 h₂⟩
  · have hw : ((0, 1) : ℂ × ℂ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
    obtain ⟨u, hu, hd, hσ, hρ⟩ := EquivariantFactorization.exists_cycle_of_iso e hz hw
    have h₁ : pairSign ((0, 1) : ℂ × ℂ) = (-1 : ℂ) • (0, 1) := by simp [pairSign]
    have h₂ : pairRep ((strandCharacter 1).comp (sliceHom 2)) (torusElement s) (0, 1) =
      weight 1 s • ((0, 1) : ℂ × ℂ) := by simp [pairRep_apply, weight]
    exact ⟨u, hu, hd, hσ (-1) h₁, hρ s hs _ h₂⟩

/-- The action on the second part of a value. -/
theorem sndPart_sliceRep (s : StrongGroup Unit 2 2) (w : tensorPair.carrier) :
    sndPart (tensorPair.rep (sliceHom 2 (torusElement s)) w) =
      (weight 0 s)⁻¹ • pairRep (strandCharacter 1) (sliceHom 2 (torusElement s)) (sndPart w) := by
  have e : sndPart.comp (TensorProduct.map (pairRep (strandCharacter 0)⁻¹
      (sliceHom 2 (torusElement s))) (pairRep (strandCharacter 1) (sliceHom 2 (torusElement s)))) =
      ((weight 0 s)⁻¹ • pairRep (strandCharacter 1) (sliceHom 2 (torusElement s))).comp sndPart :=
    TensorProduct.ext' fun p q => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_tmul, sndPart_tmul,
        pairRep_apply, map_smul, smul_smul, mul_comm, weight, MonoidHom.inv_apply,
        Units.val_inv_eq_inv_val]
  exact LinearMap.congr_fun e w

/-- A map from the fibre that is a cycle over `(0, g, 0)` is zero if the two coordinates of its
second part are. -/
theorem eq_zero_of_cycle {u : fibreMaps 2 tensorPair.carrier} {g : GL (Fin 2) ℂ}
    (hd : ∀ A : strictUpper 2, tensorPair.diff ∅ (slicePoint (basePoint g) A) (u.1 A) = 0)
    (h : ∀ A : strictUpper 2, (sndPart (u.1 A)).1 = 0 ∧ (sndPart (u.1 A)).2 = 0) : u = 0 := by
  have h₀ : fibreMap fstPart u = (0 : fibreMaps 2 (ℂ × ℂ)) := eq_of_coordinate_smul fun A => by
    have e := (diff_slicePoint (basePoint g) A (u.1 A)).2
    rw [pairMap_basePoint, sub_zero] at e
    exact e.symm.trans ((congrArg sndPart (hd A)).trans ((map_zero _).trans (smul_zero _).symm))
  exact Subtype.ext (funext fun A => ext_parts
    ((congrFun (congrArg Subtype.val h₀) A).trans (map_zero fstPart).symm)
    ((Prod.ext (h A).1 (h A).2).trans (map_zero sndPart).symm))

/-- The coordinates of the second part of an even or odd vector, for the parity multiplied by a
number. -/
theorem coordinates_of_parity {c ε : ℂ} {w : tensorPair.carrier}
    (h : c • tensorPair.sign w = ε • w) :
    (c + ε) * (sndPart w).1 = 0 ∧ (c - ε) * (sndPart w).2 = 0 := by
  have e : sndPart.comp (c • TensorProduct.map pairSign pairSign) = -c • pairSign.comp sndPart :=
    TensorProduct.ext' fun p q => by simp [sndPart_tmul, pairSign]
  have e' := (LinearMap.congr_fun e w).symm.trans
    ((congrArg sndPart h).trans (map_smul sndPart ε w))
  have e₁ : -c * (sndPart w).1 = ε * (sndPart w).1 := congrArg Prod.fst e'
  have e₂ : -c * -(sndPart w).2 = ε * (sndPart w).2 := congrArg Prod.snd e'
  exact ⟨by linear_combination -e₁, by linear_combination e₂⟩

/-- The coordinates of the second part of a vector of weight `ε` for an element that fixes the fibre
and acts by `c` times the action of the tensor product. -/
theorem coordinates_of_weight {c ε : ℂ} {s : StrongGroup Unit 2 2}
    (hs : ∀ A : strictUpper 2, torusElement s • A = A) {u : fibreMaps 2 tensorPair.carrier}
    (h : ∀ A : strictUpper 2, c • tensorPair.rep (sliceHom 2 (torusElement s))
      (u.1 ((torusElement s)⁻¹ • A : strictUpper 2)) = ε • u.1 A) (A : strictUpper 2) :
    (c * (weight 0 s)⁻¹ - ε) * (sndPart (u.1 A)).1 = 0 ∧
      (c * (weight 0 s)⁻¹ * weight 1 s - ε) * (sndPart (u.1 A)).2 = 0 := by
  have e := h A
  rw [inv_smul_eq_iff.2 (hs A).symm] at e
  have e' := (map_smul sndPart _ _).symm.trans ((congrArg sndPart e).trans (map_smul sndPart _ _))
  rw [sndPart_sliceRep] at e'
  have e₁ : c * ((weight 0 s)⁻¹ * (sndPart (u.1 A)).1) = ε * (sndPart (u.1 A)).1 :=
    congrArg Prod.fst e'
  have e₂ : c * ((weight 0 s)⁻¹ * (weight 1 s * (sndPart (u.1 A)).2)) = ε * (sndPart (u.1 A)).2 :=
    congrArg Prod.snd e'
  exact ⟨by linear_combination e₁, by linear_combination e₂⟩

/-- The element `λ = 1/2`, `μ = 2` of `T_sc`. -/
def scalingElement : StrongGroup Unit 2 2 :=
  ((), 1, (Units.mk0 2 two_ne_zero)⁻¹, Units.mk0 2 two_ne_zero)

/-- The element fixes the fibre. -/
theorem scalingElement_smul_fibre (A : strictUpper 2) : torusElement scalingElement • A = A :=
  torusElement_smul_fibre (by simp [scalingElement]) A

/-- The weights of the element. -/
theorem weight_scalingElement (k : Fin 2) : weight k scalingElement = 2 := by
  simp [weight_eq, scalingElement]
  norm_num

/-- The cycles over the point `(0, 1, 0)`, for this element. -/
theorem exists_odd_cycle {X : MixedFactorization (reducedSpace 2) fun r =>
      -reducedPotential 2 r}
    (e : (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj reducedPair) :
    ∃ u : X.carrier, u ≠ 0 ∧ X.diff ∅ (basePoint 1) u = 0 ∧ X.sign u = (-1 : ℂ) • u ∧
      X.rep (torusElement scalingElement) u = (2 : ℂ) • u := by
  have h := (exists_cycle e (s := scalingElement) (g := 1) (by simp [scalingElement])).2
  rwa [weight_scalingElement] at h

end FurtherTheory.KnorrerPair
