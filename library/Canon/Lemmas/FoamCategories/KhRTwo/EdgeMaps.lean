/-
Edge maps of cubes of circles known from the squares of their round trips.
-/
import Canon.Lemmas.FoamCategories.Sl2.EdgeModuleMap
import Canon.Lemmas.Khovanov.CubeComparison

/-!
# Edge maps from the squares of round trips

Maps both ways along an edge of a cube of circles that commute with the variables and have the
degrees of saddles are integral multiples of the two edge maps.  The multiples are signs as soon as
the round trip from the end where the crossing has two circles squares to twice the product of their
variables, up to a sign.  Edge maps commute round a square, with a composite that is not zero.

## Main results

* `FoamCat.KhRTwo.exists_signs_of_sq`: both maps are edge maps up to signs.
* `FoamCat.KhRTwo.edgeLin_comm`, `FoamCat.KhRTwo.edgeLin_edgeLin_unit_ne_zero`: squares.
-/

namespace FoamCat.KhRTwo

open Sl2 KhovanovB.CubeCommutes Function

variable {X A B : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] {f : X → A} {g : X → B} {p q : X}

/-- There and back again the unit becomes the sum of the two variables at the crossing. -/
theorem edgeLin_edgeLin_unit (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g) :
    edgeLin g f p q (edgeLin f g p q (unit A)) =
      labelVar (f p) (unit A) + labelVar (f q) (unit A) := by
  by_cases he : f p = f q
  · have hs := h.split he
    rw [edgeLin_unit_split hs hg, map_add, edgeLin_labelVar h.symm hg hf,
      edgeLin_labelVar h.symm hg hf, edgeLin_unit_merge hs hf]
  · have hm := h.merge he
    rw [edgeLin_unit_merge hm hg, edgeLin_unit_split hm hf]

/-- The integers of maps both ways, when the crossing has two circles at the start. -/
theorem isUnit_mul_of_sq (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g)
    (hne : f p ≠ f q) {r r' : ℤ} {φ : ((A → Bool) → ℤ) →ₗ[ℤ] ((B → Bool) → ℤ)}
    {ψ : ((B → Bool) → ℤ) →ₗ[ℤ] ((A → Bool) → ℤ)} (hφ : φ = r • edgeLin f g p q)
    (hψ : ψ = r' • edgeLin g f p q) (ε : ℤˣ)
    (hsq : ψ (φ (ψ (φ (unit A)))) =
      (ε : ℤ) • (2 : ℤ) • labelVar (f p) (labelVar (f q) (unit A))) : IsUnit (r * r') := by
  have round : ∀ e, ψ (φ (labelVar (f e) (unit A))) = (r * r') •
      (labelVar (f e) (labelVar (f p) (unit A)) + labelVar (f e) (labelVar (f q) (unit A))) := by
    intro e
    rw [hφ, hψ, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_comm r' r,
      edgeLin_labelVar h hf hg, edgeLin_labelVar h.symm hg hf, edgeLin_edgeLin_unit h hf hg,
      map_add]
  have one : ψ (φ (unit A)) =
      (r * r') • (labelVar (f p) (unit A) + labelVar (f q) (unit A)) := by
    rw [hφ, hψ, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_comm r' r,
      edgeLin_edgeLin_unit h hf hg]
  rw [one, map_smul, map_smul, map_add, map_add, round, round] at hsq
  have e1 : update (update (update (fun _ : A => false) (f p) true) (f q) true) (f q) false =
      update (fun _ => false) (f p) true := by
    rw [update_idem]
    exact update_eq_self_iff.2 (by rw [update_of_ne hne.symm])
  have e2 : ∀ a : A, update (update (fun _ => false) a true) a false = fun _ => false := fun a => by
    rw [update_idem]
    exact update_eq_self _ _
  have e3 : update (update (update (fun _ : A => false) (f p) true) (f q) true) (f p) false =
      update (fun _ => false) (f q) true := by
    rw [update_comm hne.symm, update_idem]
    congr 1
    exact update_eq_self _ _
  have k : r * r' * (r * r' + r * r') = ε * 2 := by
    have k := congrFun hsq (update (update (fun _ => false) (f p) true) (f q) true)
    simp only [Pi.smul_apply, Pi.add_apply, labelVar_apply, smul_eq_mul, e1, e2, e3, update_self,
      update_of_ne hne, update_of_ne hne.symm, unit, Pi.single_apply] at k
    simpa using k
  have k' : r * r' * (r * r') = ε := by linarith
  exact isUnit_of_mul_isUnit_left (k' ▸ ε.isUnit)

/-- **Edge maps from round trips.** Maps both ways along an edge that commute with the variables
and have the degrees of saddles are the edge maps up to signs, if the round trip from the end where
the crossing has two circles squares to twice the product of their variables up to a sign. -/
theorem exists_signs_of_sq (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g)
    (φ : ((A → Bool) → ℤ) →ₗ[ℤ] ((B → Bool) → ℤ))
    (ψ : ((B → Bool) → ℤ) →ₗ[ℤ] ((A → Bool) → ℤ))
    (hφ : ∀ e F, φ (labelVar (f e) F) = labelVar (g e) (φ F))
    (hψ : ∀ e F, ψ (labelVar (g e) F) = labelVar (f e) (ψ F))
    (hdφ : ∀ ℓ, φ (unit A) ℓ ≠ 0 → xCount ℓ = edgeShift f p q)
    (hdψ : ∀ ℓ, ψ (unit B) ℓ ≠ 0 → xCount ℓ = edgeShift g p q)
    (hsq : f p ≠ f q → ∃ ε : ℤˣ, ψ (φ (ψ (φ (unit A)))) =
      (ε : ℤ) • (2 : ℤ) • labelVar (f p) (labelVar (f q) (unit A)))
    (hsq' : g p ≠ g q → ∃ ε : ℤˣ, φ (ψ (φ (ψ (unit B)))) =
      (ε : ℤ) • (2 : ℤ) • labelVar (g p) (labelVar (g q) (unit B))) :
    ∃ σ σ' : ℤˣ, φ = (σ : ℤ) • edgeLin f g p q ∧ ψ = (σ' : ℤ) • edgeLin g f p q := by
  obtain ⟨r, hr⟩ := exists_eq_smul_edgeLin h hf hg φ hφ hdφ
  obtain ⟨r', hr'⟩ := exists_eq_smul_edgeLin (g := f) h.symm hg hf ψ hψ hdψ
  have hu : IsUnit (r * r') := by
    by_cases hne : f p = f q
    · obtain ⟨ε, hε⟩ := hsq' (h.split hne).1
      rw [mul_comm]
      exact isUnit_mul_of_sq h.symm hg hf (h.split hne).1 hr' hr ε hε
    · obtain ⟨ε, hε⟩ := hsq hne
      exact isUnit_mul_of_sq h hf hg hne hr hr' ε hε
  exact ⟨(isUnit_of_mul_isUnit_left hu).unit, (isUnit_of_mul_isUnit_right hu).unit, hr, hr'⟩

/-- The edge map seen on the labellings of points. -/
theorem sum_edgeLin_mul_image (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g)
    (F : (A → Bool) → ℤ) (L : X → Bool) :
    ∑ ℓ', edgeLin f g p q F ℓ' * image g ℓ' L =
      edgeOp f p q (fun L' => ∑ ℓ, F ℓ * image f ℓ L') L := by
  rw [edgeOp_sum]
  simp only [edgeLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ _ => by rw [← Finset.mul_sum, sum_edgeCoeff h hf hg]

section Square

variable {A₀ A₁ A₂ A₃ : Type*} [Fintype A₀] [DecidableEq A₀] [Fintype A₁] [DecidableEq A₁]
  [Fintype A₂] [DecidableEq A₂] [Fintype A₃] [DecidableEq A₃] {f₀ : X → A₀} {f₁ : X → A₁}
  {f₂ : X → A₂} {f₃ : X → A₃} {p' q' : X} (h₁ : MergeOrSplit f₀ f₁ p q)
  (h₃ : MergeOrSplit f₁ f₃ p' q') (hf₀ : Surjective f₀) (hf₁ : Surjective f₁) (hf₃ : Surjective f₃)
include h₁ h₃ hf₀ hf₁ hf₃

/-- Two edge maps in succession, seen on the labellings of points. -/
theorem sum_edgeLin_edgeLin_mul_image (F : (A₀ → Bool) → ℤ) (L : X → Bool) :
    ∑ ℓ, edgeLin f₁ f₃ p' q' (edgeLin f₀ f₁ p q F) ℓ * image f₃ ℓ L =
      ∑ ℓ, F ℓ * edgeOp f₁ p' q' (edgeOp f₀ p q (image f₀ ℓ)) L := by
  rw [sum_edgeLin_mul_image h₃ hf₁ hf₃, ← edgeOp_sum]
  congr 1
  funext L'
  rw [sum_edgeLin_mul_image h₁ hf₀ hf₁, edgeOp_sum]

/-- **Two edge maps in succession are not zero** on the unit. -/
theorem edgeLin_edgeLin_unit_ne_zero :
    edgeLin f₁ f₃ p' q' (edgeLin f₀ f₁ p q (unit A₀)) ≠ 0 := by
  intro h0
  obtain ⟨L, hL⟩ := exists_edgeOp_edgeOp_image_ne_zero f₀ f₁ p q p' q' hf₀ (fun _ => false) rfl rfl
    rfl
  apply hL
  have h := sum_edgeLin_edgeLin_mul_image h₁ h₃ hf₀ hf₁ hf₃ (unit A₀) L
  rw [h0] at h
  simpa [unit, Pi.single_apply] using h.symm

/-- **Edge maps commute round a square.** -/
theorem edgeLin_comm (h₂ : MergeOrSplit f₀ f₂ p' q') (h₃' : MergeOrSplit f₂ f₃ p q)
    (hf₂ : Surjective f₂) (F : (A₀ → Bool) → ℤ) :
    edgeLin f₁ f₃ p' q' (edgeLin f₀ f₁ p q F) = edgeLin f₂ f₃ p q (edgeLin f₀ f₂ p' q' F) := by
  refine coeff_eq_of_sum_mul_image_eq hf₃ _ _ fun L => ?_
  rw [sum_edgeLin_edgeLin_mul_image h₁ h₃ hf₀ hf₁ hf₃,
    sum_edgeLin_edgeLin_mul_image h₂ h₃' hf₀ hf₂ hf₃]
  exact Finset.sum_congr rfl fun ℓ _ => by rw [face_commutes h₁ h₂ h₃' h₃]

end Square

end FoamCat.KhRTwo
