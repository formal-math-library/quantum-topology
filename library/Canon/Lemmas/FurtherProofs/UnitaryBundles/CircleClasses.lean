/-
Maps of a quotient of the half-plane to the circle.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.FuchsianQuotient
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Periods

/-!
# Classes of maps to the circle

Maps to the circle of a quotient of the upper half-plane lift to functions that the group changes by
multiples of `2π`. So their classes are the homomorphisms of the group to the integers.

## Main results

* `UnitaryBundles.nonempty_H1_equiv`: the classes are the homomorphisms to the integers.
* `UnitaryBundles.nonempty_surfaceGroup_hom_equiv`: those of a surface group.
-/

noncomputable section

open Bruschlinsky FlatConnection LowDimensionalTopology.TwistedHodge Topology UpperHalfPlane
open scoped MatrixGroups Real

namespace UnitaryBundles

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] (j : Γ →* SL(2, ℝ))

/-- The functions on the half-plane that the group changes by multiples of `2π`. -/
def circlePeriods : Submodule ℤ (C(ℍ, ℝ) × (Additive Γ →+ ℤ)) where
  carrier := {m | ∀ γ z, m.1 (j γ • z) = m.1 z + 2 * π * m.2 (.ofMul γ)}
  add_mem' hm hm' γ z := by simp [hm γ z, hm' γ z]; ring
  zero_mem' _ _ := by simp
  smul_mem' r m hm γ z := by simp [hm γ z]; ring

variable {j} {p : C(ℍ, X)}

/-- A continuous function with values in the multiples of `2π` is constant. -/
theorem exists_eq_of_exp_eq_one (G : C(ℍ, ℝ)) (hG : ∀ z, Circle.exp (G z) = 1) :
    ∃ n : ℤ, ∀ z, G z = 2 * π * n := by
  obtain ⟨g, hg, h⟩ := exists_isLocallyConstant_of_exp_eq_one G hG
  exact ⟨g I, fun z ↦ by rw [h z, hg.apply_eq_of_preconnectedSpace z I, mul_comm]⟩

/-- **Classes of maps to the circle** of the quotient of the half-plane by a group. -/
theorem nonempty_H1_equiv (hpc : IsProperCocompact j) (hp : IsQuotientMap p)
    (hj : ∀ z w, p z = p w ↔ ∃ γ, j γ • z = w) : Nonempty (H1 X ≃ₗ[ℤ] (Additive Γ →+ ℤ)) := by
  have hlift {Y : Type} [TopologicalSpace Y] (f : C(ℍ, Y)) (hf : ∀ γ z, f (j γ • z) = f z) :
      ∃ u : C(X, Y), ∀ z, u (p z) = f z := by
    have h : Function.FactorsThrough f p := fun z w h ↦ by
      obtain ⟨γ, rfl⟩ := (hj z w).1 h
      exact (hf γ z).symm
    exact ⟨hp.lift f h, DFunLike.congr_fun (hp.lift_comp f h)⟩
  choose e he using fun m : circlePeriods j ↦ hlift (Circle.exp.comp m.1.1) fun γ z ↦ by
    simp [m.2 γ z, Circle.exp_add, mul_comm (2 * π)]
  let L : circlePeriods j →ₗ[ℤ] H1 X := AddMonoidHom.toIntLinearMap
    (AddMonoidHom.mk' (fun m ↦ cls (e m)) fun m m' ↦ by
      rw [← cls_mul]
      congr 1
      refine ContinuousMap.ext fun x ↦ ?_
      obtain ⟨z, rfl⟩ := hp.surjective x
      simp [he, Circle.exp_add])
  let S : circlePeriods j →ₗ[ℤ] (Additive Γ →+ ℤ) :=
    LinearMap.snd ℤ _ _ ∘ₗ (circlePeriods j).subtype
  have hL : Function.Surjective L := fun a ↦ by
    obtain ⟨u, rfl⟩ := cls_surjective a
    obtain ⟨φ, hφ⟩ := isNull_of_contractibleSpace (u.comp p)
    choose c hc using fun γ ↦ exists_eq_of_exp_eq_one
      (φ.comp ⟨fun z ↦ j γ • z, continuous_const_smul _⟩ - φ) fun z ↦ by
        have h1 := hφ (j γ • z)
        rw [ContinuousMap.comp_apply, ← (hj z _).2 ⟨γ, rfl⟩] at h1
        simp [Circle.exp_sub, ← h1, ← hφ z]
    have hc' (γ z) : φ (j γ • z) = φ z + 2 * π * c γ := sub_eq_iff_eq_add'.1 (hc γ z)
    refine ⟨⟨(φ, AddMonoidHom.mk' (fun γ ↦ c γ.toMul) fun γ δ ↦ ?_), hc'⟩, congrArg cls
      (ContinuousMap.ext fun x ↦ ?_)⟩
    · have h1 := hc' (γ.toMul * δ.toMul) I
      rw [map_mul, mul_smul, hc', hc', add_assoc, add_right_inj, ← mul_add,
        mul_right_inj' (by positivity), add_comm] at h1
      exact_mod_cast h1.symm
    · obtain ⟨z, rfl⟩ := hp.surjective x
      exact (he _ z).trans (hφ z).symm
  have hS : Function.Surjective S := fun c ↦ by
    obtain ⟨P, hP, hP'⟩ := hpc.exists_competitor (V := ℂ) (R := 1)
      (c := fun γ ↦ 2 * π * c (.ofMul γ)) fun γ δ ↦ by simp [mul_add]
    refine ⟨⟨(⟨fun z : ℍ ↦ (P z).re, Complex.continuous_re.comp (hP'.continuousOn.comp_continuous
      UpperHalfPlane.continuous_coe fun z ↦ z.im_pos)⟩, c), fun γ z ↦ ?_⟩, rfl⟩
    have h := congrArg Complex.re (hP γ z z.im_pos)
    rw [moebius_coe] at h
    refine h.trans ?_
    simp [add_comm]
  have hk : LinearMap.ker L = LinearMap.ker S := by
    ext m
    refine cls_eq_zero_iff.trans ⟨fun ⟨G, hG⟩ ↦ ?_, fun hm ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_eq_of_exp_eq_one (m.1.1 - G.comp p) fun z ↦ by
        simp [Circle.exp_sub, ← hG, he]
      refine AddMonoidHom.ext fun γ ↦ ?_
      have h1 := (hn (j γ.toMul • I)).trans (hn I).symm
      simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply] at h1
      rw [← (hj I _).2 ⟨_, rfl⟩, sub_left_inj, m.2, add_eq_left] at h1
      exact (by simpa [Real.pi_ne_zero] using h1 : m.1.2 γ = 0)
    · obtain ⟨G, hG⟩ := hlift m.1.1 fun γ z ↦ by
        rw [m.2, show m.1.2 = 0 from hm]
        simp
      refine ⟨G, fun x ↦ ?_⟩
      obtain ⟨z, rfl⟩ := hp.surjective x
      rw [he, hG]
      rfl
  exact ⟨(L.quotKerEquivOfSurjective hL).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hk ≪≫ₗ
    S.quotKerEquivOfSurjective hS⟩

/-- Homomorphisms of the surface group to the integers. -/
theorem nonempty_surfaceGroup_hom_equiv (g : ℕ) :
    Nonempty ((Additive (RelatorGroup g) →+ ℤ) ≃ₗ[ℤ] (Fin g × Fin 2 → ℤ)) := by
  let L : (Additive (RelatorGroup g) →+ ℤ) →ₗ[ℤ] (Fin g × Fin 2 → ℤ) := AddMonoidHom.toIntLinearMap
    (AddMonoidHom.mk' (fun c x ↦ c (.ofMul (PresentedGroup.of x))) fun _ _ ↦ rfl)
  refine ⟨.ofBijective L ⟨fun c c' h ↦ ?_, fun c ↦ ?_⟩⟩
  · exact AddMonoidHom.toMultiplicativeRight.injective (PresentedGroup.ext fun x ↦ congrFun h x)
  · let F : FreeGroup (Fin g × Fin 2) →* Multiplicative ℤ := FreeGroup.lift fun x ↦ .ofAdd (c x)
    have hF : ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set _), F r = 1 := by
      rintro r rfl
      rw [FurtherTheory.Faithful.mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod]
      refine List.prod_eq_one fun x hx ↦ ?_
      obtain ⟨_, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    exact ⟨AddMonoidHom.toMultiplicativeRight.symm (PresentedGroup.toGroup hF), funext fun x ↦ by
      simp [L]⟩

end UnitaryBundles
