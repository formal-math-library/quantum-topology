/-
The homology of a surgery cone does not depend on the flip equivalence.
-/
import Canon.KnotFloer.MappingConeHomology
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeBasics
import Canon.Lemmas.KnotFloer.SurgeryFormula.GradedHomology
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereAxes

/-!
# Changing the flip of a surgery cone

A homotopy of two flip equivalences gives an automorphism of the cone that carries one differential
to the other, commutes with `U` and keeps the grading.  So the homology of a cone may be computed
with any flip, when there is one up to homotopy.

## Main results

* `SurgeryFormula.exists_coneEquiv_of_isHomotopic`: the automorphism.
* `SurgeryFormula.hasRelativelyGradedEquiv_flip`: the graded homology modules agree.
* `SurgeryFormula.nonempty_coneHomology_equiv_flip`: the homology modules of all cones agree.
-/

noncomputable section

open Finsupp HeegaardFloer
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

variable {G : Type*} {C : KnotComplex G}

/-- The differential of a cone with consecutive labels lowers the grading by one. -/
theorem isHomogeneous_coneDifferential_flip (e : FlipEquivalence C) (s : ℤ → ℤ) :
    IsHomogeneous (coneGrading C s 1) (coneGrading C s 1) (-1) (coneDifferential C e s 1) := by
  classical
  rintro (⟨n, p⟩ | ⟨n, p⟩) r hr
  · rw [show single (Sum.inl ⟨n, p⟩ : ConeBasis C s) (1 : ZMod 2) =
      coneInclA C s n (single p 1) by simp [coneInclA], coneDifferential_inclA] at hr
    rcases Finset.mem_union.1 (support_add hr) with h | h
    · rcases Finset.mem_union.1 (support_add h) with h' | h'
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h')
        have h1 := (aComplex C (s n)).differential_homogeneous p q hq
        simp only [coneGrading, Sum.elim_inl] at h1 ⊢
        omega
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h')
        have h1 := (verticalMap C (s n)).2.2.2 p q hq
        simp only [coneGrading, Sum.elim_inl, Sum.elim_inr] at h1 ⊢
        omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
      have h1 := (horizontalMap C (s n) e).2.2.2 p q hq
      simp only [coneGrading, Sum.elim_inl, Sum.elim_inr, coneShift_succ] at h1 ⊢
      omega
  · rw [show single (Sum.inr (n, p) : ConeBasis C s) (1 : ZMod 2) =
      coneInclB C s n (single p 1) by simp [coneInclB], coneDifferential_inclB] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support hr)
    have h1 := (bComplex C).differential_homogeneous p q hq
    simp only [coneGrading, Sum.elim_inr] at h1 ⊢
    omega

/-- The differential of a cone with consecutive labels and the chosen flip lowers the grading by
one. -/
theorem isHomogeneous_coneDifferential (hC : HasFlipEquivalence C) (s : ℤ → ℤ) :
    IsHomogeneous (coneGrading C s 1) (coneGrading C s 1) (-1) (coneDifferential C hC s 1) :=
  isHomogeneous_coneDifferential_flip _ s

/-- Homotopic flips give isomorphic cones, by an automorphism keeping the grading of the cone
with consecutive labels. -/
theorem exists_coneEquiv_of_isHomotopic (e₁ e₂ : FlipEquivalence C)
    (he : IsHomotopic (bComplex' C) (bComplex C) 0 e₁.1 e₂.1) (s : ℤ → ℤ) (step : ℤ) :
    ∃ Φ : (ConeBasis C s →₀ ZMod 2) ≃ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2),
      (∀ v, Φ (coneDifferential C e₁ s step v) = coneDifferential C e₂ s step (Φ v)) ∧
      (∀ v, Φ (coneU C s v) = coneU C s (Φ v)) ∧
      (step = 1 → IsHomogeneous (coneGrading C s 1) (coneGrading C s 1) 0 Φ.toLinearMap) := by
  classical
  obtain ⟨H, hHU, hHd, hH⟩ := he
  let P : ∀ n, (aComplex C (s n)).Chain →ₗ[ZMod 2] (bComplex' C).Chain := fun n =>
    projection (infinityShift G (s n)) (aComplex C (s n)).basis (bComplex' C).basis
  let Φ : (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2) :=
    linearCombination (ZMod 2) <| Sum.elim
      (fun p : Σ n : ℤ, regionBasis C.alexander (aRegion (s n)) =>
        coneInclA C s p.1 (single p.2 1) + coneInclB C s (p.1 + step) (H (P p.1 (single p.2 1))))
      fun p : ℤ × regionBasis C.alexander bRegion => coneInclB C s p.1 (single p.2 1)
  have hA : ∀ n v, Φ (coneInclA C s n v) =
      coneInclA C s n v + coneInclB C s (n + step) (H (P n v)) := fun n v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]; abel
    | single p c =>
      rw [← smul_single_one p c]
      simp only [map_smul, ← smul_add]
      refine congrArg (c • ·) ?_
      simp [Φ, coneInclA]
  have hB : ∀ n v, Φ (coneInclB C s n v) = coneInclB C s n v := fun n v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | single p c =>
      rw [← smul_single_one p c]
      simp only [map_smul]
      refine congrArg (c • ·) ?_
      simp [Φ, coneInclB]
  have hinv : Φ ∘ₗ Φ = LinearMap.id := cone_hom_ext C s
    (fun n v => by
      rw [LinearMap.comp_apply, hA, map_add, hA, hB, add_assoc, ZModModule.add_self, add_zero,
        LinearMap.id_apply])
    fun n v => by rw [LinearMap.comp_apply, hB, hB, LinearMap.id_apply]
  refine ⟨LinearEquiv.ofLinearMap Φ Φ hinv hinv, fun v => ?_, fun v => ?_, fun hstep b r hr => ?_⟩
  · refine LinearMap.congr_fun (f := Φ ∘ₗ coneDifferential C e₁ s step)
      (g := coneDifferential C e₂ s step ∘ₗ Φ) (cone_hom_ext C s (fun n v => ?_) fun n v => ?_) v
    · simp only [LinearMap.comp_apply, coneDifferential_inclA, map_add, hA, hB,
        coneDifferential_inclB]
      have hP : P n ((aComplex C (s n)).differential v) = (bComplex' C).differential (P n v) :=
        LinearMap.congr_fun (isGradedChainMap_projection_shift C (s n)).1 v
      have key := congrArg (coneInclB C s (n + step)) (LinearMap.congr_fun hH (P n v))
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, ← hP] at key
      change coneInclB C s (n + step) ((horizontalMap C (s n) e₁).1 v) +
          coneInclB C s (n + step) ((horizontalMap C (s n) e₂).1 v) = _ at key
      set h₁ := coneInclB C s (n + step) ((horizontalMap C (s n) e₁).1 v)
      set h₂ := coneInclB C s (n + step) ((horizontalMap C (s n) e₂).1 v)
      set α := coneInclB C s (n + step) (H (P n ((aComplex C (s n)).differential v)))
      set β := coneInclB C s (n + step) ((bComplex C).differential (H (P n v)))
      linear_combination (norm := module) key + ZModModule.add_self α - ZModModule.add_self h₂
    · simp only [LinearMap.comp_apply, coneDifferential_inclB, hB]
  · refine LinearMap.congr_fun (f := Φ ∘ₗ coneU C s) (g := coneU C s ∘ₗ Φ)
      (cone_hom_ext C s (fun n v => ?_) fun n v => ?_) v
    · simp only [LinearMap.comp_apply, coneU_inclA, hA, map_add, coneU_inclB]
      refine congrArg (_ + coneInclB C s (n + step) ·) ?_
      have h1 : P n ((aComplex C (s n)).U v) = (bComplex' C).U (P n v) :=
        LinearMap.congr_fun (isGradedChainMap_projection_shift C (s n)).2.1 v
      rw [h1]
      exact LinearMap.congr_fun hHU _
    · simp only [LinearMap.comp_apply, coneU_inclB, hB]
  · subst hstep
    simp only [LinearEquiv.toLinearMap_ofLinearMap] at hr
    rcases b with ⟨n, p⟩ | ⟨n, p⟩
    · rw [show single (Sum.inl ⟨n, p⟩ : ConeBasis C s) (1 : ZMod 2) =
        coneInclA C s n (single p 1) by simp [coneInclA], hA] at hr
      rcases Finset.mem_union.1 (support_add hr) with hr | hr
      · simp only [coneInclA, lmapDomain_apply, mapDomain_single] at hr
        rw [Finset.mem_singleton.1 (support_single_subset hr), add_zero]
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (mapDomain_support hr)
        have := IsHomogeneous.comp' (e := 1 - 2 * s n) hHd
          (isGradedChainMap_projection_shift C (s n)).2.2 (by ring) p q hq
        simp only [coneGrading, Sum.elim_inl, Sum.elim_inr, coneShift_succ] at this ⊢
        omega
    · rw [show single (Sum.inr (n, p) : ConeBasis C s) (1 : ZMod 2) =
        coneInclB C s n (single p 1) by simp [coneInclB], hB] at hr
      simp only [coneInclB, lmapDomain_apply, mapDomain_single] at hr
      rw [Finset.mem_singleton.1 (support_single_subset hr), add_zero]

/-- The homology of every cone is that of the cone with any flip in the place of the chosen
one. -/
theorem nonempty_coneHomology_equiv_flip (hC : HasFlipEquivalence C) (e : FlipEquivalence C)
    (s : ℤ → ℤ) (step : ℤ) :
    Nonempty (coneHomology C hC s step ≃ₗ[(ZMod 2)[X]] coneHomology C e s step) := by
  obtain ⟨Φ, hd, hU, -⟩ := exists_coneEquiv_of_isHomotopic hC.toFlipEquivalence e
    (isHomotopic_flipEquivalence C hC e) s step
  obtain ⟨Ψ, -⟩ := exists_linearEquiv_of_quasiIso
    (commute_coneU_coneDifferential C _ s step) (commute_coneU_coneDifferential C e s step)
    Φ.toLinearMap hd hU (fun v _ ⟨w, hw⟩ => ⟨Φ.symm w, Φ.injective (by
      rw [hd, Φ.apply_symm_apply]; exact hw)⟩)
    fun w hw => ⟨Φ.symm w, Φ.injective (by rw [hd, Φ.apply_symm_apply, hw, map_zero]),
      ⟨0, by simp⟩⟩
  exact ⟨Ψ⟩

/-- The graded homology of a cone with consecutive labels is that of the cone with any flip in the
place of the chosen one. -/
theorem hasRelativelyGradedEquiv_flip (hC : HasFlipEquivalence C) (e : FlipEquivalence C)
    (s : ℤ → ℤ) :
    HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C hC s 1)
      (coneHomologyDegree C e s 1) := by
  obtain ⟨Φ, hd, hU, hh⟩ := exists_coneEquiv_of_isHomotopic hC.toFlipEquivalence e
    (isHomotopic_flipEquivalence C hC e) s 1
  exact hasRelativelyGradedEquiv_of_quasiIso
    (commute_coneU_coneDifferential C _ s 1) (commute_coneU_coneDifferential C e s 1)
    (isHomogeneous_coneDifferential_flip _ s) (isHomogeneous_coneDifferential_flip e s)
    Φ.toLinearMap hd hU (hh rfl)
    (fun v _ ⟨w, hw⟩ => ⟨Φ.symm w, Φ.injective (by
      rw [hd, Φ.apply_symm_apply]; exact hw)⟩)
    fun w hw => ⟨Φ.symm w, Φ.injective (by rw [hd, Φ.apply_symm_apply, hw, map_zero]),
      ⟨0, by simp⟩⟩

end KnotFloer.SurgeryFormula
