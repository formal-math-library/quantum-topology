/-
The form of a diagram on the compactified configurations on a knot.
-/
import Canon.Lemmas.Jacobi.Compactification.Form
import Canon.Lemmas.Jacobi.Compactification.Gauss

/-!
# The form of a diagram on the compactification

The form made of the extended directions of the edges gives, along the configurations, the
configuration density: a direction differs from the difference of the two points by a positive
factor, which the solid angle forms do not see.

## Main results

* `Jacobi.Compactification.exists_knotForm`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter NormedSpace Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Jacobi.Compactification

open Convergence (Space Config pairForm pairForm_apply configBasis velocity)

variable {t s : ℕ} {γ : ℝ → Space}

theorem configBasis_eq (a : HalfEdge (Fin t) (Fin s)) :
    (configBasis a : Config t s) = Sum.elim (fun a : Fin t × Fin 3 =>
        ((0, Pi.single a.1 (EuclideanSpace.single a.2 1)) :
          (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))))
      (fun l => (Pi.single l 1, 0)) a := by
  rcases a with ⟨v, i⟩ | l <;>
    simp only [configBasis, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
      Equiv.sumComm_symm, Equiv.sumComm_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr, Equiv.sigmaEquivProd_symm_apply,
      Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr] <;>
    refine Prod.ext ?_ ?_ <;> simp

theorem contDiff_spherePosition (hγ : ContDiff ℝ ∞ γ) (v : Option (Fin t ⊕ Fin s)) :
    ContDiff ℝ ∞ fun c : Config t s => spherePosition γ c v := by
  rcases v with _ | v | l
  · exact contDiff_const
  · exact contDiff_stereoInv.comp ((contDiff_apply ℝ Space v).comp contDiff_snd)
  · exact contDiff_stereoInv.comp (hγ.comp ((contDiff_apply ℝ ℝ l).comp contDiff_fst))

theorem contDiffAt_knotBlowupMap (hγ : ContDiff ℝ ∞ γ) {c : Config t s}
    (hc : Function.Injective (Diagram.knotPosition γ c)) :
    ContDiffAt ℝ ∞ (knotBlowupMap γ) c := by
  rw [show knotBlowupMap γ = fun c : Config t s => ((spherePosition γ c,
    fun A => direction A (spherePosition γ c)) : BlowupSpace t s) from funext knotBlowupMap_eq]
  have hP : ContDiff ℝ ∞ fun c : Config t s => spherePosition γ c :=
    contDiff_pi.2 (contDiff_spherePosition hγ)
  refine hP.contDiffAt.prodMk (contDiffAt_pi.2 fun A => ?_)
  rcases le_or_gt A.card 1 with hA | hA
  · simp only [direction_of_card_le_one hA]
    exact contDiffAt_const
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hA
    exact (contDiffAt_direction ⟨i, hi, j, hj, (injective_spherePosition c hc).ne hij⟩).comp c
      hP.contDiffAt

theorem eventually_injective (hγ : ContDiff ℝ ∞ γ) {c : Config t s}
    (hc : Function.Injective (Diagram.knotPosition γ c)) :
    ∀ᶠ u in 𝓝 c, Function.Injective (Diagram.knotPosition γ u) := by
  have h : ∀ p : (Fin t ⊕ Fin s) × (Fin t ⊕ Fin s), ∀ᶠ u in 𝓝 c,
      Diagram.knotPosition γ u p.1 = Diagram.knotPosition γ u p.2 → p.1 = p.2 := fun p => by
    rcases eq_or_ne p.1 p.2 with h | h
    · exact Eventually.of_forall fun _ _ => h
    · exact eventually_of_mem ((isOpen_ne_fun (Convergence.continuous_knotPosition hγ p.1)
        (Convergence.continuous_knotPosition hγ p.2)).mem_nhds (hc.ne h))
          fun u hu he => absurd he hu
  exact (eventually_all.2 h).mono fun u hu a b hab => hu (a, b) hab

/-- A direction and its derivative have the solid angle form of the difference. -/
theorem solidAngleForm_normalize {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X → Space} {P' : X →L[ℝ] Space} {c : X} (hP : HasFDerivAt P P' c) (h0 : P c ≠ 0)
    (u v : X) :
    solidAngleForm (normalize (P c)) ![fderiv ℝ (fun x => normalize (P x)) c u,
      fderiv ℝ (fun x => normalize (P x)) c v] = solidAngleForm (P c) ![P' u, P' v] := by
  have hr : DifferentiableAt ℝ (fun x => ‖P x‖⁻¹) c :=
    (hP.differentiableAt.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)
  have h : HasFDerivAt (fun x => normalize (P x)) _ c := hr.hasFDerivAt.smul hP
  rw [h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  exact Convergence.solidAngleForm_rescale (inv_pos.2 (norm_pos_iff.2 h0)) _ _ _ _ _

/-- **The form of a diagram on the compactification.** -/
theorem exists_knotForm (hγ : ContDiff ℝ ∞ γ) (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree)
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (S : ∀ z : knotCompactification t s γ,
      CornerSlice (t * 3 + s) (knotCompactification t s γ) (z : BlowupSpace t s))
    (F : HalfEdge (Fin t) (Fin s) → knotCompactification t s γ → Space)
    (hF : ∀ h (z : knotCompactification t s γ), ∃ O : Set (BlowupSpace t s), IsOpen O ∧
      (z : BlowupSpace t s) ∈ O ∧ ∃ G : BlowupSpace t s → Space, ContDiffOn ℝ ∞ G O ∧
        ∀ z' : knotCompactification t s γ, (z' : BlowupSpace t s) ∈ O → F h z' = G z')
    (h0 : ∀ h z, ‖F h z‖ = 1)
    (hval : ∀ h c, Function.Injective (Diagram.knotPosition γ c) →
      ∀ z : knotCompactification t s γ, z.1 = knotBlowupMap γ c → F h z = knotGaussMap D γ h c) :
    letI := cornerChartedSpace S
    letI := isManifold_cornerChartedSpace S
    ∃ Ω : (z : knotCompactification t s γ) →
        TangentSpace (modelWithCornersEuclideanQuadrant (t * 3 + s)) z
          [⋀^Fin (t * 3 + s)]→L[ℝ] ℝ,
      IsSmoothForm (modelWithCornersEuclideanQuadrant (t * 3 + s)) Ω ∧
      ∀ (e : Fin (t * 3 + s) ≃ HalfEdge (Fin t) (Fin s)),
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ ι : Config t s → knotCompactification t s γ,
        (∀ c, Function.Injective (Diagram.knotPosition γ c) → (ι c).1 = knotBlowupMap γ c) →
        ∀ c, Function.Injective (Diagram.knotPosition γ c) →
          Ω (ι c) (fun j => mfderiv 𝓘(ℝ, Config t s)
              (modelWithCornersEuclideanQuadrant (t * 3 + s)) ι c
              (Sum.elim (fun a : Fin t × Fin 3 =>
                  ((0, Pi.single a.1 (EuclideanSpace.single a.2 1)) :
                    (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))))
                (fun l => (Pi.single l 1, 0)) (e j))) =
            ε * D.knotConfigurationDensity T γ c := by
  let := cornerChartedSpace S
  have := isManifold_cornerChartedSpace S
  have hp := Convergence.pair_involutive D
  have hT' := Convergence.mem_iff_pair_notMem hT
  obtain ⟨Ω, hΩs, hΩ⟩ := exists_smoothForm S hp hT' Diagram.halfEdgeIndex F hF
    (fun h z hz => by simpa [hz] using h0 h z) ((2 : ℝ) ^ T.card)⁻¹
  refine ⟨Ω, hΩs, fun e => ⟨((Equiv.Perm.sign (Diagram.halfEdgeIndex.trans e) : ℤ) : ℝ), ?_,
    fun ι hι c hc => ?_⟩⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (Diagram.halfEdgeIndex.trans e)) with h | h <;>
      simp [h]
  set π : Equiv.Perm (HalfEdge (Fin t) (Fin s)) := Diagram.halfEdgeIndex.trans e
  have hev : ∀ᶠ u in 𝓝 c, (ι u : BlowupSpace t s) = knotBlowupMap γ u :=
    (eventually_injective hγ hc).mono fun u hu => hι u hu
  have hdiff := (contDiffAt_knotBlowupMap hγ hc).differentiableAt (by simp)
  set P : HalfEdge (Fin t) (Fin s) → Config t s → Space := fun h u =>
    Diagram.knotPosition γ u (Diagram.vertexOf (D.pair h)) -
      Diagram.knotPosition γ u (Diagram.vertexOf h)
  have hP : ∀ h, HasFDerivAt (P h) (velocity γ c (Diagram.vertexOf (D.pair h)) -
      velocity γ c (Diagram.vertexOf h)) c := fun h =>
    (Convergence.hasFDerivAt_knotPosition hγ c _).sub (Convergence.hasFDerivAt_knotPosition hγ c _)
  have hFP : ∀ h, ∀ᶠ u in 𝓝 c, F h (ι u) = normalize (P h u) := fun h =>
    (eventually_injective hγ hc).mono fun u hu => hval h u hu _ (hι u hu)
  have happ : ∀ h (v : Config t s), cornerDeriv S (F h) (ι c)
      (mfderiv 𝓘(ℝ, Config t s) (modelWithCornersEuclideanQuadrant (t * 3 + s)) ι c v) =
        fderiv ℝ (fun u => normalize (P h u)) c v := fun h v =>
    cornerDeriv_mfderiv S (contMDiff_corner_of_local S (hF h)) hev hdiff (hFP h) v
  rw [Convergence.density_eq_pairForm D hT, mul_left_comm]
  refine (hΩ _ _).trans (congrArg (((2 : ℝ) ^ T.card)⁻¹ * ·) ?_)
  have hperm := (pairForm hp hT' (fun h => P h c) (fun h => ((velocity γ c
      (Diagram.vertexOf (D.pair h)) - velocity γ c (Diagram.vertexOf h) :
        Config t s →L[ℝ] Space) : Config t s →ₗ[ℝ] Space))).map_perm configBasis π
  rw [Units.smul_def, zsmul_eq_mul] at hperm
  refine Eq.trans ?_ hperm
  rw [pairForm_apply, pairForm_apply]
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) (Finset.prod_congr rfl fun h _ => ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.coe_coe]
  rw [hval h c hc _ (hι c hc)]
  have hne : P h c ≠ 0 := sub_ne_zero.2 fun he => hD h (hc he)
  refine Eq.trans ?_ (solidAngleForm_normalize (hP h) hne (configBasis (π (σ h)))
    (configBasis (π (σ (D.pair h)))))
  rw [← happ, ← happ, configBasis_eq (π (σ h)), configBasis_eq (π (σ (D.pair h)))]
  rfl

end Jacobi.Compactification
