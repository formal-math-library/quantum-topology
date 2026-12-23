/-
Curves without winding in the resolved conifold stay near the zero section.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.Curves
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.MatrixVector
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Proofs.SphereClass
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ZeroSectionClass
import Canon.Lemmas.FurtherProofs.SkeinCount.Degree

/-!
# Curves without winding in the resolved conifold

Let a solid torus in the resolved conifold be Lagrangian for two symplectic forms `σ` and `σ'` such
that `2σ' - σ` is the form of the cone.  The area of the form of the cone vanishes for the curves
whose boundary does not wind around the solid torus.  So the solutions of small perturbations among
them are near the zero section, and they are closed.

## Main result

* `FurtherProofs.OoguriVafa.exists_forall_boundary_eq_empty`: the confinement.
-/

open AlgebraicTopology ConifoldTransition ConifoldTransition.ResolvedConifoldTest Function
open Manifold Set SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {i : SkeinCount.thickening Homfly.Annulus.region → X}
  {σ σ' : SymplecticForm 𝓘(ℝ, E) X}

/-- **Confinement.**  The solutions of a small perturbation of the complex structure whose boundary
does not wind around the solid torus are closed and lie near the zero section. -/
theorem exists_forall_boundary_eq_empty
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ e)
    (hr : range e = resolvedConifold) (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (ht' : σ'.IsTamed J) (hc : ∀ x v w, σ'.toFun x ![J x v, J x w] = σ'.toFun x ![v, w])
    (hJe : ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x (J x v) =
      complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x v))
    (hσ : ∀ x v w, σ.toFun x ![v, w] +
      coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x v,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x w] = 2 * σ'.toFun x ![v, w])
    (hK : ∀ r > 0, ∃ K, ∀ x, r ≤ ‖(e x).2‖ → ∀ v, σ'.toFun x ![v, J x v] ≤
      K * coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x v,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x (J x v)])
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hic : IsClosed (range i))
    (h0 : Manifold.pullback (𝓡 3) 𝓘(ℝ, E) i σ.toFun = 0)
    (h0' : Manifold.pullback (𝓡 3) 𝓘(ℝ, E) i σ'.toFun = 0)
    (hiz : ∀ p, e (i p) ∉ zeroSection)
    {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
    (hd : IsDegree e i d) (m : ℤ) {O : Set X} (hO : IsOpen O) (hzO : e ⁻¹' zeroSection ⊆ O) :
    ∃ ε > 0, ∀ (u : BareMap (range i))
      (J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
      (∀ p, IsWithin σ' J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
        ∀ A, HasClass (range i) u.toFun A → d A = (0, m) →
          (𝓡∂ 2).boundary u.carrier = ∅ ∧ ∀ p, u.toFun p ∈ O := by
  classical
  by_cases hex : ∃ A, d A = (0, m)
  swap
  · exact ⟨1, one_pos, fun u _ _ _ A _ hA => absurd ⟨A, hA⟩ hex⟩
  obtain ⟨A, hA⟩ := hex
  have hdi := hd.injective
  obtain ⟨a, ha⟩ := exists_area_conifold σ' he hr hi h0'
  obtain ⟨c, hc'⟩ := exists_coneArea he hr hi (fun x v w => (hσ x v w).trans (two_mul _)) h0 h0'
  -- the area of the form of the cone vanishes
  have hcA : c A = 0 := by
    obtain ⟨P, hP, -⟩ := existsUnique_zeroSection he.isEmbedding hr
    obtain ⟨h, hh⟩ := exists_torusHomotopyEquiv hi.isEmbedding
    have h2 := congrArg c (hdi (a₁ := (2 : ℤ) • A) (a₂ := m • _) (by
      rw [map_zsmul, hA, map_zsmul, (hd.exists_basis hh hP).1]
      ext <;> simp [mul_comm]))
    rw [map_zsmul, map_zsmul, apply_sphereClass_eq_zero he hr hP fun S _ _ _ _ v B hv hvz hB =>
      (hc' S v B hv hB).symm.trans (integral_coneForm_eq_zero he.contMDiff hv hvz), smul_zero] at h2
    simpa using h2
  obtain ⟨r, hr0, hC⟩ := exists_forall_le_norm_matrixVector he hr (hic.union hO.isClosed_compl) (by
    rintro _ (⟨p, rfl⟩ | hx)
    exacts [hiz p, fun h => hx (hzO h)])
  obtain ⟨K, hK⟩ := hK (r / 2 / (‖matrixVector‖ + 1)) (by positivity)
  have hm : ∀ x, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2 × Fin 2))
      (fun x => matrixVector (e x).2) x _ := fun x => hasMFDerivAt_matrixVector
    (he.contMDiff.mdifferentiable (by simp) x)
  have hcone : ∀ x v, coneForm ![mvfderiv 𝓘(ℝ, E) e x v, mvfderiv 𝓘(ℝ, E) e x (J x v)] =
      1 / 2 * ‖matrixVector (mvfderiv 𝓘(ℝ, E) e x v).2‖ ^ 2 := fun x v =>
    (congrArg (fun b => coneForm ![_, b]) (hJe x v)).trans ((coneForm_complexStructure _ _).trans
      (congrArg (1 / 2 * ·) (norm_matrixVector_sq _).symm))
  have hpos : ∀ (τ : SymplecticForm 𝓘(ℝ, E) X), τ.IsTamed J → ∀ x v, 0 ≤ τ.toFun x ![v, J x v] :=
    fun τ hτ x v => by
      rcases eq_or_ne v 0 with rfl | hv
      · exact ((τ.toFun x).map_coord_zero 0 rfl).ge
      · exact (hτ x v hv).le
  obtain ⟨ε, hε, h⟩ := exists_forall_norm_lt (w := fun x => matrixVector (e x).2) (K := 4 + |K|)
    hJ ht' hc ((matrixVector.comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
      (Fin 2 → Fin 2 → ℂ))).contDiff.contMDiff.comp he.contMDiff) (fun x v => by
      rw [(hm x).mfderiv]
      exact congrArg matrixVector (congrArg Prod.snd (hJe x v)))
    vectorForm_apply (half_pos hr0) (half_lt_self hr0) (fun x v => by
      rw [(hm x).mfderiv]
      have h1 := (congrArg (σ.toFun x ![v, J x v] + ·) (hcone x v)).symm.trans (hσ x v (J x v))
      have h3 := hpos σ ht x v
      have h4 := hpos σ' ht' x v
      show ‖matrixVector (mvfderiv 𝓘(ℝ, E) e x v).2‖ ^ 2 ≤ _
      nlinarith [abs_nonneg K]) (fun x hx v => by
      rw [(hm x).mfderiv]
      have h1 := (hK x ((div_le_iff₀ (by positivity)).2 (hx.trans ((matrixVector.le_opNorm _).trans
        (by nlinarith [norm_nonneg (e x).2])))) v).trans_eq (congrArg (K * ·) (hcone x v))
      show _ ≤ _ * ‖matrixVector (mvfderiv 𝓘(ℝ, E) e x v).2‖ ^ 2
      nlinarith [abs_nonneg K, le_abs_self K, sq_nonneg ‖matrixVector (mvfderiv 𝓘(ℝ, E) e x v).2‖])
    (fun x hx => hC x (.inl hx)) (a A)
  refine ⟨ε, hε, fun u J' hJ' hu A' hA' hdA => ?_⟩
  obtain rfl : A' = A := hdi (hdA.trans hA.symm)
  have key := h u (fun p => update J (u.toFun p) (J' p (u.toFun p))) (fun p x => by
      rcases eq_or_ne x (u.toFun p) with rfl | hx
      · rw [update_self]
        exact hJ' p
      · rw [update_of_ne hx]
        exact isWithin_self ht' _ _ _)
      ⟨hu.1, fun p => (hu.2 p).trans (DFunLike.congr_fun
        (update_self (u.toFun p) (J' p (u.toFun p)) J).symm _)⟩
      (ha _ _ A' hu.1 hA').le (by
    refine (congrArg _ (funext fun p => ContinuousAlternatingMap.ext fun b => ?_)).trans
      ((integral_const_smul (α := pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun
        (pullback 𝓘(ℝ, E) 𝓘(ℝ, Coord) e fun _ => coneForm)) 2).trans
          ((congrArg (2 * ·) ((hc' _ _ A' hu.1 hA').trans hcA)).trans (mul_zero _)))
    have h1 := fun v => DFunLike.congr_fun
      ((hm (u.toFun p)).comp p ((hu.1 p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
    refine (congrArg vectorForm (funext fun k => ?_)).trans ((vectorForm_matrixVector
      (mvfderiv 𝓘(ℝ, E) e (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (b 0)))
      (mvfderiv 𝓘(ℝ, E) e (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (b 1)))).trans
        (congrArg (2 * ·) (congrArg coneForm (funext fun k => ?_))))
    · fin_cases k
      exacts [h1 (b 0), h1 (b 1)]
    · fin_cases k <;> rfl)
  exact ⟨eq_empty_of_forall_notMem fun p hp => (key p).not_ge (hC _ (.inl (u.mapsTo_boundary hp))),
    fun p => by_contra fun hp => (key p).not_ge (hC _ (.inr hp))⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
