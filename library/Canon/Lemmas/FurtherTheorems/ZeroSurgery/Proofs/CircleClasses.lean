/-
Lemmas only: the values of Spin^c structures on the powers of a map to the circle.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.Additive
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.CircleValue
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.RebasedPairing

/-!
# The values of `Spin^c` structures on a map to the circle

Each `Spin^c` structure has one value on each map to the circle.  The value on a power is the
multiple of the value, and homotopic maps have one value, so that the values on two generators of
the maps to the circle agree up to sign.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_hasCircleValue_zpow`: the values on a map and on a power of it.
* `FurtherTheorems.ZeroSurgery.HasCircleValue.unique`: the value is unique.
* `FurtherTheorems.ZeroSurgery.HasCircleValue.abs_eq`: the values on two generators.
-/

open scoped Manifold ContDiff Real
open Set Module HeegaardFloer FloerAnalysis FloerAnalysis.SpinAdmissible SeibergWitten

noncomputable section

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {θ η : M → ℂ} {s : Manifold.VectorFieldClass (𝓡 3) M}
  {k l : ℤ}

/-- The degree of a power. -/
theorem degree_zpow {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ x, u x ≠ 0) (m : ℤ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => θ x ^ m) ∧
      IsTuraevClass.degree o he (fun x => θ x ^ m) u = m * IsTuraevClass.degree o he θ u := by
  have h0 : ∀ x, θ x ≠ 0 := fun x h => by simpa [h] using hθ1 x
  have hn : ∀ (m : ℤ) (x : M), ‖θ x ^ m‖ = 1 := fun m x => by rw [norm_zpow, hθ1, one_zpow]
  have hmul : ∀ {F G : M → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F → ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => F x * G x := fun hF hG =>
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hF.prodMk_space hG)
  have hinv : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (θ x)⁻¹ := by
    have : (fun x => (θ x)⁻¹) = fun x => starRingEnd ℂ (θ x) := funext fun x => by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hθ1]
      simp
    rw [this]
    exact Complex.conjCLE.contDiff.comp_contMDiff hθ
  have hone : IsTuraevClass.degree o he (fun _ : M => (1 : ℂ)) u = 0 := by
    have := degree_mul he ho (θ := fun _ : M => (1 : ℂ)) (θ' := fun _ => 1) contMDiff_const
      contMDiff_const (by simp) (by simp) hu hu0
    simp only [one_mul] at this
    linarith
  have hdinv : IsTuraevClass.degree o he (fun x => (θ x)⁻¹) u =
      -IsTuraevClass.degree o he θ u := by
    have := degree_mul he ho hθ hinv hθ1 (fun x => by rw [norm_inv, hθ1, inv_one]) hu hu0
    simp only [mul_inv_cancel₀ (h0 _), hone] at this
    linarith
  induction m using Int.induction_on with
  | zero => exact ⟨by simpa using contMDiff_const, by simpa using hone⟩
  | succ i hi =>
    have hz : (fun x => θ x ^ ((i : ℤ) + 1)) = fun x => θ x ^ (i : ℤ) * θ x :=
      funext fun x => zpow_add_one₀ (h0 x) _
    rw [hz]
    refine ⟨hmul hi.1 hθ, ?_⟩
    rw [degree_mul he ho hi.1 hθ (hn _) hθ1 hu hu0, hi.2]
    push_cast
    ring
  | pred i hi =>
    have hz : (fun x => θ x ^ (-(i : ℤ) - 1)) = fun x => θ x ^ (-(i : ℤ)) * (θ x)⁻¹ :=
      funext fun x => zpow_sub_one₀ (h0 x) _
    rw [hz]
    refine ⟨hmul hi.1 hinv, ?_⟩
    rw [degree_mul he ho hi.1 hinv (hn _) (fun x => by rw [norm_inv, hθ1, inv_one]) hu hu0, hi.2,
      hdinv]
    push_cast
    ring

/-- **The values on a map and on a power of it**, up to homotopy. -/
theorem exists_hasCircleValue_zpow [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ η) (hη1 : ∀ x, ‖η x‖ = 1) {m : ℤ} {u : C(M, ℝ)}
    (h : ∀ x, η x = θ x ^ m * Circle.exp (u x)) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    ∃ k, HasCircleValue o θ s k ∧ HasCircleValue o η s (m * k) := by
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame o
  induction s using Quotient.ind with
  | _ w =>
    obtain ⟨v, hv, hvs, hvc⟩ := exists_contMDiff_field he w.2
    obtain ⟨k, hk⟩ := exists_int_two_mul_degree o he ho hθ hθ1 hvs hv.2.1
    refine ⟨k, fun hd => ⟨e, he, v, hv, θ, ho, hvc, hvs, hθ, hθ1, hd, hk⟩,
      fun hd => ⟨e, he, v, hv, η, ho, hvc, hvs, hη, hη1, hd, ?_⟩⟩
    obtain ⟨hm, hdm⟩ := degree_zpow he ho hθ hθ1 hvs hv.2.1 m
    rw [degree_eq_of_lift o he ho hη hm (fun x => by rw [norm_zpow, hθ1, one_zpow])
      (g := fun x => u x / (2 * π)) (u.continuous.div_const _) (fun x => ?_) hvs hv.2.1, hdm]
    · push_cast
      rw [hk]
      ring
    · rw [h x, Circle.coe_exp]
      congr 2
      push_cast
      field_simp

/-- A `Spin^c` structure has one value on each map to the circle. -/
theorem HasCircleValue.unique (D : AnalyticDiagram o) (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (hk : HasCircleValue o θ s k) (hl : HasCircleValue o θ s l) : k = l := by
  obtain ⟨φ, -, hφ⟩ := Orientation.exists_isPeriodicDomain_isDual o D.isDiagram.isPointed
    ⟨fun x => ⟨θ x, mem_sphere_zero_iff_norm.2 (hθ1 x)⟩, hθ.subtype_mk _⟩
  exact hasChernPairing_unique D.isDiagram.isPointed (hk hφ) (hl hφ)

/-- **The values on two generators** agree up to sign. -/
theorem HasCircleValue.abs_eq [ConnectedSpace M] (D : AnalyticDiagram o) (hθ : IsCircleGenerator θ)
    (hη : IsCircleGenerator η) (hk : HasCircleValue o θ s k) (hl : HasCircleValue o η s l) :
    |k| = |l| := by
  have key : ∀ {θ η : M → ℂ} {k l : ℤ}, IsCircleGenerator θ → IsCircleGenerator η →
      HasCircleValue o θ s k → HasCircleValue o η s l → k ∣ l := fun hθ hη hk hl => by
    obtain ⟨m, u, hu⟩ := hθ.exists_zpow
      ⟨fun x => ⟨_, mem_sphere_zero_iff_norm.2 (hη.norm_eq_one x)⟩,
        hη.contMDiff.continuous.subtype_mk _⟩
    obtain ⟨a, ha, hb⟩ := exists_hasCircleValue_zpow o hθ.contMDiff hθ.norm_eq_one hη.contMDiff
      hη.norm_eq_one hu s
    rw [hk.unique D hθ.contMDiff.continuous hθ.norm_eq_one ha,
      hl.unique D hη.contMDiff.continuous hη.norm_eq_one hb]
    exact dvd_mul_left _ _
  exact abs_eq_abs.2 (Int.associated_iff.1
    (associated_of_dvd_dvd (key hθ hη hk hl) (key hη hθ hl hk)))

end FurtherTheorems.ZeroSurgery

end
