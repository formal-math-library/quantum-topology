/-
Hitchin's operators move the sections of vacua.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Coordinates
import Canon.Lemmas.FurtherProofs.LaszloHitchin.TwistVelocity
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordPatch
import Canon.Lemmas.FurtherProofs.LaszloRoute.HorizontalSections
import Canon.Lemmas.FurtherProofs.LaszloSection.ComparisonFamily

/-!
# Hitchin's operators move the sections of vacua

The derivatives of the sections of moving vacua are operators of order two in local homogeneous
coordinates of the moduli space, so they extend to operators on all smooth sections, with the
properties of Hitchin's.  By rigidity every connection of Hitchin differs from these by numbers.

## Main results

* `LaszloHitchin.exists_isOperatorAt_isVelocityAt`: the operators over an open set of markings.
* `LaszloHitchin.movesVacua`: Hitchin's connection moves the sections of vacua by numbers.
-/

noncomputable section

open Filter Topology Module FurtherTheory.Faithful FlatConnection QuantumRep.SUn LaszloRoute
  FurtherNotions.ExplicitFormula
  FurtherProofs.LaszloSection Set
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

section Family

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {T : Type} [NormedAddCommGroup T]
  [NormedSpace ℝ T] {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : ∀ y, IsTeichmullerPoint (h y)} {W : Set T} {κ : T → Q.Total → List (RootFactor N) → ℂ}

/-- The line bundles on the moduli space are ample. -/
theorem isAmple (Q : QuantumModuli g N 0) (hN : 2 ≤ N) : Q.IsAmple :=
  LaszloTheta.isAmple (hN := hN) fun h hh => by
    obtain ⟨W, κ, h0, hκ⟩ := exists_comparisonFamily Q hN (h := fun _ : ℝ => h) (fun _ => hh)
      (fun _ _ _ => contDiff_const) 0
    exact ⟨κ 0, hκ.isComparison (fun _ _ _ => contDiff_const) h0⟩

/-- **Hitchin's operators give the derivatives of the sections of moving vacua**, over an open set
of parameters. -/
theorem exists_isOperatorAt_isVelocityAt [FiniteDimensional ℝ T]
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hκ : IsComparisonFamily Q hN h hh W κ) (e : T) {y₀ : T} (hy₀ : y₀ ∈ W) :
    ∃ (W₀ : Set T) (v : T → ℂ → ℂ) (ℓ : T → LaurentSeries ℂ)
      (U : ℕ+ → T → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ), IsOpen W₀ ∧ y₀ ∈ W₀ ∧ W₀ ⊆ W ∧
      (∀ y ∈ W₀, IsVectorFieldLift (fun τ : ℝ => mirrorMarking (h (y + τ • e))) 0 (v y) ∧
        (ℓ y).IsExpansionAtZero fun s => v y (Complex.I + s)) ∧
      (∀ k, ∀ y ∈ W₀, IsOperatorAt Q k (h y) (hh y) (variation Q h hh e y) (U k y)) ∧
      (∀ k, ∀ y ∈ W₀, ∀ s ∈ Q.verlindeFibre k (h y) (hh y),
        IsVelocityAt hN h κ e y (ℓ y) k s (U k y s)) ∧
      ∀ k (s : ℝ → IrrTotal Q → ℂ), (∀ x, s x ∈ Q.smoothSections k) →
        ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × IrrTotal Q => s q.1 q.2) →
        ∀ q : (T × ℝ) × IrrTotal Q, q.1.1 ∈ W₀ →
          ContMDiffAt (𝓘(ℝ, T × ℝ).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
            (fun q : (T × ℝ) × IrrTotal Q => U k q.1.1 (s q.1.2) q.2) q := by
  classical
  have : NeZero N := ⟨Q.rank_pos.ne'⟩
  have : CompleteSpace T := FiniteDimensional.complete ℝ T
  have hg := Q.two_le_genus
  obtain ⟨U₀, d, F, hyU, hF⟩ := exists_isVacuumFrame hg hN 1 (t₀ := y₀) (.of_forall hh)
    (.of_forall fun t x i j => (hs x i j).contDiffAt)
  obtain ⟨v, ℓ, _, hℓ, -, hv⟩ := hF.exists_lift e
  replace hv : ∀ y ∈ U₀, IsVectorFieldLift (fun τ : ℝ => mirrorMarking (h (y + τ • e))) 0 (v y) ∧
      (ℓ y).IsExpansionAtZero fun s => v y (Complex.I + s) := fun y hy =>
    ⟨(hv y hy).1, (hv y hy).2.1⟩
  -- the derivatives
  have hex : ∀ (k : ℕ+) (y : T) (s : IrrTotal Q → ℂ), ∃ s', y ∈ U₀ ∩ W →
      s ∈ Q.verlindeFibre k (h y) (hh y) → IsVelocityAt hN h κ e y (ℓ y) k s s' ∧
        HasContinuousExtension (fun p : IrrTotal Q => p.1) s' := fun k y s => by
    by_cases hy : y ∈ U₀ ∩ W ∧ s ∈ Q.verlindeFibre k (h y) (hh y)
    · obtain ⟨s', hs'⟩ := exists_isVelocityAt hs hκ hy.1.2 (hv y hy.1.1).1 (hv y hy.1.1).2 hy.2
      exact ⟨s', fun _ _ => hs'⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hy⟩
  choose D hD using hex
  let E := Fin ((N ^ 2 - 1) * (g - 1)) → ℂ
  have hV : 2 * finrank ℂ (ℂ × E) = moduliDim g N + 2 := by
    rw [finrank_prod, finrank_self, finrank_fin_fun, mul_add]
    exact add_comm _ _
  have hP : ∀ y ∈ U₀ ∩ W, ∀ p : IrrTotal Q, ∃ (ι : Type) (_ : Fintype ι) (W : Set T)
      (O : Set (IrrTotal Q)) (Z : T → IrrTotal Q → ℂ × E)
      (c : T → IrrTotal Q → (ι → (ℂ × E) × (ℂ × E)) × (ℂ × E)),
        y ∈ W ∧ p ∈ O ∧ IsConePatch h hh e D W O Z c := fun y hy p => by
    obtain ⟨ρ₀, hρ₀⟩ := isOpenQuotientMap_toModuli.surjective (Q.projIrr p)
    obtain ⟨L, W', B, m, hyW, h0, hC, hm⟩ :=
      exists_isWordChart Q hN hh hs y ρ₀
    exact hC.exists_isConePatch hg hs hκ hF.isOpen hℓ hv
      (fun k y hy s hsk => (hD k y s hy hsk).1) hyW hy.2 hy.1 h0 (hρ₀.symm.trans hm.symm)
  have hfin : ∀ y ∈ W, ∀ k, FiniteDimensional ℂ (Q.verlindeFibre k (h y) (hh y)) :=
    fun y hy k => by
      have := LaszloVacuum.finiteDimensional_vacuaFibre hg hN (hh y) k
      obtain ⟨f, -⟩ := (hκ.isComparison hs hy).exists_linearEquiv k
      exact f.symm.finiteDimensional
  have hc : ∀ y, ContDiff ℝ ∞ fun τ : ℝ => y + τ • e := fun y => by fun_prop
  obtain ⟨U, hU, hUD, hUs⟩ := exists_isOperatorAt (hF.isOpen.inter hκ.isOpen) hV hP
    (fun y hy => dense_hasCoordinates hV (fun p => by
      obtain ⟨ι, _, W', O, Z, c, hyW, hp, hZ⟩ := hP y hy p
      exact ⟨O, Z y, hp, hZ.toIsConeFrame.const hyW⟩) (isAmple Q hN _ _) (hfin y hy.2))
    (fun y m X => (contDiff_complexStructure (hasHolomorphicFamilies_charted Q.toPrequantumModuli)
      (c := fun τ : ℝ => h (y + τ • e)) (fun τ => hh _) (fun x i j => (hs x i j).comp (hc y)) m
        X).differentiable (by simp) 0)
    (fun k y hy s hsk => (hD k y s hy hsk).2) fun k y hy χ Ψ s hsk =>
      have hsk' := comp_twist_mem_verlindeFibre Ψ hsk
      IsVelocityAt.unique hs hκ hy.2 (hv y hy.1).1 (hv y hy.1).2 (hD k y _ hy hsk').1
        ((hD k y s hy hsk).1.comp_twist hs hκ hy.2 (hv y hy.1).1 (hv y hy.1).2 Ψ hsk) hsk'
  exact ⟨U₀ ∩ W, v, ℓ, U, hF.isOpen.inter hκ.isOpen, ⟨hyU, hy₀⟩, inter_subset_right,
    fun y hy => hv y hy.1, hU, fun k y hy s hsk => hUD k y hy s hsk ▸ (hD k y s hy hsk).1, hUs⟩

end Family

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}

/-- Vector fields along a shifted path. -/
theorem isVectorFieldLift_of_add {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {t : ℝ} {v : ℂ → ℂ}
    (hv : IsVectorFieldLift (fun τ : ℝ => c (t + τ • (1 : ℝ))) 0 v) : IsVectorFieldLift c t v := by
  obtain ⟨h1, h2⟩ := hv
  simp only [smul_eq_mul, mul_one, add_zero] at h1 h2
  refine ⟨h1, fun x z hz => ?_⟩
  have h3 := h2 x z hz
  rw [← sub_self t] at h3
  simpa using h3.comp_sub_const t t

/-- **Hitchin's connection moves the sections of horizontal vacua by numbers.** -/
theorem movesVacua (hH : IsRigid Q k)
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} (hu : HasHeatLaws Q k u) :
    MovesVacua Q hN k u := by
  intro c hc W κ hκ φ s hφ hφs hφF t ht hhor
  obtain ⟨W₀, v, ℓ, U, hW₀, ht₀, -, hv, hU, hUv, -⟩ :=
    exists_isOperatorAt_isVelocityAt hc.2 hκ 1 ht
  have h1 : variation Q c hc.1 1 t = Q.complexStructureVariation c hc t := by
    funext m X
    have h2 := deriv_comp_const_add (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t 0
    rw [add_zero] at h2
    refine Eq.trans ?_ h2
    simp only [variation, smul_eq_mul, mul_one]
  obtain ⟨b, hb⟩ := (isOperatorAt_of_hasHeatLaws hu hc t).exists_eq_add_smul hH
    (h1 ▸ hU k t ht₀)
  obtain ⟨a, ha⟩ := hhor.2.2 (v t) (ℓ t)
    (isVectorFieldLift_of_add (c := fun τ => mirrorMarking (c τ)) (hv t ht₀).1) (hv t ht₀).2
  refine ⟨a + b, fun p => ?_⟩
  have h2 := hUv k t ht₀ (s t) (hφF t ht).1 W φ s a hκ.isOpen ht
    (fun z hz => ⟨hφ z hz, (hφF z hz).2⟩) hφs rfl
    (fun w => by simpa using (ha w).hasFDerivAt.hasLineDerivAt 1) p
  simp only [HasLineDerivAt, smul_eq_mul, mul_one] at h2
  rw [hb _ (hφF t ht).1, ← sub_self t] at h2
  have h3 := h2.comp_sub_const t t
  simp only [add_sub_cancel] at h3
  refine h3.congr_deriv ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end LaszloHitchin
