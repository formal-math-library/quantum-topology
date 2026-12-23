/-
Hitchin's explicit formula and the connection of the projectivised Verlinde bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.Coprime
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.GenusTwo
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.FormulaLaws

/-!
# The connection of the projectivised Verlinde bundle is unique

Let `n` and `d` be coprime, or let `(g, n, d) = (2, 2, 0)`.  Two families of operators with the laws
of the heat equation differ, on the holomorphic sections, by a smooth one-form on Teichmüller space
with scalar values.  So they induce one connection of the projectivised Verlinde bundle, that of
Hitchin's formula.

## Main results

* `FurtherNotions.HitchinOperator.exists_scalarForm`: the connection is unique.
* `FurtherNotions.HitchinOperator.isFlatSection_iff_of_isHitchinFormula`: its covariantly constant
  sections are those of the formula.
-/

open FurtherTheory.Faithful FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u u' : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- The Verlinde bundles are smooth and projectively flat, and the moduli space is rigid. -/
theorem hasFlatVerlindeBundles (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) :
    HasFlatVerlindeBundles Q := by
  rcases hd with hd | ⟨rfl, rfl, rfl⟩
  · exact hasFlatVerlindeBundles_of_coprime hd
  · exact hasFlatVerlindeBundles_genusTwo Q

variable (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))
  (hu : HasHeatLaws Q k u) (hu' : HasHeatLaws Q k u')

include hd hu hu'

/-- **Two families of operators of the heat equation differ by a scalar one-form.**  The one-form
`α` takes the velocity of a path of markings to a number; it is linear, it is the same for two paths
that give one path in Teichmüller space, and it is smooth. -/
theorem exists_scalarForm :
    ∃ α : (SurfaceGroupExtension g →* SL(2, ℝ)) →
        (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ,
      (∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        u' (c t) (markingVelocity c t) s =
          u (c t) (markingVelocity c t) s + α (c t) (markingVelocity c t) • s) ∧
      (∀ c c₁ c₂, IsSmoothMarkingCurve c → IsSmoothMarkingCurve c₁ → IsSmoothMarkingCurve c₂ →
        ∀ t : ℝ, c₁ t = c t → c₂ t = c t → ∀ a b : ℝ,
          markingVelocity c t = a • markingVelocity c₁ t + b • markingVelocity c₂ t →
            α (c t) (markingVelocity c t) =
              a * α (c t) (markingVelocity c₁ t) + b * α (c t) (markingVelocity c₂ t)) ∧
      (∀ c c', IsSmoothMarkingCurve c → IsSmoothMarkingCurve c' →
        (∀ t, SameMarkedStructure (c t) (c' t)) → ∀ t : ℝ,
          α (c' t) (markingVelocity c' t) = α (c t) (markingVelocity c t)) ∧
      ∀ Γ, IsSmoothMarkingFamily Γ →
        ContDiff ℝ ∞ fun τ : ℝ => α (Γ τ 0) (markingVelocity (Γ τ) 0) := by
  have hQ : HasFlatVerlindeBundles Q := hasFlatVerlindeBundles hd
  have key : ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ))
      (v : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ), ∃ a : ℂ,
      (∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, c t = h → markingVelocity c t = v →
        ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t), ∀ p, u' h v s p = u h v s p + a * s p) ∧
      ((∀ hh, ∀ s ∈ Q.verlindeFibre k h hh, s = 0) → a = 0) := fun h v => by
    by_cases hV : ∀ hh, ∀ s ∈ Q.verlindeFibre k h hh, s = 0
    · refine ⟨0, fun c hc t hct _ s hs p => ?_, fun _ => rfl⟩
      subst hct
      simp [hV (hc.1 t) s hs]
    · by_cases hc : ∃ c, ∃ _ : IsSmoothMarkingCurve c, ∃ t : ℝ, c t = h ∧ markingVelocity c t = v
      · obtain ⟨c, hc, t, rfl, rfl⟩ := hc
        obtain ⟨a, ha⟩ := (hQ.isRigid k).isUniqueUpToScalars u u' hu hu' c hc t
        refine ⟨a, fun c' hc' t' ht _ s hs p => ha s ?_ p, fun h0 => (hV h0).elim⟩
        simp only [ht] at hs
        exact hs
      · exact ⟨0, fun c hc' t h1 h2 => (hc ⟨c, hc', t, h1, h2⟩).elim, fun _ => rfl⟩
  choose α hα hα0 using key
  have hα1 : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
      ∀ p, u' (c t) (markingVelocity c t) s p =
        u (c t) (markingVelocity c t) s p + α (c t) (markingVelocity c t) * s p :=
    fun c hc t => hα _ _ c hc t rfl rfl
  refine ⟨α, fun c hc t s hs => funext fun p => hα1 c hc t s hs p,
    fun c c₁ c₂ hc hc₁ hc₂ t h₁ h₂ a b hab => ?_, fun c c' hc hc' h t => ?_, fun Γ hΓ => ?_⟩
  · by_cases hV : ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t), s = 0
    · rw [hα0 _ _ fun _ => hV, hα0 _ _ fun _ => hV, hα0 _ _ fun _ => hV]
      simp
    · push Not at hV
      obtain ⟨s, hs, hne⟩ := hV
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
      have e := hu.linear_velocity c c₁ c₂ hc hc₁ hc₂ t h₁ h₂ a b hab s hs.1 p
      have e' := hu'.linear_velocity c c₁ c₂ hc hc₁ hc₂ t h₁ h₂ a b hab s hs.1 p
      have e0 := hα1 c hc t s hs p
      have e1 := hα1 c₁ hc₁ t s (by simpa only [h₁] using hs) p
      have e2 := hα1 c₂ hc₂ t s (by simpa only [h₂] using hs) p
      beta_reduce at e e'
      rw [h₁] at e1
      rw [h₂] at e2
      rw [h₁, h₂] at e e'
      refine mul_right_cancel₀ hp ?_
      linear_combination e' - e - e0 + a * e1 + b * e2
  · have hF := verlindeFibre_congr (k := k) (hc.1 t) (hc'.1 t)
      (complexStructure_congr Q (h t))
    by_cases hV : ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t), s = 0
    · rw [hα0 _ _ fun _ => hV, hα0 _ _ fun _ s hs => hV s (hF ▸ hs)]
    · push Not at hV
      obtain ⟨s, hs, hne⟩ := hV
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
      have e := congrFun (hu.congr_marking c c' hc hc' h t s hs.1) p
      have e' := congrFun (hu'.congr_marking c c' hc hc' h t s hs.1) p
      have e0 := hα1 c hc t s hs p
      have e1 := hα1 c' hc' t s (hF ▸ hs) p
      refine mul_right_cancel₀ hp ?_
      linear_combination e' - e + e0 - e1
  · refine contDiff_iff_contDiffAt.2 fun τ₀ => ?_
    obtain ⟨N, e, he, hek, -, hloc⟩ := hQ.hasSmoothFrames k Γ hΓ (τ₀, 0)
    have hloc' := (continuousAt_id.prodMk continuousAt_const : ContinuousAt
      (fun τ : ℝ => (τ, (0 : ℝ))) τ₀).eventually hloc
    rcases N with _ | N
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hloc'] with τ hτ
      exact hα0 _ _ fun _ s hs => by simpa using hτ.2 hs
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 (hloc'.self_of_nhds.1.ne_zero 0)
      have hs : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
          fun q : ℝ × IrrTotal Q => e 0 (q.1, 0) q.2 :=
        (he 0).comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd)
      have hU : ∀ {w : (SurfaceGroupExtension g →* SL(2, ℝ)) →
          (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)},
          Q.IsConnectionForm k w →
            ContDiff ℝ ∞ fun τ : ℝ => w (Γ τ 0) (markingVelocity (Γ τ) 0) (e 0 (τ, 0)) p :=
        fun hw => contMDiff_iff_contDiff.1 ((hw.smooth_velocity Γ hΓ.1 hΓ.2.2 (fun τ => e 0 (τ, 0))
          (fun τ => (hek 0 (τ, 0)).1) hs).comp (contMDiff_id.prodMk contMDiff_const))
      have h0 : ContDiff ℝ ∞ fun τ : ℝ => e 0 (τ, 0) p :=
        contMDiff_iff_contDiff.1 (hs.comp (contMDiff_id.prodMk contMDiff_const))
      refine (((hU hu'.toIsConnectionForm).sub (hU hu.toIsConnectionForm)).contDiffAt.mul
        (h0.contDiffAt.inv hp)).congr_of_eventuallyEq ?_
      filter_upwards [h0.continuous.continuousAt.eventually_ne hp] with τ hτ
      rw [hα1 (Γ τ) (hΓ.1 τ) 0 _ (hek 0 (τ, 0)) p, add_sub_cancel_left]
      exact (mul_inv_cancel_right₀ hτ _).symm

/-- **Two families of operators of the heat equation have the same covariantly constant sections**:
the connection of the projectivised bundle is unique. -/
theorem isFlatSection_iff
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ} :
    Q.IsFlatSection k u S ↔ Q.IsFlatSection k u' S := by
  have hU := ((hasFlatVerlindeBundles (Q := Q) hd).isRigid k).isUniqueUpToScalars
  exact ⟨isFlatSection_congr (hU u u' hu hu'),
    isFlatSection_congr (hU u' u hu' hu)⟩

omit hu in
/-- **The connection of the projectivised bundle is that of Hitchin's formula**: its covariantly
constant sections are those of the operators that the formula gives. -/
theorem isFlatSection_iff_of_isHitchinFormula (hu : Q.IsHitchinFormula k u)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ} :
    Q.IsFlatSection k u S ↔ Q.IsFlatSection k u' S :=
  isFlatSection_iff hd (hasHeatLaws hd hu) hu'

end FurtherNotions.HitchinOperator

end
