/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.TwistingLifts
import Canon.Lemmas.FurtherProofs.PushPull.PowerFrames

/-!
# Frames of the powers of a twisting at other suspension coordinates

The powers of a twisting do not depend on the suspension coordinates: a frame over a tuple of
suspended points gives one over the tuple with other suspension coordinates.

## Main results

* `KTheory.ConjugationTwisting.PowerSystem.exists_frameProduct`: products of frames over tuples
  with any suspension coordinates.
* `KTheory.ConjugationTwisting.PowerSystem.exists_movedFrame`: the change of the coordinates.
-/

noncomputable section

namespace KTheory.ConjugationTwisting.PowerSystem

variable {G K P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ}

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- Products of frames over tuples with any suspension coordinates. -/
theorem exists_frameProduct (T : PowerSystem τ d) (k : ℕ) :
    ∃ (θ : (Fin k → unitary (K →L[ℂ] K)) →* unitary (K →L[ℂ] K))
      (F : (Fin k → P) × (Fin k → WithTrivialAction G (EuclideanSpace ℝ (Fin d))) → T.Frames k),
      Continuous F ∧ (∀ p t i, (T.twisting k).proj (F (p, t)) i = (τ.proj (p i), t i)) ∧
      (∀ (g : Fin k → G) p t, F (fun i => g i • p i, t) = g • F (p, t)) ∧
      (∀ p t u, F (fun i => τ.act (p i) (u i), t) = (T.twisting k).act (F (p, t)) (θ u)) ∧
      (∀ (e : Fin k → UnitAddCircle) u, θ (fun i => phase (e i) * u i) = phase (∑ i, e i) * θ u) ∧
      ∀ {Y : Type} [TopologicalSpace Y] (u : Fin k → Y → unitary (K →L[ℂ] K)) (s : Set Y),
        (∀ i, IsStrongOn (u i) s) → IsStrongOn (fun y => θ fun i => u i y) s := by
  obtain ⟨θ, F, hF, hFp, hFg, hFa, hθp, hθs⟩ := T.exists_productFrame k
  refine ⟨θ, fun q => F fun i => ⟨((τ.proj (q.1 i), q.2 i), q.1 i), rfl⟩, ?_,
    fun p t i => hFp _ i, fun g p t => ?_, fun p t u => ?_, hθp, hθs⟩
  · exact hF.comp (continuous_pi fun i => Continuous.subtype_mk
      (((τ.continuous_proj.comp ((continuous_apply i).comp continuous_fst)).prodMk
        ((continuous_apply i).comp continuous_snd)).prodMk
          ((continuous_apply i).comp continuous_fst)) _)
  · rw [← hFg]
    exact congrArg F (funext fun i => Subtype.ext (Prod.ext (Prod.ext (τ.proj_smul _ _) rfl) rfl))
  · rw [← hFa]
    exact congrArg F (funext fun i => Subtype.ext (Prod.ext (Prod.ext (τ.proj_act _ _) rfl) rfl))

/-- **The suspension coordinates of a frame** of a power of a twisting can be changed. -/
theorem exists_movedFrame (T : PowerSystem τ d) (k : ℕ) :
    ∃ M : T.Frames k × (Fin k → WithTrivialAction G (EuclideanSpace ℝ (Fin d))) → T.Frames k,
      Continuous M ∧
      (∀ p t i, (T.twisting k).proj (M (p, t)) i = (((T.twisting k).proj p i).1, t i)) ∧
      (∀ p t u, M ((T.twisting k).act p u, t) = (T.twisting k).act (M (p, t)) u) ∧
      ∀ (g : Fin k → G) p t, M (g • p, t) = g • M (p, t) := by
  obtain ⟨θ, F, hF, hFp, hFg, hFa, -, -⟩ := T.exists_frameProduct k
  let σ := T.twisting k
  let W := Fin k → WithTrivialAction G (EuclideanSpace ℝ (Fin d))
  have key : ∀ p t₀ v p' t₀' v', σ.act (F (p, t₀)) v = σ.act (F (p', t₀')) v' →
      ∀ t, σ.act (F (p, t)) v = σ.act (F (p', t)) v' := by
    intro p t₀ v p' t₀' v' h t
    have h1 i : (τ.proj (p i), t₀ i) = (τ.proj (p' i), t₀' i) := by
      rw [← hFp, ← hFp, ← σ.proj_act _ v, h, σ.proj_act]
    choose u hu using fun i => τ.exists_act_eq (p i) (p' i) (congrArg Prod.fst (h1 i))
    have h2 s : F (p', s) = σ.act (F (p, s)) (θ u) := by rw [← hFa, funext hu]
    obtain rfl : t₀ = t₀' := funext fun i => congrArg Prod.snd (h1 i)
    rw [h2, σ.act_mul] at h ⊢
    obtain ⟨e, rfl⟩ := σ.exists_phase_of_act_eq h
    exact σ.act_phase_mul _ _ _
  have hex : ∀ p : T.Frames k, ∃ q w, σ.act (F q) w = p := fun p => by
    choose q hq using fun i => τ.surjective_proj (σ.proj p i).1
    exact ⟨(q, fun i => (σ.proj p i).2), σ.exists_act_eq _ _ (funext fun i => by rw [hFp, hq])⟩
  choose q w hqw using hex
  have hM : ∀ {p s v r}, σ.act (F (p, s)) v = r → ∀ t,
      σ.act (F ((q r).1, t)) (w r) = σ.act (F (p, t)) v := fun h =>
    key _ _ _ _ _ _ ((hqw _).trans h.symm)
  refine ⟨fun x => σ.act (F ((q x.1).1, x.2)) (w x.1), ?_, fun p t i => ?_, fun p t u => ?_,
    fun g p t => ?_⟩
  · refine continuous_iff_continuousAt.2 fun x₀ => ?_
    choose U hU hxU s hs hsp using fun i => τ.exists_section (σ.proj x₀.1 i).1
    have hσ i : Continuous fun x : T.Frames k × W => σ.proj x.1 i :=
      (continuous_apply i).comp (σ.continuous_proj.comp continuous_fst)
    let O := ⋂ i, (fun x : T.Frames k × W => (σ.proj x.1 i).1) ⁻¹' U i
    have hO : IsOpen O := isOpen_iInter_of_finite fun i =>
      (hU i).preimage (continuous_fst.comp (hσ i))
    have hsO : ContinuousOn (fun x : T.Frames k × W => fun i => s i (σ.proj x.1 i).1) O :=
      continuousOn_pi.2 fun i => (hs i).comp (continuous_fst.comp (hσ i)).continuousOn
        fun x hx => Set.mem_iInter.1 hx i
    obtain ⟨V, hV, hxV, hVO, u, hu, hu'⟩ := σ.exists_act_lift_near
      (g := fun x => F (fun i => s i (σ.proj x.1 i).1, fun i => (σ.proj x.1 i).2)) hO
      continuous_fst.continuousOn (hF.comp_continuousOn (hsO.prodMk (continuous_pi fun i =>
        continuous_snd.comp (hσ i)).continuousOn)) (fun x hx => funext fun i => by
          rw [hFp, hsp i _ (Set.mem_iInter.1 hx i)]) (Set.mem_iInter.2 hxU)
    refine (ContinuousOn.congr (σ.continuousOn_act_of_strong hu (hF.comp_continuousOn
      ((hsO.mono hVO).prodMk continuous_snd.continuousOn))) fun x hx => ?_).continuousAt
        (hV.mem_nhds hxV)
    exact hM (hu' x hx) x.2
  · change σ.proj (σ.act (F ((q p).1, t)) (w p)) i = _
    rw [σ.proj_act, hFp]
    have h : (τ.proj ((q p).1 i), (q p).2 i) = σ.proj p i := by
      rw [← hFp, ← σ.proj_act _ (w p), hqw]
    rw [← h]
  · refine (hM (s := (q p).2) (v := w p * u) ?_ t).trans (σ.act_mul _ _ _).symm
    rw [← σ.act_mul, hqw]
  · refine (hM (p := fun i => g i • (q p).1 i) (v := w p) (s := (q p).2) ?_ t).trans ?_
    · rw [hFg, ← σ.smul_act, hqw]
    · rw [hFg, ← σ.smul_act]

end KTheory.ConjugationTwisting.PowerSystem
