/-
Translation orients a normal operator in one way.
-/
import Canon.Lemmas.FloerApplications.Taubes.GivenSign

/-!
# The orientation by translation

Where translation is a solution of the normal equation, two borders that are positive on it give
one orientation, so the choice of that border does not matter.

## Main results

* `FarFloer.Taubes.relSign_translationBorder`: two translation borders have the relative sign one.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter EmbeddedContact
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {ι : Type*}
  {u : ι → Parametrisation M}

/-- Two borders with one equation and no unknown that are positive on one element of the kernel
give one orientation. -/
theorem relSign_eq_one_of_pos {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} (hlin : IsLinearMap ℝ fun v : U0 => D v)
    {T0 : Set T} {Q0 : Set (U → ℝ)} {b b' : Border U T}
    (hb : b.IsFraming D U0 T0 Q0) (hb' : b'.IsFraming D U0 T0 Q0) (hm : b.m = 0 ∧ b.n = 1)
    (hm' : b'.m = 0 ∧ b'.n = 1) {τ : U} (hτ : τ ∈ U0) (hD : D τ = 0) (hT : (0 : T) ∈ T0)
    (hpos : ∀ i, 0 < b.Q τ i) (hpos' : ∀ i, 0 < b'.Q τ i) :
    relSign D (U0 : Set U) T0 Q0 b b' = 1 := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨m', n', ψ', Q', N'⟩ := b'
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 1 := hm
  obtain ⟨rfl, rfl⟩ : m' = 0 ∧ n' = 1 := hm'
  change ∀ i, 0 < Q τ i at hpos
  change ∀ i, 0 < Q' τ i at hpos'
  unfold SingularInstanton.relSign
  rw [if_pos ⟨hb, hb', rfl⟩]
  obtain ⟨-, -, -, hsmul', hsol⟩ := hb'
  have hsmul := hb.2.2.2.1
  set r : ℝ := (Q' τ 0)⁻¹ with hr
  have hr0 : r * Q' τ 0 = 1 := inv_mul_cancel₀ (hpos' 0).ne'
  have hQ : Q (r • τ) 0 = r * Q τ 0 := congrFun (hsmul r τ hτ) 0
  have hQ' : Q' (r • τ) = Pi.single 0 1 := by
    funext i
    rw [Subsingleton.elim i 0, Pi.single_eq_same]
    exact (congrFun (hsmul' r τ hτ) 0).trans hr0
  have hDr : D (r • τ) = 0 := by
    have e := hlin.map_smul r ⟨τ, hτ⟩
    simpa [hD] using e
  have hsolve : Border.solve D (U0 : Set U) ψ' Q' N' (0, Pi.single 0 1) = (r • τ, 0) :=
    Border.solve_eq (hsol 0 hT _) ⟨U0.smul_mem r hτ, Prod.ext
      (by simp [Border.extend, hDr]) (show Q' (r • τ) + N'.mulVec _ = _ by simp [hQ'])⟩
  let B : Border U T := ⟨0, 1, ψ, Q, N⟩
  let B' : Border U T := ⟨0, 1, ψ', Q', N'⟩
  have e1 : B.padQ 1 = Q := by
    funext v i
    exact dif_pos i.isLt
  have e1' : B'.padQ 1 = Q' := by
    funext v i
    exact dif_pos i.isLt
  have e2 : B.padψ 0 = ψ := funext fun j => j.elim0
  have e2' : B'.padψ 0 = ψ' := funext fun j => j.elim0
  have e3 : B.padM 0 1 = N := Matrix.ext fun _ j => j.elim0
  have e3' : B'.padM 0 1 = N' := Matrix.ext fun _ j => j.elim0
  show ((SignType.sign (Border.compMatrix D (U0 : Set U) (B.padψ 0) (B'.padψ 0) (B.padQ 1)
    (B'.padQ 1) (B.padM 0 1) (B'.padM 0 1)).det) : ℤ) = 1
  rw [e1, e1', e2, e2', e3, e3']
  have : Subsingleton (Fin 0 ⊕ Fin 1) := ⟨fun x y => by
    rcases x with j | j <;> rcases y with k | k
    all_goals first | exact j.elim0 | exact k.elim0 | rw [Subsingleton.elim j k]⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ (Sum.inr 0)]
  simp only [Border.compMatrix, Matrix.of_apply, Sum.elim_inr, hsolve, Matrix.one_apply_eq,
    Pi.sub_apply, hQ, hQ', Pi.single_eq_same, Matrix.mulVec_zero, add_zero, add_sub_cancel]
  rw [sign_pos (mul_pos (inv_pos.2 (hpos' 0)) (hpos 0))]
  rfl

/-- **Translation orients in one way**: where the translation is a solution of the normal
equation, two borders of the normal operator that are positive on it have the relative sign one. -/
theorem relSign_translationBorder {b b' : Border (SectionAlong u) (FormAlong u)}
    (hlin : SingularInstanton.IsLinearOn (normalOperator α J u 0) (normalSections α J u)
      (normalTargets α J u))
    (hτ : translationField α J u ∈ normalSections α J u)
    (hD : normalOperator α J u 0 (translationField α J u) = 0)
    (hb : IsTranslationBorder α J u b) (hb' : IsTranslationBorder α J u b') :
    relSign (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u) (normalForms u)
      b b' = 1 := by
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := hlin
  obtain ⟨hm, hn, hf, hp⟩ := hb
  obtain ⟨hm', hn', hf', hp'⟩ := hb'
  rw [← hE] at hτ hf hf' ⊢
  exact relSign_eq_one_of_pos hl hf hf' ⟨hm, hn⟩ ⟨hm', hn'⟩ hτ hD (hF ▸ F.zero_mem) hp hp'

end FarFloer.Taubes

end
