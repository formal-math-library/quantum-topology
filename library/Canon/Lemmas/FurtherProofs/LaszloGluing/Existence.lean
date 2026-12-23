/-
Flat bundles with values in the special unitary group are glued by words.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Surface
import Canon.Lemmas.FurtherProofs.LaszloGluing.Trivialisation

/-!
# Flat bundles are glued by words

Every representation of the surface group in `SU(N)`, reducible or not, gives a bundle that is glued by
a product of root loops.  Over a smooth family of markings the words near one representation have
coefficients that are smooth functions of the parameter and the values of the representation, and the
matrices of the gluing are smooth in the same sense, jointly with the point.

## Main results

* `LaszloRoute.exists_isGluingData_near`
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge
open QuantumRep.SUn FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet)
open scoped MatrixGroups ContDiff Matrix.Norms.L2Operator

namespace LaszloRoute

variable {g N : ℕ}

/-- The coefficients of a word that are smooth within a set extend to smooth functions. -/
theorem exists_contDiffAt_wordAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E}
    {x₀ : E} {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}
    (hL : ∀ f ∈ L, IsSmoothWithin f.2.2 R x₀) :
    ∃ L' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ)),
      (∀ f ∈ L', ContDiffAt ℝ ∞ f.2.2 x₀) ∧ ∀ᶠ x in 𝓝[R] x₀, wordAt L x = wordAt L' x := by
  induction L with
  | nil => exact ⟨[], by simp, Eventually.of_forall fun _ => rfl⟩
  | cons f L ih =>
    obtain ⟨L', hL', e'⟩ := ih fun f hf => hL f (List.mem_cons_of_mem _ hf)
    obtain ⟨F, hF, e⟩ := hL f List.mem_cons_self
    refine ⟨(f.1, f.2.1, F) :: L', ?_, ?_⟩
    · rintro f' hf'
      rcases List.mem_cons.1 hf' with rfl | hf'
      · exact hF
      · exact hL' f' hf'
    · filter_upwards [e, e'] with x h1 h2
      exact congrArg₂ List.cons (by simp only [h1]) h2

variable [NeZero N] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T}

/-- A trivialisation off the orbit of `i` and a word make a gluing. -/
theorem isGluingData_of_isAutomorphic {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {ρ : Rep g N} {w : List (RootFactor N)} {r : ℝ}
    {A B : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsAutomorphic (mirrorHom h) (flatFactor (unitaryHom ρ)) A)
    (hA1 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (mirrorHom h γ) z ≠ Complex.I) →
      DifferentiableAt ℂ A z ∧ (A z).det = 1) (hB : DifferentiableOn ℂ B (Metric.ball 0 r))
    (hB1 : ∀ s ∈ Metric.ball (0 : ℂ) r, (B s).det = 1 ∧
      (s ≠ 0 → B s = A (Complex.I + s) * loopMatrix w s)) :
    IsGluingData (mirrorMarking h) ρ.value w r A B := by
  have ho := offMarked_mirrorHom hg hh
  have hoff : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking h) →
      ∀ γ, moebius (mirrorHom h γ) z ≠ Complex.I := fun z hz hn =>
    (show z ∈ offMarked (mirrorHom h) from ho ▸ ⟨hz, hn⟩).2
  refine ⟨fun i j z hz => ?_, fun z hz => (hA1 z z.2 (hoff z z.2 hz)).2, fun x z hz => ?_,
    fun i j => (entryCLM i j).differentiable.comp_differentiableOn hB, fun s hs => (hB1 s hs).1,
    fun s hs => (hB1 s hs).2⟩
  · exact ((entryCLM i j).differentiableAt.comp z
      (hA1 z hz.1 (hoff z hz.1 hz.2)).1).differentiableWithinAt
  · have h1 := hA (PresentedGroup.of x) z z.2
    rw [mirrorHom_of hg hh, moebius_coe] at h1
    rw [← h1, ← mul_assoc]
    have h2 := mul_flatFactor (unitaryHom ρ) (PresentedGroup.of x) (z : ℂ)
    rw [show ((unitaryHom ρ) (PresentedGroup.of x)).1 = ρ.value x from
      congrArg Subtype.val (surfaceHom_of ρ x)] at h2
    rw [h2, one_mul]

/-- **Smooth gluings** near a representation. -/
theorem exists_isGluingData_near (hg : 2 ≤ g) (hh : ∀ t, IsTeichmullerPoint (h t))
    (hs : ∀ x i k, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i k) t₀) (ρ₀ : Rep g N) :
    ∃ (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ ×
        (T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ))) (r : ℝ)
      (A B : T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ → Matrix (Fin N) (Fin N) ℂ), 0 < r ∧
      (∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 (t₀, ρ₀.value)) ∧
      (∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking (h t₀)) →
        IsSmoothWithin (fun y : (T × _) × ℂ => A y.1 y.2) ((univ ×ˢ range Rep.value) ×ˢ univ)
          ((t₀, ρ₀.value), z)) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r,
        IsSmoothWithin (fun y : (T × _) × ℂ => B y.1 y.2) ((univ ×ˢ range Rep.value) ×ˢ univ)
          ((t₀, ρ₀.value), s)) ∧
      ∀ᶠ y in 𝓝[univ ×ˢ range Rep.value] (t₀, ρ₀.value),
        IsGluingData (mirrorMarking (h y.1)) y.2 (wordAt L y) r (A y) (B y) := by
  have hI : Complex.I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hc := isFactorFamily_surfaceFactor hg hh hs ρ₀
  have hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (mirrorHom (h t₀) γ) z = z → γ = 1 :=
    fun γ z hz => eq_one_of_moebius_eq_self (isProperCocompact_mirrorHom hg (hh t₀))
      (fun _ => isOfFinOrder_relatorGroup hg) hz
  obtain ⟨r, hr0, hrU, hr⟩ := exists_radius hc hI fun γ => hfree γ _ hI
  obtain ⟨L, A, B, hL, hA, hB, hAB⟩ := exists_gluing hc (by
    rintro ⟨t, _⟩ ⟨-, ρ, rfl⟩
    exact isFlat_surfaceFactor t ρ) (surfaceFactor_eq t₀ ρ₀) hI hr0 hrU hr hfree
  obtain ⟨L', hL', e⟩ := exists_contDiffAt_wordAt hL
  refine ⟨L', r, A, B, hr0, hL', fun z hz hn => ?_, hB, ?_⟩
  · have h1 : z ∈ offMarked (mirrorHom (h t₀)) := offMarked_mirrorHom hg (hh t₀) ▸ ⟨hz, hn⟩
    exact (hA z hz h1.2).isSmoothWithin
  · filter_upwards [hAB, e, self_mem_nhdsWithin] with y hy ey hyR
    obtain ⟨t, v⟩ := y
    obtain ⟨-, ρ, rfl⟩ := hyR
    rw [← ey]
    have h1 := hy.1
    rw [surfaceFactor_eq t ρ] at h1
    exact isGluingData_of_isAutomorphic hg (hh t) h1 hy.2.1 hy.2.2.1 hy.2.2.2

/-- **Every flat bundle is glued by a word.** -/
theorem exists_glues (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (ρ : Rep g N) : ∃ w, Glues h ρ w := by
  obtain ⟨L, r, A, B, hr, -, -, -, hAB⟩ := exists_isGluingData_near (T := ℝ) (t₀ := 0)
    (h := fun _ => h) hg (fun _ => hh) (fun _ _ _ => contDiffAt_const) ρ
  exact ⟨_, (hAB.self_of_nhdsWithin ⟨mem_univ _, mem_range_self ρ⟩).isGluingOf hr⟩

end LaszloRoute

end
