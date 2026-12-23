/-
Every section over the moduli space comes from exactly one vacuum.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.LaszloGluing.Existence
import Canon.Lemmas.FurtherProofs.LaszloRoute.Identifications
import Canon.Lemmas.FurtherProofs.LaszloRoute.Uniqueness
import Canon.Lemmas.FurtherProofs.LaszloRoute.VacuumFrames
import Canon.Lemmas.FurtherProofs.LaszloTheta.Ample
import Canon.Lemmas.FurtherProofs.LaszloVacuum.DiscriminantExistence
import Canon.Lemmas.FurtherProofs.LaszloVacuum.SectionVacuum

/-!
# Sections and vacua

For a comparison of the values of vacua with holomorphic sections over the moduli space, every
section comes from exactly one vacuum.

## Main result

* `LaszloVacuum.hasVacua`
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection LaszloRoute Module QuantisationTheory.ThetaGluing
  QuantumRep.SUn Filter Topology Set
open scoped ContDiff Manifold MatrixGroups

namespace LaszloVacuum

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {κ : Q.Total → List (RootFactor N) → ℂ}

/-- The vacua of the conjugate curve have finite dimension. -/
theorem finiteDimensional_vacuaFibre (hg : 2 ≤ g) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h) (K : ℕ) :
    FiniteDimensional ℂ (vacuaFibre hN K (mirrorMarking h)) := by
  obtain ⟨U, d, F, hU, hF⟩ := exists_isVacuumFrame (T := ℝ) (t₀ := 0) hg hN K
    (.of_forall fun _ => hh) (.of_forall fun _ _ _ _ => contDiffAt_const)
  rw [← hF.span_eq 0 hU]
  exact FiniteDimensional.span_of_finite ℂ (finite_range _)

/-- A word with vanishing coefficients is trivial. -/
theorem loopMatrix_map_zero (a : List (RootFactor N)) (s : ℂ) :
    loopMatrix (a.map fun f => (f.1, f.2.1, 0 * f.2.2)) s = 1 := by
  induction a with
  | nil => rfl
  | cons f a ih =>
    rw [List.map_cons, loopMatrix, ih, mul_one, zero_mul, zero_mul, Matrix.single_zero, add_zero]

/-- In every direction there are words near a word that glues an irreducible bundle which do so. -/
theorem frequently_exists_glues (hg : 2 ≤ g) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h)
    {ρ₀ : IrreducibleRep g N 0} {w₀ : List (RootFactor N)} (hw₀ : Glues h ρ₀.1 w₀)
    (a : List (RootFactor N)) : ∃ᶠ τ in 𝓝[≠] (0 : ℂ),
      ∃ ρ : IrreducibleRep g N 0, Glues h ρ.1 (w₀ ++ a.map fun f => (f.1, f.2.1, τ * f.2.2)) := by
  let L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ → ℂ)) :=
    w₀.map (fun f => (f.1, f.2.1, fun _ : ℝ => f.2.2)) ++
      a.map fun f => (f.1, f.2.1, fun t : ℝ => (t : ℂ) * f.2.2)
  have hL : ∀ t, wordAt L t = w₀ ++ a.map fun f => (f.1, f.2.1, (t : ℂ) * f.2.2) := fun t => by
    simp [L, wordAt, Function.comp_def]
  have h0 : ∀ s, loopMatrix (wordAt L 0) s = loopMatrix w₀ s := fun s => by
    rw [hL, loopMatrix_append, Complex.ofReal_zero, loopMatrix_map_zero, mul_one]
  obtain ⟨γ, -, -, -, -, -, -, hγ⟩ := exists_isWordFamilyAt_of_affine hg hN hh (ρ := ρ₀) (L := L)
    (fun f hf => by
      rcases List.mem_append.1 hf with hf | hf <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
      exacts [⟨f.2.2, 0, fun t => by simp⟩, ⟨0, f.2.2, fun t => by simp⟩]) (by
    obtain ⟨A, B, h1, h2, h3, h4, h5, h6⟩ := hw₀
    exact ⟨A, B, h1, h2, h3, h4, h5, by simpa only [h0] using h6⟩)
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t ht => Complex.ofReal_ne_zero.2 ht)
  exact h1.frequently ((hγ.filter_mono nhdsWithin_le_nhds).frequently.mono fun t ht =>
    ⟨γ t, hL t ▸ ht⟩)

/-- **Every section comes from exactly one vacuum.** -/
theorem hasVacua (hκ : IsComparison Q hN h hh κ) : HasVacua hN h hh κ := fun k s hs => by
  have : NeZero N := ⟨by omega⟩
  have hg := Q.two_le_genus
  have hglue : ∀ ρ : Rep g N, ∃ w, Glues h ρ w := exists_glues hg hh
  obtain ⟨W, hW⟩ := exists_valueSystem hκ hglue
  obtain ⟨M, n, φ, Δ, hD, ρ₁, w₁, hw₁, hΔ₁⟩ := exists_isDiscriminant hκ hW hglue
    (finiteDimensional_vacuaFibre hg hN hh) (LaszloTheta.eventually_separatesClasses hg hN hh)
  have hacc : ∀ a : List (RootFactor N), ∃ᶠ τ in 𝓝[≠] (0 : ℂ), ∃ p ν,
      W.IsOver (w₁ ++ a.map fun f => (f.1, f.2.1, τ * f.2.2)) p ν := fun a =>
    (frequently_exists_glues hg hN hh hw₁ a).mono fun τ ⟨ρ, hρ⟩ => by
      obtain ⟨p, hp⟩ := surjective_projIrr Q ρ.toModuli
      exact ⟨p.1, _, hW ρ.1 _ p.1 hρ (congrArg Subtype.val hp)⟩
  obtain ⟨p₁, hp₁⟩ := surjective_projIrr Q ρ₁.toModuli
  have h₁ := hW ρ₁.1 w₁ p₁.1 hw₁ (congrArg Subtype.val hp₁)
  obtain ⟨F, hF, hFs⟩ : ∃ F ∈ Q.globalSections k h hh, ∀ p : IrrTotal Q, F p.1 = s p := by
    obtain ⟨F, hF, hFs⟩ := hs.2.2
    obtain rfl : (fun p : IrrTotal Q => F p.1) = s := funext hFs
    exact ⟨F, ⟨hF, hs⟩, hFs⟩
  obtain ⟨ψ, hψ, hψF⟩ := hD.exists_vacuum hΔ₁ hacc h₁ hF
  obtain ⟨G, hG, hGψ⟩ := hκ.exists_section k ψ hψ
  have hsG : s = fun p => G p.1 := by
    have hN' : 0 < N := by omega
    have := (LaszloCone.hasConeCharts (d := (0 : ZMod N)) hg hN').preconnectedSpace hg hN'
    refine sub_eq_zero.1 (eq_zero_of_eventually (sub_mem hs hG.2) (p₀ := p₁) ?_)
    have h2 : ∀ᶠ p : IrrTotal Q in 𝓝 p₁, W.value M Δ p.1 ≠ 0 :=
      ((W.mem_globalSections M Δ hD.mem).1.comp continuous_subtype_val).continuousAt.eventually_ne
        (right_ne_zero_of_mul (h₁.apply_eq M Δ hD.mem ▸ hΔ₁))
    filter_upwards [h2] with p hp
    obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (Q.proj p.1)
    obtain ⟨w, hw⟩ := hglue ρ
    have h3 := hW ρ w p.1 hw hρ.symm
    have h4 := hψF w p.1 _ (h3.apply_eq M Δ hD.mem ▸ mul_ne_zero (pow_ne_zero _ h3.ne_zero) hp) h3
    rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (hκ.ne_zero ρ w p.1 hw hρ.symm)), hFs,
      ← hGψ ρ w p.1 hw hρ.symm] at h4
    exact sub_eq_zero.2 h4
  have hψs : IsSectionOf hN k h κ ψ s := fun ρ w p hw hp => hsG ▸ hGψ ρ w p.1 hw hp
  refine ⟨ψ, ⟨hψ, hψs⟩, fun φ ⟨hφ, hφs⟩ => sub_eq_zero.1
    (hD.eq_zero_of_value_eq_zero hΔ₁ hacc (sub_mem hφ hψ) fun p hp => ?_)⟩
  obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (Q.proj p)
  obtain ⟨w, hw⟩ := hglue ρ
  have h2 := hW ρ w p hw hρ.symm
  have h3 := (hφs ρ w ⟨p, hD.mem_irreducibleModuli p hp⟩ hw hρ.symm).symm.trans
    (hψs ρ w ⟨p, hD.mem_irreducibleModuli p hp⟩ hw hρ.symm)
  have h4 := h2.apply_eq k _ (sub_mem hφ hψ)
  rw [LinearMap.sub_apply, mul_left_cancel₀ (pow_ne_zero _ (hκ.ne_zero ρ w p hw hρ.symm)) h3,
    sub_self] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left (pow_ne_zero _ h2.ne_zero)

end LaszloVacuum

end
