/-
Discs of a setting near a marked disc are normalised by small symmetries.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Normalise

/-!
# Discs near a marked disc

When discs of a setting converge to a marked disc after symmetries, so do their first derivatives.
So they are normalised by near symmetries, and an arc of such discs stays normalised.

## Main results

* `KnotContact.Gluing.MarkedDisc.IsSlice.exists_isNormal_moved`: discs are normalised.
* `KnotContact.Gluing.MarkedDisc.IsSlice.eventually_exists_velocity`: arcs stay normalised.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc cylinderMaps contDiffOn_toComplex)

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {c c₁ : ι}
  {k K n : ℕ} {e : Fin K → ι} {e₁ : Fin k → ι} {N : Phase → Phase} {D : MarkedDisc k n}
  {S : Subgroup ℝˣ} {T : Target} {v : ℕ → HalfMap} {a b s : ℕ → ℝ}

/-- When discs converge after symmetries, so do their first derivatives. -/
theorem tendstoLocallyUniformlyOn_fderiv_moved (hV : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hv : ∀ m, v m ∈ cylinderMaps T L R V c e) {w : ℂ → Phase}
    (hw : ContinuousOn w {z | 0 < z.im}) (hw0 : ∀ z : ℂ, 0 < z.im → (w z).2 ≠ 0)
    (hlim : TendstoLocallyUniformlyOn (fun m => (v m).moved (a m) (b m) (s m)) w atTop
      {z | 0 < z.im}) :
    TendstoLocallyUniformlyOn (fun m => fderiv ℝ ((v m).moved (a m) (b m) (s m))) (fderiv ℝ w) atTop
      {z | 0 < z.im} := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h1 : ∀ m, EqOn ((v m).moved (a m) (b m) (s m)) ((v m).affine (a m, b m, s m)).toComplex
      {z | 0 < z.im} := fun m z hz => ((v m).toComplex_affine (a m, b m, s m) hz).symm
  have h2 := hV.tendstoLocallyUniformlyOn_fderiv
    (T := fun m => T.scale (Real.exp (-s m)))
    (fun m => hV.isFamily.scale_mem T hT _ (Real.exp_pos (-s m)))
    (v := fun m => (v m).affine (a m, b m, s m))
    (fun m => hV.affine_mem_cylinderMaps hT (hv m) (a m, b m, s m)) hw hw0
    (hlim.congr fun m => h1 m)
  refine h2.congr fun m z hz => ?_
  exact ((h1 m).eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq.symm

namespace MarkedDisc.IsSlice

/-- **Discs near a marked disc are normalised** by near symmetries. -/
theorem exists_isNormal_moved (h : D.IsSlice N S) (hV : IsSetting 𝒯 L R V)
    (hN : IsRetraction L N) (hD : D.IsSpread) (hDT : D.target ∈ 𝒯)
    (hDe : IsEndDisc D.target L R V D.point c₁ e₁ D.map) (hT : T ∈ 𝒯)
    (hv : ∀ m, v m ∈ cylinderMaps T L R V c e)
    (hlim : TendstoLocallyUniformlyOn (fun m => (v m).moved (a m) (b m) (s m)) D.map atTop
      {z | 0 < z.im}) :
    ∃ α β χ : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧ Tendsto χ atTop (𝓝 0) ∧
      (S = ⊥ → ∀ m, χ m = 0) ∧ ∀ ρ > 0, ∀ ε > 0, ∀ᶠ m in atTop, D.IsNormal N ρ ε
        ((v m).moved (a m + α m) (Real.exp (a m) * β m + b m) (s m + χ m)) := by
  obtain ⟨h1, h2⟩ := hDe.contDiffOn
  have h3 (m) := hV.affine_mem_cylinderMaps hT (hv m) (a m, b m, s m)
  have h4 := hlim.congr fun m z hz => ((v m).toComplex_affine (a m, b m, s m) hz).symm
  obtain ⟨α, β, χ, hα, hβ, hχ, hS, h5⟩ := h.exists_isNormal hV.isFamily hN hDT
    (h1.of_le (by simp)) h2 (fun j z hz => (hD.form_mem j z hz).1)
    (fun m => (contDiffOn_toComplex (h3 m)).of_le (by simp)) h4
    (hV.tendstoLocallyUniformlyOn_fderiv
      (fun m => hV.isFamily.scale_mem T hT _ (Real.exp_pos (-s m))) h3 h1.continuousOn h2 h4)
  refine ⟨α, β, χ, hα, hβ, hχ, hS, fun ρ hρ ε hε => (h5 ρ hρ ε hε).mono fun m hm =>
    hm.congr hD hε fun z (hz : 0 < z.im) => ?_⟩
  have h6 : 0 < (Real.exp (α m) * z + β m : ℂ).im := by
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    exact mul_pos (Real.exp_pos _) hz
  rw [moved_moved, ← (v m).toComplex_affine (a m, b m, s m) h6]
  rfl

/-- **Arcs of discs near a marked disc stay normalised** after small symmetries, and their velocity
is then a zero of the equations. -/
theorem eventually_exists_velocity (h : D.IsSlice N S) (hV : IsSetting 𝒯 L R V)
    (hN : IsRetraction L N) (hD : D.IsSpread) (hDT : D.target ∈ 𝒯)
    (hDe : IsEndDisc D.target L R V D.point c₁ e₁ D.map) (hT : T ∈ 𝒯) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ (γ : ℝ → HalfMap) (t₀ a₀ b₀ s₀ : ℝ), IsSmoothArcAt γ t₀ →
      γ t₀ ∈ cylinderMaps T L R V c e → D.IsNormal N ρ ε ((γ t₀).moved a₀ b₀ s₀) →
        ∃ (α β χ : ℝ → ℝ) (α' β' χ' : ℝ), (α t₀ = 0 ∧ β t₀ = 0 ∧ χ t₀ = 0) ∧
          (HasStrictDerivAt α α' t₀ ∧ HasStrictDerivAt β β' t₀ ∧ HasStrictDerivAt χ χ' t₀) ∧
          (S = ⊥ → ∀ t, χ t = 0) ∧
          (∀ᶠ t in 𝓝 t₀, D.IsNormal N ρ ε
            ((γ t).moved (a₀ + α t) (Real.exp a₀ * β t + b₀) (s₀ + χ t))) ∧
          D.IsTangent N ρ ((γ t₀).moved a₀ b₀ s₀) (movedVelocity γ t₀ a₀ b₀ s₀ α' β' χ') := by
  obtain ⟨h1, h2⟩ := hDe.contDiffOn
  have hf : ∀ j, ∀ z ∈ (D.form j).support, 0 < z.im := fun j z hz => (hD.form_mem j z hz).1
  obtain ⟨ρ₀, hρ₀, h3⟩ := h.exists_velocity hV.isFamily hN hDT (h1.of_le (by simp)) h2 hf
  filter_upwards [Ioc_mem_nhdsGT hρ₀] with ρ hρ
  obtain ⟨ε₀, hε₀, h4⟩ := h3 ρ hρ
  have h5 : ∀ᶠ ε in 𝓝[>] 0, ∀ v ∈ cylinderMaps T L R V c e, ∀ a b s,
      D.IsNormal N ρ ε (v.moved a b s) → ∀ j, ∀ z ∈ (D.form j).support,
        ‖fderiv ℝ (v.moved a b s) z - fderiv ℝ D.map z‖ ≤ ε₀ := by
    by_contra hcon
    obtain ⟨ε, hε, h5⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    push Not at h5
    choose v hv a b s hn j z hz hlt using h5
    have h6 := tendstoLocallyUniformlyOn_fderiv_moved hV hT hv h1.continuousOn h2
      (MarkedDisc.tendstoLocallyUniformlyOn hε hn)
    have h7 : ∀ᶠ m in atTop, ∀ z ∈ D.readPoints,
        ‖fderiv ℝ ((v m).moved (a m) (b m) (s m)) z - fderiv ℝ D.map z‖ < ε₀ := by
      refine (Finset.eventually_all _).2 fun z hz => ?_
      obtain ⟨i, hi⟩ := mem_readPoints.1 hz
      exact (Metric.tendsto_nhds.1 (h6.tendsto_at (hf i z hi)) ε₀ hε₀).mono fun m hm => by
        rwa [← dist_eq_norm]
    obtain ⟨m, hm⟩ := h7.exists
    exact (hlt m).not_gt (hm _ (mem_readPoints.2 ⟨_, hz m⟩))
  filter_upwards [Ioc_mem_nhdsGT hε₀, h5] with ε hε h5 γ t₀ a₀ b₀ s₀ hγ hγA hn
  obtain ⟨α, β, χ, α', β', χ', h6, h7, h8, h9, h10, h11, h12⟩ :=
    h4 ε hε γ t₀ a₀ b₀ s₀ hγ hn (h5 _ hγA _ _ _ hn)
  exact ⟨α, β, χ, α', β', χ', ⟨h6, h7, h8⟩, ⟨h9, h10, h11⟩, h12⟩

end MarkedDisc.IsSlice

end KnotContact.Gluing

end
