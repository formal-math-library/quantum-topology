/-
Orientation data for a nondegenerate contact form exist.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CanonicalFraming
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CoverPotential
import Canon.Lemmas.FloerApplications.Taubes.Orientation.OrbitFrame
import Canon.Lemmas.Manifold3.ReebReturn

/-!
# Orientation data exist

A nondegenerate contact form on a closed three-manifold with a compatible structure has orientation
data: an orbit that is not hyperbolic has a linearised return map without real eigenvectors, so
the operators of its covers have canonical framings.

## Main result

* `FarFloer.Taubes.nonempty_orientationData`
-/

open EmbeddedContact Manifold3 Set
open SingularInstanton (Border)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The linearised return map of an orbit that is not hyperbolic has no real eigenvectors. -/
theorem eq_zero_of_framedFlow_eq_smul [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    {ψ : (x : M) → TangentSpace (𝓡 3) x} {φ : ℝ → M → M} (hφ : IsReebFlow α φ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T)
    (h1 : ∀ y ∈ range γ, Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] = 1)
    (h : ¬ IsHyperbolicOrbit α (range γ)) {v : ℂ} {r : ℝ}
    (hv : framedFlow α J ψ φ (γ 0) T v = r • v) : v = 0 := by
  have h2 (t : ℝ) : φ t (γ 0) = γ t := (flow_trajectory hα hφ hγ.2.1 t 0).trans (by rw [add_zero])
  have h3 (t : ℝ) := h1 (φ t (γ 0)) ⟨t, (h2 t).symm⟩
  have h4 : φ T (γ 0) = γ 0 := (h2 T).trans hγ.2.2.1.eq
  obtain ⟨-, -, hadd, -, h5, h6⟩ := framedFlow_spec hα hn hJ hφ hψ hψα h3 hγ.1 h4
  by_contra hv0
  by_cases hr : r = 1
  · exact hv0 (h5 v (by rw [hv, hr, one_smul]))
  by_cases hr' : r = -1
  · refine hv0 ((framedFlow_spec hα hn hJ hφ hψ hψα h3 (add_pos hγ.1 hγ.1)
      (by rw [flow_add hα hφ, h4, h4])).2.2.2.2.1 v ?_)
    rw [hadd, ContinuousLinearMap.comp_apply, hv, map_smul, hv, hr', smul_smul]
    simp
  · obtain ⟨w, s, hw⟩ := h6.1 ⟨v, r, hv0, hr, hr', hv⟩
    exact h ((Reeb.isHyperbolicOrbit_range_iff hα hφ hγ).2 ⟨w, s, hw⟩)

/-- **Orientation data exist.** -/
theorem nonempty_orientationData [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) :
    Nonempty (OrientationData α J) := by
  obtain ⟨φ, hφ, -⟩ := id hn
  have h1 (C : Set M) : ∃ (x : Option M) (T : ℝ) (ψ : (x : M) → TangentSpace (𝓡 3) x),
      C ∈ reebOrbits α → (∃ γ, IsReebOrbit α γ T ∧ range γ = C ∧ x = some (γ 0)) ∧
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) ∧
          (∀ x, α x (fun _ => ψ x) = 0) ∧
            ∀ y ∈ C, Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] = 1 := by
    by_cases hC : C ∈ reebOrbits α
    · obtain ⟨γ, T, h, h'⟩ := id hC
      obtain ⟨ψ, hψ⟩ := exists_frame_of_mem_reebOrbits hα hn hJ hC
      exact ⟨some (γ 0), T, ψ, fun _ => ⟨⟨γ, h, h', rfl⟩, hψ⟩⟩
    · exact ⟨none, 0, 0, fun h => absurd h hC⟩
  choose start period frame h1 using h1
  have h2 (C : Set M) (k : ℕ) : ∃ b : Border CylinderField CylinderField, C ∈ reebOrbits α →
      0 < k → ∀ x ∈ start C,
        (b.IsFraming (endOperator α J (frame C) φ x (k * period C)) cylinderFields cylinderFields
          cylinderForms ∧ Even b.m ∧ ∀ j, ∃ R : ℝ, ∀ s t : ℝ, R < |s| → b.ψ j s t = 0) ∧
        (¬ IsHyperbolicOrbit α C →
          IsCanonicalFraming (asymptoticPotential α J (frame C) φ x (k * period C)) b) := by
    by_cases h : C ∈ reebOrbits α ∧ 0 < k
    swap
    · exact ⟨⟨0, 0, 0, 0, 0⟩, fun h' h'' => absurd ⟨h', h''⟩ h⟩
    obtain ⟨⟨γ, hγ, hC, hx⟩, hψ, hψα, hψ1⟩ := h1 C h.1
    have h3 (t : ℝ) : φ t (γ 0) = γ t :=
      (flow_trajectory hα hφ hγ.2.1 t 0).trans (by rw [add_zero])
    obtain ⟨hS, -, hnd, hell⟩ := asymptoticPotential_spec hα hn hJ hφ hψ hψα
      (fun t => hψ1 _ (hC ▸ ⟨t, (h3 t).symm⟩)) hγ.1 ((h3 _).trans hγ.2.2.1.eq) h.2
    by_cases hh : IsHyperbolicOrbit α C
    · obtain ⟨b, hb, -, hb'⟩ :=
        exists_even_isFraming_switched hS hnd (isSymmetricLoop_complexPart hS)
      refine ⟨b, fun _ _ x h => ?_⟩
      obtain rfl : γ 0 = x := Option.some_injective _ (hx.symm.trans h)
      exact ⟨⟨hb'.1, hb, hb'.2⟩, fun h => absurd hh h⟩
    · subst hC
      obtain ⟨P, hP⟩ := hell fun v r hv =>
        eq_zero_of_framedFlow_eq_smul hα hn hJ hφ hψ hψα hγ hψ1 hh hv
      obtain ⟨b, hb, hb'⟩ := hP.exists_isCanonicalFraming
      refine ⟨b, fun _ _ x h => ?_⟩
      obtain rfl : γ 0 = x := Option.some_injective _ (hx.symm.trans h)
      exact ⟨⟨hb'.2.1, hb'.1, hb'.2.2⟩, fun _ => hb⟩
  choose framing h2 using h2
  exact ⟨{
    start, period, frame, framing
    order := IsWellOrder.linearOrder WellOrderingRel
    isReebOrbit := fun C hC => (h1 C hC).1
    isFrame := fun C hC => (h1 C hC).2
    isFraming := fun C hC k hk φ' hφ' x hx => by
      obtain rfl := Reeb.flow_unique hα hφ' hφ
      exact (h2 C k hC hk.1 x hx).1
    isCanonical := fun C hC h k hk φ' hφ' x hx => by
      obtain rfl := Reeb.flow_unique hα hφ' hφ
      exact (h2 C k hC hk x hx).2 h }⟩

end FarFloer.Taubes
