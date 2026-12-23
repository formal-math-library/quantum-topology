/-
Uniqueness in simultaneous uniformisation, for maps of the two half-planes into the plane.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Dynamics
import Canon.Lemmas.Kleinian.Uniformisation.LineSolution
import Canon.Lemmas.Kleinian.Uniformisation.Unique.Normalised

/-!
# Uniqueness in simultaneous uniformisation

The data of one simultaneous uniformisation, read through a uniformisation of the first surface: a
map `u` of the two half-planes with a fixed dilatation `μ` onto two regions of the plane,
intertwining the real action `α` with the representation `ρ`, its extension `f` to the closed upper
half of the sphere, and the squeezing of compact sets of the two regions.  Two representations with
such data are conjugate in `PSL(2, ℂ)`.

## Main definitions

* `Kleinian.Uniformisation.IsUniformisingMap`: the data.

## Main results

* `Kleinian.Uniformisation.IsUniformisingMap.exists_normalised`: the normalised map.
* `Kleinian.Uniformisation.IsUniformisingMap.exists_conj`: uniqueness up to conjugacy.
-/

open OnePoint Set Filter Topology Hyperbolic Complex
open scoped MatrixGroups ContDiff

noncomputable section

namespace Kleinian.Uniformisation

variable {G : Type*}

/-- A map `u` of the two half-planes with dilatation `μ`, with extension `f` to the closed upper
half of the sphere, uniformises the representation `ρ` along the real action `α`. -/
structure IsUniformisingMap (α ρ : G → SL(2, ℂ)) (μ : ℂ → ℂ) (u : ℂ → ℂ)
    (f : OnePoint ℂ → OnePoint ℂ) : Prop where
  /-- The map has the dilatation off the line. -/
  isDilatationOn : IsDilatationOn μ u offLine
  /-- The extension agrees with the map above the line. -/
  eqOn_upper : ∀ z : ℂ, 0 < z.im → f z = (u z : ℂ)
  /-- The extension is continuous. -/
  continuousOn : ContinuousOn f lowerSphereᶜ
  /-- The extension is injective. -/
  injOn : InjOn f lowerSphereᶜ
  /-- The map is injective below the line. -/
  injOn_lower : InjOn u {z | z.im < 0}
  /-- The extension covers what is left by the lower half. -/
  image_eq : f '' lowerSphereᶜ = (((↑) : ℂ → OnePoint ℂ) '' (u '' {z | z.im < 0}))ᶜ
  /-- The map intertwines the actions off the line. -/
  equivariant : ∀ γ, ∀ z ∈ offLine, ∀ w : ℂ, moebiusAtInfinity (α γ) z = (w : OnePoint ℂ) →
    moebiusAtInfinity (ρ γ) (u z : ℂ) = (u w : ℂ)
  /-- Elements leaving the finite sets squeeze compact sets of the two regions to one point. -/
  squeeze : ∀ γ : ℕ → G, Tendsto γ atTop cofinite →
    ∀ L : Set ℂ, L ⊆ u '' {z | 0 < z.im} → IsCompact L →
    ∀ L' : Set ℂ, L' ⊆ u '' {z | z.im < 0} → IsCompact L' →
    ∀ a b : ℕ → ℂ, (∀ n, a n ∈ L) → (∀ n, b n ∈ L') → ∃ φ : ℕ → ℕ, ∃ p, StrictMono φ ∧
      Tendsto (fun n => moebiusAtInfinity (ρ (γ (φ n))) (a (φ n))) atTop (𝓝 p) ∧
      Tendsto (fun n => moebiusAtInfinity (ρ (γ (φ n))) (b (φ n))) atTop (𝓝 p)

/-- **The normalised map** of a uniformising map, when the real action has a compact set meeting
every orbit above the line. -/
theorem IsUniformisingMap.exists_normalised {α ρ : G → SL(2, ℂ)} {μ u : ℂ → ℂ}
    {f : OnePoint ℂ → OnePoint ℂ} (hu : IsUniformisingMap α ρ μ u f)
    (hreal : ∀ γ i j, starRingEnd ℂ (α γ i j) = α γ i j)
    (hupper : ∀ γ, MapsTo (moebiusAtInfinity (α γ)) upperSphere upperSphere)
    (hlower : ∀ γ, MapsTo (moebiusAtInfinity (α γ)) lowerSphere lowerSphere)
    {K : Set (OnePoint ℂ)} (hK : IsCompact K) (hKu : K ⊆ upperSphere)
    (hcov : ∀ p ∈ upperSphere, ∃ γ, ∃ k ∈ K, moebiusAtInfinity (α γ) k = p) :
    ∃ (h : ℂ ≃ₜ ℂ) (N : SL(2, ℂ)), h 0 = 0 ∧ h 1 = 1 ∧ IsDilatationOn μ h offLine ∧
      ∀ γ p, h.onePointCongr (moebiusAtInfinity (α γ) p) =
        moebiusAtInfinity (N * ρ γ * N⁻¹) (h.onePointCongr p) := by
  set g : OnePoint ℂ → OnePoint ℂ := OnePoint.map u
  have hgB : g '' lowerSphere = ((↑) : ℂ → OnePoint ℂ) '' (u '' {z | z.im < 0}) := by
    simp only [lowerSphere, image_image]
    rfl
  have hgc : ContinuousOn g lowerSphere := by
    rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt (OnePoint.continuousAt_coe.2 ?_)
    exact OnePoint.continuous_coe.continuousAt.comp
      ((hu.isDilatationOn.differentiableAt isOpen_offLine (ne_of_lt hz)).continuousAt)
  have hgi : InjOn g lowerSphere := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    exact congrArg _ (hu.injOn_lower hz hw (OnePoint.coe_injective e))
  have hfU : ∀ p ∈ upperSphere, f p = g p := by
    rintro _ ⟨z, hz, rfl⟩
    exact hu.eqOn_upper z hz
  have hequiv : ∀ γ, ∀ p ∈ upperSphere ∪ lowerSphere,
      g (moebiusAtInfinity (α γ) p) = moebiusAtInfinity (ρ γ) (g p) := by
    intro γ p hp
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ offLine, (z : OnePoint ℂ) = p := by
      rcases hp with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · exact ⟨z, ne_of_gt hz, rfl⟩
      · exact ⟨z, ne_of_lt hz, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℂ, moebiusAtInfinity (α γ) z = (w : OnePoint ℂ) := by
      rcases hp with hp | hp
      · obtain ⟨w, -, hw⟩ := hupper γ hp
        exact ⟨w, hw.symm⟩
      · obtain ⟨w, -, hw⟩ := hlower γ hp
        exact ⟨w, hw.symm⟩
    rw [hw]
    exact (hu.equivariant γ z hz w hw).symm
  have : FirstCountableTopology (OnePoint ℂ) := ⟨isCountablyGenerated_nhds⟩
  have hmem : ∀ S : Set ℂ, g '' (((↑) : ℂ → OnePoint ℂ) '' S) =
      ((↑) : ℂ → OnePoint ℂ) '' (u '' S) := fun S => by simp only [image_image]; rfl
  have hpre : ∀ {L : Set (OnePoint ℂ)} {V : Set ℂ}, IsCompact L → L ⊆ (↑) '' V →
      IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' L) ∧ ((↑) : ℂ → OnePoint ℂ) ⁻¹' L ⊆ V := by
    intro L V hL hLV
    refine ⟨OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hL
      (hLV.trans (image_subset_range _ _)), fun z hz => ?_⟩
    obtain ⟨w, hw, e⟩ := hLV hz
    exact OnePoint.coe_injective e ▸ hw
  have hsq : ∀ γ : ℕ → G, Tendsto γ atTop cofinite → ∀ L ⊆ g '' upperSphere, IsCompact L →
      ∀ L' ⊆ g '' lowerSphere, IsCompact L' → ∀ a b : ℕ → OnePoint ℂ, (∀ n, a n ∈ L) →
      (∀ n, b n ∈ L') → ∃ φ : ℕ → ℕ, ∃ p, StrictMono φ ∧
        Tendsto (fun n => moebiusAtInfinity (ρ (γ (φ n))) (a (φ n))) atTop (𝓝 p) ∧
        Tendsto (fun n => moebiusAtInfinity (ρ (γ (φ n))) (b (φ n))) atTop (𝓝 p) := by
    intro γ hγ L hL hLc L' hL' hL'c a b ha hb
    rw [upperSphere, hmem] at hL
    rw [lowerSphere, hmem] at hL'
    choose a' ha' ha'e using fun n => hL (ha n)
    choose b' hb' hb'e using fun n => hL' (hb n)
    obtain ⟨hLc', hLV⟩ := hpre hLc hL
    obtain ⟨hL'c', hL'V⟩ := hpre hL'c hL'
    obtain ⟨φ, p, hφ, hpa, hpb⟩ := hu.squeeze γ hγ _ hLV hLc' _ hL'V hL'c' a' b'
      (fun n => by rw [mem_preimage, ha'e]; exact ha n)
      (fun n => by rw [mem_preimage, hb'e]; exact hb n)
    exact ⟨φ, p, hφ, hpa.congr fun n => by rw [ha'e], hpb.congr fun n => by rw [hb'e]⟩
  obtain ⟨F, hFA, hFB⟩ := exists_homeomorph_of_squeeze (A := upperSphere) (B := lowerSphere)
    (W := g '' upperSphere) (W' := g '' lowerSphere) (K := K) (σ := conjSphere) (f := f) (g := g)
    (a := fun γ => moebiusAtInfinity (α γ)) (ρ := fun γ => moebiusAtInfinity (ρ γ))
    isOpen_lowerSphere conjSphere.continuous conjSphere_conjSphere mapsTo_conjSphere_upper
    mapsTo_conjSphere_lower (fun _ => conjSphere_eq_self) disjoint_upperSphere_lowerSphere
    closure_upperSphere_subset frontier_lowerSphere_subset hu.continuousOn hu.injOn hgc hgi
    (hgB ▸ hu.image_eq) hK hKu hcov (fun γ => (continuous_moebiusAtInfinity _).continuousOn)
    hupper (fun γ p => conjSphere_moebiusAtInfinity (hreal γ) p)
    (fun γ p hp => by rw [hfU p hp, hfU _ (hupper γ hp), hequiv γ p (Or.inl hp)])
    (fun γ p hp => hequiv γ p (Or.inr hp))
    (fun p hp => hfU p hp ▸ mem_image_of_mem g hp) (mapsTo_image g _) hsq
  have hFg : ∀ p ∈ upperSphere ∪ lowerSphere, F p = g p := fun p hp => by
    rcases hp with hp | hp
    · rw [hFA (disjoint_left.1 disjoint_upperSphere_lowerSphere hp), hfU p hp]
    · exact hFB hp
  refine exists_normalised_of_homeomorph F hu.isDilatationOn (fun z hz => ?_) fun γ p hp => ?_
  · refine hFg z ?_
    rcases lt_or_gt_of_ne hz with h | h
    · exact Or.inr (coe_mem_lowerSphere.2 h)
    · exact Or.inl (coe_mem_upperSphere.2 h)
  · rw [hFg p hp, ← hequiv γ p hp, hFg]
    rcases hp with hp | hp
    exacts [Or.inl (hupper γ hp), Or.inr (hlower γ hp)]

/-- **Uniqueness in simultaneous uniformisation.**  Two representations with uniformising maps of
the same dilatation along the same cocompact real action are conjugate in `PSL(2, ℂ)`. -/
theorem IsUniformisingMap.exists_conj {α ρ₁ ρ₂ : G → SL(2, ℂ)} {μ u₁ u₂ : ℂ → ℂ}
    {f₁ f₂ : OnePoint ℂ → OnePoint ℂ} (h₁ : IsUniformisingMap α ρ₁ μ u₁ f₁)
    (h₂ : IsUniformisingMap α ρ₂ μ u₂ f₂) {k : ℝ} (hk : k < 1)
    (hμ : ∀ z ∈ offLine, ‖μ z‖ ≤ k) (hreal : ∀ γ i j, starRingEnd ℂ (α γ i j) = α γ i j)
    (hupper : ∀ γ, MapsTo (moebiusAtInfinity (α γ)) upperSphere upperSphere)
    (hlower : ∀ γ, MapsTo (moebiusAtInfinity (α γ)) lowerSphere lowerSphere)
    {K : Set (OnePoint ℂ)} (hK : IsCompact K) (hKu : K ⊆ upperSphere)
    (hcov : ∀ p ∈ upperSphere, ∃ γ, ∃ k ∈ K, moebiusAtInfinity (α γ) k = p) :
    ∃ M : PSL(2, ℂ), ∀ γ, (ρ₂ γ : PSL(2, ℂ)) = M * (ρ₁ γ : PSL(2, ℂ)) * M⁻¹ := by
  obtain ⟨a, N₁, a0, a1, ad, ae⟩ := h₁.exists_normalised hreal hupper hlower hK hKu hcov
  obtain ⟨b, N₂, b0, b1, bd, be⟩ := h₂.exists_normalised hreal hupper hlower hK hKu hcov
  exact exists_conj_of_normalised (lineSolution_unique hk hμ ad bd a0 a1 b0 b1) ae be

end Kleinian.Uniformisation
