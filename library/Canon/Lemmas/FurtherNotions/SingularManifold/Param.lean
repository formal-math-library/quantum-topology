import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# Local equations from local parametrisations

A subset of a vector space with a smooth parametrisation near a point is a submanifold there, with a
local equation whose kernel is the image of the differential.
-/

open Filter Topology Function Set HigherBord

open scoped Manifold ContDiff

namespace CobordismSingularities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A subset of a vector space with a smooth local parametrisation near a point has a local equation
there, whose tangent space is the image of the differential. -/
theorem exists_isLocalEquation_of_param {Ψ : S → V} {x : S}
    (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Ψ)
    (hd : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Ψ x)) {N : Set V}
    (h1 : ∀ᶠ y in 𝓝 x, Ψ y ∈ N) (h2 : ∀ W ∈ 𝓝 x, ∀ᶠ z in 𝓝 (Ψ x), z ∈ N → z ∈ Ψ '' W) :
    ∃ (c : ℕ) (F : V → Fin c → ℝ), c + Module.finrank ℝ E = Module.finrank ℝ V ∧
      IsLocalEquation N (Ψ x) F ∧ ∀ v, fderiv ℝ F (Ψ x) v = 0 ↔
        ∃ u : TangentSpace 𝓘(ℝ, E) x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Ψ x u = v := by
  set φ := extChartAt 𝓘(ℝ, E) x with hφ
  have hx : φ.symm (φ x) = x := extChartAt_to_inv x
  have hT : φ.target ∈ 𝓝 (φ x) := extChartAt_target_mem_nhds x
  have hg : ContDiffOn ℝ ∞ (Ψ ∘ φ.symm) φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hΨ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  obtain ⟨g, hgs, hgeq⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (g := Ψ ∘ φ.symm) (p := φ x) (by
      filter_upwards [eventually_eventually_nhds.2 hT] with y hy
      exact hg.contDiffAt hy)
  have hgx : g (φ x) = Ψ x := hgeq.self_of_nhds.trans (congrArg Ψ hx)
  have hder : ∀ u, fderiv ℝ g (φ x) u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Ψ x u := by
    intro u
    rw [hgeq.fderiv_eq, ((hΨ x).mdifferentiableAt (by simp)).mfderiv]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have hF : IsLocalEquation (univ : Set E) (φ x) (fun _ => (0 : Fin 0 → ℝ)) :=
    ⟨contDiff_const, fun y => ⟨0, Subsingleton.elim _ _⟩, univ, isOpen_univ, mem_univ _, by
      ext z
      simp⟩
  obtain ⟨c, F, hc, hF', hker⟩ := hF.exists_image (M' := N) hgs (fun u v h => hd (by
      rw [← hder, ← hder]
      exact h)) (by
      have h3 : ∀ᶠ z in 𝓝 (φ x), Ψ (φ.symm z) ∈ N := by
        have := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x)
        rw [ContinuousAt, ← hφ, hx] at this
        exact this.eventually h1
      filter_upwards [h3, hgeq] with z h4 h5 _
      rw [h5]
      exact h4) (by
      intro W hW
      have h3 : φ ⁻¹' (W ∩ {z | g z = Ψ (φ.symm z)}) ∩ φ.source ∈ 𝓝 x :=
        inter_mem ((continuousAt_extChartAt x).preimage_mem_nhds (inter_mem hW hgeq))
          (extChartAt_source_mem_nhds x)
      rw [hgx]
      filter_upwards [h2 _ h3] with z hz hzN
      obtain ⟨y, ⟨⟨hyW, hye⟩, hys⟩, rfl⟩ := hz hzN
      refine ⟨φ y, ⟨mem_univ _, hyW⟩, ?_⟩
      have hy' : g (φ y) = Ψ (φ.symm (φ y)) := hye
      rw [hy', φ.left_inv hys])
  rw [hgx] at hF' hker
  refine ⟨c, F, by omega, hF', fun v => (hker v).trans ?_⟩
  constructor
  · rintro ⟨u, -, rfl⟩
    exact ⟨u, (hder u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, Subsingleton.elim _ _, hder u⟩

end CobordismSingularities
