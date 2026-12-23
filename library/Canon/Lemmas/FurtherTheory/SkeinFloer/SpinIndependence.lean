/-
Spin structures on simply connected Lagrangians.
-/
import Canon.Lemmas.FurtherTheory.SkeinFloer.EmbeddedPair

/-!
# Spin structures on simply connected Lagrangians

Let a symplectic manifold with two Lagrangians be embedded in a vector space, onto the manifold of a
pair in this space.  When the Lagrangians are simply connected, any spin structures on them are the
square roots of the volume forms of the pair.

## Main results

* `FurtherTheory.SkeinFloer.exists_sections_isEmbeddedPair`
-/

open Set Function Filter Module Manifold Topology Bundle FurtherTheory.LagrangianFloer
open FarTopology.SkeinFloer (PairData IsLagrangianAt IsParametrisation)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The derivative of a parametrisation of an embedded manifold takes values in its tangent
space. -/
theorem exists_mfderiv_eq_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {C : Type} [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C] {j : C → V}
    (hj : IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, V) ω j) {x : C} {χ : E → V}
    (hχ : IsParametrisation (range j) (j x) χ) (u : E) :
    ∃ v : TangentSpace 𝓘(ℂ, E) x, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) j x v = fderiv ℂ χ 0 u := by
  have : Nonempty C := ⟨x⟩
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  obtain ⟨hχa, hx, -, hχC, -⟩ := hχ
  let ψ : E → C := fun z => invFun j (χ z)
  have e : j ∘ ψ =ᶠ[𝓝 0] χ := hχC.mono fun z hz => invFun_eq hz
  have hψ : ψ 0 = x := hj.isEmbedding.injective (e.eq_of_nhds.trans hx)
  have hψc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω ψ 0 :=
    (ContMDiffAt.iff_comp_isImmersionAt (hj.isImmersion.isImmersionAt _)).2
      ⟨(hj.isEmbedding.isInducing.continuousAt_iff).2 (hχa.continuousAt.congr e.symm),
        hχa.contDiffAt.contMDiffAt.congr_of_eventuallyEq e⟩
  have h := mfderiv_comp (0 : E) (hj.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt
    𝓘(ℂ, E) 𝓘(ℂ, V) j (ψ 0)) (hψc.mdifferentiableAt (by simp))
  rw [e.mfderiv_eq, mfderiv_eq_fderiv] at h
  have key : ∀ y (_ : ψ 0 = y), ∃ v : TangentSpace 𝓘(ℂ, E) y,
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) j y v = fderiv ℂ χ 0 u := by
    rintro y rfl
    exact ⟨mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ψ 0 u, (congrArg (fun f : E →L[ℂ] V => f u) h).symm⟩
  exact key x hψ

/-- Holomorphic embeddings compose. -/
theorem isSmoothEmbedding_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {C : Type} [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ, F) ω M] {i : C → M}
    {j : M → V} (hj : IsSmoothEmbedding 𝓘(ℂ, F) 𝓘(ℂ, V) ω j)
    (hi : IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, F) ω i) : IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, V) ω (j ∘ i) := by
  refine ⟨isImmersion_of_injective_mfderiv (hj.contMDiff.comp hi.contMDiff) fun x => ?_,
    hj.isEmbedding.comp hi.isEmbedding⟩
  rw [mfderiv_comp x (hj.contMDiff.mdifferentiableAt (by simp))
    (hi.contMDiff.mdifferentiableAt (by simp))]
  exact (hj.isImmersion.injective_mfderiv (by simp) (i x)).comp
    (hi.isImmersion.injective_mfderiv (by simp) x)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Coord n × Coord n) M]
  [IsManifold 𝓘(ℂ, Coord n × Coord n) ω M]
  {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord n × Coord n) x [⋀^Fin 2]→L[ℂ] ℂ}
  {η : V → V [⋀^Fin n]→ₗ[ℂ] ℂ} {Λ : Set V}

/-- **Spin structures of simply connected Lagrangians** have sections with given square. -/
theorem exists_section_spinLagrangian {hσ : IsHolomorphicSymplecticForm σ} (L : SpinLagrangian hσ)
    {j : M → V} (hj : IsSmoothEmbedding 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, V) ω j)
    {β : V → LinearMap.BilinForm ℂ V}
    (hη : ContinuousOn (fun p : V × (Fin n → V) => η p.1 p.2) (Λ ×ˢ univ)) (hΛ : Λ ⊆ range j)
    (hL : ∀ x, x ∈ L.carrier ↔ j x ∈ Λ) (h : ∀ x ∈ Λ, IsLagrangianAt n Λ β η x)
    [SimplyConnectedSpace Λ] [LocallyPathConnectedSpace Λ] :
    ∃ s : ∀ x, L.spin.fibre x, (Continuous fun x => TotalSpace.mk' ℂ x (s x)) ∧ (∀ x, s x ≠ 0) ∧
      ∀ (x : L.carrier) (v : Fin n → TangentSpace 𝓘(ℂ, Coord n) x),
        L.spin.square x (s x) v = η (j x) fun i =>
          mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, V) (fun y : L.carrier => j y) x (v i) := by
  have hS := isSmoothEmbedding_comp hj L.isSmoothEmbedding
  have hr : range (j ∘ (Subtype.val : L.carrier → M)) = Λ := by
    rw [range_comp, Subtype.range_coe, show L.carrier = j ⁻¹' Λ from ext hL,
      image_preimage_eq_of_subset hΛ]
  let e : L.carrier ≃ₜ Λ := hS.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  have : SimplyConnectedSpace L.carrier := e.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace L.carrier := e.symm.isQuotientMap.locallyPathConnectedSpace
  have hv : IsVolumeForm (restrictVolume hη (j := j ∘ (Subtype.val : L.carrier → M))
      fun x => (hL x).1 x.2) := by
    refine isVolumeForm_restrictVolume hη _ hS.contMDiff fun x => ?_
    obtain ⟨χ, hχ, -, h0⟩ := h (j x) ((hL x).1 x.2)
    choose v hv using fun i : Fin n =>
      exists_mfderiv_eq_fderiv hS (x := x) (by rw [hr]; exact hχ) (Pi.single i 1)
    exact ⟨v, by rw [funext hv]; exact h0⟩
  obtain ⟨s, hs, hs1⟩ := exists_section_square_eq hv L.spin
  refine ⟨s, hs, fun x h0 => hv.ne_zero x ?_, fun x v => ?_⟩
  · rw [← hs1, h0, ← zero_smul ℂ (0 : L.spin.fibre x), L.spin.square_smul, zero_pow two_ne_zero]
    exact zero_smul ℂ (L.spin.square x 0)
  · rw [hs1]
    rfl

/-- **The spin structures of simply connected Lagrangians do not matter**: when the symplectic
manifold of `A` is embedded onto that of a pair `L` in a vector space, with the Lagrangians onto
those of `L`, then the spin structures of `A` are the square roots of the volume forms of `L`. -/
theorem exists_sections_isEmbeddedPair {L : PairData V} {A : LagrangianPair L.halfDim}
    {ι : A.ambient → V}
    (hι : IsSmoothEmbedding 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V) ω ι)
    (hr : range ι = L.ambient)
    (hform : ∀ (x : A.ambient) (v w : TangentSpace 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) x),
      A.form x ![v, w] = L.form (ι x)
        (mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V) ι x v)
        (mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V) ι x w))
    (h₀ : ∀ x, x ∈ A.fst.carrier ↔ ι x ∈ L.fst) (h₁ : ∀ x, x ∈ A.snd.carrier ↔ ι x ∈ L.snd)
    [SimplyConnectedSpace L.fst] [LocallyPathConnectedSpace L.fst]
    [SimplyConnectedSpace L.snd] [LocallyPathConnectedSpace L.snd] :
    ∃ (s₀ : ∀ x, A.fst.spin.fibre x) (s₁ : ∀ x, A.snd.spin.fibre x),
      IsEmbeddedPair (L := L) ι s₀ s₁ := by
  obtain ⟨s₀, hs₀, hn₀, hq₀⟩ := exists_section_spinLagrangian A.fst hι L.fstVolume_continuousOn
    (hr ▸ L.fst_subset) h₀ L.fst_isLagrangianAt
  obtain ⟨s₁, hs₁, hn₁, hq₁⟩ := exists_section_spinLagrangian A.snd hι L.sndVolume_continuousOn
    (hr ▸ L.snd_subset) h₁ L.snd_isLagrangianAt
  exact ⟨s₀, s₁, hι, hr, hform, h₀, h₁, ⟨hs₀, hn₀⟩, ⟨hs₁, hn₁⟩, hq₀, hq₁⟩

end FurtherTheory.SkeinFloer

end
