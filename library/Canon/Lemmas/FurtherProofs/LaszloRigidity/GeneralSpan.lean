/-
Lines through the general points of a torus of monomial representations.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.General
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.GeneralPoints
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LineSections
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Span

/-!
# Lines through general points

Through almost every point of a torus of irreducible monomial representations there are, for
countably many conjugate markings whose marked points tend to the given one, standard lines in all
directions off the diagonal that end in monomial representations.  With the directions of the
torus their velocities span the tangent space of the moduli space.

## Main results

* `LaszloRigidity.ae_dComplex_eq_zero`: a holomorphic function whose differential vanishes on the
  standard lines and on the torus has the differential zero.
-/

open Complex Filter Topology Set Matrix FlatConnection QuantumRep.SUn MeasureTheory
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection LaszloRoute
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace LaszloRigidity

variable {g N : ℕ} {d : ZMod N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ρ₀ : IrreducibleRep g N d} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [MeasurableSpace V]

/-- There are countably many transformations that take the marked point to general points near a
given one. -/
theorem exists_tendsto_moebius {B : Set ℂ} (hB : B.Countable) :
    ∃ t : ℕ → SL(2, ℝ), (∀ k, moebius (t k) I ∉ B) ∧
      Tendsto (fun k => moebius (t k) I) atTop (𝓝[≠] I) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have h1 : I ∈ closure (upperHalfPlaneSet ∩ (insert I B)ᶜ) :=
    ((hB.insert I).dense_compl ℝ).open_subset_closure_inter isOpen_upperHalfPlaneSet hI
  obtain ⟨z, hz, hzI⟩ := mem_closure_iff_seq_limit.1 h1
  have h2 : ∀ k, ∃ t : SL(2, ℝ), moebius t I = z k := fun k => by
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I ⟨z k, (hz k).1⟩
    exact ⟨t, (moebius_coe t UpperHalfPlane.I).trans (congrArg UpperHalfPlane.coe ht)⟩
  choose t ht using h2
  refine ⟨t, fun k hk => (hz k).2 (.inr (ht k ▸ hk)), ?_⟩
  rw [funext ht]
  exact tendsto_nhdsWithin_iff.2 ⟨hzI, .of_forall fun k hk => (hz k).2 (.inl hk)⟩

/-- **The lines and the torus span.**  At almost all points of a torus of monomial representations
the tangent space is spanned by the directions of the torus and of the standard lines that end in
monomial representations. -/
theorem ae_dComplex_eq_zero [NeZero N] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (Q : QuantumModuli g N d) (hgN : ¬(g = 2 ∧ N = 2)) (hh : IsTeichmullerPoint h)
    (hconj : ∀ t : SL(2, ℝ), IsTeichmullerPoint ((MulAut.conj t).toMonoidHom.comp h))
    {x : Fin g × Fin 2} (hρ : IsMonomial ρ₀ (rotationHom N x))
    (form : V ≃ₗ[ℂ] permutedForms (markingHom h) (rotationHom N x)) :
    letI := Q.charted
    ∀ᵐ a ∂μ, IsIrreducible (torusTuple ρ₀ (form a)) → ∀ f : irreducibleModuli g N d → ℂ,
      (∀ᶠ y in 𝓝 (torusRep ρ₀ (form a)).toModuli,
        IsHolomorphicFunctionAt (𝓡 (moduliDim g N)) (Q.complexStructure h hh) f y) →
      (∀ m m', IsStandardLine (𝓡 (moduliDim g N)) (Q.complexStructure h hh) m m' →
        m 0 = (torusRep ρ₀ (form a)).toModuli →
          (∃ ρ : IrreducibleRep g N d, IsMonomial ρ (rotationHom N x) ∧ ρ.toModuli = m' 0) →
            dComplex (𝓡 (moduliDim g N)) f (torusRep ρ₀ (form a)).toModuli
              (LaszloRigidity.velocity (𝓡 (moduliDim g N)) m 0) = 0) →
      (∀ w, dComplex (𝓡 (moduliDim g N)) f (torusRep ρ₀ (form a)).toModuli
        (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g N)) (fun b => (torusRep ρ₀ (form b)).toModuli) a w) = 0) →
      dComplex (𝓡 (moduliDim g N)) f (torusRep ρ₀ (form a)).toModuli = 0 := by
  let := Q.charted
  have hg := Q.two_le_genus
  have hc := isProperCocompact_markingHom hg hh
  obtain ⟨B, hB, hω⟩ := exists_countable_differentials hg hh
  obtain ⟨t, htB, htI⟩ := exists_tendsto_moebius hB
  have he : ∀ s : SL(2, ℝ), SameMarkedStructure h ((MulAut.conj s).toMonoidHom.comp h) := fun s =>
    ⟨hh, hconj s, QuotientGroup.mk' _ s, fun x => by
      simp only [projectiveHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        map_mul, map_inv]⟩
  have ht : ∀ k x, markedGenerator ((MulAut.conj (t k)⁻¹).toMonoidHom.comp h) x =
      (t k)⁻¹ * markedGenerator h x * t k := fun k x => by
    simp [markedGenerator]
  have hω' := fun k => hω (t k) _ (hconj (t k)⁻¹) (ht k) (htB k)
  filter_upwards [ae_all_iff.2 fun k => ae_exists_isIrreducibleLine μ hg (hconj (t k)⁻¹) hc hρ form
      (ae_isGeneralLine μ hg hgN hc hρ form (hconj (t k)⁻¹)),
    ae_all_iff.2 fun k => ae_hasNoLineEndomorphism μ hg (hconj (t k)⁻¹) (hω' k).1 (hω' k).2 hc hρ
      form] with a h1 h2 ha f hf h3 h4
  refine eq_zero_of_isPolarVelocity Q hh hρ form ha hf.self_of_nhds.2
    (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet) (htI.frequently (.of_forall fun k =>
      ⟨t k, _, hconj (t k)⁻¹, ht k, rfl, fun i j hij => ?_⟩)) h4
  obtain ⟨ρ, ρ', h5, hρ', hl⟩ := h1 k ha ⟨(i, j), hij⟩
  have h6 := h2 k ha ⟨(i, j), hij⟩
  rw [← h5] at h6 h3 ⊢
  obtain ⟨m', hm, hm'⟩ := hl.isStandardLine Q (hconj (t k)⁻¹) h6
  have hp := hl.isPolarVelocity Q (hconj (t k)⁻¹)
  refine ⟨_, hp, h3 (fun b => (ρ b).toModuli) m' ?_ rfl ⟨ρ', hρ', hm'.symm⟩⟩
  rwa [funext (complexStructure_congr Q (he (t k)⁻¹))]

end LaszloRigidity
