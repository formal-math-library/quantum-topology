/-
Regular pairs for a potential are regular pairs for one that is flat far out.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Steps
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.FlatEnd
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.PotentialTaming
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.AngleDegree

/-!
# Pairs for a potential

Let two compact graded submanifolds of a Kähler submanifold be exact for any potential, and let a
regular path of almost complex structures be tamed by its Kähler form.  All this concerns a compact
part only, so the potential may be taken flat far out.

## Main results

* `SeidelSmith.exists_isPotentialPair`
-/

open EmbeddedKahler Filter HeegaardFloer Module Set
open SymplecticKhovanov (IsSpherePower)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeidelSmith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d n : ℕ}
  {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {ι : X → E} {Φ Ψ : E → ℝ} {L₀ L₁ : Set E} {a₀ a₁ : E → ℝ} {c r : ℝ} {y v w : E}

omit [FiniteDimensional ℂ E] in
/-- Potentials that agree near a point up to a factor and a constant. -/
theorem kahlerFormOf_eq_mul (h : Ψ =ᶠ[𝓝 y] fun z => c * (Φ z + r)) (hΦ : ContDiff ℝ ∞ Φ) :
    potentialForm Ψ y v = c * potentialForm Φ y v ∧
      kahlerFormOf Ψ y v w = c * kahlerFormOf Φ y v w := by
  have h1 : ∀ z, fderiv ℝ (fun z => c * (Φ z + r)) z = c • fderiv ℝ Φ z := fun z =>
    (((hΦ.differentiable (by simp) z).hasFDerivAt.add_const r).const_mul c).fderiv
  have h2 : fderiv ℝ Ψ =ᶠ[𝓝 y] fun z => c • fderiv ℝ Φ z :=
    h.fderiv.trans (.of_forall h1)
  have h3 : fderiv ℝ (fderiv ℝ Ψ) y = c • fderiv ℝ (fderiv ℝ Φ) y :=
    h2.fderiv_eq.trans ((((hΦ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
      y).hasFDerivAt.const_smul c).fderiv)
  constructor
  · rw [potentialForm, potentialForm, h2.eq_of_nhds]
    simp
  · rw [kahlerFormOf, kahlerFormOf, h3]
    simp [mul_sub]

/-- **Pairs for a potential.**  Two graded submanifolds that are exact for a potential, with a
regular path of structures tamed by its Kähler form, are a pair for a potential that is flat far
out. -/
theorem exists_isPotentialPair (hd : d = 2 * n) (hι : IsKahlerEmbedding (d := d) ι)
    {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} (hη : IsVolumeFormOn (range ι) η) (hΦ : ContDiff ℝ ∞ Φ)
    (hpos : ∀ y ∈ range ι, ∀ v ∈ tangent (range ι) y, v ≠ 0 → 0 < levi Φ y v)
    (hL₀ : L₀ ⊆ range ι) (hL₁ : L₁ ⊆ range ι) (hs₀ : HigherBord.IsSubmanifold d L₀)
    (hs₁ : HigherBord.IsSubmanifold d L₁) (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (he₀ : IsExactFor Φ L₀) (he₁ : IsExactFor Φ L₁) (hg₀ : IsGrading η L₀ a₀)
    (hg₁ : IsGrading η L₁ a₁) (hp₀ : IsSpherePower n L₀) (hp₁ : IsSpherePower n L₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) {C : Set X} (hC : IsCompact C)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsTamedFor ι Φ C J)
    (hreg : IsRegularFor J (ι ⁻¹' L₀) (ι ⁻¹' L₁)) {deg : X → ℤ}
    (hdeg : ∀ x, ι x ∈ L₀ ∩ L₁ → HasAngleDegree (range ι) (ι x) (tangent L₀ (ι x)) (a₀ (ι x))
      (tangent L₁ (ι x)) (a₁ (ι x)) (deg x)) :
    ∃ Ψ, IsPotentialPair n η Ψ L₀ a₀ L₁ a₁ ι J deg := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  obtain ⟨R, hR⟩ := ((hc₀.union hc₁).union (hC.image hι.1.contMDiff.continuous)).isBounded
    |>.exists_norm_le
  obtain ⟨Ψ, c, r, hc, hΨ, hpos', heq, R', hR'⟩ := exists_isPotential_flat (P := ℝ)
    (F := {0} ×ˢ range ι) (T := fun x => tangent (range ι) x.2) (fun R => by
      convert (isCompact_singleton (x := (0 : ℝ))).prod
        ((isCompact_closedBall (0 : E) R).inter_left hι.2.1) using 1
      ext x
      simp [and_assoc]) (hΦ.comp contDiff_snd)
    (fun x hx v hv hv0 => hpos x.2 hx.2 v hv hv0) R
  have hΨ' : ContDiff ℝ ∞ fun y => Ψ (0, y) := hΨ.comp (contDiff_prodMk_right 0)
  have heq' : ∀ y ∈ range ι, ‖y‖ ≤ R → (fun z => Ψ (0, z)) =ᶠ[𝓝 y] fun z => c * (Φ z + r) :=
    fun y hy hR => (heq (0, y) ⟨rfl, hy⟩ hR).comp_tendsto
      (Continuous.prodMk_right (0 : ℝ)).continuousAt
  have hex : ∀ {L : Set E}, L ⊆ range ι → (∀ y ∈ L, ‖y‖ ≤ R) → IsExactFor Φ L →
      IsExactFor (fun y => Ψ (0, y)) L := by
    rintro L hL hLR ⟨k, hk, hkL⟩
    refine ⟨fun y => c * k y, contDiff_const.mul hk, fun y hy v hv => ?_⟩
    rw [(kahlerFormOf_eq_mul (w := v) (heq' y (hL hy) (hLR y hy)) hΦ).1, hkL y hy v hv,
      fderiv_const_mul (hk.differentiable (by simp) y)]
    rfl
  refine ⟨fun y => Ψ (0, y), hd, hι, hη, hΨ', fun y hy v hv => hpos' (0, y) ⟨rfl, hy⟩ v hv,
    ⟨R', fun y hy => hR' (0, y) ⟨rfl, hy⟩⟩, hL₀, hL₁, hs₀, hs₁,
    hex hL₀ (fun y hy => hR y (.inl (.inl hy))) he₀,
    hex hL₁ (fun y hy => hR y (.inl (.inr hy))) he₁, hg₀, hg₁, hp₀, hp₁, ht,
    ⟨C, hC, hJ.isAlmostComplexPath, fun s hs p v hv => ?_, hJ.eq_complexStructure⟩, hreg, hdeg⟩
  by_cases hp : p ∈ C
  · rw [(kahlerFormOf_eq_mul (heq' _ (mem_range_self p)
      (hR _ (.inr (mem_image_of_mem ι hp)))) hΦ).2]
    exact mul_pos hc (hJ.pos s hs p v hv)
  · rw [hJ.eq_complexStructure s hs p hp]
    exact ((isTamingForm_potentialKahlerForm hι hΨ' (fun y hy v hv => hpos' (0, y) ⟨rfl, hy⟩ v hv)
      p).pos v hv).trans_eq (potentialKahlerForm_apply hΨ' p v _)

end SeidelSmith
