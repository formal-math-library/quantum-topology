/-
Chern classes of homeomorphic bundles in different universes.
-/
import Canon.Lemmas.RelativeCohomology.Basic.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CocyclePullback
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Transport
import Canon.FurtherNotions.ChernClass
import Canon.Lemmas.FurtherNotions.ChernClass.Orbibundle

/-!
# Chern classes along maps between universes

A map of complex vector bundles that is injective on the fibres gives a map of the projective
bundles, which pulls the class of the divisor at infinity back to that class.  So homeomorphic
bundles have the same Chern classes, also when their total spaces lie in different universes.

## Main definitions

* `GromovWitten.completionMap`: the map of the projective bundles.

## Main results

* `GromovWitten.isInfinityClass_transport`: the class of the divisor at infinity is natural.
* `GromovWitten.isChernClasses_transport`: homeomorphic bundles have the same Chern classes.
-/

universe u v

open AlgebraicTopology ModuliIntersectionData ProjectiveCompletion StableMappingClass
  StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {V B : Type u} {V' B' : Type v} [MulAction ℂ V] [MulAction ℂ V'] [TopologicalSpace V]
  [TopologicalSpace V']

/-- A map of bundles that is injective on the fibres maps the projective bundles. -/
def completionMap (F : C(V, V')) (h : ∀ (a : ℂ) x, F (a • x) = a • F x)
    (h0 : ∀ x, (0 : ℂ) • F x = F x → (0 : ℂ) • x = x) :
    C(ProjectiveCompletion V, ProjectiveCompletion V') where
  toFun := Quot.map (fun q => ⟨(F q.1.1, q.1.2), q.2.imp_left (mt (h0 _))⟩)
    fun q r ⟨a, ha, h₁, h₂⟩ => ⟨a, ha, by rw [← h, h₁], h₂⟩
  continuous_toFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    ((F.continuous.comp continuous_fst).prodMk continuous_snd |>.comp
      continuous_subtype_val).subtype_mk _

/-- **The class of the divisor at infinity** is natural. -/
theorem isInfinityClass_transport (F : C(V, V')) (h : ∀ (a : ℂ) x, F (a • x) = a • F x)
    (h0 : ∀ x, (0 : ℂ) • F x = F x → (0 : ℂ) • x = x)
    {ζ : ComplexCohomology (ProjectiveCompletion V')} (hζ : IsInfinityClass ζ) :
    IsInfinityClass (cohomologyRingTransport ℂ (completionMap F h h0) ζ) := by
  obtain ⟨u, rfl, hu, huv⟩ := hζ
  refine ⟨cocycleTransport ℂ (completionMap F h h0) _ u,
    (cohomologyRingTransport_of (completionMap F h h0) (2 * 1) (Submodule.Quotient.mk u)).symm,
    ?_, ?_⟩
  · refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
    refine mem_relativeCochains_iff_forall.1 hu _ fun t => ?_
    obtain ⟨x, hx⟩ := hσ t
    exact ⟨F x, congrArg (completionMap F h h0) hx⟩
  · exact fun x hx a s ha hs => huv (F x) (mt (h0 x) hx) a _ ha fun w hw =>
      congrArg (completionMap F h h0) (hs w hw)

variable [TopologicalSpace B] [TopologicalSpace B']

/-- One direction of `isChernClasses_transport`. -/
theorem isChernClasses_transport_of (e : B ≃ₜ B') (i : V ≃ₜ V')
    (hi : ∀ (a : ℂ) x, i (a • x) = a • i x) {p : C(V, B)} {p' : C(V', B')}
    (h : ∀ x, p' (i x) = e (p x)) {r : ℕ} {c : ℕ → ComplexCohomology B'}
    (hc : IsChernClasses p' r c) :
    IsChernClasses p r fun j => cohomologyRingTransport ℂ (e : C(B, B')) (c j) := by
  obtain ⟨hp', hc0, hcr, hcd, π, ζ, hπ, hζ, hs⟩ := hc
  let Φ := completionMap (i : C(V, V')) hi fun x hx => i.injective ((hi 0 x).trans hx)
  let π' : C(ProjectiveCompletion V, B) := (e.symm : C(B', B)).comp (π.comp Φ)
  refine ⟨hp'.of_homeomorph e i hi h, (congrArg _ hc0).trans (map_one _),
    fun j hj => (congrArg _ (hcr j hj)).trans (map_zero _), fun j => ?_, π',
    cohomologyRingTransport ℂ Φ ζ, fun x t ht => ?_, isInfinityClass_transport _ _ _ hζ, ?_⟩
  · obtain ⟨a, ha⟩ := hcd j
    exact ⟨_, (congrArg _ ha).trans (cohomologyRingTransport_of _ _ a)⟩
  · exact e.symm_apply_eq.2 ((hπ _ _ _).trans (h x))
  · have hcomp (d : ComplexCohomology B') : ComplexCohomology.pullback π'
        (cohomologyRingTransport ℂ (e : C(B, B')) d) =
          cohomologyRingTransport ℂ Φ (ComplexCohomology.pullback π d) := by
      have h1 : (e : C(B, B')).comp π' = π.comp Φ := ContinuousMap.ext fun x =>
        e.apply_symm_apply _
      rw [ComplexCohomology.pullback, ← cohomologyRingTransport_eq_map,
        ComplexCohomology.pullback, ← cohomologyRingTransport_eq_map,
        cohomologyRingTransport_cohomologyRingTransport,
        cohomologyRingTransport_cohomologyRingTransport, h1]
    have hs' := congrArg (cohomologyRingTransport ℂ Φ) hs
    simpa only [map_sum, map_mul, map_pow, map_zero, hcomp] using hs'

/-- **Homeomorphic bundles have the same Chern classes**, also in different universes. -/
theorem isChernClasses_transport (e : B ≃ₜ B') (i : V ≃ₜ V')
    (hi : ∀ (a : ℂ) x, i (a • x) = a • i x) {p : C(V, B)} {p' : C(V', B')}
    (h : ∀ x, p' (i x) = e (p x)) {r : ℕ} {c : ℕ → ComplexCohomology B'} :
    IsChernClasses p' r c ↔
      IsChernClasses p r fun j => cohomologyRingTransport ℂ (e : C(B, B')) (c j) := by
  refine ⟨isChernClasses_transport_of e i hi h, fun hc => ?_⟩
  have h1 := isChernClasses_transport_of (p := p') e.symm i.symm
    (fun a x => i.symm_apply_eq.2 (by rw [hi, i.apply_symm_apply]))
    (fun x => (e.symm_apply_eq.2 (by rw [← h, i.apply_symm_apply])).symm) hc
  have h2 : (e : C(B, B')).comp (e.symm : C(B', B)) = ContinuousMap.id B' :=
    ContinuousMap.ext e.apply_symm_apply
  simpa only [cohomologyRingTransport_cohomologyRingTransport, h2, cohomologyRingTransport_eq_map,
    singularCohomologyRingMap_id, AlgHom.id_apply] using h1

end GromovWitten
