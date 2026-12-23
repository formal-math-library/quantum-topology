/-
Limits of curves of the model families and of their isomorphisms.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Basic
import Canon.Lemmas.GromovWitten.CurveBundle.MarkTranslation

/-!
# Limits in the model families

Curves of a model family at converging parameters tend to the curve at the limit, and isomorphisms
between converging curves tend to an isomorphism of the limits along a subsequence.

## Main results

* `GromovWitten.exists_isModelLimit`, `GromovWitten.IsModelLimit.comp`.
* `GromovWitten.IsModelLimit.exists_subseq`: limits of isomorphisms.
* `GromovWitten.TendsToIsoBy.trans`, `GromovWitten.TendsToIsoBy.comp_strictMono`.
-/

open Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C C' : StableNodalCurve g n} {F : CoverDiscs C} {F' : CoverDiscs C'}
  {hN : ∃ f P r, F.Normalises f P r} {hN' : ∃ f P r, F'.Normalises f P r}

/-- **Curves at converging parameters converge.** -/
theorem exists_isModelLimit (hN : ∃ f P r, F.Normalises f P r) {a : Fin F.paramDim → ℂ}
    (ha : ‖F.paramEquiv a‖ < 1 / 8) {p : ℕ → Fin F.paramDim → ℂ} (hp : Tendsto p atTop (𝓝 a)) :
    ∃ h, IsModelLimit F hN a p h := by
  have hopen : IsOpen {a : Fin F.paramDim → ℂ | ‖F.paramEquiv a‖ < 1 / 8} :=
    isOpen_lt F.paramEquiv.continuous.norm continuous_const
  have hw : Tendsto (fun k => F.familyParam (p k)) atTop (𝓝 (F.familyParam a)) := by
    rw [F.familyParam_eq ha]
    refine ((F.paramEquiv.continuous.tendsto a).comp hp).congr' ?_
    filter_upwards [hp.eventually (hopen.mem_nhds ha)] with k hk
    exact (F.familyParam_eq hk).symm
  have hmodel : ∀ v, F.IsModelCurve (F.familyParam v) (F.norm_familyParam_lt v)
      (F.curveFamily hN v) (Homeomorph.refl _) (F.keptEquiv (F.familyParam v)) := fun v =>
    CoverDiscs.isModelCurve_curve hN (F.norm_familyParam_lt v)
  obtain ⟨h, hh, hfix⟩ := (hmodel a).exists_seq_maps_translate (fun k => hmodel (p k)) hw
  exact ⟨h, hp, ⟨_, (hmodel a).isCoordinateSystem_modelCoord, hh⟩, hfix.mono fun _ hk => hk.1,
    hfix.mono fun _ hk => hk.2⟩

/-- A subsequence of converging curves converges. -/
theorem IsModelLimit.comp {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
    {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
    (H : IsModelLimit F hN a p h) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsModelLimit F hN a (fun k => p (φ k)) fun k => h (φ k) :=
  ⟨H.tendsto.comp hφ.tendsto_atTop, H.isNearlyWithinBy.imp fun _ hz => ⟨hz.1, fun r hr ε hε =>
    hφ.tendsto_atTop.eventually (hz.2 r hr ε hε)⟩, hφ.tendsto_atTop.eventually H.apply_corePoint,
    hφ.tendsto_atTop.eventually H.apply_mark⟩

variable {C₀ C₁ C₂ : StableNodalCurve g n} {D₀ D₁ D₂ : ℕ → StableNodalCurve g n}
  {h₀ : ∀ k, C₀.carrier → (D₀ k).carrier} {h₁ : ∀ k, C₁.carrier → (D₁ k).carrier}
  {h₂ : ∀ k, C₂.carrier → (D₂ k).carrier}

/-- A subsequence has the same limit. -/
theorem TendsToIsoBy.comp_strictMono {e : ∀ k, (D₀ k).carrier → (D₁ k).carrier}
    {γ : C₀.carrier → C₁.carrier} (H : TendsToIsoBy h₀ h₁ e γ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendsToIsoBy (fun k => h₀ (φ k)) (fun k => h₁ (φ k)) (fun k => e (φ k)) γ := fun x hx V hV =>
  (H x hx V hV).imp fun _ ⟨hN, hev⟩ => ⟨hN, hφ.tendsto_atTop.eventually hev⟩

/-- **Limits of isomorphisms compose.** -/
theorem TendsToIsoBy.trans {e : ∀ k, (D₀ k).carrier → (D₁ k).carrier}
    {e' : ∀ k, (D₁ k).carrier → (D₂ k).carrier}
    {γ : RiemannSurface.Biholomorph C₀.carrier C₁.carrier} (hγ : IsNodalIso C₀ C₁ γ)
    {γ' : C₁.carrier → C₂.carrier} (H : TendsToIsoBy h₀ h₁ e γ.toEquiv)
    (H' : TendsToIsoBy h₁ h₂ e' γ') :
    TendsToIsoBy h₀ h₂ (fun k x => e' k (e k x)) (fun x => γ' (γ.toEquiv x)) := by
  intro x hx V hV
  have hγx : γ.toEquiv x ∉ C₁.branchSet ∪ range C₁.mark := by
    rw [← hγ.image_special, γ.toEquiv.injective.mem_set_image]
    exact hx
  obtain ⟨N', hN', hev'⟩ := H' _ hγx V hV
  obtain ⟨N, hN, hev⟩ := H x hx N' hN'
  refine ⟨N, hN, ?_⟩
  filter_upwards [hev, hev'] with k hk hk' y hy
  obtain ⟨y', hy', hyy⟩ := hk hy
  have hy₁ : e k (h₀ k y) = h₁ k y' := hyy.symm
  change e' k (e k (h₀ k y)) ∈ _
  rw [hy₁]
  exact hk' hy'

/-- **Isomorphisms between converging curves tend to an isomorphism** along a subsequence. -/
theorem IsModelLimit.exists_subseq {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
    {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
    (H : IsModelLimit F hN a p h) {a' : Fin F'.paramDim → ℂ} {p' : ℕ → Fin F'.paramDim → ℂ}
    {h' : ∀ k, (F'.curveFamily hN' a').carrier → (F'.curveFamily hN' (p' k)).carrier}
    (H' : IsModelLimit F' hN' a' p' h') (e : ∀ k, RiemannSurface.Biholomorph
      (F.curveFamily hN (p k)).carrier (F'.curveFamily hN' (p' k)).carrier)
    (he : ∀ k, IsNodalIso _ _ (e k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ, IsNodalIso _ _ γ ∧
      TendsToIsoBy (fun k => h (φ k)) (fun k => h' (φ k)) (fun k => ⇑(e (φ k)).toEquiv)
        ⇑γ.toEquiv := by
  obtain ⟨z, hz, hn⟩ := H.isNearlyWithinBy
  obtain ⟨z', hz', hn'⟩ := H'.isNearlyWithinBy
  exact exists_subseq_tendsto_nodalIso hz hz' hn hn' e he

end GromovWitten
