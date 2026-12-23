/-
The curve bundle of the regular differentials.
-/
import Canon.Lemmas.GromovWitten.Hodge.Frame

/-!
# The Hodge bundle as a curve bundle

The regular differentials of the stable curves, with the isomorphisms given by isomorphisms of
curves and the coefficients at test points as frames, form a curve bundle of rank `g`.

## Main definitions

* `GromovWitten.hodgeBundle`: the bundle.

## Main results

* `GromovWitten.tendsto_hodgeFrame`: the coordinates of converging differentials converge.
* `GromovWitten.tendsto_hodgeFrame_regularMap`: converging isomorphisms have converging matrices.
-/

open Filter Set Topology Metric StableMappingClass.Moduli Module
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

open RiemannSurface

variable {g n : ℕ} {C C' : StableNodalCurve g n} {F : CoverDiscs C} {F' : CoverDiscs C'}
  {hN : ∃ f P r, F.Normalises f P r} {hN' : ∃ f P r, F'.Normalises f P r}
  {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
  {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
  {a' : Fin F'.paramDim → ℂ} {p' : ℕ → Fin F'.paramDim → ℂ}
  {h' : ∀ k, (F'.curveFamily hN' a').carrier → (F'.curveFamily hN' (p' k)).carrier}

/-- The coordinates of converging differentials converge. -/
theorem tendsto_hodgeFrame (H : IsModelLimit F hN a p h) (ha : a ∈ frameDomain F hN)
    {θ : ∀ k, regularOneForms (F.curveFamily hN (p k)).node}
    {θ₀ : regularOneForms (F.curveFamily hN a).node}
    (hθ : TendsToForm atTop h (range (specialPoint (F.curveFamily hN a)))
      (fun k => (θ k : atlas ℂ (F.curveFamily hN (p k)).carrier → ℂ → ℂ)) θ₀) :
    Tendsto (fun k => hodgeFrame F hN (p k) (θ k)) atTop (𝓝 (hodgeFrame F hN a θ₀)) := by
  obtain ⟨P, hchart, hcoord⟩ := H.exists_poleCoordinates
  refine tendsto_pi_nhds.2 fun i => ?_
  have h1 := hθ _ (P.notMem_special i) _ _ _ (P.mem_source i) (P.isLimit i)
    (fun k => familyPoint F hN (p k) (framePoint F hN i)) (H.isPoleFamily i)
  rw [hchart, hcoord] at h1
  rw [hodgeFrame_apply ha]
  refine h1.congr' ?_
  filter_upwards [H.tendsto.eventually (isOpen_frameDomain.mem_nhds ha)] with k hk
  exact (congrFun (hodgeFrame_apply hk (θ k)) i).symm

/-- **Converging isomorphisms have converging matrices** in the frames. -/
theorem tendsto_hodgeFrame_regularMap (H : IsModelLimit F hN a p h)
    (H' : IsModelLimit F' hN' a' p' h') (ha : a ∈ frameDomain F hN) (ha' : a' ∈ frameDomain F' hN')
    {e : ∀ k, Biholomorph (F.curveFamily hN (p k)).carrier (F'.curveFamily hN' (p' k)).carrier}
    (he : ∀ k, IsNodalIso _ _ (e k)) {γ : Biholomorph
      (F.curveFamily hN a).carrier (F'.curveFamily hN' a').carrier} (hγ : IsNodalIso _ _ γ)
    (hl : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) {y : ℕ → Fin g → ℂ}
    {y₀ : Fin g → ℂ} (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun k => hodgeFrame F' hN' (p' k) (regularMap (e k) (he k)
      ((hodgeFrame F hN (p k)).symm (y k)))) atTop
        (𝓝 (hodgeFrame F' hN' a' (regularMap γ hγ ((hodgeFrame F hN a).symm y₀)))) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, hφ, hsymm⟩ := (H.comp hnψ).isNearLimit.exists_subseq_symm (H'.comp hnψ).isNearLimit
    (fun k => he _) hγ (hl.comp_strictMono hnψ)
  have hm : StrictMono fun k => ns (ψ (φ k)) := hnψ.comp hφ
  exact ⟨ψ ∘ φ, tendsto_hodgeFrame (H'.comp hm) ha' <|
    (H'.comp hm).isNearLimit.tendsToForm_regularMap (fun k => he _) hγ (hl.comp_strictMono hm) hsymm
      (tendsToForm_hodgeFrame (H.comp hm) ha (hy.comp hm.tendsto_atTop))⟩

variable (g n) in
/-- **The Hodge bundle** as a curve bundle: the regular differentials of the stable curves. -/
def hodgeBundle : CurveBundle g n fun _ : Fin g => 1 where
  fibre C := regularOneForms C.node
  dilate _ t := t • LinearMap.id
  map e he := regularMap e he
  map_trans _ _ he he' v := regularMap_trans he he' v
  map_dilate _ _ _ _ := by simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  domain F hN := frameDomain F hN
  isOpen_domain _ _ := isOpen_frameDomain
  zero_mem_domain _ _ := zero_mem_frameDomain
  frame F hN a := hodgeFrame F hN a
  frame_dilate F hN a t v i := by
    rw [pow_one, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    rfl
  tendsto_frame F hN F' hN' a ha a' ha' p p' h h' H H' e he γ hγ hl y :=
    tendsto_hodgeFrame_regularMap H H' ha ha' he hγ hl tendsto_const_nhds

end GromovWitten
