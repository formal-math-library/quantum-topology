/-
The inverses of motions of the half plane depend smoothly on the parameters.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies.EndField
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Families of inverses of motions

The motions along smooth fields depend smoothly on their parameters and on the point, and so do
their inverses, by the theorem on inverse functions.

## Main results

* `KnotContact.Gluing.Motion.IsMotion.contDiffOn_inverse`: the inverses of motions.
* `KnotContact.Gluing.contDiff_discMotion`: the motions of a disc.
-/

open Set Filter Topology
open scoped ContDiff

namespace KnotContact.Gluing

/-- Points that a small motion carries to the open half plane are in it. -/
theorem Motion.IsMotion.im_pos {U : Type*} {m : Motion U} {X : Finset ℝ} (h : m.IsMotion X)
    {q : U → ℝ} (hq : m.IsSmall q) {z : ℂ} (hz : z ∈ upperHalf) (h0 : 0 < (m.map q z).im) :
    0 < z.im := by
  refine LE.le.lt_of_ne' hz fun h1 => h0.ne' ?_
  have h2 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl h1.symm
  rw [← h2, h.im_eq_zero q hq]

/-- **The inverses of motions** depend smoothly on the parameters. -/
theorem Motion.IsMotion.contDiffOn_inverse {U : Type*} [Fintype U] {m : Motion U} {X : Finset ℝ}
    (h : m.IsMotion X) (hs : ContDiff ℝ ∞ fun a : (U → ℝ) × ℂ => m.map a.1 a.2) {O : Set (U → ℝ)}
    (hO : IsOpen O) (hOs : ∀ q ∈ O, m.IsSmall q) {ψ : (U → ℝ) → ℂ → ℂ}
    (hψ : ∀ q ∈ O, MapsTo (ψ q) upperHalf upperHalf ∧ ∀ z ∈ upperHalf, m.map q (ψ q z) = z) :
    ContDiffOn ℝ ∞ (fun a : (U → ℝ) × ℂ => ψ a.1 a.2) (O ×ˢ {z | 0 < z.im}) := by
  rintro ⟨q₀, w₀⟩ ⟨hq₀ : q₀ ∈ O, hw₀ : 0 < w₀.im⟩
  obtain ⟨hψ₁, hψ₂⟩ := hψ q₀ hq₀
  have hz₀ : 0 < (ψ q₀ w₀).im :=
    h.im_pos (hOs q₀ hq₀) (hψ₁ hw₀.le) (by rwa [hψ₂ w₀ hw₀.le])
  set z₀ := ψ q₀ w₀
  have hn : upperHalf ∈ 𝓝 z₀ := mem_of_superset
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀) fun z (hz : 0 < z.im) => hz.le
  set Φ : (U → ℝ) × ℂ → (U → ℝ) × ℂ := fun a => (a.1, m.map a.1 a.2) with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk hs
  have hd : HasFDerivAt (fun a : (U → ℝ) × ℂ => m.map a.1 a.2) _ (q₀, z₀) :=
    (hs.differentiable (by simp) (q₀, z₀)).hasFDerivAt
  set A := fderiv ℝ (fun a : (U → ℝ) × ℂ => m.map a.1 a.2) (q₀, z₀)
  have hA : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ (U → ℝ) ℂ).prod A) (q₀, z₀) :=
    hasFDerivAt_fst.prodMk hd
  have hz (ζ : ℂ) : A (0, ζ) = fderivWithin ℝ (m.map q₀) upperHalf z₀ ζ := by
    rw [fderivWithin_of_mem_nhds hn]
    have h1 : HasFDerivAt (m.map q₀) (A.comp (.inr ℝ (U → ℝ) ℂ)) z₀ :=
      hd.comp z₀ (hasFDerivAt_prodMk_right q₀ z₀)
    rw [h1.fderiv]
    rfl
  have hi : Function.Injective ((ContinuousLinearMap.fst ℝ (U → ℝ) ℂ).prod A) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨p, ζ⟩ := a
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ha
    obtain rfl : p = 0 := h1
    replace h2 : A (0, ζ) = 0 := h2
    rw [hz] at h2
    rw [(injective_iff_map_eq_zero _).1 (h.injective_fderivWithin q₀ (hOs q₀ hq₀) z₀
      (mem_of_mem_nhds hn)) ζ h2]
    rfl
  set E := (LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv
  have hE : HasFDerivAt Φ (E : (U → ℝ) × ℂ →L[ℝ] (U → ℝ) × ℂ) (q₀, z₀) := hA
  have hc := hΦs.contDiffAt (x := (q₀, z₀))
  set P := hc.toOpenPartialHomeomorph Φ hE (by simp)
  have h0 : Φ (q₀, z₀) = (q₀, w₀) := Prod.ext rfl (hψ₂ w₀ hw₀.le)
  have hP : (q₀, w₀) ∈ P.target := h0 ▸ hc.image_mem_toOpenPartialHomeomorph_target hE (by simp)
  have hP' : P.symm (q₀, w₀) = (q₀, z₀) := h0 ▸ hc.localInverse_apply_image hE (by simp)
  have hg : ContDiffAt ℝ ∞ P.symm (q₀, w₀) := h0 ▸ hc.to_localInverse hE (by simp)
  have hz' : 0 < (P.symm (q₀, w₀)).2.im := by rwa [hP']
  refine (hg.snd.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hcont : ContinuousAt (fun a => (P.symm a).2.im) (q₀, w₀) :=
    Complex.continuous_im.continuousAt.comp hg.continuousAt.snd
  filter_upwards [P.open_target.mem_nhds hP, (hO.preimage continuous_fst).mem_nhds hq₀,
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)).mem_nhds hw₀,
    hcont.eventually (lt_mem_nhds hz')] with a haP haO haw haz
  have h1 : Φ (P.symm a) = a := P.right_inv haP
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
  replace h2 : (P.symm a).1 = a.1 := h2
  replace h3 : m.map (P.symm a).1 (P.symm a).2 = a.2 := h3
  rw [h2] at h3
  refine (h.bijOn _ (hOs _ haO)).injOn ((hψ _ haO).1 (le_of_lt haw)) (le_of_lt haz) ?_
  rw [h3, (hψ _ haO).2 _ (le_of_lt haw)]

/-- Motions along smooth fields depend smoothly on the parameters and on the point. -/
theorem contDiff_ofFields {U : Type*} [Fintype U] {X : U → ℂ → ℂ} {χ : ℂ → ℝ}
    (hX : ∀ j, ContDiff ℝ ∞ (X j)) :
    ContDiff ℝ ∞ fun a : (U → ℝ) × ℂ => (Motion.ofFields X χ).map a.1 a.2 :=
  contDiff_snd.add (ContDiff.sum fun j _ =>
    ((contDiff_apply ℝ ℝ j).comp contDiff_fst).smul ((hX j).comp contDiff_snd))

/-- The motions of a disc depend smoothly on the parameters and on the point. -/
theorem contDiff_discMotion {k : ℕ} {x : Fin k → ℝ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    ContDiff ℝ ∞ fun a : (Fin k × Fin 2 ⊕ Unit → ℝ) × ℂ => (discMotion x ρ R).map a.1 a.2 :=
  contDiff_ofFields fun j => by
    cases j with
    | inl j => exact contDiff_endField hρ j
    | inr j => exact (contDiff_const.sub (contDiff_bump hR)).smul contDiff_id

end KnotContact.Gluing
