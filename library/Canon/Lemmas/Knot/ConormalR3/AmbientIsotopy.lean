/-
Ambient isotopic knots of three-space have Legendrian isotopic conormal tori.
-/
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Checks.Knot.ConormalImage
import Canon.Lemmas.Knot.PlaneFraming
import Canon.Lemmas.KnotContact.LegendrianTorus.ConormalFamily
import Canon.Skein.AmbientIsotopyB

/-!
# Conormal tori under ambient isotopy

An isotopy of three-space moves a knot together with a field that is nowhere tangent to it, and the
part of the field that is normal to the moved knots gives coordinates on their conormal tori.

## Main results

* `KnotContact.legendrianIsotopic_of_transverse`: families of knots with a field that is nowhere
  tangent.
* `KnotContact.legendrianIsotopic_unitConormal`: ambient isotopic knots.
* `KnotContact.exists_isLegendrianEmbedding_range_eq`: the conormal torus of a knot is a Legendrian
  torus.
-/

open Manifold Set Real
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The conormal tori of a smooth family of knots with a field that is nowhere tangent to them are
Legendrian isotopic. -/
theorem legendrianIsotopic_of_transverse {K : ℝ → SpaceKnot} {n : ℝ → ℝ → Space}
    (hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 0 p.2)
    (hn : ContDiff ℝ ∞ fun p : ℝ × ℝ => n p.1 p.2)
    (hp : ∀ t, Function.Periodic (n t) (2 * π))
    (h : ∀ t s, ∀ c : ℝ, n t s ≠ c • deriv (K t 0) s) :
    LegendrianIsotopic (unitConormal (K 0)) (unitConormal (K 1)) := by
  have hT : ∀ t s, ‖unitTangent (K t) s‖ = 1 := fun t s => by
    rw [unitTangent, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 ((K t).deriv_ne_zero 0 s))]
  have hc : ∀ t s, cross (unitTangent (K t) s) (n t s) ≠ 0 := fun t s => by
    rw [cross, ← Knot.cross_eq_crossProduct]
    refine Knot.cross_ne_zero (fun h0 => by simpa [h0] using hT t s) fun c => ?_
    rw [unitTangent, smul_smul]
    exact h t s _
  have hs := contDiff_cross_comp (contDiff_unitTangent_family hK) hn
  refine legendrianIsotopic_of_family
    (N := fun t s => ‖cross (unitTangent (K t) s) (n t s)‖⁻¹ • cross (unitTangent (K t) s) (n t s))
    hK (((hs.norm ℝ fun p => hc _ _).inv fun p => norm_ne_zero_iff.2 (hc _ _)).smul hs)
    (fun t s => ?_) fun t s => ⟨hT t s, ?_, ?_⟩
  · simp only [periodic_unitTangent (K t) s, hp t s]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hc t s))]
  · rw [real_inner_smul_left, real_inner_comm, (inner_self_cross _ _).1, mul_zero]

/-- **Ambient isotopic knots of three-space have Legendrian isotopic conormal tori.** -/
theorem legendrianIsotopic_unitConormal {K K' : SpaceKnot}
    (h : Skein.AmbientIsotopic 𝓘(ℝ, Space) K.carrier K'.carrier) :
    LegendrianIsotopic (unitConormal K) (unitConormal K') := by
  obtain ⟨Φ, hfst, h0, -, himg⟩ := h
  have hs : ∀ f : ℝ × Space → ℝ × Space, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space)) ∞ f → ContDiff ℝ ∞ f := fun f hf => by
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hf
  have hΦ := hs _ Φ.contMDiff
  have hΨ := hs _ Φ.symm.contMDiff
  have hslice : ∀ F : ℝ × Space → ℝ × Space, ContDiff ℝ ∞ F → ∀ t,
      ContDiff ℝ ∞ fun q => (F (t, q)).2 := fun F hF t =>
    contDiff_snd.comp (hF.comp (contDiff_const.prodMk contDiff_id))
  have hinv : ∀ t, Function.LeftInverse (fun q => (Φ.symm (t, q)).2) fun q => (Φ (t, q)).2 :=
    fun t q => by
      dsimp only
      rw [show (t, (Φ (t, q)).2) = Φ (t, q) from Prod.ext (hfst (t, q)).symm rfl,
        Φ.symm_apply_apply]
  have hd : ∀ t q, Function.Injective (fderiv ℝ (fun q => (Φ (t, q)).2) q) := fun t q => by
    have h1 := (((hslice _ hΨ t).differentiable (by simp) _).hasFDerivAt.comp q
      ((hslice _ hΦ t).differentiable (by simp) q).hasFDerivAt).unique
        ((hasFDerivAt_id q).congr_of_eventuallyEq (Filter.Eventually.of_forall (hinv t)))
    exact Function.LeftInverse.injective (DFunLike.congr_fun h1)
  let L : ℝ → SpaceKnot := fun t => K.map (fun q => (Φ (t, q)).2) (hslice _ hΦ t).contMDiff
    (hinv t).injective fun q => by
      rw [mfderiv_eq_fderiv]
      exact hd t q
  obtain ⟨v, hv⟩ := NormalFrame.exists_forall_ne_smul_deriv (K.contDiff 0)
  have hL : ∀ t s, deriv (L t 0) s = fderiv ℝ (fun q => (Φ (t, q)).2) (K 0 s) (deriv (K 0) s) :=
    fun t s => (((hslice _ hΦ t).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((K.contDiff 0).differentiable (by simp) s).hasDerivAt).deriv
  have hΦK : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, K 0 p.2) :=
    contDiff_fst.prodMk ((K.contDiff 0).comp contDiff_snd)
  have hn : ∀ t s, fderiv ℝ (fun q => (Φ (t, q)).2) (K 0 s) v =
      (fderiv ℝ Φ (t, K 0 s) (0, v)).2 := fun t s => by
    have h1 := hasFDerivAt_snd.comp (K 0 s) ((hΦ.differentiable (by simp) _).hasFDerivAt.comp
      (K 0 s) (hasFDerivAt_prodMk_right t (K 0 s)))
    exact DFunLike.congr_fun h1.fderiv v
  have key := legendrianIsotopic_of_transverse (K := L)
    (n := fun t s => fderiv ℝ (fun q => (Φ (t, q)).2) (K 0 s) v)
    (contDiff_snd.comp (hΦ.comp hΦK)) ?_ (fun t s => by simp only [K.periodic 0 s])
    fun t s c hc => hv c s (hd t _ (by rw [hc, hL, map_smul]))
  · rwa [show L 0 = K from Knot.Link.ext fun i s => congrArg Prod.snd (h0 _),
      Checks.ConormalImage.unitConormal_eq (L 1) K' ((K.carrier_map _ _ _ _).trans himg)] at key
  · simp only [hn]
    exact contDiff_snd.comp (((hΦ.fderiv_right (by simp)).comp hΦK).clm_apply contDiff_const)

/-- **The unit conormals of a knot of three-space are a Legendrian torus.** -/
theorem exists_isLegendrianEmbedding_range_eq (K : SpaceKnot) :
    ∃ φ, IsLegendrianEmbedding φ ∧ range φ = unitConormal K :=
  let ⟨Φ, _, hΦ, h0, _⟩ := legendrianIsotopic_unitConormal (.refl K.carrier)
  ⟨Φ 0, hΦ 0, h0⟩

end KnotContact
