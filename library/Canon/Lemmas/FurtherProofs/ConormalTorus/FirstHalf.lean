/-
Isotopic knots of three-space have Legendrian isotopic conormal tori.
-/
import Canon.Lemmas.Checks.Knot.ConormalImage
import Canon.Lemmas.Geometry.Conifold.NormalFrame
import Canon.Lemmas.FurtherProofs.ConormalTorus.Parametrisation
import Canon.Skein.AmbientIsotopyB

/-!
# The conormal tori of isotopic knots

An ambient isotopy moves a knot through a smooth family of knots, and the images of a fixed vector
that is nowhere tangent to the first knot are nowhere tangent to the others. Their normal parts give
Legendrian parametrisations of the conormal tori that vary smoothly.

## Main results

* `FurtherProofs.ConormalTorus.legendrianIsotopic_of_family`: families of knots.
* `FurtherProofs.ConormalTorus.legendrianIsotopic_of_ambientIsotopic`: isotopic knots.
-/

open Set KnotContact
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.ConormalTorus

section Family

variable {K : ℝ → SpaceKnot} (hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 0 p.2)
include hK

/-- The velocities of a smooth family of knots are smooth in the time. -/
theorem contDiff_family_deriv : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (K p.1 0) p.2 :=
  (ContDiff.fderiv (f := fun (p : ℝ × ℝ) s => K p.1 0 s) (n := ∞) (m := ∞)
    (hK.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
    (by simp)).clm_apply contDiff_const

/-- The unit tangents of a smooth family of knots are smooth in the time. -/
theorem contDiff_family_unitTangent : ContDiff ℝ ∞ fun p : ℝ × ℝ => unitTangent (K p.1) p.2 :=
  (((contDiff_family_deriv hK).norm ℝ fun p => (K p.1).deriv_ne_zero 0 p.2).inv fun p =>
    norm_ne_zero_iff.2 ((K p.1).deriv_ne_zero 0 p.2)).smul (contDiff_family_deriv hK)

/-- A smooth family of knots with unit normal fields carries a Legendrian isotopy between the
conormal tori. -/
theorem legendrianIsotopic_of_unitNormal {N : ℝ → ℝ → Space}
    (hN : ContDiff ℝ ∞ fun p : ℝ × ℝ => N p.1 p.2)
    (hNp : ∀ t, Function.Periodic (N t) (2 * Real.pi))
    (h : ∀ t s, IsUnitPair (unitTangent (K t) s) (N t s)) :
    LegendrianIsotopic (unitConormal (K 0)) (unitConormal (K 1)) := by
  refine ⟨fun t => torusParametrisation (K t) (N t), ?_, fun t =>
    isLegendrianEmbedding_torusParametrisation
      (hN.comp (contDiff_const.prodMk contDiff_id)) (hNp t) (h t),
    range_torusParametrisation (hNp 0) (h 0), range_torusParametrisation (hNp 1) (h 1)⟩
  have hq : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ∞ (Prod.map (id : ℝ → ℝ) torusCover) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap isLocalDiffeomorph_torusCover
  refine hq.contMDiff_of_comp (Function.surjective_id.prodMap surjective_torusCover) ?_
  have e : (fun p : ℝ × (Circle × Circle) => torusParametrisation (K p.1) (N p.1) p.2) ∘
      Prod.map (id : ℝ → ℝ) torusCover =
      fun p : ℝ × (ℝ × ℝ) => torusPoint (K p.1) (N p.1) p.2.1 p.2.2 :=
    funext fun p => congrFun (torusParametrisation_comp (K := K p.1) (hNp p.1)) p.2
  rw [e]
  have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => p.2.2 := contDiff_snd.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => torusPoint (K p.1) (N p.1) p.2.1 p.2.2 :=
    (hK.comp h1).prodMk (((Real.contDiff_cos.comp h2).smul (hN.comp h1)).add
      ((Real.contDiff_sin.comp h2).smul (contDiff_cross.comp
        (((contDiff_family_unitTangent hK).comp h1).prodMk (hN.comp h1)))))
  exact h3.contMDiff.comp (contMDiff_fst.prodMk_space
    ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd)))

/-- A smooth family of knots with vector fields along them that are nowhere tangent carries a
Legendrian isotopy between the conormal tori. -/
theorem legendrianIsotopic_of_family {V : ℝ → ℝ → Space}
    (hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 p.2)
    (hp : ∀ t, Function.Periodic (V t) (2 * Real.pi))
    (hne : ∀ t s, ∀ r : ℝ, V t s ≠ r • deriv (K t 0) s) :
    LegendrianIsotopic (unitConormal (K 0)) (unitConormal (K 1)) := by
  have hT := contDiff_family_unitTangent hK
  let W : ℝ → ℝ → Space := fun t s => V t s - ⟪V t s, unitTangent (K t) s⟫ • unitTangent (K t) s
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 p.2 := hV.sub ((hV.inner ℝ hT).smul hT)
  have hW0 : ∀ t s, W t s ≠ 0 := fun t s h0 => hne t s (⟪V t s, unitTangent (K t) s⟫ *
    ‖deriv (K t 0) s‖⁻¹) (by rw [mul_smul]; exact sub_eq_zero.1 h0)
  refine legendrianIsotopic_of_unitNormal hK (N := fun t s => ‖W t s‖⁻¹ • W t s)
    (((hW.norm ℝ fun p => hW0 _ _).inv fun p => norm_ne_zero_iff.2 (hW0 _ _)).smul hW)
    (fun t s => ?_) fun t s => ?_
  · have hper : deriv (K t 0) (s + 2 * Real.pi) = deriv (K t 0) s := by
      rw [← deriv_comp_add_const, show (fun y => K t 0 (y + 2 * Real.pi)) = K t 0 from
        funext ((K t).periodic 0)]
    simp only [W, unitTangent, hper, hp t s]
  · have hTT : ‖unitTangent (K t) s‖ = 1 := by
      rw [unitTangent, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 ((K t).deriv_ne_zero 0 s))]
    refine ⟨hTT, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hW0 t s))]
    · rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hTT]
      ring

end Family

/-- **Isotopic knots of three-space have Legendrian isotopic conormal tori.** -/
theorem legendrianIsotopic_of_ambientIsotopic {K K' : SpaceKnot}
    (h : Skein.AmbientIsotopic 𝓘(ℝ, Space) K.carrier K'.carrier) :
    LegendrianIsotopic (unitConormal K) (unitConormal K') := by
  obtain ⟨Φ, hΦt, hΦ0, -, hΦ1⟩ := h
  let f : ℝ → Space → Space := fun t x => (Φ (t, x)).2
  let g : ℝ → Space → Space := fun t x => (Φ.symm (t, x)).2
  have hcd : ∀ {u : ℝ × Space → ℝ × Space},
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space)) ∞ u →
      ContDiff ℝ ∞ fun p : ℝ × Space => (u p).2 := fun {u} hu => by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space)) 𝓘(ℝ, Space) ∞ fun p : ℝ × Space => (u p).2 :=
      contMDiff_snd.comp hu
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiff
  have hf : ContDiff ℝ ∞ fun p : ℝ × Space => f p.1 p.2 := hcd Φ.contMDiff
  have hg : ContDiff ℝ ∞ fun p : ℝ × Space => g p.1 p.2 := hcd Φ.symm.contMDiff
  have hgf : ∀ t x, g t (f t x) = x := fun t x => by
    show (Φ.symm (t, f t x)).2 = x
    rw [show ((t, f t x) : ℝ × Space) = Φ (t, x) from Prod.ext (hΦt (t, x)).symm rfl,
      Φ.symm_apply_apply]
  have hft : ∀ t, ContDiff ℝ ∞ (f t) := fun t => hf.comp (contDiff_const.prodMk contDiff_id)
  have hgt : ∀ t, ContDiff ℝ ∞ (g t) := fun t => hg.comp (contDiff_const.prodMk contDiff_id)
  have hinj : ∀ t x, Function.Injective (fderiv ℝ (f t) x) := fun t x => by
    have hc := fderiv_comp x ((hgt t).differentiable (by simp) (f t x))
      ((hft t).differentiable (by simp) x)
    rw [show g t ∘ f t = id from funext (hgf t), fderiv_id] at hc
    exact Function.LeftInverse.injective (g := fderiv ℝ (g t) (f t x)) fun v =>
      (DFunLike.congr_fun hc v).symm
  let L : ℝ → SpaceKnot := fun t => K.map (f t) (hft t).contMDiff
    (Function.LeftInverse.injective (hgf t)) fun x => by
      rw [mfderiv_eq_fderiv]
      exact hinj t x
  obtain ⟨v, hv⟩ := ConifoldTransition.exists_forall_ne_smul
    (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2
  have key := legendrianIsotopic_of_family (K := L)
    (hf.comp (contDiff_fst.prodMk ((K.contDiff 0).comp contDiff_snd)))
    (V := fun t s => fderiv ℝ (f t) (K 0 s) v)
    ((ContDiff.fderiv (f := fun (p : ℝ × ℝ) x => f p.1 x) (n := ∞) (m := ∞)
      (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      ((K.contDiff 0).comp contDiff_snd) (by simp)).clm_apply contDiff_const)
    (fun t s => by simp only [K.periodic 0 s]) fun t s r hr => hv r s ?_
  · rwa [Checks.ConormalImage.unitConormal_eq (L 0) K ((Knot.Link.carrier_map ..).trans
        ((image_congr fun x _ => congrArg Prod.snd (hΦ0 x)).trans (image_id' _))),
      Checks.ConormalImage.unitConormal_eq (L 1) K' ((Knot.Link.carrier_map ..).trans hΦ1)] at key
  · refine hinj t (K 0 s) ?_
    have hd : deriv (L t 0) s = fderiv ℝ (f t) (K 0 s) (deriv (K 0) s) :=
      (((hft t).differentiable (by simp) (K 0 s)).hasFDerivAt.comp_hasDerivAt s
        ((K.contDiff 0).differentiable (by simp) s).hasDerivAt).deriv
    rw [map_smul, ← hd]
    exact hr.symm

end FurtherProofs.ConormalTorus
