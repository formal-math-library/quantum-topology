/-
Comparison of two families of hyperbolic structures that deform a cusp.
-/
import Canon.Lemmas.Hyperbolic.CuspDeformationPath
import Canon.Published3.Hyperbolic.CuspDeformation

/-!
# The deformations of a cusp

Let `X` be the quotient of hyperbolic 3-space `H³` by a group of translations
`(z, t) ↦ (z + c, t)`, with its complete hyperbolic structure `S`. Two families of hyperbolic
structures on `X` with a complex parameter `w` are compared:

* `Hyperbolic.DevelopingPair.cuspDeformation`, with the developing map that sends `(z, t)` to
  the point with `w Z + 1 = exp (w z) / r` and `T = |exp (w z)| t / r`, for `r = √(1 + |w|² t²)`;
* `Published3.Hyperbolic.cuspDeformation`, with the developing map that sends `(z, t)` to the
  point with `w Z + 1 = exp (w z)` and `T = |exp (w z)| t`.

The two have the same holonomy, and the first developing map is the second one after the
self-homeomorphism `(z, t) ↦ (z - log r / w, t)` of `H³`, which commutes with the translations.
This homeomorphism is joined to the identity by homeomorphisms of the same kind. Hence the first
hyperbolic structure on `X` is the second one pulled back by a homeomorphism of `X` isotopic to
the identity. The developing pairs are equal for `w = 0` only.

## Main statements

* `exists_isotopy_cuspDeformation`: the isotopy of `X` that carries the first structure to the
  second one.
* `cuspDeformation_eq_iff`: the two developing pairs are equal exactly for `w = 0`.
-/

open Topology Complex

noncomputable section

namespace Published3.Links.CuspDeformation

open _root_.Hyperbolic

/-! ### The homeomorphisms of the upper half-space -/

/-- The distance along the translations by which the homeomorphism with time `s` moves the points
of height `t`. -/
private def slideBy (w : ℂ) (s t : ℝ) : ℂ :=
  ((s * Real.log √(1 + ‖w‖ ^ 2 * t ^ 2) : ℝ) : ℂ) / w

private theorem continuous_slideBy (w : ℂ) : Continuous fun q : ℝ × ℝ => slideBy w q.1 q.2 := by
  have h : Continuous fun q : ℝ × ℝ => Real.log √(1 + ‖w‖ ^ 2 * q.2 ^ 2) :=
    Real.continuousOn_log.comp_continuous (by fun_prop) fun q =>
      (Real.sqrt_pos.2 (by positivity)).ne'
  exact (Complex.continuous_ofReal.comp (continuous_fst.mul h)).div_const w

/-- The horizontal shear `(z, t) ↦ (z - s log √(1 + |w|² t²) / w, t)` of the upper half-space. -/
private def slide (w : ℂ) (s : ℝ) (p : UpperHalfSpace) : UpperHalfSpace :=
  .mk (p.z - slideBy w s p.t) p.t p.t_pos

private theorem continuous_slide (w : ℂ) :
    Continuous fun q : ℝ × UpperHalfSpace => slide w q.1 q.2 := by
  have hz : Continuous fun q : ℝ × UpperHalfSpace => q.2.z :=
    (continuous_fst.comp UpperHalfSpace.continuous_coords).comp continuous_snd
  have ht : Continuous fun q : ℝ × UpperHalfSpace => q.2.t :=
    (continuous_snd.comp UpperHalfSpace.continuous_coords).comp continuous_snd
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  exact (hz.sub ((continuous_slideBy w).comp (continuous_fst.prodMk ht))).prodMk ht

private theorem slide_slide (w : ℂ) (s s' : ℝ) (p : UpperHalfSpace) :
    slide w s (slide w s' p) = slide w (s + s') p :=
  UpperHalfSpace.ext (by
    simp only [slide, slideBy, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t]
    push_cast
    ring) rfl

private theorem slide_zero (w : ℂ) (p : UpperHalfSpace) : slide w 0 p = p :=
  UpperHalfSpace.ext (by simp [slide, slideBy]) rfl

/-- The horizontal shears are homeomorphisms of the upper half-space. -/
private def slideHomeomorph (w : ℂ) (s : ℝ) : UpperHalfSpace ≃ₜ UpperHalfSpace where
  toFun := slide w s
  invFun := slide w (-s)
  left_inv p := by rw [slide_slide, neg_add_cancel, slide_zero]
  right_inv p := by rw [slide_slide, add_neg_cancel, slide_zero]
  continuous_toFun := (continuous_slide w).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_slide w).comp (continuous_const.prodMk continuous_id)

/-- The first developing map is the second one after a horizontal shear. -/
private theorem cuspDev_eq (w : ℂ) (p : UpperHalfSpace) :
    _root_.Hyperbolic.cuspDev w p = Published3.Hyperbolic.cuspDev w (slide w 1 p) := by
  rcases eq_or_ne w 0 with rfl | hw
  · have h : slide 0 1 p = p := UpperHalfSpace.ext (by simp [slide, slideBy]) rfl
    rw [_root_.Hyperbolic.cuspDev_zero, h]
    exact UpperHalfSpace.ext (by simp [Published3.Hyperbolic.cuspDev,
      Published3.Hyperbolic.expPrimitive]) (by simp [Published3.Hyperbolic.cuspDev])
  · have hr : 0 < √(1 + ‖w‖ ^ 2 * p.t ^ 2) := Real.sqrt_pos.2 (by positivity)
    have he : exp (w * (slide w 1 p).z) =
        exp (w * p.z) / (√(1 + ‖w‖ ^ 2 * p.t ^ 2) : ℝ) := by
      rw [slide, UpperHalfSpace.mk_z, slideBy, one_mul, mul_sub, mul_div_cancel₀ _ hw, exp_sub,
        ← ofReal_exp, Real.exp_log hr]
    refine UpperHalfSpace.ext ?_ ?_
    · show _ = Published3.Hyperbolic.expPrimitive w (slide w 1 p).z
      rw [Published3.Hyperbolic.expPrimitive, if_neg hw, eq_div_iff hw, he,
        ← _root_.Hyperbolic.mul_cuspDev_z_add_one]
      ring
    · show _ = ‖exp (w * (slide w 1 p).z)‖ * p.t
      rw [he, _root_.Hyperbolic.cuspDev_t, norm_div, norm_real, Real.norm_of_nonneg hr.le]
      ring

/-! ### The homeomorphisms of the quotient -/

variable {X : Type*} [TopologicalSpace X]

/-- Homeomorphisms of hyperbolic 3-space that depend continuously on a parameter and commute with
the group of a complete structure induce homeomorphisms of the quotient that depend continuously
on the parameter. -/
private theorem exists_homeomorph_proj {ι : Type*} [TopologicalSpace ι] (S : CompleteStructure X)
    (Φ : ι → UpperHalfSpace ≃ₜ UpperHalfSpace)
    (hΦ : Continuous fun q : ι × UpperHalfSpace => Φ q.1 q.2)
    (hΓ : ∀ s, ∀ γ ∈ S.Γ, ∀ p, Φ s (γ p) = γ (Φ s p)) :
    ∃ f : ι → X ≃ₜ X, Continuous (fun q : ι × X => f q.1 q.2) ∧
      ∀ s p, f s (S.proj p) = S.proj (Φ s p) := by
  have hπ := S.proj_isQuotientCoveringMap
  have hq : IsOpenQuotientMap S.proj :=
    ⟨hπ.surjective, hπ.continuous, hπ.isCoveringMap.isLocalHomeomorph.isOpenMap⟩
  have hsymm : ∀ s, ∀ γ ∈ S.Γ, ∀ p, (Φ s).symm (γ p) = γ ((Φ s).symm p) := fun s γ hγ p => by
    rw [Homeomorph.symm_apply_eq, hΓ s γ hγ, Homeomorph.apply_symm_apply]
  have hlift : ∀ F : UpperHalfSpace → UpperHalfSpace, (∀ γ ∈ S.Γ, ∀ p, F (γ p) = γ (F p)) →
      ∀ p, S.proj (F (Function.surjInv hq.surjective (S.proj p))) = S.proj (F p) := by
    intro F hF p
    obtain ⟨γ, hγ⟩ := hπ.apply_eq_iff_mem_orbit.1 (Function.surjInv_eq hq.surjective (S.proj p))
    have h : γ.1 p = Function.surjInv hq.surjective (S.proj p) := hγ
    rw [← h, hF γ.1 γ.2]
    exact hπ.map_smul γ
  let f : ι → X ≃ₜ X := fun s =>
    { toFun := fun x => S.proj (Φ s (Function.surjInv hq.surjective x))
      invFun := fun x => S.proj ((Φ s).symm (Function.surjInv hq.surjective x))
      left_inv := fun x => by
        obtain ⟨p, rfl⟩ := hq.surjective x
        beta_reduce
        rw [hlift _ (hΓ s), hlift _ (hsymm s), Homeomorph.symm_apply_apply]
      right_inv := fun x => by
        obtain ⟨p, rfl⟩ := hq.surjective x
        beta_reduce
        rw [hlift _ (hsymm s), hlift _ (hΓ s), Homeomorph.apply_symm_apply]
      continuous_toFun := hq.isQuotientMap.continuous_iff.2
        ((hq.continuous.comp (Φ s).continuous).congr fun p => (hlift _ (hΓ s) p).symm)
      continuous_invFun := hq.isQuotientMap.continuous_iff.2
        ((hq.continuous.comp (Φ s).symm.continuous).congr fun p => (hlift _ (hsymm s) p).symm) }
  refine ⟨f, ?_, fun s p => hlift _ (hΓ s) p⟩
  refine (IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff.2 ?_
  exact (hq.continuous.comp hΦ).congr fun q => (hlift _ (hΓ q.1) q.2).symm

/-- The charts induced by a developing map after a homeomorphism `F` of hyperbolic 3-space are the
charts induced by the developing map itself after the homeomorphism `f` of the quotient. -/
private theorem mem_devCharts_comp_iff (S : CompleteStructure X)
    (dev : UpperHalfSpace → UpperHalfSpace) (F : UpperHalfSpace ≃ₜ UpperHalfSpace) (f : X ≃ₜ X)
    (hf : ∀ p, f (S.proj p) = S.proj (F p)) (φ : OpenPartialHomeomorph X UpperHalfSpace) :
    φ ∈ devCharts S.proj dev ↔
      f.toOpenPartialHomeomorph.trans φ ∈ devCharts S.proj fun p => dev (F p) := by
  have hs : ∀ p, S.proj p ∈ (f.toOpenPartialHomeomorph.trans φ).source ↔
      S.proj (F p) ∈ φ.source := fun p => by simp [hf]
  have he : ∀ p, f.toOpenPartialHomeomorph.trans φ (S.proj p) = φ (S.proj (F p)) :=
    fun p => congrArg φ (hf p)
  constructor
  · intro h p hp
    obtain ⟨g, hg⟩ := h (F p) ((hs p).1 hp)
    exact ⟨g, (F.continuous.continuousAt.eventually hg).mono fun q hq => (he q).trans hq⟩
  · intro h p hp
    obtain ⟨g, hg⟩ := h (F.symm p) ((hs _).2 (by rwa [Homeomorph.apply_symm_apply]))
    refine ⟨g, (F.symm.continuous.continuousAt.eventually hg).mono fun q hq => ?_⟩
    simpa only [he, Homeomorph.apply_symm_apply] using hq

/-! ### The comparison -/

variable (S : CompleteStructure X)
  (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
  (hS : ∀ γ ∈ S.Γ, ∃ a : ℂ, ∀ p, γ p = UpperHalfSpace.shift a p)

/-- The two deformations of a cusp with the same parameter have the same holonomy. -/
theorem cuspDeformation_hol_eq (w : ℂ) :
    (DevelopingPair.cuspDeformation hΓ w).hol =
      (Published3.Hyperbolic.cuspDeformation S hS w).hol := by
  refine MonoidHom.ext fun γ => congrArg (fun b => moebius (affineMatrix (w * shiftOf γ.1) b)) ?_
  rw [Published3.Hyperbolic.expPrimitive]
  split_ifs with hw
  · rw [hw, zero_mul, expSlope_zero, mul_one]
    rfl
  · rw [eq_div_iff hw, mul_comm, ← mul_assoc, mul_expSlope]
    rfl

/-- The two deformations of a cusp with the same parameter `w` are isotopic: there are
homeomorphisms `f s` of the quotient `X` and homeomorphisms `Φ s` of hyperbolic 3-space over them,
both depending continuously on the real number `s` and equal to the identity for `s = 0`, such
that the first developing map is the second one after `Φ 1`, and the charts of the first structure
are the maps `φ ∘ f 1` for the charts `φ` of the second one. The holonomies are equal. -/
theorem exists_isotopy_cuspDeformation (w : ℂ) :
    ∃ (f : ℝ → X ≃ₜ X) (Φ : ℝ → UpperHalfSpace ≃ₜ UpperHalfSpace),
      Continuous (fun q : ℝ × X => f q.1 q.2) ∧
      Continuous (fun q : ℝ × UpperHalfSpace => Φ q.1 q.2) ∧
      (∀ s p, f s (S.proj p) = S.proj (Φ s p)) ∧
      f 0 = Homeomorph.refl X ∧ Φ 0 = Homeomorph.refl UpperHalfSpace ∧
      (∀ p, (DevelopingPair.cuspDeformation hΓ w).dev p =
        (Published3.Hyperbolic.cuspDeformation S hS w).dev (Φ 1 p)) ∧
      (∀ φ, φ ∈ (Published3.Hyperbolic.cuspDeformation S hS w).atlas ↔
        (f 1).toOpenPartialHomeomorph.trans φ ∈ (DevelopingPair.cuspDeformation hΓ w).atlas) ∧
      (DevelopingPair.cuspDeformation hΓ w).hol =
        (Published3.Hyperbolic.cuspDeformation S hS w).hol := by
  have hcomm : ∀ s, ∀ γ ∈ S.Γ, ∀ p, slideHomeomorph w s (γ p) = γ (slideHomeomorph w s p) := by
    intro s γ hγ p
    obtain ⟨c, hc⟩ := hΓ γ hγ
    rw [hc, hc]
    exact UpperHalfSpace.ext (add_sub_right_comm p.z c (slideBy w s p.t)) rfl
  obtain ⟨f, hf, hfΦ⟩ := exists_homeomorph_proj S (slideHomeomorph w) (continuous_slide w) hcomm
  refine ⟨f, slideHomeomorph w, hf, continuous_slide w, hfΦ, Homeomorph.ext fun x => ?_,
    Homeomorph.ext (slide_zero w), cuspDev_eq w, fun φ => ?_, cuspDeformation_hol_eq S hΓ hS w⟩
  · obtain ⟨p, rfl⟩ := S.proj_isQuotientCoveringMap.surjective x
    exact (hfΦ 0 p).trans (congrArg S.proj (slide_zero w p))
  · have h := mem_devCharts_comp_iff S (Published3.Hyperbolic.cuspDev w) (slideHomeomorph w 1) (f 1)
      (hfΦ 1) φ
    rwa [show (fun p => Published3.Hyperbolic.cuspDev w (slideHomeomorph w 1 p)) =
      _root_.Hyperbolic.cuspDev w from funext fun p => (cuspDev_eq w p).symm] at h

/-- The two deformations of a cusp with the same parameter `w` are equal as developing pairs
exactly for `w = 0`. -/
theorem cuspDeformation_eq_iff (w : ℂ) :
    DevelopingPair.cuspDeformation hΓ w = Published3.Hyperbolic.cuspDeformation S hS w ↔
      w = 0 := by
  constructor
  · intro h
    by_contra hw
    have h1 := congrArg (fun P : DevelopingPair S.homeomorph =>
      (P.dev (UpperHalfSpace.mk 0 1 one_pos)).t) h
    have h2 : ‖exp (w * 0)‖ * 1 / √(1 + ‖w‖ ^ 2 * 1 ^ 2) = ‖exp (w * 0)‖ * 1 := h1
    have h3 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
    rw [mul_zero, exp_zero, norm_one, one_mul, one_pow, mul_one, div_eq_one_iff_eq
      (Real.sqrt_pos.2 (by positivity)).ne', eq_comm, Real.sqrt_eq_one] at h2
    linarith
  · rintro rfl
    have := S.t2Space_and_secondCountableTopology.1
    have := S.t2Space_and_secondCountableTopology.2
    refine DevelopingPair.ofDev_congr (funext fun p => ?_) (cuspDeformation_hol_eq S hΓ hS 0)
      _ _ _ _
    rw [cuspDev_eq]
    exact congrArg _ (UpperHalfSpace.ext (by simp [slide, slideBy]) rfl)

end Published3.Links.CuspDeformation
