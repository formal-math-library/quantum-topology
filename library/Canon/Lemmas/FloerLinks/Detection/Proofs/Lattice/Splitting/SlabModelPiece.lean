/-
A modelled piece with a clamped sign, and the window round a slab on the sphere.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Doubled.Clamp
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.ParentModel
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SlabWindow

/-!
# The model piece of a slab

A piece carried to the nonnegative part of a height, with a multiple of this height as height and
the scaled clamp of the carried sign as sign, keeps the carried sheets.  Where its side meets small
imaginary parts of the carried map with real part not negative it lies in space, and the map has
there the values and the differential of the map given in space.

## Main results

* `FloerLinks.Lattice.exists_modelPiece`
* `FloerLinks.Lattice.exists_mem_slabWindow`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured FloerLinks.Detection
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- In space the differential of a function on the sphere, on a pushed vector. -/
theorem spaceDeriv_eq {F : SphereThree → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (y w : Space) :
    spaceDeriv F y w = mvfderiv (𝓡 3) F (Canon.toSphereThree y) (pushForward y w) := by
  rw [← fderiv_comp_toSphereThree hF]
  rfl

/-- **The model piece.** -/
theorem exists_modelPiece {P : Piece SphereThree} (hf : P.filled = ∅)
    (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) {H : SphereThree → ℝ}
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    (hside : e '' P.side = {x | 0 ≤ H x}) {σ : ℝ → ℝ} {a Λ : ℝ} (hσ : IsClamp σ a) (ha₁ : a ≤ 1)
    (hΛ : 0 < Λ) :
    ∃ P₁ : Piece SphereThree, (P₁.height = fun x => Λ * H x) ∧
      (P₁.sign = fun x => 4 / a * σ (P.sign (e.symm x))) ∧ P₁.filled = ∅ ∧
      ∀ {ψ : SphereThree → ℂ}, P.IsSheet ψ → P₁.IsSheet (ψ ∘ e.symm) := by
  set P₂ := P.comap e.symm with hP₂
  set H' : SphereThree → ℝ := fun x => Λ * H x
  have hH' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H' := contMDiff_const.mul hH
  have hset : {x | 0 ≤ H x} = {x | 0 ≤ H' x} :=
    Set.ext fun x => (mul_nonneg_iff_of_pos_left hΛ).symm
  have hreg' : ∀ x, H' x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H' x ≠ 0 := fun x hx h => by
    refine hreg x ((mul_eq_zero_iff_left hΛ.ne').1 hx) ?_
    have := (((hH x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul Λ).mfderiv
    exact (smul_eq_zero.1 (this.symm.trans h :)).resolve_left hΛ.ne'
  have hside₂ : {x | 0 ≤ H' x} = P₂.side := by
    rw [hP₂, Piece.comap_side, ← hset, ← hside]
    exact e.toEquiv.image_eq_preimage_symm _
  have hcs : Canon.Chartwise.IsCompactSide H' :=
    ⟨hH', hreg', (isClosed_le continuous_const hH'.continuous).isCompact⟩
  have hpos₂ : ∀ x, 0 < H' x ↔ 0 < P₂.height x := fun x => Set.ext_iff.1
    (hcs.interior_eq.symm.trans ((congrArg interior hside₂).trans P₂.isCompactSide.interior_eq)) x
  have hzero₂ : ∀ x, H' x = 0 ↔ P₂.height x = 0 := fun x => by
    have h1 : 0 ≤ H' x ↔ 0 ≤ P₂.height x := Set.ext_iff.1 hside₂ x
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt (a := (0 : ℝ)), hpos₂, h1]
  have h4 : (0 : ℝ) < 4 / a := div_pos four_pos hσ.pos
  let P₁ : Piece SphereThree :=
    { height := H'
      sign := fun x => 4 / a * σ (P.sign (e.symm x))
      filled := ∅
      isCompactSide := hcs
      contMDiff_sign := contMDiff_const.mul
        (hσ.contDiff.contMDiff.comp (P.contMDiff_sign.comp e.symm.contMDiff))
      transverse := fun x hx hs => by
        have h0 : |P₂.sign x| < a / 2 := by
          by_contra! hge
          have h1 : a / 2 ≤ |σ (P₂.sign x)| := by
            rcases le_abs.1 hge with h' | h'
            · exact (hσ.half_le h').trans (le_abs_self _)
            · exact (le_neg.1 (hσ.le_neg_half (by linarith))).trans (neg_le_abs _)
          rw [abs_mul, abs_of_pos h4, div_mul_eq_mul_div, div_le_one hσ.pos] at hs
          linarith [show |σ (P.sign (e.symm x))| = |σ (P₂.sign x)| from rfl, hσ.pos]
        have hT : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P₂.sign x :=
          (P₂.contMDiff_sign x).mdifferentiableAt (by simp)
        have h := Canon.Chartwise.surjective_mfderiv_prod_of_side
          ((P₂.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
          ((hH' x).mdifferentiableAt (by simp)) hT ((hzero₂ x).1 hx) hx
          (P₂.isCompactSide.regular x ((hzero₂ x).1 hx)) (hreg' x hx)
          (Eventually.of_forall fun z hz => (Set.ext_iff.1 hside₂ z).2 hz)
          (P₂.transverse x ((hzero₂ x).1 hx) (by linarith [hσ.pos]))
        -- near the band the sign is a multiple of the carried one
        have hev : (fun z => 4 / a * σ (P.sign (e.symm z))) =ᶠ[𝓝 x] fun z => 4 / a * P₂.sign z := by
          filter_upwards [(isOpen_lt P₂.contMDiff_sign.continuous.abs continuous_const).mem_nhds
            h0] with z hz
          show 4 / a * σ (P₂.sign z) = _
          rw [hσ.eq_self _ (le_of_lt hz)]
        refine (Canon.surjective_mfderiv_pair_iff ((hH' x).mdifferentiableAt (by simp))
          (((contMDiff_const.mul
            (hσ.contDiff.contMDiff.comp (P.contMDiff_sign.comp e.symm.contMDiff))) x
              ).mdifferentiableAt (n := ∞) (by simp))).2 fun p q => ?_
        obtain ⟨v, hv, hv'⟩ := (Canon.surjective_mfderiv_pair_iff
          ((hH' x).mdifferentiableAt (by simp)) hT).1 h p (q / (4 / a))
        refine ⟨v, hv, ?_⟩
        have := congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
          (hev.mfderiv_eq.trans (hT.hasMFDerivAt.const_smul (4 / a)).mfderiv)
        refine this.trans ?_
        show 4 / a * mvfderiv (𝓡 3) P₂.sign x v = q
        rw [hv', mul_div_cancel₀ _ h4.ne']
      isConnected := by rw [hside₂]; exact P₂.isConnected
      filled_subset := empty_subset _
      filled_components := fun y hy => hy.elim }
  refine ⟨P₁, rfl, rfl, rfl, fun hψ => ?_⟩
  refine (Piece.HasSameSets.of_side_eq (P := P₂) (Q := P₁) hside₂ (fun x _ => ?_)
    (by simp [P₁, hP₂, hf])).isSheet (hψ.comap e.symm)
  obtain ⟨h1, h2⟩ := hσ.sign_iff (P₂.sign x)
  exact ⟨(mul_pos_iff_of_pos_left h4).trans h1, (mul_eq_zero_iff_left h4.ne').trans h2⟩

/-- Near the value one on the circle: the squared distance is at most twice the squared imaginary
part. -/
theorem norm_sub_one_le_of_im {z : ℂ} {b : ℝ} (hz : ‖z‖ = 1) (hr : 0 ≤ z.re) (hi : |z.im| ≤ b) :
    ‖z - 1‖ ≤ 2 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans hi
  rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hr1 : z.re ≤ 1 := (Complex.re_le_norm z).trans_eq hz
  have h2 := mul_le_mul hi hi (abs_nonneg _) hb
  rw [abs_mul_abs_self] at h2
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  nlinarith

/-- **The window lies in space.**  If far out on the side the map stays away from one, a point of
the side where the carried map has real part not negative and small imaginary part is in the
window, with the values and the differential of the map in space. -/
theorem exists_mem_slabWindow {P : Piece SphereThree} {φ : SphereThree → ℂ} {g : Space → ℂ}
    {δ : ℝ} {O : Set Space} (hφ : P.IsSheet φ) (hδ : 0 < δ) (hδ₁ : 4 * δ < 1)
    (hpole : P.height SphereThree.northPole ≠ 0) (hO : IsOpen O)
    (hsub : ∀ y, 0 ≤ P.height (Canon.toSphereThree y) → y ∈ O) (hg : ContDiffOn ℝ ∞ g O)
    (heq : ∀ y, 0 ≤ P.height (Canon.toSphereThree y) → φ (Canon.toSphereThree y) = g y)
    (hfar : ∃ r, ∀ y, 0 ≤ P.height (Canon.toSphereThree y) → r < ‖y‖ → 9 * δ ≤ ‖g y - 1‖)
    {x : SphereThree} (hx : 0 ≤ P.height x) (hre : 0 ≤ (φ x).re) (him : |(φ x).im| ≤ 4 * δ) :
    ∃ y ∈ slabWindow g δ P.height, Canon.toSphereThree y = x ∧ φ x = g y ∧
      ∀ w : Space, mvfderiv (𝓡 3) (fun z => (φ z).im) x (pushForward y w) =
        fderiv ℝ (fun z => (g z).im) y w := by
  obtain ⟨r, hr⟩ := hfar
  have hsmall := norm_sub_one_le_of_im (hφ.norm_eq_one x hx) hre him
  obtain ⟨y, rfl⟩ : x ∈ range Canon.toSphereThree := by
    rw [Canon.range_toSphereThree]
    intro hxe
    replace hxe : x = SphereThree.northPole := hxe
    subst hxe
    have hcl : 9 * δ ≤ ‖φ SphereThree.northPole - 1‖ := by
      refine (isClosed_le continuous_const
        (hφ.contMDiff.continuous.sub continuous_const).norm).closure_subset
        (mem_closure_iff_nhds.2 fun U hU => ?_)
      have hW : (Canon.toSphereThree '' Metric.closedBall (0 : Space) r)ᶜ ∈
          𝓝 SphereThree.northPole :=
        ((isCompact_closedBall (0 : Space) r).image Canon.continuous_toSphereThree).isClosed
          |>.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => Canon.toSphereThree_ne_northPole z hz
      obtain ⟨z, ⟨hz₁, hz₂⟩, hz₃⟩ := (Canon.tendsto_toSphereThree_cocompact.eventually
        (inter_mem (inter_mem hU hW) ((isOpen_lt continuous_const P.continuous_height).mem_nhds
          (hx.lt_of_ne' hpole)))).exists
      refine ⟨_, hz₁, ?_⟩
      show 9 * δ ≤ ‖φ (Canon.toSphereThree z) - 1‖
      rw [heq z (le_of_lt hz₃)]
      exact hr z (le_of_lt hz₃) (lt_of_not_ge fun h => hz₂ ⟨z, by simpa using h, rfl⟩)
    linarith
  have hφy := heq y hx
  refine ⟨y, ⟨hx, ?_, hφy ▸ him⟩, rfl, hφy, fun w => ?_⟩
  · rw [← hφy]
    refine hre.lt_of_ne fun h => ?_
    have h1 := hφ.norm_eq_one _ hx
    have h2 := Complex.abs_im_eq_norm.2 h.symm
    rw [h1] at h2
    linarith [him]
  -- the differentials agree inside, hence on the edge
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ z).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hIs : ContDiff ℝ ∞ fun z => (φ (Canon.toSphereThree z)).im :=
    (hI.comp Canon.contMDiff_toSphereThree).contDiff
  have hHs : ContDiff ℝ ∞ fun z => P.height (Canon.toSphereThree z) :=
    (P.isCompactSide.contMDiff.comp Canon.contMDiff_toSphereThree).contDiff
  have hgI : ContDiffOn ℝ ∞ (fun z => (g z).im) O := Complex.imCLM.contDiff.comp_contDiffOn hg
  rw [← fderiv_comp_toSphereThree hI]
  refine congrArg (fun D : Space →L[ℝ] ℝ => D w) ?_
  rcases (show (0 : ℝ) ≤ P.height (Canon.toSphereThree y) from hx).lt_or_eq with h | h
  · refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_lt continuous_const hHs.continuous).mem_nhds h] with z hz
    rw [heq z (le_of_lt hz)]
  · refine fderiv_eq_of_eqOn_pos hO (hsub y hx) hIs.contDiffOn hgI hHs h.symm (fun hd => ?_)
      fun z _ hz => by rw [heq z hz.le]
    refine P.isCompactSide.regular _ h.symm ?_
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := exists_pushForward_eq y v
    show mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) (pushForward y u) = 0
    rw [← fderiv_comp_toSphereThree P.isCompactSide.contMDiff]
    exact congrArg (fun D : Space →L[ℝ] ℝ => D u) hd

end FloerLinks.Lattice

end
