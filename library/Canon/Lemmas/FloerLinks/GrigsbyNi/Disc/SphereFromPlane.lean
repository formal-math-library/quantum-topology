/-
A plane standard outside a disc as a sphere standard near a pole, and back.
-/
import Canon.Lemmas.Port.Knot.Alexander.Inversion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Inverting a plane that is standard outside a disc

The inversion at the south pole turns an immersed plane of space that is horizontal outside a disc
into an immersed sphere that is round near the pole.  A diffeomorphism of space that is fixed near
the pole and near infinity goes back to a diffeomorphism with compact support.

## Main results

* `FloerLinks.GrigsbyNi.exists_sphere_of_plane`: the sphere.
* `FloerLinks.GrigsbyNi.exists_diffeomorph_conj_inversion`: back from the pole.
-/

open Set Metric Topology Filter Function
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Port.Alexander

/-- The inversion is an injection. -/
theorem injective_southInversion : Injective southInversion :=
  Function.LeftInverse.injective southInversion_southInversion

/-- The inversion carries the horizontal plane onto the round sphere less the pole. -/
theorem southInversion_mem_roundSphere {p : ℂ × ℝ} (hp : p.2 = 0) :
    p ≠ south ∧ southInversion p ∈ roundSphere := by
  have hne : p ≠ south := fun h => by
    simpa [south, hp] using congrArg Prod.snd h
  refine ⟨hne, (southInversion_snd_eq_zero_iff (southInversion_ne_south hne)).1 ?_⟩
  rw [southInversion_southInversion, hp]

/-- The south pole lies on the round sphere. -/
theorem south_mem_roundSphere : south ∈ roundSphere := by
  show sqNorm south = 1
  simp [sqNorm, south]

/-- **The sphere of a plane.**  An immersed injective plane that is horizontal outside a disc and
lies above height `-1/2` inverts to an immersed injective sphere: the pole and the images of the
points of the plane. -/
theorem exists_sphere_of_plane {c : ℂ → ℂ × ℝ} (hc : ContDiff ℝ ∞ c) (hinj : Injective c)
    (himm : ∀ z, Injective (fderiv ℝ c z)) {R : ℝ} (hR : ∀ z, R ≤ ‖z‖ → c z = (z, 0))
    (hlow : ∀ z, -(1 / 2) ≤ (c z).2) :
    ∃ f : ℂ × ℝ → ℂ × ℝ, (∀ x ∈ roundSphere, ContDiffAt ℝ ∞ f x) ∧ InjOn f roundSphere ∧
      (∀ x ∈ roundSphere, ∀ v, fderiv ℝ sqNorm x v = 0 → fderiv ℝ f x v = 0 → v = 0) ∧
      f '' roundSphere = insert south (southInversion '' range c) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set F : ℂ × ℝ → ℂ × ℝ := fun y => y + b y.2 • (c y.1 - (y.1, 0)) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_id.add
    ((b.contDiff.comp contDiff_snd).smul ((hc.comp contDiff_fst).sub
      (contDiff_fst.prodMk contDiff_const)))
  have hF0 : ∀ z, F (z, 0) = c z := fun z => by
    have h1 : b 0 = 1 := b.one_of_mem_closedBall (by simp; norm_num)
    simp [F, h1]
  have hFout : ∀ y : ℂ × ℝ, R ≤ ‖y.1‖ ∨ 1 / 2 ≤ |y.2| → F y = y := fun y hy => by
    rcases hy with hy | hy
    · simp [F, hR _ hy]
    · have h1 : b y.2 = 0 := b.zero_of_le_dist (by simpa [b] using hy)
      simp [F, h1]
  have hFsouth : F south = south := hFout _ (Or.inr (by norm_num [south]))
  set f : ℂ × ℝ → ℂ × ℝ := fun p => southInversion (F (southInversion p)) with hf
  have hplane : ∀ x ∈ roundSphere, x ≠ south →
      southInversion x = ((southInversion x).1, 0) := fun x hx hne =>
    Prod.ext rfl ((southInversion_snd_eq_zero_iff hne).2 hx)
  have hne : ∀ x ∈ roundSphere, x ≠ south → F (southInversion x) ≠ south := fun x hx hxs he => by
    rw [hplane x hx hxs, hF0] at he
    have := hlow (southInversion x).1
    rw [he] at this
    norm_num [south] at this
  have hnear : f =ᶠ[𝓝 south] id := by
    set C : ℝ := R ^ 2 + (|R| + 1) ^ 2 + 3 with hC
    have hC0 : 0 < C := by positivity
    have hlt : ∀ᶠ q in 𝓝 south, sqNorm (q - south) < 4 / C :=
      (((contDiff_sqNorm.continuous.comp (continuous_id.sub continuous_const))).tendsto'
        south 0 (by simp [sqNorm])).eventually_lt_const (by positivity)
    filter_upwards [hlt] with q hq
    rcases eq_or_ne q south with rfl | hqs
    · simp [f, hFsouth]
    show southInversion (F (southInversion q)) = q
    rw [hFout _ ?_, southInversion_southInversion]
    by_contra hh
    rw [not_or, not_le, not_le] at hh
    have h1 := sqNorm_southInversion_sub hqs
    have hd := sqNorm_sub_south_pos hqs
    rw [lt_div_iff₀ hC0] at hq
    rw [eq_div_iff hd.ne', sqNorm_sub_south] at h1
    have h2 : ‖(southInversion q).1‖ ^ 2 + ((southInversion q).2 + 1) ^ 2 ≤ C := by
      have ha := abs_lt.1 hh.2
      have hb := pow_le_pow_left₀ (norm_nonneg _) hh.1.le 2
      nlinarith [sq_nonneg (|R| + 1)]
    nlinarith
  refine ⟨f, fun x hx => ?_, fun x hx y hy he => ?_, fun x hx v hv hv' => ?_, ?_⟩
  · rcases eq_or_ne x south with rfl | hxs
    · exact contDiffAt_id.congr_of_eventuallyEq hnear
    · exact (contDiffAt_southInversion (hne x hx hxs)).comp x
        (hFs.contDiffAt.comp x (contDiffAt_southInversion hxs))
  · have h1 : F (southInversion x) = F (southInversion y) := injective_southInversion he
    refine injective_southInversion ?_
    rcases eq_or_ne x south with rfl | hxs <;> rcases eq_or_ne y south with rfl | hys
    · rfl
    · exact absurd (by rw [← h1, southInversion_south, hFsouth]) (hne y hy hys)
    · exact absurd (by rw [h1, southInversion_south, hFsouth]) (hne x hx hxs)
    · rw [hplane x hx hxs, hplane y hy hys, hF0, hF0] at h1
      rw [hplane x hx hxs, hplane y hy hys, hinj h1]
  · rcases eq_or_ne x south with rfl | hxs
    · rw [hnear.fderiv_eq, fderiv_id] at hv'
      exact hv'
    have hI : HasFDerivAt southInversion (fderiv ℝ southInversion x) x :=
      ((contDiffAt_southInversion hxs).differentiableAt (by simp)).hasFDerivAt
    have hI' : HasFDerivAt southInversion (fderiv ℝ southInversion (southInversion x))
        (southInversion x) :=
      ((contDiffAt_southInversion (southInversion_ne_south hxs)).differentiableAt
        (by simp)).hasFDerivAt
    set w := fderiv ℝ southInversion x v with hw
    have hback : fderiv ℝ southInversion (southInversion x) w = v := by
      have h := hI'.comp x hI
      rw [show southInversion ∘ southInversion = id from funext southInversion_southInversion] at h
      exact DFunLike.congr_fun (h.unique (hasFDerivAt_id x)) v
    -- the image of a tangent vector is horizontal
    have hw2 : w.2 = 0 := by
      have hd : HasFDerivAt (fun p => (southInversion p).2)
          ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ southInversion x)) x :=
        hasFDerivAt_snd.comp x hI
      have hq : HasFDerivAt (fun p => (1 - sqNorm p) * (sqNorm (p - south))⁻¹)
          ((1 - sqNorm x) • fderiv ℝ (fun p => (sqNorm (p - south))⁻¹) x +
            (sqNorm (x - south))⁻¹ • -fderiv ℝ sqNorm x) x := by
        refine HasFDerivAt.mul ?_ ?_
        · exact (contDiff_sqNorm.differentiable (by simp) x).hasFDerivAt.const_sub 1
        · exact ((((contDiff_sqNorm.comp (contDiff_id.sub contDiff_const)).differentiable
            (by simp)) x).inv (sqNorm_sub_south_pos hxs).ne').hasFDerivAt
      have hev : (fun p => (southInversion p).2) =ᶠ[𝓝 x]
          fun p => (1 - sqNorm p) * (sqNorm (p - south))⁻¹ :=
        (eventually_ne_nhds hxs).mono fun p hp => by
          simp only [southInversion_snd hp, div_eq_mul_inv]
      have := DFunLike.congr_fun (hd.unique (hq.congr_of_eventuallyEq hev)) v
      simpa [hv, show sqNorm x = 1 from hx, w] using this
    -- so it is killed only if it vanishes
    have hFd : HasFDerivAt F (fderiv ℝ F (southInversion x)) (southInversion x) :=
      (hFs.differentiable (by simp) _).hasFDerivAt
    have hI'' : HasFDerivAt southInversion (fderiv ℝ southInversion (F (southInversion x)))
        (F (southInversion x)) :=
      ((contDiffAt_southInversion (hne x hx hxs)).differentiableAt (by simp)).hasFDerivAt
    rw [show f = (southInversion ∘ F) ∘ southInversion from rfl,
      ((hI''.comp _ hFd).comp x hI).fderiv] at hv'
    simp only [ContinuousLinearMap.comp_apply, ← hw] at hv'
    have hleft : fderiv ℝ F (southInversion x) w = 0 := by
      have hJ : HasFDerivAt southInversion
          (fderiv ℝ southInversion (southInversion (F (southInversion x))))
          (southInversion (F (southInversion x))) :=
        ((contDiffAt_southInversion (southInversion_ne_south (hne x hx hxs))).differentiableAt
          (by simp)).hasFDerivAt
      have h := hJ.comp _ hI''
      rw [show southInversion ∘ southInversion = id from funext southInversion_southInversion] at h
      have h' := DFunLike.congr_fun (h.unique (hasFDerivAt_id _))
        (fderiv ℝ F (southInversion x) w)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hv', map_zero] at h'
      exact h'.symm
    have hline : HasFDerivAt (fun z : ℂ => ((z, 0) : ℂ × ℝ))
        ((ContinuousLinearMap.id ℝ ℂ).prod 0) (southInversion x).1 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have hcd : fderiv ℝ c (southInversion x).1 = (fderiv ℝ F (southInversion x)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod 0) := by
      rw [show c = fun z => F (z, 0) from funext fun z => (hF0 z).symm]
      rw [hplane x hx hxs]
      exact ((hFs.differentiable (by simp) _).hasFDerivAt.comp _ hline).fderiv
    have hw1 : w.1 = 0 := himm (southInversion x).1 (by
      rw [map_zero, hcd, ContinuousLinearMap.comp_apply]
      have : ((ContinuousLinearMap.id ℝ ℂ).prod 0) w.1 = w := Prod.ext rfl hw2.symm
      rw [this, hleft])
    rw [← hback, show w = 0 from Prod.ext hw1 hw2, map_zero]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_ne x south with rfl | hxs
      · exact Or.inl hnear.self_of_nhds
      · refine Or.inr ⟨_, ⟨(southInversion x).1, rfl⟩, ?_⟩
        rw [← hF0, ← hplane x hx hxs]
    · rintro p (rfl | ⟨_, ⟨z, rfl⟩, rfl⟩)
      · exact ⟨south, south_mem_roundSphere, hnear.self_of_nhds⟩
      · refine ⟨southInversion (z, 0), (southInversion_mem_roundSphere rfl).2, ?_⟩
        simp [f, southInversion_southInversion, hF0]

/-- **Back from the pole.**  A diffeomorphism of space fixed near the south pole and outside a
compact set is conjugated by the inversion to a diffeomorphism with compact support. -/
theorem exists_diffeomorph_conj_inversion (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ))
    (hsouth : ∀ᶠ p in 𝓝 south, Ψ p = p) {C : Set (ℂ × ℝ)} (hC : IsCompact C)
    (hΨ : ∀ p ∉ C, Ψ p = p) :
    ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ p, G p = southInversion (Ψ (southInversion p))) ∧
      ∃ K, IsCompact K ∧ ∀ p ∉ K, G p = p := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hfar : ∀ p : ℂ × ℝ, R < ‖p‖ → Ψ p = p := fun p hp =>
    hΨ p fun h => (mem_closedBall_zero_iff.1 (hR h)).not_gt hp
  -- the inversion sends a neighbourhood of the pole out of every ball
  have hesc : ∀ᶠ q in 𝓝[≠] south, R < ‖southInversion q‖ := by
    set B : ℝ := R ^ 2 + (|R| + 1) ^ 2 + 1
    have hB : 0 < B := by positivity
    have hlt : ∀ᶠ q in 𝓝 south, sqNorm (q - south) < 4 / B :=
      (((contDiff_sqNorm.continuous.comp (continuous_id.sub continuous_const))).tendsto'
        south 0 (by simp [sqNorm])).eventually_lt_const (by positivity)
    filter_upwards [hlt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqs
    by_contra hle
    rw [not_lt, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hle
    have h1 := sqNorm_southInversion_sub hqs
    have hd := sqNorm_sub_south_pos hqs
    rw [lt_div_iff₀ hB] at hq
    rw [eq_div_iff hd.ne', sqNorm_sub_south] at h1
    have ha := abs_le.1 (hle.2.trans (le_abs_self R))
    have hb := pow_le_pow_left₀ (norm_nonneg _) hle.1 2
    nlinarith [sq_nonneg (|R| + 1)]
  have hs : Ψ south = south := hsouth.self_of_nhds
  have hs' : Ψ.symm south = south := by
    conv_lhs => rw [← hs]
    exact Ψ.symm_apply_apply south
  have hfar' : ∀ p : ℂ × ℝ, R < ‖p‖ → Ψ.symm p = p := fun p hp => by
    conv_lhs => rw [← hfar p hp]
    exact Ψ.symm_apply_apply p
  have key : ∀ F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), F south = south → (∀ p, R < ‖p‖ → F p = p) →
      ContDiff ℝ ∞ fun p => southInversion (F (southInversion p)) := by
    intro F hFS hF
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    rcases eq_or_ne p south with rfl | hp
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsWithin_iff.1 hesc] with q hq
      rcases eq_or_ne q south with rfl | hqs
      · simp [hFS]
      · rw [hF _ (hq hqs), southInversion_southInversion]
        rfl
    · have h2 : F (southInversion p) ≠ south := fun h =>
        southInversion_ne_south hp (F.injective (h.trans hFS.symm))
      exact (contDiffAt_southInversion h2).comp p
        (F.contDiff.contDiffAt.comp p (contDiffAt_southInversion hp))
  obtain ⟨U, hUs, hU, hUsouth⟩ := _root_.eventually_nhds_iff.1 hsouth
  refine ⟨⟨⟨fun p => southInversion (Ψ (southInversion p)),
    fun p => southInversion (Ψ.symm (southInversion p)),
    fun p => by simp [southInversion_southInversion],
    fun p => by simp [southInversion_southInversion]⟩,
    (key Ψ hs hfar).contMDiff, (key Ψ.symm hs' hfar').contMDiff⟩, fun p => rfl, ?_⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU south hUsouth
  refine ⟨closedBall 0 (4 / ε + 2), isCompact_closedBall _ _, fun p hp => ?_⟩
  show southInversion (Ψ (southInversion p)) = p
  rw [hUs _ (hεU ?_), southInversion_southInversion]
  rw [mem_closedBall_zero_iff, not_le] at hp
  have hps : p ≠ south := fun e => by
    have h4 : 0 < 4 / ε := by positivity
    have hn : ‖south‖ = 1 := by simp [south, Prod.norm_def]
    rw [e, hn] at hp
    linarith
  -- the square distance to the pole is large, so that of the image is small
  have hbig : (4 / ε) ^ 2 < sqNorm (p - south) := by
    rw [sqNorm_sub_south]
    have h4 : 0 < 4 / ε := by positivity
    rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs] at hp
    rcases hp with hp | hp
    · nlinarith [pow_lt_pow_left₀ (a := 4 / ε) (show 4 / ε < ‖p.1‖ by linarith) h4.le two_ne_zero,
        sq_nonneg (p.2 + 1)]
    · have : 4 / ε + 1 < |p.2 + 1| := by
        have := abs_sub_abs_le_abs_sub p.2 (-1)
        simp at this
        linarith
      nlinarith [pow_lt_pow_left₀ (show 4 / ε < |p.2 + 1| by linarith) h4.le two_ne_zero,
        sq_abs (p.2 + 1), sq_nonneg ‖p.1‖]
  have himg : sqNorm (southInversion p - south) < ε ^ 2 := by
    rw [sqNorm_southInversion_sub hps, div_lt_iff₀ (sqNorm_sub_south_pos hps)]
    rw [div_pow, div_lt_iff₀ (by positivity)] at hbig
    linarith
  rw [mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
  rw [sqNorm_sub_south] at himg
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    have : (southInversion p - south).1 = (southInversion p).1 := by simp [south]
    rw [this]
    nlinarith [sq_nonneg ((southInversion p).2 + 1)]
  · refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    have : (southInversion p - south).2 = (southInversion p).2 + 1 := by simp [south]
    rw [this, sq_abs]
    nlinarith [sq_nonneg ‖(southInversion p).1‖]

end GrigsbyNi

end FloerLinks
