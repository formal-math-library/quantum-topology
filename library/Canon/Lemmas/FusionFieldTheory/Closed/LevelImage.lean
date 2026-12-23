/-
The lower part of a gluing in space, below a level of a function.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.FusionFieldTheory.Closed.SeamOrientation
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The lower part of a gluing in space

Let the first piece of a gluing lie in space below the zero level of a function, its collar along
a flow which raises the function at unit speed.  Continued along the flow, this carries the part
of the gluing below the height three quarters onto the points below a small positive level,
preserving orientation, so that the function is a multiple of the height on the band of the seam.

## Main results

* `FusionFieldTheory.exists_levelImage`: the map.
-/

open Set Function BordismB Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FusionFieldTheory

variable {M N P : ClosedOrientedManifold 2} {W : BordismB M N} {W₂ : BordismB N P}
  {A : BordismB M P} {a₁ : W.carrier → A.carrier} {a₂ : W₂.carrier → A.carrier}
  {f : A.carrier → ℝ} {T : EuclideanSpace ℝ (Fin 3) → ℝ}
  {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {ψ : W.carrier → EuclideanSpace ℝ (Fin 3)} {a δ : ℝ}

/-- **The lower part of a gluing below a level in space.** -/
theorem exists_levelImage (hA : IsGluing W W₂ A a₁ a₂)
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hf₁ : range a₁ = {x | f x ≤ 0})
    (hfb : ∀ p : ℝ × N.carrier, |p.1| ≤ 1 → f (bicollar W W₂ a₁ a₂ p) = p.1)
    (hfo : ∀ x, |f x| < 1 → ∃ p : ℝ × N.carrier, |p.1| < 1 ∧ bicollar W W₂ a₁ a₂ p = x)
    (hψ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ψ) (hinj : Injective ψ) (hrange : range ψ = {q | T q ≤ 0})
    (hbij : ∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) ψ w))
    (hor : ∀ w, W.orientation.PreservesAt o ψ w) (ha : 0 < a) (haδ : a < δ)
    (hcol : ∀ p : EuclideanHalfSpace 1 × N.carrier, halfLineCoord p.1 ≤ 1 →
      ψ (W.outCollar p) = Θ (-(a * halfLineCoord p.1)) (ψ (W.outEnd p.2)))
    (hT : ContDiff ℝ ∞ T) (hΘ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hTΘ : ∀ s x, |T x| < δ → |T x + s| < δ → T (Θ s x) = T x + s)
    (hend : ∀ y, T (ψ (W.outEnd y)) = 0) (hzero : ∀ q, T q = 0 → ∃ y, ψ (W.outEnd y) = q) :
    ∃ Ψ : A.carrier → EuclideanSpace ℝ (Fin 3),
      (∀ x, f x < 3 / 4 → ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ Ψ x ∧
        Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Ψ x) ∧ A.orientation.PreservesAt o Ψ x) ∧
      InjOn Ψ {x | f x < 3 / 4} ∧ (∀ w, Ψ (a₁ w) = ψ w) ∧
      (∀ p : ℝ × N.carrier, -1 ≤ p.1 →
        Ψ (bicollar W W₂ a₁ a₂ p) = Θ (a * p.1) (ψ (W.outEnd p.2))) ∧
      (∀ q, T q < a * (3 / 4) → ∃ x, f x < 3 / 4 ∧ Ψ x = q) ∧
      (∀ x, |f x| < 3 / 4 → T (Ψ x) = a * f x) ∧
      ∀ x, f x ≤ -(3 / 4) → T (Ψ x) ≤ -(a * (3 / 4)) := by
  classical
  set β := bicollar W W₂ a₁ a₂ with hβ
  let G : ℝ × N.carrier → EuclideanSpace ℝ (Fin 3) := fun p => Θ (a * p.1) (ψ (W.outEnd p.2))
  let Ψ : A.carrier → EuclideanSpace ℝ (Fin 3) := fun x =>
    if hx : ∃ w, a₁ w = x then ψ hx.choose
    else if hx' : ∃ p, β p = x then G hx'.choose else 0
  have hΨ₁ : ∀ w, Ψ (a₁ w) = ψ w := fun w => by
    have hx : ∃ w', a₁ w' = a₁ w := ⟨w, rfl⟩
    simp only [Ψ, dif_pos hx, hA.injective_left hx.choose_spec]
  have hΨβ : ∀ p : ℝ × N.carrier, -1 ≤ p.1 → Ψ (β p) = G p := by
    rintro ⟨s, y⟩ hs
    change -1 ≤ s at hs
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [hβ, BordismB.bicollar_of_nonpos hs0, hΨ₁,
        hcol _ (by rw [halfLineCoord_mk_of_nonneg (by linarith)]; linarith)]
      simp only [G, halfLineCoord_mk_of_nonneg (by linarith : (0 : ℝ) ≤ -s), mul_neg, neg_neg]
    · have hno : ¬∃ w, a₁ w = β (s, y) := fun hx =>
        not_le.2 hs0 ((hA.bicollar_mem_range_left_iff (s, y)).1 hx)
      have hx' : ∃ p, β p = β (s, y) := ⟨_, rfl⟩
      simp only [Ψ, dif_neg hno, dif_pos hx', hA.injective_bicollar hx'.choose_spec]
  have hTG : ∀ p : ℝ × N.carrier, |p.1| ≤ 1 → T (G p) = a * p.1 := fun p hp => by
    have hlt : |a * p.1| < δ := by
      rw [abs_mul, abs_of_pos ha]
      exact (mul_le_of_le_one_right ha.le hp).trans_lt haδ
    have h := hTΘ (a * p.1) (ψ (W.outEnd p.2))
      (by rw [hend]; simpa using ha.trans haδ) (by rwa [hend, zero_add])
    rwa [hend, zero_add] at h
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ G :=
    hΘ.comp_contMDiff (((contDiff_const.mul contDiff_id).comp_contMDiff
      contMDiff_fst).prodMk_space ((hψ.comp (W.isLocalDiffeomorph_outCollar.contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id))).comp contMDiff_snd))
  -- the flow, straightened
  let R : EuclideanSpace ℝ (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 3) :=
    fun x => (T x, Θ (-T x) x)
  have hRG : ∀ p : ℝ × N.carrier, |p.1| ≤ 1 → R (G p) = (a * p.1, ψ (W.outEnd p.2)) :=
    fun p hp => Prod.ext (hTG p hp) (by
      change Θ (-T (G p)) (Θ (a * p.1) _) = _
      rw [hTG p hp, ← hadd, neg_add_cancel, h0])
  have hGinj : ∀ p q : ℝ × N.carrier, |p.1| ≤ 1 → |q.1| ≤ 1 → G p = G q → p = q :=
    fun p q hp hq h => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 ((hRG p hp).symm.trans ((congrArg R h).trans (hRG q hq)))
      exact Prod.ext (mul_left_cancel₀ ha.ne' e₁) (Prod.ext_iff.1
        (W.injective_outCollar (hinj e₂) : (halfLineMk 0, p.2) = (halfLineMk 0, q.2))).2
  have hGbij : ∀ p : ℝ × N.carrier, |p.1| < 1 →
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) G p) := fun p hp => by
    have hR : ContMDiff (𝓡 3) (𝓘(ℝ).prod (𝓡 3)) ∞ R :=
      hT.contMDiff.prodMk (hΘ.comp (hT.neg.prodMk contDiff_id)).contMDiff
    let b : N.carrier → EuclideanSpace ℝ (Fin 3) := ψ ∘ W.outEnd
    have hb : Injective (mfderiv (𝓡 2) (𝓡 3) b p.2) := by
      have hi := (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓡∂ 1) (halfLineMk 0) p.2).prodMk
        (hasMFDerivAt_id (I := 𝓡 2) p.2)
      have hd := (hψ.mdifferentiableAt (by simp) (x := W.outEnd p.2)).hasMFDerivAt.comp p.2
        (((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.2 hi)
      change Injective (mfderiv (𝓡 2) (𝓡 3) (ψ ∘ W.outEnd) p.2)
      rw [hd.mfderiv]
      exact (hbij _).1.comp (((W.isLocalDiffeomorph_outCollar _).mfderivToContinuousLinearEquiv
        (by simp)).injective.comp fun u v h => congrArg Prod.snd h)
    have hm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun s : ℝ => a * s :=
      (contDiff_const.mul contDiff_id).contMDiff
    have hmi : Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => a * s) p.1) := by
      have hd := ((hasDerivAt_id p.1).const_mul a).hasFDerivAt.hasMFDerivAt
      rw [show (fun s : ℝ => a * s) = fun s => a * id s from rfl, hd.mfderiv]
      exact fun u v h => mul_left_injective₀ (b := a * 1) (by simp [ha.ne']) h
    have hev : R ∘ G =ᶠ[𝓝 p] Prod.map (fun s : ℝ => a * s) b := by
      filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds hp] with q hq
      exact hRG q (le_of_lt hq)
    have hinjG : Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) G p) := by
      refine Injective.of_comp (f := mfderiv (𝓡 3) (𝓘(ℝ).prod (𝓡 3)) R (G p)) ?_
      have h := ((mfderiv_comp p (hR.mdifferentiableAt (by simp))
        (hG.mdifferentiableAt (by simp) (x := p))).symm.trans hev.mfderiv_eq).trans
          (mfderiv_prodMap (hm.mdifferentiableAt (by simp))
            ((hψ.mdifferentiableAt (by simp)).comp p.2
              ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp) |>.comp p.2
                (mdifferentiableAt_const.prodMk mdifferentiableAt_id))))
      exact (congrArg (fun L => Injective (DFunLike.coe L)) h).mpr (hmi.prodMap hb)
    have hrank : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
    exact ⟨hinjG, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) G p).toLinearMap) hrank).1 hinjG⟩
  -- the points below three quarters
  have hlow : ∀ {x}, f x < 3 / 4 →
      (∃ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} ∧ a₁ w = x) ∨
      ∃ p : ℝ × N.carrier, (-1 < p.1 ∧ p.1 < 3 / 4) ∧ β p = x := fun {x} hx => by
    rcases le_or_gt (f x) 0 with hle | hlt
    · obtain ⟨w, rfl⟩ := hf₁.superset hle
      by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W w).1 hw
        exact Or.inr ⟨(0, y), ⟨by norm_num, by norm_num⟩, hA.bicollar_zero y⟩
      · exact Or.inl ⟨w, hw, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := hfo x (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [hfb p hp.le] at hlt hx
      exact Or.inr ⟨p, ⟨by linarith, hx⟩, rfl⟩
  have hint : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} → ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ Ψ (a₁ w) ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Ψ (a₁ w)) ∧ A.orientation.PreservesAt o Ψ (a₁ w) :=
    fun w hw => by
      have hd := hA.isLocalDiffeomorphAt_left w hw
      have hc : Ψ ∘ a₁ = ψ := funext hΨ₁
      have hsm : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ Ψ (a₁ w) := by
        refine ((hψ _).comp (a₁ w) hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [hd.localInverse_eventuallyEq_right] with x hx
        exact (congrArg Ψ hx).symm.trans (hΨ₁ _)
      refine ⟨hsm, ?_, ?_⟩
      · have h := mfderiv_comp w (hsm.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
        rw [hc] at h
        exact (Bijective.of_comp_iff _ (hd.mfderivToContinuousLinearEquiv (by simp)).bijective).1
          ((congrArg (fun L => Bijective (DFunLike.coe L)) h).mp (hbij w))
      · exact Manifold.Orientation.PreservesAt.of_comp_right (hA.preservesAt_left w hw)
          (hc.symm ▸ hor w) (hsm.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
  have hband : ∀ p : ℝ × N.carrier, -1 < p.1 → p.1 < 3 / 4 →
      ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ Ψ (β p) ∧ Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Ψ (β p)) := by
    intro p h1 h2
    have hd := hA.isLocalDiffeomorph_bicollar p
    have hc : Ψ ∘ β =ᶠ[𝓝 p] G := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h1] with q hq
      exact hΨβ q (le_of_lt hq)
    have hsm : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ Ψ (β p) := by
      refine ((hG _).comp (β p) hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      have hcont : ContinuousAt hd.localInverse (β p) := hd.localInverse_contMDiffAt.continuousAt
      have hip : hd.localInverse (β p) = p :=
        hA.injective_bicollar hd.localInverse_eventuallyEq_right.self_of_nhds
      filter_upwards [hd.localInverse_eventuallyEq_right,
        (hcont.tendsto.congr' .rfl).eventually (hip.symm ▸ hc)] with x hx hx'
      exact (congrArg Ψ hx).symm.trans hx'
    refine ⟨hsm, ?_⟩
    have h := (mfderiv_comp p (hsm.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))).symm.trans hc.mfderiv_eq
    exact (Bijective.of_comp_iff _ (hd.mfderivToContinuousLinearEquiv (by simp)).bijective).1
      ((congrArg (fun L => Bijective (DFunLike.coe L)) h).mpr
        (hGbij p (abs_lt.2 ⟨h1, by linarith⟩)))
  have hTΨ : ∀ x, |f x| < 3 / 4 → T (Ψ x) = a * f x := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hfo x (hx.trans (by norm_num))
    rw [hΨβ p (abs_le.1 hp.le).1, hTG p hp.le, hfb p hp.le]
  refine ⟨Ψ, fun x hx => ?_, fun x hx x' hx' he => ?_, hΨ₁, hΨβ, fun q hq => ?_, hTΨ,
    fun x hx => ?_⟩
  · rcases hlow hx with ⟨w, hw, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hint w hw
    · refine ⟨(hband p hp.1 hp.2).1, (hband p hp.1 hp.2).2, ?_⟩
      refine Manifold.Orientation.PreservesAt.of_isPreconnected
        (U := (fun s : ℝ => β (s, p.2)) '' Ioo (-1) (3 / 4))
        (isPreconnected_Ioo.image _ (hA.isLocalDiffeomorph_bicollar.contMDiff.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn)
        (fun v hv => ?_) (fun v hv => ?_) (x₀ := β (-1 / 2, p.2))
        ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_ ⟨p.1, hp, rfl⟩
      · obtain ⟨s, hs, rfl⟩ := hv
        exact ((hband (s, p.2) hs.1 hs.2).1).of_le (by simp)
      · obtain ⟨s, hs, rfl⟩ := hv
        exact (hband (s, p.2) hs.1 hs.2).2
      · rw [hβ, BordismB.bicollar_of_nonpos (by norm_num)]
        refine (hint _ ?_).2.2
        rintro ⟨q, hq, hqe⟩
        have h2 : halfLineCoord q.1 = -(-1 / 2 : ℝ) := by
          rw [W.injective_outCollar hqe, halfLineCoord_mk_of_nonneg (by norm_num)]
        have h3 : (0 : ℝ) = -(-1 / 2) := hq.symm.trans h2
        norm_num at h3
  · -- injectivity
    rcases le_or_gt (f x) 0 with h | h <;> rcases le_or_gt (f x') 0 with h' | h'
    · obtain ⟨w, rfl⟩ := hf₁.superset h
      obtain ⟨w', rfl⟩ := hf₁.superset h'
      rw [hΨ₁, hΨ₁] at he
      rw [hinj he]
    · obtain ⟨w, rfl⟩ := hf₁.superset h
      have hle : T (Ψ (a₁ w)) ≤ 0 := by
        rw [hΨ₁]
        exact hrange.subset (mem_range_self w)
      rw [he, hTΨ x' (abs_lt.2 ⟨by linarith, hx'⟩)] at hle
      exact absurd hle (not_le.2 (mul_pos ha h'))
    · obtain ⟨w, rfl⟩ := hf₁.superset h'
      have hle : T (Ψ (a₁ w)) ≤ 0 := by
        rw [hΨ₁]
        exact hrange.subset (mem_range_self w)
      rw [← he, hTΨ x (abs_lt.2 ⟨by linarith, hx⟩)] at hle
      exact absurd hle (not_le.2 (mul_pos ha h))
    · have hx1 : f x < 3 / 4 := hx
      have hx1' : f x' < 3 / 4 := hx'
      obtain ⟨p, hp, rfl⟩ := hfo x (abs_lt.2 ⟨by linarith, by linarith⟩)
      obtain ⟨q, hq, rfl⟩ := hfo x' (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [hΨβ p (abs_le.1 hp.le).1, hΨβ q (abs_le.1 hq.le).1] at he
      rw [hGinj p q hp.le hq.le he]
  · rcases le_or_gt (T q) 0 with h | h
    · obtain ⟨w, rfl⟩ := hrange.superset h
      exact ⟨a₁ w, lt_of_le_of_lt (hf₁.subset (mem_range_self w)) (by norm_num), hΨ₁ w⟩
    · have hlt : |T q| < δ := by
        rw [abs_of_pos h]
        exact hq.trans (lt_trans (mul_lt_of_lt_one_right ha (by norm_num)) haδ)
      obtain ⟨y, hy⟩ := hzero (Θ (-T q) q) (by
        rw [hTΘ _ _ hlt (by simpa using ha.trans haδ), add_neg_cancel])
      have hs : T q / a < 3 / 4 := (div_lt_iff₀ ha).2 (by linarith)
      have hs0 : 0 < T q / a := div_pos h ha
      refine ⟨β (T q / a, y), ?_, ?_⟩
      · rw [hfb _ (abs_le.2 ⟨by linarith, by linarith⟩)]
        exact hs
      · rw [hΨβ (T q / a, y) (le_trans (by norm_num) hs0.le)]
        change Θ (a * (T q / a)) (ψ (W.outEnd y)) = q
        rw [hy, mul_div_cancel₀ _ ha.ne', ← hadd, add_neg_cancel, h0]
  · obtain ⟨w, rfl⟩ := hf₁.superset (show f x ≤ 0 by linarith)
    rw [hΨ₁]
    by_contra hlt
    rw [not_le] at hlt
    have hle : T (ψ w) ≤ 0 := hrange.subset (mem_range_self w)
    have hlt' : |T (ψ w)| < δ := by
      rw [abs_of_nonpos hle]
      linarith [mul_lt_of_lt_one_right ha (by norm_num : (3 / 4 : ℝ) < 1)]
    obtain ⟨y, hy⟩ := hzero (Θ (-T (ψ w)) (ψ w)) (by
      rw [hTΘ _ _ hlt' (by simpa using ha.trans haδ), add_neg_cancel])
    have hs0 : T (ψ w) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle ha.le
    have hs : -(3 / 4) < T (ψ w) / a := (lt_div_iff₀ ha).2 (by linarith)
    have hmem : β (T (ψ w) / a, y) = a₁ w := by
      obtain ⟨v, hv⟩ := (hA.bicollar_mem_range_left_iff (T (ψ w) / a, y)).2 hs0
      change a₁ v = β (T (ψ w) / a, y) at hv
      have e := hΨβ (T (ψ w) / a, y) (show (-1 : ℝ) ≤ T (ψ w) / a by linarith)
      rw [← hv, hΨ₁] at e
      change ψ v = Θ (a * (T (ψ w) / a)) (ψ (W.outEnd y)) at e
      rw [hy, mul_div_cancel₀ _ ha.ne', ← hadd, add_neg_cancel, h0] at e
      rw [← hv, hinj e]
    rw [← hmem, hfb _ (abs_le.2 ⟨by linarith, by linarith⟩)] at hx
    change T (ψ w) / a ≤ -(3 / 4) at hx
    linarith

end FusionFieldTheory
