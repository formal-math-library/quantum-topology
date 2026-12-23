/-
The pages around a Seifert surface as levels of a map to the circle.
-/
import Canon.Lemmas.Analysis.CircleValued
import Canon.Lemmas.Knot.Signature.NormalPush
import Canon.Lemmas.Knot.Signature.PushCoordinates
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.EdgeFunction
import Canon.Lemmas.Surface.TypeCompact
import Canon.Knot.Complement
import Canon.Knot.SeifertMatrix
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pages around a Seifert surface

Let `F` be an oriented surface in `ℝ³` bounded by a knot `K`.  Push it along `a h ν`, where `h`
is positive on `F` off the knot and zero on it: for small `a` the pushed surfaces are oriented
surfaces of `K` that meet only in `K`, and their union is the part of a neighbourhood of `F` on
which a map to the circle, smooth off `K` and constant far away, takes values near `0`.  The
parameter `a` is the value of that map, and it grows along the normals of the pages.

## Main results

* `Knot.exists_pushField`: the field `h ν`;
* `Knot.exists_pageSurface`: a pushed surface;
* `Knot.exists_pages`: the map to the circle and its levels near `0`.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Metric AddCircle

namespace Knot

/-- A profile that is the identity on `|s| ≤ T / 4`, the constants `± 2π` on `|s| ≥ T / 2`, and
takes values of size at most `2π` and more than `T / 4` elsewhere. -/
theorem exists_profile {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ s, |s| ≤ T / 4 → b s = s) ∧
      (∀ s, T / 2 ≤ s → b s = 2 * Real.pi) ∧ (∀ s, s ≤ -(T / 2) → b s = -(2 * Real.pi)) ∧
      (∀ s, |b s| ≤ 2 * Real.pi) ∧ ∀ s, |b s| < T / 4 → b s = s := by
  set χ : ℝ → ℝ := fun s => Real.smoothTransition ((s - T / 4) / (T / 4))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have h0 : ∀ s, s ≤ T / 4 → χ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have h1 : ∀ s, T / 2 ≤ s → χ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hχ0 : ∀ s, 0 ≤ χ s := fun s => Real.smoothTransition.nonneg _
  have hχ1 : ∀ s, χ s ≤ 1 := fun s => Real.smoothTransition.le_one _
  have hpi := Real.pi_gt_three
  refine ⟨fun s => s + χ s * (2 * Real.pi - s) + χ (-s) * (-(2 * Real.pi) - s),
    (contDiff_id.add (hχ.mul (contDiff_const.sub contDiff_id))).add
      ((hχ.comp contDiff_neg).mul (contDiff_const.sub contDiff_id)),
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s => ?_, fun s hs => ?_⟩
  · rw [abs_le] at hs
    simp [h0 s hs.2, h0 (-s) (by linarith)]
  · simp [h1 s hs, h0 (-s) (by linarith)]
  · simp [h1 (-s) (by linarith), h0 s (by linarith)]
  · rcases le_or_gt s (T / 4) with h | h
    · rcases le_or_gt (-s) (T / 4) with h' | h'
      · simp only [h0 s h, h0 (-s) h', zero_mul, add_zero]
        rw [abs_le]
        constructor <;> linarith
      · simp only [h0 s h, zero_mul, add_zero]
        rcases le_or_gt (T / 2) (-s) with h'' | h''
        · rw [h1 _ h'', abs_le]
          constructor <;> linarith
        · rw [abs_le]
          constructor <;> nlinarith [hχ0 (-s), hχ1 (-s)]
    · simp only [h0 (-s) (by linarith), zero_mul, add_zero]
      rcases le_or_gt (T / 2) s with h'' | h''
      · rw [h1 _ h'', abs_le]
        constructor <;> linarith
      · rw [abs_le]
        constructor <;> nlinarith [hχ0 s, hχ1 s]
  · rcases le_or_gt s (T / 4) with h | h
    · rcases le_or_gt (-s) (T / 4) with h' | h'
      · simp [h0 s h, h0 (-s) h']
      · exfalso
        simp only [h0 s h, zero_mul, add_zero] at hs
        rw [abs_lt] at hs
        rcases le_or_gt (T / 2) (-s) with h'' | h''
        · rw [h1 _ h''] at hs
          linarith
        · nlinarith [hχ0 (-s), hχ1 (-s)]
    · exfalso
      simp only [h0 (-s) (by linarith), zero_mul, add_zero] at hs
      rw [abs_lt] at hs
      rcases le_or_gt (T / 2) s with h'' | h''
      · rw [h1 _ h''] at hs
        linarith
      · nlinarith [hχ0 s, hχ1 s]

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A smooth field with compact support that along the surface is a multiple of the normal,
positive off the knot and zero on it. -/
theorem exists_pushField (hF : IsSeifertMatrix.IsOrientedSurface K F ν) :
    ∃ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x ∈ K.carrier, v x = 0) ∧
        ∀ x ∈ F \ K.carrier, ∃ h : ℝ, 0 < h ∧ v x = h • ν x := by
  obtain ⟨⟨g, hg⟩, -, hedge, hν, -, -⟩ := hF
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 (Surface.IsOfType.compactSpace hg)
  have hedge' : ∀ p ∈ K.carrier, ∃ φ, Manifold.IsEdgeChart F K.carrier φ ∧ p ∈ φ.source := by
    intro p hp
    obtain ⟨φ, hφ, hpφ, h1, h2⟩ := hedge p hp
    exact ⟨φ, ⟨hφ, h1, h2⟩, hpφ⟩
  obtain ⟨h, hh, hh0, hhC, hhF, -⟩ := Manifold.exists_edgeFunction K.isCompact_carrier hedge'
  obtain ⟨R, hR⟩ := hFc.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun x => (χ x * h x) • ν x, (χ.contDiff.mul (contMDiff_iff_contDiff.1 hh)).smul hν,
    (χ.hasCompactSupport.mul_right).smul_right, fun x hx => by simp [hhC x hx], fun x hx => ?_⟩
  refine ⟨χ x * h x, ?_, rfl⟩
  rw [χ.one_of_mem_closedBall (closedBall_subset_closedBall
    (by have := le_abs_self R; linarith) (hR hx.1)), one_mul]
  exact lt_of_le_of_ne (hh0 x hx.1) fun h0 => hx.2 (hhF x hx.1 h0.symm)

/-- **A page.**  A small multiple of a compactly supported field that vanishes on the knot moves
an oriented surface of the knot to another one, with the transported normal. -/
theorem exists_pageSurface (hF : IsSeifertMatrix.IsOrientedSurface K F ν) (hv : ContDiff ℝ ∞ v)
    (hvK : ∀ x ∈ K.carrier, v x = 0) {L : ℝ≥0} (hL : LipschitzWith L v) {a : ℝ}
    (ha : |a| * L < 1) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (∀ x, Φ x = x + a • v x) ∧
      IsSeifertMatrix.IsOrientedSurface K (Φ '' F) (transportUnitNormal Φ ν) ∧
      Φ '' F \ K.carrier = Φ '' (F \ K.carrier) := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, h1, ho⟩ := hF
  set c : ℝ≥0 := ‖a‖₊ * L
  have hc : c < 1 := by
    rw [← NNReal.coe_lt_coe]
    simpa [c] using ha
  have hlip : ∀ u : ℝ, LipschitzWith c fun x => (Real.smoothTransition u * a) • v x := fun u =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, ← smul_sub, norm_smul, norm_mul, dist_eq_norm, NNReal.coe_mul, coe_nnnorm,
        Real.norm_of_nonneg (Real.smoothTransition.nonneg u), mul_assoc, mul_assoc]
      have hvxy : ‖v x - v y‖ ≤ L * ‖x - y‖ := by simpa [dist_eq_norm] using hL.dist_le_mul x y
      calc Real.smoothTransition u * (‖a‖ * ‖v x - v y‖) ≤ 1 * (‖a‖ * ‖v x - v y‖) :=
            mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one u) (by positivity)
        _ ≤ ‖a‖ * (L * ‖x - y‖) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left hvxy (norm_nonneg a)
  let Ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) := fun u =>
    SmoothPerturbation.diffeomorph _ (hlip u) hc (hv.const_smul _)
  have hΨ : ∀ u x, Ψ u x = x + (Real.smoothTransition u * a) • v x := fun u x => rfl
  have hdet : ∀ x, 0 < (fderiv ℝ (Ψ 1) x).det := fun x =>
    SmoothPerturbation.det_fderiv_pos_of_family (ψ := Ψ)
      (contDiff_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        contDiff_const).smul (hv.comp contDiff_snd)))
      (Diffeomorph.ext fun x => by simp [hΨ, Real.smoothTransition.zero]) 1 x
  set Φ := Ψ 1
  have hΦ : ∀ x, Φ x = x + a • v x := fun x => by rw [hΨ, Real.smoothTransition.one, one_mul]
  have hfix : ∀ x ∈ K.carrier, Φ x = x := fun x hx => by rw [hΦ, hvK x hx, smul_zero, add_zero]
  have hcar : Φ '' K.carrier = K.carrier := by
    rw [image_congr hfix, image_id']
  have hKΦ : K.mapDiffeo Φ = K :=
    Link.ext fun i t => hfix _ (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  have hvel := transportUnitNormal_velocity Φ hdet hedge h1 ho
  rw [hKΦ] at hvel
  refine ⟨Φ, hΦ, ⟨⟨g, hg.of_homeomorph (Φ.toHomeomorph.image F)⟩, ?_, fun p hp => ?_,
    contDiff_transportUnitNormal Φ hν, ?_, hvel⟩, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hxK⟩
    refine (hint x ⟨hx, fun h => hxK ?_⟩).image Φ le_rfl
    rwa [hfix x h]
  · have h := (hedge p hp).image Φ le_rfl
    rwa [hcar, hfix p hp] at h
  · rintro _ ⟨x, hx, rfl⟩
    exact norm_transportUnitNormal Φ (by rw [Φ.symm_apply_apply]; exact h1 x hx)
  · conv_lhs => rw [← hcar]
    exact (image_sdiff Φ.injective F K.carrier).symm

/-- **The pages around a Seifert surface.**  A map to the circle, smooth off the knot and constant
far away, has the surface as its level `0` and oriented surfaces of the knot as the levels near
`0`, which are regular; the map grows along their normals, and a point of the level `a` is
within a multiple of `|a|` times the distance to each point of the knot from some point of the
surface. -/
theorem exists_pages (hF : IsSeifertMatrix.IsOrientedSurface K F ν) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)) (η : ℝ), 0 < η ∧ η ≤ 1 ∧
      HasSmoothLiftsOn ψ K.carrierᶜ ∧
      (∃ R, ∀ x, R ≤ ‖x‖ → ψ x = ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi))) ∧
      F \ K.carrier = {x | x ∉ K.carrier ∧ ψ x = 0} ∧
      (∃ L : ℝ, ∀ (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)), |a| < η → x ∉ K.carrier →
        ψ x = (a : AddCircle (4 * Real.pi)) → ∀ y ∈ K.carrier,
          ∃ p ∈ F \ K.carrier, ‖x - p‖ ≤ |a| * L * ‖p - y‖) ∧
      ∀ a : ℝ, |a| < η → IsRegularValueOn ψ K.carrierᶜ (a : AddCircle (4 * Real.pi)) ∧
        ∃ Fa νa, IsSeifertMatrix.IsOrientedSurface K Fa νa ∧
          Fa \ K.carrier = {x | x ∉ K.carrier ∧ ψ x = (a : AddCircle (4 * Real.pi))} ∧
          ∀ x ∈ Fa \ K.carrier, ∀ (U : Set (EuclideanSpace ℝ (Fin 3)))
            (f : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen U → x ∈ U → ContDiffOn ℝ ∞ f U →
            (∀ y ∈ U, (f y : AddCircle (4 * Real.pi)) = ψ y) → 0 < fderiv ℝ f x (νa x) := by
  classical
  obtain ⟨v, hv, hvs, hvK, hvF⟩ := exists_pushField hF
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩ := id hF
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 (Surface.IsOfType.compactSpace hg)
  have hKc : IsClosed K.carrier := K.isCompact_carrier.isClosed
  have hperp := fun γ w hγ hd => (ho γ w hγ hd).1
  obtain ⟨η₀, hη₀, hinj⟩ := exists_pos_injOn_normalPush hFc hint hedge hν hunit hperp
  obtain ⟨L₀, hL₀⟩ := (hvs.fderiv ℝ).exists_bound_of_continuous (hv.continuous_fderiv (by simp))
  obtain ⟨B, hB⟩ := hvs.exists_bound_of_continuous hv.continuous
  have hL : LipschitzWith L₀.toNNReal v :=
    lipschitzWith_of_nnnorm_fderiv_le (hv.differentiable (by simp)) fun x => by
      rw [← norm_toNNReal]
      exact Real.toNNReal_le_toNNReal (hL₀ x)
  have hL0 : 0 ≤ L₀ := (norm_nonneg _).trans (hL₀ 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨T, hT, hT1, hTL, hTB⟩ : ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ T * L₀ ≤ 1 / 4 ∧ T * B ≤ η₀ := by
    refine ⟨min 1 (min (1 / (4 * (L₀ + 1))) (η₀ / (B + 1))), by positivity, min_le_left _ _, ?_, ?_⟩
    · refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hL0).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    · refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hB0).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
  -- the pushed points determine their parameters
  have hbound : ∀ p ∈ F \ K.carrier, ∀ s : ℝ, |s| ≤ T →
      ∃ h : ℝ, 0 < h ∧ v p = h • ν p ∧ s * h ∈ Icc (-η₀) η₀ := by
    intro p hp s hs
    obtain ⟨h, hh, hvp⟩ := hvF p hp
    refine ⟨h, hh, hvp, ?_⟩
    have h1 : h ≤ B := by
      have := hB p
      rwa [hvp, norm_smul, hunit p hp.1, mul_one, Real.norm_of_nonneg hh.le] at this
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hh]
    exact (mul_le_mul hs h1 hh.le hT.le).trans hTB
  have huniq : ∀ p ∈ F \ K.carrier, ∀ q ∈ F, ∀ s t : ℝ, |s| ≤ T → |t| ≤ T →
      p + s • v p = q + t • v q → p = q ∧ s = t := by
    intro p hp q hq s t hs ht he
    obtain ⟨h, hh, hvp, hm⟩ := hbound p hp s hs
    by_cases hqK : q ∈ K.carrier
    · exfalso
      rw [hvK q hqK, smul_zero, add_zero, hvp, smul_smul] at he
      have := @hinj (p, s * h) ⟨hp.1, hm⟩ (q, 0) ⟨hq, by simp [hη₀.le]⟩ (by simpa using he)
      exact hp.2 (by rw [(Prod.mk.inj this).1]; exact hqK)
    · obtain ⟨h', hh', hvq, hm'⟩ := hbound q ⟨hq, hqK⟩ t ht
      rw [hvp, hvq, smul_smul, smul_smul] at he
      obtain ⟨hpq, hst⟩ := Prod.mk.inj (@hinj (p, s * h) ⟨hp.1, hm⟩ (q, t * h') ⟨hq, hm'⟩ he)
      subst hpq
      have : h • ν p = h' • ν p := hvp.symm.trans hvq
      have hhh : h = h' := by
        have h2 := congrArg (fun x => inner ℝ (ν p) x) this
        simpa [inner_smul_right, real_inner_self_eq_norm_sq, hunit p hp.1] using h2
      subst hhh
      exact ⟨rfl, mul_right_cancel₀ hh.ne' hst⟩
  -- the parameter, extended by `T`
  let σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z =>
    if hz : ∃ q : EuclideanSpace ℝ (Fin 3) × ℝ,
      q.1 ∈ F \ K.carrier ∧ |q.2| < T ∧ z = q.1 + q.2 • v q.1 then hz.choose.2 else T
  have hσ : ∀ p ∈ F \ K.carrier, ∀ s : ℝ, |s| < T → σ (p + s • v p) = s := by
    intro p hp s hs
    have hz : ∃ q : EuclideanSpace ℝ (Fin 3) × ℝ,
        q.1 ∈ F \ K.carrier ∧ |q.2| < T ∧ p + s • v p = q.1 + q.2 • v q.1 :=
      ⟨(p, s), hp, hs, rfl⟩
    simp only [σ, dif_pos hz]
    obtain ⟨hq, ht, he⟩ := hz.choose_spec
    exact (huniq p hp _ hq.1 s _ hs.le ht.le he).2.symm
  have hσ' : ∀ z, σ z = T ∨ ∃ p ∈ F \ K.carrier, |σ z| < T ∧ z = p + σ z • v p := by
    intro z
    by_cases hz : ∃ q : EuclideanSpace ℝ (Fin 3) × ℝ,
        q.1 ∈ F \ K.carrier ∧ |q.2| < T ∧ z = q.1 + q.2 • v q.1
    · simp only [σ, dif_pos hz]
      exact Or.inr ⟨_, hz.choose_spec.1, hz.choose_spec.2⟩
    · exact Or.inl (dif_neg hz)
  obtain ⟨b, hb, hb1, hb2, hb3, hbabs, hbinv⟩ := exists_profile hT hT1
  set ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi) :=
    fun z => ((b (σ z) : ℝ) : AddCircle (4 * Real.pi))
  have hlevel : ∀ a : ℝ, |a| < T / 4 → ∀ z, ψ z = (a : AddCircle (4 * Real.pi)) →
      ∃ p ∈ F \ K.carrier, z = p + a • v p := by
    intro a ha z hz
    have hpi := Real.pi_gt_three
    have h1 : b (σ z) = a := by
      refine eq_of_coe_eq_of_abs_sub_lt hz ?_
      rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
      calc |b (σ z) - a| ≤ |b (σ z)| + |a| := abs_sub _ _
        _ < 4 * Real.pi := by linarith [hbabs (σ z)]
    have h2 : σ z = a := by rw [← hbinv (σ z) (by rwa [h1]), h1]
    rcases hσ' z with h | ⟨p, hp, -, hpz⟩
    · rw [h] at h2
      linarith [le_abs_self a]
    · exact ⟨p, hp, by rw [← h2]; exact hpz⟩
  have hψval : ∀ p ∈ F \ K.carrier, ∀ a : ℝ, |a| ≤ T / 4 →
      ψ (p + a • v p) = (a : AddCircle (4 * Real.pi)) := fun p hp a ha => by
    show ((b (σ (p + a • v p)) : ℝ) : AddCircle (4 * Real.pi)) = _
    rw [hσ p hp a (by linarith), hb1 a ha]
  -- the pages
  have hTa : ∀ a : ℝ, |a| < T → |a| * L₀ ≤ 1 / 4 := fun a ha =>
    (mul_le_mul_of_nonneg_right ha.le hL0).trans hTL
  have hpage : ∀ a : ℝ, |a| < T →
      ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
        (∀ x, Φ x = x + a • v x) ∧
        IsSeifertMatrix.IsOrientedSurface K (Φ '' F) (transportUnitNormal Φ ν) ∧
        Φ '' F \ K.carrier = Φ '' (F \ K.carrier) := fun a ha =>
    exists_pageSurface hF hv hvK hL (by
      rw [Real.coe_toNNReal L₀ hL0]
      exact (hTa a ha).trans_lt (by norm_num))
  have hcoord : ∀ p ∈ F \ K.carrier, ∀ a : ℝ, |a| < T → ∀ (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3,
      𝓡 3⟯ EuclideanSpace ℝ (Fin 3)), (∀ x, Φ x = x + a • v x) →
      ∃ (W : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ),
        IsOpen W ∧ Φ p ∈ W ∧ ContDiffOn ℝ ∞ f W ∧ f (Φ p) = a ∧ (∀ z ∈ W, σ z = f z) ∧
        0 < fderiv ℝ f (Φ p) (transportUnitNormal Φ ν (Φ p)) := by
    intro p hp a ha Φ hΦ
    obtain ⟨h, hh, hvp⟩ := hvF p hp
    obtain ⟨W, f, hW, hpW, hf, hfa, hfW, hpos⟩ := exists_pushCoordinate hKc hint hperp hv Φ hΦ hp
      (hunit p hp.1) hh hvp
      ((mul_le_mul_of_nonneg_left (hL₀ p) (abs_nonneg a)).trans (hTa a ha))
    refine ⟨W ∩ f ⁻¹' Ioo (-T) T, f, hf.continuousOn.isOpen_inter_preimage hW isOpen_Ioo,
      ⟨hpW, by rw [mem_preimage, hfa]; exact abs_lt.1 ha⟩, hf.mono inter_subset_left, hfa,
      fun z hz => ?_, hpos⟩
    obtain ⟨q, hq, hzq⟩ := hfW z hz.1
    have := hσ q hq (f z) (abs_lt.2 hz.2)
    rwa [← hzq] at this
  -- a compact set outside which the map is constant
  set C₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.1 + q.2 • v q.1) '' (F ×ˢ Icc (-(T / 2)) (T / 2))
  have hC₀ : IsCompact C₀ := (hFc.prod isCompact_Icc).image
    (continuous_fst.add (continuous_snd.smul (hv.continuous.comp continuous_fst)))
  have hout : ∀ z ∉ C₀, ψ z = ((2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) := by
    intro z hz
    have hbT : b T = 2 * Real.pi := hb2 T (by linarith)
    rcases hσ' z with h | ⟨p, hp, -, hpz⟩
    · show ((b (σ z) : ℝ) : AddCircle (4 * Real.pi)) = _
      rw [h, hbT]
    · show ((b (σ z) : ℝ) : AddCircle (4 * Real.pi)) = _
      have hout : ¬(-(T / 2) ≤ σ z ∧ σ z ≤ T / 2) := fun h =>
        hz ⟨(p, σ z), ⟨hp.1, h⟩, hpz.symm⟩
      rw [not_and_or, not_le, not_le] at hout
      rcases hout with h | h
      · rw [hb3 _ h.le, ← AddCircle.coe_add_period (4 * Real.pi) (-(2 * Real.pi))]
        congr 1
        ring
      · rw [hb2 _ h.le]
  have hsmooth : HasSmoothLiftsOn ψ K.carrierᶜ := by
    intro z hzK
    by_cases hz : z ∈ C₀
    · obtain ⟨⟨p, a⟩, ⟨hp, ha⟩, rfl⟩ := hz
      have hpK : p ∉ K.carrier := fun h => hzK (by simpa [hvK p h] using h)
      have haT : |a| < T := abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
      obtain ⟨Φ, hΦ, -, -⟩ := hpage a haT
      obtain ⟨W, f, hW, hpW, hf, -, hσf, -⟩ := hcoord p ⟨hp, hpK⟩ a haT Φ hΦ
      rw [hΦ] at hpW
      exact ⟨W, hW, hpW, fun y => b (f y), hb.comp_contDiffOn hf, fun y hy => by
        show _ = ((b (σ y) : ℝ) : AddCircle (4 * Real.pi))
        rw [hσf y hy]⟩
    · exact ⟨C₀ᶜ, hC₀.isClosed.isOpen_compl, hz, fun _ => 2 * Real.pi, contDiffOn_const,
        fun y hy => (hout y hy).symm⟩
  have hgrow : ∀ a : ℝ, |a| < T / 4 → ∀ (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3,
      𝓡 3⟯ EuclideanSpace ℝ (Fin 3)), (∀ x, Φ x = x + a • v x) → ∀ p ∈ F \ K.carrier,
      ∀ (U : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen U →
        Φ p ∈ U → ContDiffOn ℝ ∞ f U →
        (∀ y ∈ U, (f y : AddCircle (4 * Real.pi)) = ψ y) →
        0 < fderiv ℝ f (Φ p) (transportUnitNormal Φ ν (Φ p)) := by
    intro a ha Φ hΦ p hp U f hU hxU hf hfψ
    obtain ⟨W, s, hW, hpW, hs, hsa, hσs, hpos⟩ := hcoord p hp a (by linarith) Φ hΦ
    set W' := W ∩ s ⁻¹' Ioo (-(T / 4)) (T / 4)
    have hW' : IsOpen W' := hs.continuousOn.isOpen_inter_preimage hW isOpen_Ioo
    have hpW' : Φ p ∈ W' := ⟨hpW, by rw [mem_preimage, hsa]; exact abs_lt.1 ha⟩
    rw [fderiv_eq_of_lifts hU hxU hf hfψ hW' hpW' (hs.mono inter_subset_left) fun y hy => by
      show _ = ((b (σ y) : ℝ) : AddCircle (4 * Real.pi))
      rw [hσs y hy.1, hb1 _ (abs_lt.2 hy.2).le]]
    exact hpos
  refine ⟨ψ, T / 4, by positivity, by linarith, hsmooth, ?_, ?_,
    ⟨L₀, fun a x ha _ hxa y hy => ?_⟩, fun a ha => ?_⟩
  · obtain ⟨R, hR⟩ := hC₀.isBounded.subset_closedBall 0
    refine ⟨R + 1, fun x hx => hout x fun h => ?_⟩
    have := mem_closedBall_zero_iff.1 (hR h)
    linarith
  · ext x
    constructor
    · intro hx
      have := hψval x hx 0 (by rw [abs_zero]; positivity)
      rw [zero_smul, add_zero, AddCircle.coe_zero] at this
      exact ⟨hx.2, this⟩
    · rintro ⟨-, hx⟩
      obtain ⟨p, hp, rfl⟩ := hlevel 0 (by simp [hT]) x (by rw [AddCircle.coe_zero]; exact hx)
      rwa [zero_smul, add_zero]
  · obtain ⟨p, hp, rfl⟩ := hlevel a ha x hxa
    refine ⟨p, hp, ?_⟩
    have hdist := hL.dist_le_mul p y
    rw [dist_eq_norm, dist_eq_norm, hvK y hy, sub_zero, Real.coe_toNNReal L₀ hL0] at hdist
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdist (abs_nonneg a)
  · obtain ⟨Φ, hΦ, hsurf, hdiff⟩ := hpage a (by linarith)
    refine ⟨fun x hxK hxa U f hU hxU hf hfψ h0 => ?_, Φ '' F, transportUnitNormal Φ ν, hsurf, ?_,
      ?_⟩
    · obtain ⟨p, hp, hxp⟩ := hlevel a ha x hxa
      rw [← hΦ] at hxp
      subst hxp
      have := hgrow a ha Φ hΦ p hp U f hU hxU hf hfψ
      rw [h0] at this
      simp at this
    · rw [hdiff]
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hmem : Φ p ∈ Φ '' F \ K.carrier := hdiff ▸ mem_image_of_mem Φ hp
        exact ⟨hmem.2, by rw [hΦ]; exact hψval p hp a ha.le⟩
      · rintro ⟨-, hxa⟩
        obtain ⟨p, hp, rfl⟩ := hlevel a ha x hxa
        exact ⟨p, hp, hΦ p⟩
    · intro x hx U f hU hxU hf hfψ
      rw [hdiff] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact hgrow a ha Φ hΦ p hp U f hU hxU hf hfψ

end Knot
