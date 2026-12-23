/-
A strip that crosses a positive annulus outwards ends along the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.StripSign
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.PositiveTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.PositiveTwist

/-!
# The direction of a strip across an annulus

A strip of a page, turned with the pages, is a local diffeomorphism, so it preserves orientation
everywhere or nowhere.  A strip that crosses a positive annulus outwards, with its second coordinate
along the angle, therefore runs with the binding at its end `1`.

## Main results

* `FurtherProofs.ContactClass.IsTwistAnnulus.pos_of_straight_end`: the direction.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact
open HeegaardFloer.IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}
  {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {F : ℝ × ℝ → M} {O : Set (ℝ × ℝ)}

/-- The strip `F` turned with the pages. -/
def turnedStrip (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (F : ℝ × ℝ → M) (p : ℝ × ℂ) : M :=
  H p.2.im (F (p.2.re, p.1))

/-- A turned strip is smooth. -/
theorem contMDiffAt_turnedStrip
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2) (hO : IsOpen O)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F O) {p : ℝ × ℂ} (hp : (p.2.re, p.1) ∈ O) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (turnedStrip H F) p := by
  refine (hHs _).comp (f := fun q : ℝ × ℂ => (q.2.im, F (q.2.re, q.1))) p
    ((Complex.imCLM.comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ)).contDiff.contMDiff.contMDiffAt.prodMk ?_)
  exact ContMDiffAt.comp (g := F) (f := fun q : ℝ × ℂ => (q.2.re, q.1)) p
    (hF.contMDiffAt (hO.mem_nhds hp)) ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
      (ContinuousLinearMap.fst ℝ ℝ ℂ)).contDiff.contMDiff.contMDiffAt

variable (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
  (hH : IsPageTurn L π fun t => (H t).toHomeomorph) (hO : IsOpen O)
  (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F O)

include hHs hH hO hF

/-- The angle of a turned strip grows with the time. -/
theorem mfderiv_angle_turnedStrip
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπF : ∀ p ∈ O, π (F p) = -1 ∧ F p ∉ ⋃ i, range (L i)) {p : ℝ × ℝ} (hp : p ∈ O) (v : ℝ × ℂ) :
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (F p))
      ((show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (turnedStrip H F) (p.2, (p.1 : ℂ))) v) =
        -(Complex.I * (v.2.im : ℂ)) := by
  set P : ℝ × ℂ := (p.2, (p.1 : ℂ))
  have hPO : (P.2.re, P.1) ∈ O := hp
  have hΦP : turnedStrip H F P = F p := by
    show H ((p.1 : ℂ)).im (F (((p.1 : ℂ)).re, p.2)) = F p
    rw [Complex.ofReal_im, Complex.ofReal_re]
    exact hH.2.1 _
  have hturn : π ∘ turnedStrip H F =ᶠ[𝓝 P] fun q => -Complex.exp ((q.2.im : ℂ) * Complex.I) := by
    filter_upwards [(hO.preimage (f := fun q : ℝ × ℂ => (q.2.re, q.1)) (by fun_prop)).mem_nhds hPO]
      with q hq
    obtain ⟨hπq, hBq⟩ := hπF _ hq
    show π ((H q.2.im).toHomeomorph (F (q.2.re, q.1))) = _
    rw [hH.2.2.2 _ _ hBq, hπq, Circle.coe_exp]
    ring
  have hexp : ∀ Q : ℝ × ℂ, HasFDerivAt (fun q : ℝ × ℂ => -Complex.exp ((q.2.im : ℂ) * Complex.I))
      (-(Complex.exp ((Q.2.im : ℂ) * Complex.I) • (Complex.I • (Complex.ofRealCLM.comp
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))))) Q := fun Q =>
    ((((Complex.ofRealCLM.comp (Complex.imCLM.comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ))).hasFDerivAt).mul_const Complex.I).cexp).neg
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) (π ∘ turnedStrip H F) P
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (turnedStrip H F P)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (turnedStrip H F) P)) :=
    ((hsm (turnedStrip H F P) (by rw [hΦP]; exact (hπF p hp).2)).1.mdifferentiableAt
      (by simp)).hasMFDerivAt.comp P
      ((contMDiffAt_turnedStrip hHs hO hF hPO).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := hasMFDerivAt_unique hc ((hexp P).hasMFDerivAt.congr_of_eventuallyEq hturn)
  rw [hΦP] at h1
  refine (DFunLike.congr_fun h1 v).trans ?_
  show -(Complex.exp ((P.2.im : ℂ) * Complex.I) • (Complex.I • ((v.2.im : ℝ) : ℂ))) = _
  simp [P]

/-- Along the page the differential of a turned strip is that of the strip. -/
theorem mfderiv_turnedStrip_ofReal {p : ℝ × ℝ} (hp : p ∈ O) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (turnedStrip H F) (p.2, (p.1 : ℂ)) (v.2, (v.1 : ℂ)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p v := by
  let emb : ℝ × ℝ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hrest : turnedStrip H F ∘ emb = F := funext fun q => by
    show H ((q.1 : ℂ)).im (F (((q.1 : ℂ)).re, q.2)) = F q
    rw [Complex.ofReal_im, Complex.ofReal_re]
    exact hH.2.1 _
  have h1 := mfderiv_comp_apply p (g := turnedStrip H F) (f := emb)
    ((contMDiffAt_turnedStrip hHs hO hF (p := emb p) hp).mdifferentiableAt (by simp))
    emb.differentiableAt.mdifferentiableAt v
  rw [hrest, mfderiv_eq_fderiv, emb.fderiv] at h1
  exact h1.symm

/-- A turned strip is a local diffeomorphism at time `0`. -/
theorem bijective_mfderiv_turnedStrip
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hd : ∀ p ∈ O, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p))
    (hπF : ∀ p ∈ O, π (F p) = -1 ∧ F p ∉ ⋃ i, range (L i)) {p : ℝ × ℝ} (hp : p ∈ O) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (turnedStrip H F) (p.2, (p.1 : ℂ))) := by
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (turnedStrip H F) (p.2, (p.1 : ℂ))
  have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
    have h1 := mfderiv_angle_turnedStrip hHs hH hO hF hsm hπF hp v
    have him : v.2.im = 0 := by
      have h2 : (0 : ℂ) = -(Complex.I * (v.2.im : ℂ)) :=
        (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (F p))).symm.trans ((congrArg _ hv).symm.trans h1)
      simpa using h2
    have hv' : ((v.1, ((v.2.re : ℝ) : ℂ)) : ℝ × ℂ) = v :=
      Prod.ext rfl (Complex.ext rfl (by simp [him]))
    have h3 := mfderiv_turnedStrip_ofReal hHs hH hO hF hp (v.2.re, v.1)
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p (v.2.re, v.1) = 0 :=
      h3.symm.trans ((congrArg D hv').trans hv)
    have h5 : ((v.2.re, v.1) : ℝ × ℝ) = 0 := (injective_iff_map_eq_zero _).1 (hd p hp) _ h4
    obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
    exact hv'.symm.trans (Prod.ext h7 (congrArg Complex.ofReal h6))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

omit hHs hH hO hF

/-- Near a straight end a turned strip is a turned end in the tube. -/
theorem turnedStrip_eventuallyEq_end (htube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
      H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    {i : Fin n} {t c k δ : ℝ} (hδ : 0 < δ) (hk : 0 < k) (hk' : k * δ ≤ 1)
    (h₁ : ∀ s ∈ Ioo (1 - δ) 1, ∀ u ∈ Ioo (-1 : ℝ) 1,
      F (s, u) = T i (t + c * u, ((-(k * (1 - s)) : ℝ) : ℂ))) :
    turnedStrip H F =ᶠ[𝓝 ((0, ((1 - δ / 2 : ℝ) : ℂ)) : ℝ × ℂ)] T i ∘ turnedEnd t c (-k) k := by
  filter_upwards [((isOpen_Ioo.prod isOpen_Ioo).preimage
    (f := fun q : ℝ × ℂ => (q.2.re, q.1)) (by fun_prop)).mem_nhds
    (show ((((1 - δ / 2 : ℝ) : ℂ)).re, (0 : ℝ)) ∈ Ioo (1 - δ) 1 ×ˢ Ioo (-1 : ℝ) 1 from
      ⟨⟨by rw [Complex.ofReal_re]; linarith, by rw [Complex.ofReal_re]; linarith⟩,
        by norm_num⟩)] with q hq
  have hq1 : |-k + k * q.2.re| ≤ 1 := abs_le.2 ⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩
  show H q.2.im (F (q.2.re, q.1)) = _
  rw [h₁ _ hq.1 _ hq.2, show -(k * (1 - q.2.re)) = -k + k * q.2.re by ring,
    htube i (t + c * q.1, _) (by rwa [Complex.norm_real]), Circle.coe_exp]
  rfl

/-- **The direction of a strip across an annulus.**  A strip that crosses a positive annulus
outwards, with its second coordinate along the angle, runs with the binding at the end `1`. -/
theorem IsTwistAnnulus.pos_of_straight_end [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {A : ℂ → M} (hA : IsTwistAnnulus o L π A) {δ e : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < e)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F (Ioo 0 1 ×ˢ Ioo (-1) 1))
    (hd : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p))
    (hπF : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, π (F p) = -1 ∧ F p ∉ ⋃ i, range (L i))
    (hmid : ∀ᶠ p : ℝ × ℝ in 𝓝 (1 / 2, 0),
      F p = A ((3 * p.1 : ℝ) * Complex.exp ((e * p.2 : ℝ) * Complex.I)))
    {i : Fin n} {t c k : ℝ} (hc : c ≠ 0) (hk : 0 < k) (hk' : k * δ ≤ 1)
    (h₁ : ∀ s ∈ Ioo (1 - δ) 1, ∀ u ∈ Ioo (-1 : ℝ) 1,
      F (s, u) = T i (t + c * u, ((-(k * (1 - s)) : ℝ) : ℂ))) : 0 < c := by
  obtain ⟨H, hHs, -, hH, htube⟩ := exists_pageTurn hsm hπ
  set O : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  by_contra hc'
  have hc0 : c < 0 := lt_of_le_of_ne (not_lt.1 hc') hc
  -- at the end the turned strip preserves orientation
  set s₁ := 1 - δ / 2 with hs₁
  have hs₁O : ((s₁, 0) : ℝ × ℝ) ∈ O := ⟨⟨by linarith, by linarith⟩, by norm_num⟩
  have hend := turnedStrip_eventuallyEq_end htube hδ hk hk' h₁
  have hd₁ : k * (-k + k * s₁) < 0 := by rw [hs₁]; nlinarith [mul_pos hk hδ]
  have hpos₁ := (preservesAt_iff_of_turnedEnd hT hend (mul_ne_zero hc hd₁.ne)).2
    (mul_pos_of_neg_of_neg hc0 hd₁)
  -- so it does in the middle
  have hhalf : ((1 / 2, 0) : ℝ × ℝ) ∈ O := ⟨by norm_num, by norm_num⟩
  let g : ℝ × ℝ → ℝ × ℂ := fun p => (p.2, (p.1 : ℂ))
  have hV : IsPreconnected (g '' O) :=
    ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1)).isPreconnected.image g
      (by fun_prop)
  have hmid₁ := Manifold.Orientation.PreservesAt.of_isPreconnected hV
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact (contMDiffAt_turnedStrip hHs hO hF (p := g p) hp).of_le (by simp))
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact bijective_mfderiv_turnedStrip hHs hH hO hF hsm hd hπF hp)
    (mem_image_of_mem g hs₁O) hpos₁ (mem_image_of_mem g hhalf)
  -- the frame of the annulus
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (turnedStrip H F) (g (1 / 2, 0))
  let DA : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A (3 / 2)
  let DF : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F (1 / 2, 0)
  have hz : 1 / 2 < ‖(3 / 2 : ℂ)‖ ∧ ‖(3 / 2 : ℂ)‖ < 3 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  let m : ℝ × ℝ → ℂ := fun p => (3 * p.1 : ℝ) * Complex.exp ((e * p.2 : ℝ) * Complex.I)
  have hm0 : m (1 / 2, 0) = 3 / 2 := by simp [m]; norm_num
  have hm : ∃ E : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt m E (1 / 2, 0) ∧ E (1, 0) = (3 : ℝ) • (1 : ℂ) ∧
      E (0, 1) = (3 / 2 * e : ℝ) • Complex.I := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((3 * p.1 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (1 / 2, 0) :=
      Complex.ofRealCLM.hasFDerivAt.comp _ (hasFDerivAt_fst.const_mul 3)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => Complex.exp ((e * p.2 : ℝ) * Complex.I)) _ (1 / 2, 0) :=
      ((Complex.ofRealCLM.hasFDerivAt.comp (1 / 2, 0)
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul e)).mul_const Complex.I).cexp
    refine ⟨_, h1.mul h2, ?_, ?_⟩
    · simp
    · simp
      ring
  obtain ⟨E, hE, hE1, hE2⟩ := hm
  have hx : F (1 / 2, 0) = A (3 / 2) := hmid.self_of_nhds.trans (congrArg A hm0)
  have hFA : ∀ v, DF v = DA (E v) := fun v => by
    have hAd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) A (m (1 / 2, 0)) := by
      rw [hm0]
      exact (hA.contMDiffOn.contMDiffAt (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds hz)).mdifferentiableAt (by simp)
    have h1 := ((hAd.hasMFDerivAt.comp _ hE.hasMFDerivAt).congr_of_eventuallyEq hmid).mfderiv
    rw [hm0] at h1
    exact DFunLike.congr_fun h1 v
  have hD1 : D (0, 1) = (3 : ℝ) • DA 1 := by
    have h1 := mfderiv_turnedStrip_ofReal hHs hH hO hF hhalf (1, 0)
    exact ((congrArg D (Prod.ext rfl Complex.ofReal_one.symm)).trans h1).trans
      ((hFA _).trans ((congrArg DA hE1).trans (map_smul DA _ _)))
  have hD0 : D (1, 0) = (3 / 2 * e : ℝ) • DA Complex.I := by
    have h1 := mfderiv_turnedStrip_ofReal hHs hH hO hF hhalf (0, 1)
    exact ((congrArg D (Prod.ext rfl Complex.ofReal_zero.symm)).trans h1).trans
      ((hFA _).trans ((congrArg DA hE2).trans (map_smul DA _ _)))
  let De : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearEquiv.ofBijective D.toLinearMap
    (bijective_mfderiv_turnedStrip hHs hH hO hF hsm hd hπF hhalf)
  have hw : ∀ i, IsUnit ((![1 / 3, (3 / 2 * e)⁻¹, 1] : Fin 3 → ℝ) i) := fun i => by
    rw [isUnit_iff_ne_zero]
    fin_cases i <;> simp [he.ne']
  let b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ((Manifold3.realComplexBasis.reindex (Equiv.swap 0 1)).isUnitSMul hw).map De
  have hb : ∀ i, b i = (![1 / 3, (3 / 2 * e)⁻¹, 1] : Fin 3 → ℝ) i •
      D (Manifold3.realComplexBasis (Equiv.swap 0 1 i)) := fun i => by
    simp only [b, Basis.map_apply, Basis.isUnitSMul_apply, Basis.reindex_apply, Equiv.symm_swap,
      map_smul]
    rfl
  have hb0 : b 0 = DA 1 := by
    rw [hb, Equiv.swap_apply_left, Manifold3.realComplexBasis_one, hD1, smul_smul]
    norm_num
  have hb1 : b 1 = DA Complex.I := by
    rw [hb, Equiv.swap_apply_right, Manifold3.realComplexBasis_zero, hD0, smul_smul]
    show ((3 / 2 * e)⁻¹ * (3 / 2 * e)) • _ = _
    rw [inv_mul_cancel₀ (by positivity), one_smul]
  have hb2 : b 2 = D (0, Complex.I) := by
    rw [hb, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Manifold3.realComplexBasis_two]
    exact one_smul ℝ _
  have hfor : ∀ x, F (1 / 2, 0) = x →
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x) (b 2) =
        -Complex.I := by
    rintro _ rfl
    rw [hb2]
    exact (mfderiv_angle_turnedStrip hHs hH hO hF hsm hπF hhalf (0, Complex.I)).trans (by simp)
  have hor : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      o.toFun (A (3 / 2)) := by
    have hre : ∀ i : Fin 3, b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm i) = b i := fun i => by
      rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    refine hA.orientation_eq (3 / 2) hz.1 hz.2
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)) ((hre 0).trans hb0)
      ((hre 1).trans hb1) ?_
    have h1 := (congrArg (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (A (3 / 2))) (hre 2)).trans (hfor _ hx)
    have h2 : π (A (3 / 2)) = -1 := by
      rw [← hx]
      exact (hπF _ hhalf).1
    have h3 : (starRingEnd ℂ (π (A (3 / 2))) * -Complex.I).im = 1 := by rw [h2]; simp
    exact lt_of_lt_of_eq one_pos (h3.symm.trans
      (congrArg (fun w : ℂ => (starRingEnd ℂ (π (A (3 / 2))) * w).im) h1.symm))
  -- the two frames have different signs
  have hposA : ∀ x, x = A (3 / 2) → ∀ u v w : EuclideanSpace ℝ (Fin 3),
      IsPositiveTriple o x u v w → 0 < b.det ![u, v, w] := by
    rintro _ rfl u v w h
    exact (isPositiveTriple_iff (x := A (3 / 2)) (b := b) hor).1 h
  have htriple := isPositiveTriple_of_preservesAt hmid₁ (u := (1, 0)) (v := (0, 1))
    (w := (0, Complex.I)) (by
      rw [show (![(1, 0), (0, 1), (0, Complex.I)] : Fin 3 → ℝ × ℂ) = Manifold3.realComplexBasis by
        funext i
        fin_cases i
        exacts [Manifold3.realComplexBasis_zero.symm, Manifold3.realComplexBasis_one.symm,
          Manifold3.realComplexBasis_two.symm], Basis.det_self]
      exact one_pos)
  have hΦx : turnedStrip H F (g (1 / 2, 0)) = A (3 / 2) := by
    rw [← hx]
    show H (((1 / 2 : ℝ) : ℂ)).im (F ((((1 / 2 : ℝ) : ℂ)).re, 0)) = _
    rw [Complex.ofReal_im, Complex.ofReal_re]
    exact hH.2.1 _
  have hdet := hposA _ hΦx (D (1, 0)) (D (0, 1)) (D (0, Complex.I)) htriple
  rw [hD0, hD1, ← hb0, ← hb1, ← hb2, Basis.det_apply, Matrix.det_fin_three] at hdet
  simp [Basis.toMatrix_apply] at hdet
  nlinarith

end FurtherProofs.ContactClass

end
