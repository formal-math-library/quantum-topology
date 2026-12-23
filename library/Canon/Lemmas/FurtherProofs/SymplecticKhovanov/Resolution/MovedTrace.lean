/-
Images of resolutions under diffeomorphisms.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.SphereBundle
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.MoserPath
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Moved
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ProperImage

/-!
# Diffeomorphisms move resolutions

The product of a diffeomorphism of a Hermitian space with a dilation of the planes carries a
submanifold of the shape of a resolution to another one.

## Main results

* `SymplecticKhovanov.IsTrace.image`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d N : ℕ}

/-- The product at a point. -/
theorem planesMap_planePoint (s : ℝ) (f : E → E) (y : E) (ζ : Fin N → ℂ) :
    planesMap f s (planePoint y ζ) = planePoint (f y) (s • ζ) := rfl

/-- The dilations of the corners. -/
theorem smul_corner (s r : ℝ) (S : Fin N → Bool) : s • corner r S = corner (s * r) S :=
  funext fun k => by
    simp only [corner, Pi.smul_apply]
    split_ifs <;> simp [mul_assoc]

/-- The product of inverse maps. -/
theorem planesMap_planesMap {s : ℝ} (hs : s ≠ 0) {f f' : E → E} (h : LeftInverse f' f)
    (p : PlaneSpace E N) : planesMap f' s⁻¹ (planesMap f s p) = p :=
  WithLp.ofLp_injective 2 (Prod.ext (h p.fst) (inv_smul_smul₀ hs p.snd))

/-- The derivative of the product. -/
theorem fderiv_planesMap (s : ℝ) {f : E → E} {p : PlaneSpace E N}
    (hf : DifferentiableAt ℝ f p.fst) (v : PlaneSpace E N) :
    fderiv ℝ (planesMap f s) p v = WithLp.toLp 2 (fderiv ℝ f p.fst v.fst, s • v.snd) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E (EuclideanSpace ℂ (Fin N))).symm
  have h1 := hf.hasFDerivAt.comp p (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt
  have h2 := (s • WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt (x := p)
  have h3 : HasFDerivAt (planesMap f s) _ p := e.hasFDerivAt.comp p (h1.prodMk h2)
  rw [h3.fderiv]
  rfl

/-- A smooth family of products. -/
theorem contDiff_planesMap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : P → ℝ}
    {f : P → E → E} (hs : ContDiff ℝ ∞ s) (hf : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ fun q : P × PlaneSpace E N => planesMap (f q.1) (s q.1) q.2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E (EuclideanSpace ℂ (Fin N))).symm.contDiff.comp
    ((hf.comp (contDiff_fst.prodMk (contDiff_withLp_fst.comp contDiff_snd))).prodMk
      ((hs.comp contDiff_fst).smul (contDiff_withLp_snd.comp contDiff_snd)))

/-- The product of a smooth map with a dilation is smooth. -/
theorem contDiff_planesMap_const (s : ℝ) {f : E → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planesMap f s : PlaneSpace E N → PlaneSpace E N) :=
  (contDiff_planesMap (P := ℝ) (s := fun _ => s) (f := fun _ => f) contDiff_const
    (hf.comp contDiff_snd)).comp (contDiff_prodMk_right 0)

/-- The derivative of the product is injective. -/
theorem eq_zero_of_fderiv_planesMap {s : ℝ} (hs : s ≠ 0) {f f' : E → E} (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f') (h : LeftInverse f' f) {p v : PlaneSpace E N}
    (hv : fderiv ℝ (planesMap f s) p v = 0) : v = 0 := by
  rw [← SeidelSmith.fderiv_fderiv_of_leftInverse
    ((contDiff_planesMap_const s⁻¹ hf').differentiable (by simp))
    ((contDiff_planesMap_const s hf).differentiable (by simp)) (planesMap_planesMap hs h) p v, hv,
    map_zero]

variable [FiniteDimensional ℂ E] {K : Set E} {L : (Fin N → Bool) → Set E} {V : Set (PlaneSpace E N)}
  {r s : ℝ} {f f' : E → E} (h : IsTrace d K L V r) (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
  (h₁ : LeftInverse f' f) (h₂ : LeftInverse f f') (hs : 0 < s)
include h hf hf' h₁ h₂ hs

/-- The image of a resolution is a closed submanifold. -/
theorem IsTrace.isSubmanifold_image : HigherBord.IsSubmanifold (d + N) (planesImage f s V) ∧
    IsClosed (planesImage f s V) ∧ ∀ p ∈ V, tangent (planesImage f s V) (planesMap f s p) =
      (tangent V p).map (fderiv ℝ (planesMap f s) p : PlaneSpace E N →ₗ[ℝ] PlaneSpace E N) := by
  have : FiniteDimensional ℝ (PlaneSpace E N) := FiniteDimensional.complexToReal _
  have hg := contDiff_planesMap_const (N := N) s hf
  have hg' := contDiff_planesMap_const (N := N) s⁻¹ hf'
  have hi := planesMap_planesMap (N := N) hs.ne' h₁
  have hi' := planesMap_planesMap (N := N) (inv_ne_zero hs.ne') h₂
  rw [inv_inv] at hi'
  have h3 := isSubmanifold_image_of_isCompact_preimage h.isSubmanifold hg
    (LeftInverse.injective hi).injOn
    (fun p _ v _ => eq_zero_of_fderiv_planesMap hs.ne' hf hf' h₁) fun R => by
      rw [← image_eq_preimage_of_inverse hi' hi]
      exact ((isCompact_closedBall 0 R).image hg'.continuous).inter_left h.isClosed
  exact ⟨h3.1, h3.2.1, h3.2.2.1⟩

/-- **Diffeomorphisms move resolutions.** -/
theorem IsTrace.image :
    IsTrace d (f '' K) (fun S => f '' L S) (planesImage f s V) (s * r) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal _
  have hg := contDiff_planesMap_const (N := N) s hf
  have hg' := contDiff_planesMap_const (N := N) s⁻¹ hf'
  have hi := planesMap_planesMap (N := N) hs.ne' h₁
  have hi' := planesMap_planesMap (N := N) (inv_ne_zero hs.ne') h₂
  rw [inv_inv] at hi'
  obtain ⟨h3, h4, h5⟩ := h.isSubmanifold_image hf hf' h₁ h₂ hs
  have hD := SeidelSmith.fderiv_fderiv_of_leftInverse (hg'.differentiable (by simp))
    (hg.differentiable (by simp)) hi
  have hd (p v : PlaneSpace E N) : fderiv ℝ (planesMap f s) p v = _ :=
    fderiv_planesMap s (hf.differentiable (by simp) _) v
  have hc (p : PlaneSpace E N) (k : Fin N) : (planesMap f s p).snd k = s • p.snd k := rfl
  have hn (z : ℂ) : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  have hle {x y : ℝ} : s * x ≤ s * y ↔ x ≤ y := mul_le_mul_iff_right₀ hs
  have hmem (y : E) (ζ : Fin N → ℂ) {A : Set E} (hA : planePoint (f' y) ζ ∈ V ↔ f' y ∈ A) :
      planePoint y (s • ζ) ∈ planesImage f s V ↔ y ∈ f '' A := by
    rw [planesImage, image_eq_preimage_of_inverse hi hi', image_eq_preimage_of_inverse h₁ h₂,
      mem_preimage, mem_preimage, planesMap_planePoint, inv_smul_smul₀ hs.ne', hA]
  have hu (p : PlaneSpace E N) (k : Fin N) (z : ℂ)
      (hz : planePoint p.fst (update p.snd k z) ∈ V) : planePoint (planesMap f s p).fst
        (update (planesMap f s p).snd k (s • z)) ∈ planesImage f s V := by
    refine ⟨_, hz, ?_⟩
    rw [planesMap_planePoint]
    exact congrArg (planePoint (f p.fst)) (funext fun l => by
      rcases eq_or_ne l k with rfl | hl
      · simp
      · simp [hl, planesMap])
  refine ⟨h3, h4, ?_, ?_, ?_, ?_, mul_pos hs h.pos, ?_, ?_, ?_, ?_, fun y => ?_, fun S y => ?_⟩
  · have h6 : WithLp.fst '' (planesImage f s V) = f '' (WithLp.fst '' V) := by
      simp only [planesImage, image_image]
      rfl
    rw [h6]
    exact (h.isBounded.isCompact_closure.image hf.continuous).isBounded.subset
      (image_mono subset_closure)
  · have := h.simplyConnected
    let e : PlaneSpace E N ≃ₜ PlaneSpace E N :=
      ⟨⟨planesMap f s, planesMap f' s⁻¹, hi, hi'⟩, hg.continuous, hg'.continuous⟩
    exact (e.image V).symm.toHomotopyEquiv.simplyConnectedSpace
  · obtain ⟨F, hF, hb⟩ := h.isStablyFramed
    let A (q : PlaneSpace E N) : PlaneSpace E N × (Fin 2 → ℝ) →L[ℝ] PlaneSpace E N × (Fin 2 → ℝ) :=
      (ContinuousLinearMap.inl ℝ _ _).comp ((fderiv ℝ (planesMap f s) q).comp (.fst ℝ _ _)) +
        (ContinuousLinearMap.inr ℝ _ _).comp (.snd ℝ _ _)
    have hA : ContDiff ℝ ∞ A := (contDiff_const.clm_comp
      ((hg.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)).add contDiff_const
    refine ⟨fun q => (A (planesMap f' s⁻¹ q)).comp (F (planesMap f' s⁻¹ q)),
      (hA.comp hg').clm_comp (hF.comp hg'), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hAp (v : PlaneSpace E N × (Fin 2 → ℝ)) :
        A p v = (fderiv ℝ (planesMap f s) p v.1, v.2) :=
      Prod.ext (add_zero _) (zero_add _)
    simp only [hi, h5 p hp]
    refine BijOn.comp (g := A p) ⟨fun v hv => ?_, fun v _ w _ hvw => ?_, ?_⟩ (hb p hp)
    · exact ⟨v.1, hv, (congrArg Prod.fst (hAp v)).symm⟩
    · rw [hAp, hAp] at hvw
      exact Prod.ext (LeftInverse.injective (hD p) (congrArg Prod.fst hvw))
        (congrArg (fun v => v.2) hvw)
    · rintro ⟨_, w⟩ ⟨v, hv, rfl⟩
      exact ⟨(v, w), hv, hAp _⟩
  · rintro _ ⟨p, hp, rfl⟩ k
    rw [hc, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm]
    exact mul_nonneg (mul_pos hs hs).le (h.mem_quadrants p hp k)
  · rintro _ ⟨p, hp, rfl⟩ k hk
    rw [hc] at hk ⊢
    simpa [hs.ne'] using h.mem_axes p hp k (hle.1 (hk.trans_eq (hn _)))
  · rintro _ ⟨p, hp, rfl⟩ k hk c hc'
    rw [hc] at hk hc' ⊢
    rw [mul_smul_comm] at hc' ⊢
    exact hu p k _ (h.update_mem p hp k (hle.1 (hk.trans_eq (hn _))) c
      (hle.1 (hc'.trans_eq (hn _))))
  · obtain ⟨ρ, hρ, h6⟩ := h.exists_diagonal
    refine ⟨s * ρ, mul_pos hs hρ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ k hk
    rw [hc] at hk
    obtain ⟨h7, h8⟩ := h6 p hp k (hle.1 ((hn _).symm.trans_le hk))
    refine ⟨?_, fun c hc' => ?_⟩
    · rw [hc, Complex.smul_re, Complex.smul_im, h7]
    · have h9 : (c * (1 + Complex.I) : ℂ) = s • (((s⁻¹ * c : ℝ) : ℂ) * (1 + Complex.I)) := by
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel_left₀ hs.ne']
      rw [h9] at hc' ⊢
      exact hu p k _ (h8 _ (hle.1 ((hn _).symm.trans_le hc')))
  · rintro _ ⟨p, hp, rfl⟩ k
    obtain ⟨U, hU, P, hP, h6⟩ := h.exists_splitting p hp k
    refine ⟨planesMap f' s⁻¹ ⁻¹' U, hg'.continuous.continuousAt.preimage_mem_nhds (by rwa [hi]),
      fun q => (fderiv ℝ (planesMap f s) (planesMap f' s⁻¹ q)).comp
        ((P (planesMap f' s⁻¹ q)).comp (fderiv ℝ (planesMap f' s⁻¹) q)), ?_, ?_⟩
    · exact ((hg.fderiv_right (m := ∞) (by simp)).comp hg').contDiffOn.clm_comp
        ((hP.comp hg'.contDiffOn fun _ hq => hq).clm_comp
          (hg'.fderiv_right (m := ∞) (by simp)).contDiffOn)
    · rintro _ ⟨⟨q, hq, rfl⟩, hqU⟩ v hv
      rw [h5 q hq] at hv ⊢
      obtain ⟨v, hv, rfl⟩ := hv
      rw [mem_preimage, hi] at hqU
      obtain ⟨h7, h8⟩ := h6 q ⟨hq, hqU⟩ v hv
      simp only [hi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe, hD]
      refine ⟨⟨_, h7, rfl⟩, ?_⟩
      rw [hd, hd]
      exact (congrArg (s • ·) h8).trans (WithLp.ofLp_injective 2 (Pi.single_smul k s _).symm)
  · have h6 := hmem y 0 (h.mem_zero_iff (f' y))
    rwa [smul_zero] at h6
  · have h6 := hmem y (corner r S) (h.mem_corner_iff S (f' y))
    rwa [smul_corner] at h6

end SymplecticKhovanov
