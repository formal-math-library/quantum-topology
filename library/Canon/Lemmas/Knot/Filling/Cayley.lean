/-
A transverse ℂ-link as the zeros of an entire function on the boundary of the Siegel domain.
-/
import Canon.Knot.Transverse
import Canon.Lemmas.Knot.Filling.Cayley.Pole
import Canon.Lemmas.Knot.Filling.Cayley.Pullback
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.TransverseZeroSetLink

/-!
# Cayley coordinates for transverse ℂ-links

After a unitary rotation a transverse ℂ-link avoids `(0, -1)` and the Cayley map turns it into a
transverse link of `ℝ³` cut out on `Im η = |ζ|² / 2` by an entire function, simple there in `η`,
that grows far out in the domain (`Knot.IsTransverseCLinkOf.exists_isHalfspaceCLink`).
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric MvPolynomial Complex Knot.TransverseCLink

noncomputable section

namespace Knot

/-- `K` is cut out on `h = 0` by the holomorphic function `F`, which has no zeros far out in
`h ≥ -1/2`. -/
structure IsHalfspaceCLink (F : ℂ × ℂ → ℂ) {m : ℕ}
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) : Prop where
  /-- The function is entire. -/
  contDiff : ContDiff ℂ ∞ F
  /-- It grows at least quadratically in the second variable, also slightly below the boundary. -/
  lower_bound : ∃ c, 0 < c ∧ ∃ R, ∀ x, -1 / 2 ≤ halfspaceHeight x → R ≤ ‖x‖ →
    c * (1 + ‖x.2‖) ^ 2 ≤ ‖F x‖
  /-- The link is the zero set on the boundary. -/
  carrier_eq : K.carrier = {X | F (halfspaceLift X) = 0}
  /-- The link is positively transverse. -/
  transverse : K.IsTransverse
  /-- The zeros on the boundary are simple in the second variable. -/
  deriv_ne_zero : ∀ i t, fderiv ℂ F (halfspaceLift (K i t)) (0, 1) ≠ 0

/-- A curve with an immersed image under a differentiable map is immersed. -/
theorem deriv_ne_zero_of_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {c : ℝ → E} {g : E → E'} {k : ℝ → E'} {t : ℝ}
    (hg : DifferentiableAt ℝ g (c t)) (hc : DifferentiableAt ℝ c t) (hgc : ∀ s, g (c s) = k s)
    (hk : deriv k t ≠ 0) : deriv c t ≠ 0 := by
  intro h
  have h1 := hg.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  rw [h, map_zero] at h1
  exact hk (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hgc s).symm)).deriv

/-- A transverse polynomial does not vanish on the whole sphere. -/
theorem exists_eval_ne_zero {f : MvPolynomial (Fin 2) ℂ} (hf : IsTransverseToSphere f) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, eval (toC2 x) f ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  let x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := stereoInv 0
  obtain ⟨v, hv⟩ := surjective_mfderiv_eval_toC2 hf x (hall x) (1 : ℂ)
  rw [show (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => eval (toC2 y) f) = fun _ => 0 from
    funext hall, mfderiv_const] at hv
  exact one_ne_zero (α := ℂ) hv.symm

/-- The boundary chart along a curve of the sphere gives back the curve and its contact value. -/
theorem hermitian_cayley_lift {K : ℝ → EuclideanSpace ℝ (Fin 3)} {K' : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hK : HasDerivAt K K' t) :
    ∃ τ : Fin 2 → ℂ, HasDerivAt (fun s => cayley (halfspaceLift (K s))) τ t ∧
      standardContactForm (K t) K' =
        normSq (I + (halfspaceLift (K t)).2) / 2 *
          (hermitian (cayley (halfspaceLift (K t))) τ).im := by
  set X := K t with hX
  have hk : ∀ k : Fin 3, HasDerivAt (fun s => K s k) (K' k) t := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hK
  set ζ : ℂ := ⟨X 0, X 1⟩ with hζ
  set η : ℂ := ⟨X 2, (X 0 ^ 2 + X 1 ^ 2) / 2⟩ with hη
  set ζ' : ℂ := (K' 0 : ℝ) + (K' 1 : ℝ) * I with hζ'
  set η' : ℂ := (K' 2 : ℝ) + ((X 0 * K' 0 + X 1 * K' 1 : ℝ) : ℂ) * I with hη'
  have hlift : ∀ s, halfspaceLift (K s) = ((K s 0 : ℂ) + (K s 1 : ℂ) * I,
      (K s 2 : ℂ) + (((K s 0 ^ 2 + K s 1 ^ 2) / 2 : ℝ) : ℂ) * I) := fun s => by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [halfspaceLift, -ofReal_div]
  have hd1 : HasDerivAt (fun s => (halfspaceLift (K s)).1) ζ' t := by
    simp only [hlift]
    exact (hk 0).ofReal_comp.add ((hk 1).ofReal_comp.mul_const I)
  have hd2 : HasDerivAt (fun s => (halfspaceLift (K s)).2) η' t := by
    simp only [hlift]
    refine (hk 2).ofReal_comp.add (HasDerivAt.mul_const (HasDerivAt.ofReal_comp ?_) I)
    refine (((hk 0).pow 2).add ((hk 1).pow 2)).div_const 2 |>.congr_deriv ?_
    rw [← hX]
    ring
  have hD : I + η ≠ 0 := I_add_ne_zero (halfspaceHeight_lift X).ge
  refine ⟨![((√2 : ℂ) * I * ζ' * (I + η) - (√2 : ℂ) * I * ζ * η') / (I + η) ^ 2,
    (-η' * (I + η) - (I - η) * η') / (I + η) ^ 2], hasDerivAt_pi.2 fun j => ?_, ?_⟩
  · fin_cases j
    · exact (hd1.const_mul ((√2 : ℂ) * I)).div (hd2.const_add I) hD
    · exact (hd2.const_sub I).div (hd2.const_add I) hD
  · have hh : η.im = normSq ζ / 2 := by simp [hη, hζ, normSq_mk, sq]
    show _ = normSq (I + η) / 2 * (hermitian (cayley (ζ, η)) _).im
    rw [hermitian_cayley hD hh, Complex.div_ofReal_im]
    have hn : normSq (I + η) ≠ 0 := normSq_eq_zero.not.2 hD
    simp [hζ, hζ', hη', standardContactForm]
    field_simp
    ring

/-- **A transverse ℂ-link in Cayley coordinates.** -/
theorem IsTransverseCLinkOf.exists_isHalfspaceCLink {f : MvPolynomial (Fin 2) ℂ} {m : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (h : IsTransverseCLinkOf f L) :
    ∃ (F : ℂ × ℂ → ℂ) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      IsHalfspaceCLink F K ∧ K.toSphere.Equivalent L := by
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero h.transverse
  have hL : ∀ i t, eval (toC2 (L i t)) f = 0 := fun i t => by
    have h1 : L i t ∈ L.carrier := L.apply_mem_carrier i t
    rwa [h.carrier_eq] at h1
  obtain ⟨p, hp, hfp, hpole⟩ := exists_pole h.transverse hL hx₀
  -- the rotated curves
  let q : Fin m → ℝ → Fin 2 → ℂ := fun i t => turnedRotation p 1 (toC2 (L i t))
  have hq : ∀ i t, q i t = unitaryInv p (toC2 (L i t)) := fun i t => by
    simp only [q, turnedRotation_apply, one_mul]
    funext j
    fin_cases j <;> rfl
  have hqn : ∀ i t, ‖q i t 0‖ ^ 2 + ‖q i t 1‖ ^ 2 = 1 := fun i t => by
    rw [hq, norm_sq_unitaryInv hp]
    exact mem_sphere_iff.1 (L i t).2
  have hq1 : ∀ i t, 1 + q i t 1 ≠ 0 := fun i t h1 => hfp <| by
    have h0 : q i t 0 = 0 := by
      have h2 := hqn i t
      rw [add_comm, ← eq_neg_iff_add_eq_zero] at h1
      rw [h1, norm_neg, norm_one, one_pow, add_eq_right] at h2
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
    have hqp : q i t = ![0, -1] := by
      funext j
      fin_cases j
      · exact h0
      · exact eq_neg_of_add_eq_zero_right h1
    rw [show p = toC2 (L i t) by
      rw [← unitary_unitaryInv hp (toC2 (L i t)), ← hq, hqp, unitary_apply_pole]]
    exact hL i t
  have hqs : ∀ i, ContDiff ℝ ∞ (q i) := fun i =>
    (turnedRotation p 1).contDiff.comp (contDiff_toC2_link L i)
  let γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => halfspaceProj (cayleyInv (q i t))
  have hback : ∀ i t, cayley (halfspaceLift (γ i t)) = q i t := fun i t => by
    show cayley (halfspaceLift (halfspaceProj _)) = _
    rw [halfspaceLift_cayleyInv (hq1 i t) (hqn i t), cayley_cayleyInv (hq1 i t)]
  have hγs : ∀ i, ContDiff ℝ ∞ (γ i) := fun i => by
    have hc : ∀ j, ContDiff ℝ ∞ fun t => q i t j := fun j => contDiff_pi.1 (hqs i) j
    have hd := fun t => hq1 i t
    have h1 : ContDiff ℝ ∞ fun t => (cayleyInv (q i t)).1 := by
      simp only [cayleyInv, div_eq_mul_inv]
      exact (contDiff_const.mul (hc 0)).mul ((contDiff_const.add (hc 1)).inv hd)
    have h2 : ContDiff ℝ ∞ fun t => (cayleyInv (q i t)).2 := by
      simp only [cayleyInv, div_eq_mul_inv]
      exact (contDiff_const.mul (contDiff_const.sub (hc 1))).mul
        ((contDiff_const.add (hc 1)).inv hd)
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    exacts [Complex.reCLM.contDiff.comp h1, Complex.imCLM.contDiff.comp h1,
      Complex.reCLM.contDiff.comp h2]
  -- velocities
  have hqd : ∀ i t, HasDerivAt (q i) (unitaryInv p (velocity L i t)) t := fun i t => by
    have h1 := (turnedRotation p 1).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_velocity L i t)
    refine h1.congr_deriv ?_
    rw [turnedRotation_apply, one_mul]
    funext j
    fin_cases j <;> rfl
  have hlink : ∀ i t, 0 < standardContactForm (γ i t) (deriv (γ i) t) := fun i t => by
    obtain ⟨τ, hτ, hform⟩ :=
      hermitian_cayley_lift (((hγs i).differentiable (by simp)) t).hasDerivAt
    have hτ' : τ = unitaryInv p (velocity L i t) :=
      hτ.unique ((hqd i t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hback i s))
    rw [hform, hback, hτ', hq, hermitian_unitaryInv hp]
    exact mul_pos (half_pos (normSq_pos.2 (I_add_ne_zero (halfspaceHeight_lift _).ge)))
      (im_hermitian_pos h i t)
  let K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m :=
    Link.ofContDiff γ hγs
      (fun i t => by
        simp only [γ, q]
        rw [L.periodic i t])
      (fun i t h0 => by
        have h1 := hlink i t
        rw [h0, map_zero] at h1
        exact lt_irrefl _ h1)
      (fun i j s t hst => by
        refine L.injective (Subtype.ext (coordsEquiv.injective ?_))
        refine turnedRotation_injective hp one_ne_zero ?_
        show q i s = q j t
        rw [← hback i s, ← hback j t, hst])
  refine ⟨cayleyPullback f p, K, ⟨contDiff_cayleyPullback,
    exists_lower_bound_cayleyPullback hfp, ?_, hlink, fun i t => ?_⟩, ?_⟩
  · ext X
    have hD := I_add_ne_zero (halfspaceHeight_lift X).ge
    rw [Set.mem_ofPred_eq, cayleyPullback_eq_zero_iff hD]
    refine ⟨fun hX => ?_, fun hX => ?_⟩
    · obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hX
      show eval (unitary p (cayley (halfspaceLift (γ i t)))) f = 0
      rw [hback, hq, unitary_unitaryInv hp]
      exact hL i t
    · have hy : coordsEquiv.symm (unitary p (cayley (halfspaceLift X))) ∈
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
        rw [mem_sphere_iff, toC2_coordsEquiv_symm, norm_sq_unitary hp]
        exact norm_cayley_lift X
      obtain ⟨i, t, hit⟩ := Link.mem_carrier.1 (show (⟨_, hy⟩ : sphere _ _) ∈ L.carrier by
        rw [h.carrier_eq]
        show eval (toC2 (coordsEquiv.symm _)) f = 0
        rwa [toC2_coordsEquiv_symm])
      refine Link.mem_carrier.2 ⟨i, t, ?_⟩
      show halfspaceProj (cayleyInv (q i t)) = X
      rw [hq, hit, toC2_coordsEquiv_symm, unitaryInv_unitary hp, cayleyInv_cayley hD,
        halfspaceProj_lift]
  · have hpt : unitary p (cayley (halfspaceLift (K i t))) = toC2 (L i t) := by
      show unitary p (cayley (halfspaceLift (γ i t))) = _
      rw [hback, hq, unitary_unitaryInv hp]
    have hD := I_add_ne_zero (halfspaceHeight_lift (K i t)).ge
    rw [fderiv_cayleyPullback_apply hD (by rw [hpt]; exact hL i t), hpt]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hD)) (hpole i t)
  -- the isotopy
  have hsmooth : ∀ (i : Fin m) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      ContDiff ℝ ∞ fun t => cayleyShear s (γ i t) := fun i s hs =>
    contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp t
      (g := fun r : ℝ × EuclideanSpace ℝ (Fin 3) => cayleyShear r.1 r.2)
      (f := fun t => (s, γ i t)) (contDiffAt_cayleyShear hs (γ i t))
      (contDiffAt_const.prodMk (hγs i).contDiffAt)
  let K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m :=
    Link.ofContDiff (fun i t => cayleyShear 1 (γ i t))
      (fun i => hsmooth i 1 (by simp))
      (fun i t => congrArg (cayleyShear 1) (K.periodic i t))
      (fun i t => deriv_ne_zero_of_comp (differentiable_cayleyShearInv (s := 1) (by simp) _)
        ((hsmooth i 1 (by simp)).differentiable (by simp) t) (fun s => cayleyShearInv_shear
            (by simp) _) (K.deriv_ne_zero i t))
      (fun i j s t hst => K.injective (show γ i s = γ j t by
        rw [← cayleyShearInv_shear (s := 1) (by simp) (γ i s),
          ← cayleyShearInv_shear (s := 1) (by simp) (γ j t)]
        exact congrArg (cayleyShearInv 1) hst))
  have hA : L.IsotopicB K₁.toSphere := isotopicB_turned hp fun i t => by
    rw [Link.toSphere_apply]
    show toC2 (stereoInv (cayleyShear 1 (γ i t)) : EuclideanSpace ℝ (Fin 4)) = _
    rw [stereoInv_cayleyShear_one, hback, hq, turnedRotation_apply]
  have hB : K.toSphere.IsotopicB K₁.toSphere := by
    let φ : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
      cayleyShear (Real.smoothTransition u) (γ i t)
    have hs : ∀ u, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    refine Link.isotopic_of_sphereCurveFamily _ _
      (fun u i t => (stereoInv (φ u i t) : EuclideanSpace ℝ (Fin 4))) (fun i => ?_)
      (fun u _ i t => (stereoInv _).2) (fun u _ i t => ?_) (fun u _ i t => ?_)
      (fun u _ i j s t hst => ?_) (fun i t => ?_) (fun i t => ?_)
    · exact contDiff_coe_stereoInv.comp (contDiff_iff_contDiffAt.2 fun r =>
        ContDiffAt.comp r (g := fun r : ℝ × EuclideanSpace ℝ (Fin 3) => cayleyShear r.1 r.2)
          (f := fun r : ℝ × ℝ => (Real.smoothTransition r.1, γ i r.2))
          (contDiffAt_cayleyShear (hs r.1) (γ i r.2))
          ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
            ((hγs i).comp contDiff_snd)).contDiffAt)
    · simp only [φ]
      rw [show γ i (t + 2 * Real.pi) = γ i t from K.periodic i t]
    · refine deriv_ne_zero_of_comp (g := fun y => cayleyShearInv (Real.smoothTransition u)
          (stereoProj y)) ((differentiable_cayleyShearInv (hs u) _).comp _
            (differentiableAt_stereoProj (stereoInv_apply_three_ne_one _)))
          ((contDiff_coe_stereoInv.differentiable (by simp) _).comp t
              ((hsmooth i _ (hs u)).differentiable (by simp) t))
          (fun s => ?_) (K.deriv_ne_zero i t)
      rw [stereoProj_stereoInv, cayleyShearInv_shear (hs u)]
      rfl
    · refine K.injective (show γ i s = γ j t from ?_)
      rw [← cayleyShearInv_shear (hs u) (γ i s), ← cayleyShearInv_shear (hs u) (γ j t)]
      exact congrArg _ (stereoInv_injective (Subtype.ext hst))
    · simp only [φ, Real.smoothTransition.zero, cayleyShear_zero]
      rfl
    · simp only [φ, Real.smoothTransition.one]
      rfl
  exact (hB.trans hA.symm).equivalent

end Knot

end
