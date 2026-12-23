/-
Parallels of a knot near it act as longitudes.
-/
import Canon.Bridge.Proofs.Skein.BandLink
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.GermTube
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.TubeLongitude

/-!
# Parallels near a knot are longitudes

The skein module of a knot complement of the other part of the library, whose links are curves with framing
vectors, is identified with that of this library, whose links are sets swept out by annuli.  The
parallels of a knot along the germ of an annulus, near enough to the knot, become the annuli ruled
by the radii of a tube, which act as longitudes.

## Main results

* `Skein.exists_skeinEquiv_linkClass`: the identification.
* `Skein.exists_longitude_germParallel`: parallels near a knot are longitudes.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric

noncomputable section

namespace Skein

open Canon.PlatModel OtherBridge

variable {R : Type*} [CommRing R] {A : Rˣ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {K' : Canon.Knot}

/-- The curve `(1, 0)` of the boundary torus adds a meridian. -/
theorem IsKnotPeripheralAction.isMeridianOperator
    {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R] Module.End R (KnotSkeinModule K R A)}
    (hρ : IsKnotPeripheralAction K A ρ) :
    IsMeridianOperator K ((Manifold.sphereOrientation 3).restrictOpens K.complement) A
      (ρ (QuantumTorus.threaded A detForm (1, 0))) := by
  obtain ⟨T, -, h, rfl⟩ := hρ
  have e : peripheralAction h R A (QuantumTorus.threaded A detForm (1, 0)) =
      collarAction h R A (torusThreaded R A (1, 0)) := by
    show collarAction h R A ((torusIdentification R A).symm _) = _
    rw [← torusIdentification_torusThreaded, AlgEquiv.symm_apply_apply]
  rw [e]
  exact isMeridianOperator_collarAction h R A

/-- **The skein modules of the two parts of the library beside corresponding knots.**  The class of a link is
that of its thickening, carried back by the diffeomorphism of the sphere. -/
theorem exists_skeinEquiv_linkClass (A : Rˣ)
    (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg : g '' K.carrier = K'.1.sphereImage) :
    ∃ Ψ : Canon.SkeinModule K'.complementOrientation R A ≃ₗ[R] KnotSkeinModule K R A,
      ∀ L U, linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K'.sphereComplement) U →
        ∃ V : FramedLink (𝓡 3) K.complement, Subtype.val '' (V : Set K.complement) =
            g.symm '' (Subtype.val '' (U : Set K'.sphereComplement)) ∧
          Ψ (Canon.SkeinModule.mk _ R A L) = SkeinModule.mk _ R A V := by
  obtain ⟨φ, hφ⟩ := exists_complementDiffeo g hg
  have ho := preserves_complementDiffeo g hgo φ hφ
  obtain ⟨Φ, hΦ⟩ := exists_complementSkeinEquiv K' A
  refine ⟨Φ.trans (SkeinModule.mapEquiv φ ho).symm, fun L U h => ⟨U.map φ.symm, ?_, ?_⟩⟩
  · rw [FramedLink.coe_map φ.symm.contMDiff φ.symm.injective ho.diffeomorph_symm, image_image,
      image_image]
    refine image_congr fun y _ => ?_
    conv_rhs => rw [← φ.apply_symm_apply y, hφ, g.symm_apply_apply]
  · rw [LinearEquiv.trans_apply, hΦ L U h, LinearEquiv.symm_apply_eq]
    refine (SkeinModule.map_mk_of_coe_eq φ.contMDiff φ.injective ho ?_).symm
    rw [FramedLink.coe_map φ.symm.contMDiff φ.symm.injective ho.diffeomorph_symm, image_image]
    simp

/-- The parallel of a knot at a positive distance in a tube, in the complement of the knot, with a
germ of bands along it that are ruled by the radii of the tube. -/
theorem exists_isGermOf_germParallel
    (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hg : g '' K.carrier = K'.1.sphereImage) (T : Knot.Tube K)
    {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hP : ContDiff ℝ ∞ P) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : Surjective φ) (hψ : ContDiff ℝ ∞ ψ) (hψd : ∀ r, 0 < deriv ψ r)
    (hT : ∀ t r : ℝ, g (T 0 (t, (r : ℂ))) = Canon.toSphereThree (P (φ t, ψ r)))
    {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℝ) (b : Fin 1 → ℝ × ℝ → K'.sphereComplement) (hb : IsBandGerm (𝓡 3) b), 0 < k ∧
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' (bandLink hb).support =
        tangentMap (𝓡 3) (𝓡 3) Canon.toSphereThree '' germParallel P (ψ r) ∧
      ∀ i s t, g.symm (b i (s, t)) = T 0 (2 * Real.pi * s, ((r * Real.exp (k * t) : ℝ) : ℂ)) := by
  set k : ℝ := (r * deriv ψ r)⁻¹ with hk
  have hkpos : 0 < k := inv_pos.2 (mul_pos hr (hψd r))
  let ι : ℝ × ℝ → ℝ × ℂ := fun p => (2 * Real.pi * p.1, ((r * Real.exp (k * p.2) : ℝ) : ℂ))
  have hmem : ∀ p, g (T 0 (ι p)) ∈ K'.sphereComplement := fun p h => by
    obtain ⟨y, hy, e⟩ := hg.ge h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    have h0 := (T.injective ((T.core i t).trans (g.injective e))).2.1
    exact (mul_pos hr (Real.exp_pos (k * p.2))).ne (Complex.ofReal_injective h0)
  let b : Fin 1 → ℝ × ℝ → K'.sphereComplement := fun _ p => ⟨g (T 0 (ι p)), hmem p⟩
  have hι : ContDiff ℝ ∞ ι := ContDiff.prodMk (by fun_prop)
    (Complex.ofRealCLM.contDiff.comp (f := fun p : ℝ × ℝ => r * Real.exp (k * p.2)) (by fun_prop))
  have hι' : ∀ s (v : ℝ × ℝ), fderiv ℝ ι (s, 0) v =
      (2 * Real.pi * v.1, ((r * k * v.2 : ℝ) : ℂ)) := fun s v => by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => r * Real.exp (k * p.2))
        ((r * k) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) := by
      have h0 := hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))
      refine ((h0.const_mul k).exp.const_mul r).congr_fderiv ?_
      ext <;> simp
    have h2 : HasFDerivAt ι _ (s, 0) := ((hasFDerivAt_fst (p := ((s, 0) : ℝ × ℝ))).const_mul
      (2 * Real.pi)).prodMk (Complex.ofRealCLM.hasFDerivAt.comp _ h1)
    rw [h2.fderiv]
    rfl
  have hbs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b 0) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact g.contMDiff.comp ((T.contMDiff_self 0).comp hι.contMDiff)
  have hb : IsBandGerm (𝓡 3) b := by
    refine ⟨fun _ => hbs, fun i s t => Subtype.ext (congrArg g ?_), fun i s => ?_,
      fun i j s s' h => ⟨Subsingleton.elim _ _, ?_⟩,
      fun i s => BoundarylessManifold.isInteriorPoint⟩
    · show T 0 (2 * Real.pi * (s + 1), _) = _
      rw [mul_add, mul_one, T.periodic]
    · have h : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (g ∘ T 0 ∘ ι) (s, 0)) := by
        rw [mfderiv_comp (s, (0 : ℝ)) (g.mdifferentiable (by simp) _)
          (((T.contMDiff_self 0).comp hι.contMDiff).mdifferentiableAt (by simp)),
          mfderiv_comp (s, (0 : ℝ)) ((T.contMDiff_self 0).mdifferentiableAt (by simp))
            (hι.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
        refine (g.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
          ((T.mfderiv_self_injective 0 _).comp fun v w h => ?_)
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hι' s v).symm.trans (h.trans (hι' s w)))
        exact Prod.ext (mul_left_cancel₀ Real.two_pi_pos.ne' h1)
          (mul_left_cancel₀ (mul_pos hr hkpos).ne' (Complex.ofReal_injective h2))
      intro v w e
      refine h ?_
      have h1 := mfderiv_comp_val K'.sphereComplement (hbs.mdifferentiableAt (by simp)
        (x := (s, (0 : ℝ))))
      exact (h1 v).trans (e.trans (h1 w).symm)
    · obtain ⟨n, hn⟩ := (T.injective (g.injective (congrArg Subtype.val h))).2.2
      refine ⟨-n, ?_⟩
      have h1 : 2 * Real.pi * (s - s' - n) = 0 := by linear_combination hn
      have h2 := (mul_eq_zero.1 h1).resolve_left Real.two_pi_pos.ne'
      push_cast
      linarith
  refine ⟨k, b, hb, hkpos, ?_, fun i s t => g.symm_apply_apply _⟩
  let Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    P (φ (2 * Real.pi * p.1), ψ (r * Real.exp (k * p.2)))
  have key : ∀ t : ℝ, tangentMap (𝓡 3) (𝓡 3) Subtype.val
      (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b 0) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩) =
        tangentMap (𝓡 3) (𝓡 3) Canon.toSphereThree (Canon.Skein.spaceFramedPoint
          (P (φ (2 * Real.pi * t), ψ r)) (fderiv ℝ P (φ (2 * Real.pi * t), ψ r) (0, 1))) := by
    intro t
    have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => (φ (2 * Real.pi * p.1), ψ (r * Real.exp (k * p.2))) :=
      (hφ.comp (by fun_prop)).prodMk (hψ.comp (by fun_prop))
    have hQ : ContDiff ℝ ∞ Q := hP.comp hq
    have h1 : HasDerivAt (fun v : ℝ => ψ (r * Real.exp (k * v))) 1 0 := by
      have h2 : HasDerivAt (fun v : ℝ => r * Real.exp (k * v)) (r * k) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul k).exp.const_mul r)
      refine ((hψ.differentiable (by simp) _).hasDerivAt.comp 0 h2).congr_deriv ?_
      have := (hψd r).ne'
      simp only [mul_zero, Real.exp_zero, mul_one, hk]
      field_simp
    have h2 : fderiv ℝ Q (t, 0) (0, 1) = fderiv ℝ P (φ (2 * Real.pi * t), ψ r) (0, 1) := by
      have h3 := ((hQ.differentiable (by simp) (t, 0)).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
      have h4 := ((hP.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (φ (2 * Real.pi * t))).prodMk h1)
      rw [mul_zero, Real.exp_zero, mul_one] at h4
      exact h3.unique h4
    have e : Subtype.val ∘ b 0 = Canon.toSphereThree ∘ Q := funext fun p => hT _ _
    rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hbs.mdifferentiableAt (by simp)), e,
      tangentMap_comp_at _ (Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp))
        (hQ.contMDiff.mdifferentiableAt (by simp))]
    have h3 : Q (t, 0) = P (φ (2 * Real.pi * t), ψ r) := by simp [Q]
    have h4 : tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Q ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ =
        Canon.Skein.spaceFramedPoint (Q (t, 0)) (fderiv ℝ Q (t, 0) (0, 1)) := by
      rw [← mfderiv_eq_fderiv]
      rfl
    rw [h4, h3, h2]
  ext v
  constructor
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, ⟨φ (2 * Real.pi * t), rfl⟩, (key t).symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ := hφs t
    refine ⟨_, mem_iUnion.2 ⟨(0 : Fin 1), t / (2 * Real.pi), rfl⟩, (key _).trans ?_⟩
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- The thin bands of that germ sweep out the annuli ruled by the radii of the tube. -/
theorem image_bandSet_thinBand (T : Knot.Tube K)
    {g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {b : Fin 1 → ℝ × ℝ → K'.sphereComplement} {r k w : ℝ} (hr : 0 < r) (hk : 0 < k)
    (h : ∀ i s t, g.symm (b i (s, t)) =
      T 0 (2 * Real.pi * s, ((r * Real.exp (k * t) : ℝ) : ℂ))) (hw : 0 < w) :
    g.symm '' (Subtype.val '' bandSet (thinBand w b)) =
      (fun p : ℝ × ℝ => T 0 (p.1, (p.2 : ℂ))) ''
        (univ ×ˢ Icc (r * Real.exp (-(k * w))) (r * Real.exp (k * w))) := by
  have hkw := mul_pos hk hw
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    refine ⟨(2 * Real.pi * s, r * Real.exp (k * (w * t))), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hr.le
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hr.le
    · rw [thinBand_apply]
      exact (h i s (w * t)).symm
  · rintro ⟨⟨t, a⟩, ⟨-, h1, h2⟩, rfl⟩
    have ha : 0 < a / r := div_pos ((mul_pos hr (Real.exp_pos _)).trans_le h1) hr
    rw [mul_comm, ← le_div_iff₀ hr, ← Real.le_log_iff_exp_le ha] at h1
    rw [mul_comm, ← div_le_iff₀ hr, ← Real.log_le_iff_le_exp ha] at h2
    refine ⟨_, ⟨_, ⟨(0 : Fin 1), t / (2 * Real.pi), Real.log (a / r) / (k * w), ?_, rfl⟩, rfl⟩, ?_⟩
    · rw [abs_div, abs_of_pos hkw, div_le_one hkw]
      exact abs_le.2 ⟨h1, h2⟩
    · rw [thinBand_apply, h, mul_div_cancel₀ _ Real.two_pi_pos.ne',
        show k * (w * (Real.log (a / r) / (k * w))) = Real.log (a / r) by field_simp,
        Real.exp_log ha, mul_div_cancel₀ _ hr.ne']

/-- A closed set off a knot misses the thin solid tori of a tube. -/
theorem exists_pos_disjoint_tube (T : Knot.Tube K)
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : IsClosed C)
    (hCK : Disjoint C K.carrier) :
    ∃ c : ℝ, 0 < c ∧ Disjoint C (T 0 '' (univ ×ˢ ball (0 : ℂ) c)) := by
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) (isCompact_singleton (x := (0 : ℂ)))
    (hC.isOpen_compl.preimage (T.contMDiff_self 0).continuous) (by
      rintro ⟨t, w⟩ ⟨-, rfl⟩ h
      exact disjoint_left.1 hCK h (T.core 0 t ▸ K.apply_mem_carrier 0 t))
  obtain ⟨c, hc, hcv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  refine ⟨c, hc, disjoint_left.2 ?_⟩
  rintro _ hx ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
  have hp : Periodic (fun t => T 0 (t, w)) (2 * Real.pi) := fun t => T.periodic 0 t w
  obtain ⟨t', ht', e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
  exact huv (mk_mem_prod (hu ⟨ht'.1, ht'.2.le⟩) (hcv hw)) (e ▸ hx)

/-- **Parallels near a knot are longitudes**, read in the skein module of the other part of the library. -/
theorem exists_longitude_germParallel {R : Type*} [CommRing R] {A : Rˣ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R] Module.End R (KnotSkeinModule K R A)}
    (hρ : IsKnotPeripheralAction K A ρ) {K' : Canon.Knot}
    (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg : g '' K.carrier = K'.1.sphereImage) :
    ∃ (x : Module.End R (Canon.SkeinModule K'.complementOrientation R A))
      (Ψ : Canon.SkeinModule K'.complementOrientation R A ≃ₗ[R] KnotSkeinModule K R A),
      (∀ L U, K'.IsMeridianExtension L U →
        x (Canon.SkeinModule.mk _ R A L) = Canon.SkeinModule.mk _ R A U) ∧
      (∀ v, Ψ (x v) = ρ (QuantumTorus.threaded A detForm (1, 0)) (Ψ v)) ∧
      ∀ P, IsParallelGerm K' P → ∃ j : ℤ, ∀ S, IsLinkIn K'.1.imageᶜ S →
        ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ioo 0 ε, Ψ (spaceClass K' R A (germParallel P u ∪ S)) =
          ρ (QuantumTorus.threaded A detForm (j, 1)) (Ψ (spaceClass K' R A S)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_skeinEquiv_linkClass (R := R) A g hgo hg
  have hμ := hρ.isMeridianOperator
  obtain ⟨X, hX⟩ := Canon.Knot.exists_meridianAction K' A
  refine ⟨Ψ.symm.toLinearMap ∘ₗ ρ (QuantumTorus.threaded A detForm (1, 0)) ∘ₗ Ψ.toLinearMap, Ψ,
    fun L U hLU => ?_, fun v => Ψ.apply_symm_apply _, fun P hP => ?_⟩
  · obtain ⟨U₀, T, δ, L₁, L₂, hext, hδ, hδπ, hL₁, hL₂, hdis, himg⟩ :=
      exists_meridianExtension_linkClass g hg L
    obtain ⟨V₁, hV₁, e₁⟩ := hΨ L L₁ hL₁
    obtain ⟨V₂, hV₂, e₂⟩ := hΨ U₀ L₂ hL₂
    rw [← hX L U hLU, hX L U₀ hext]
    refine (LinearEquiv.symm_apply_eq Ψ).2 ?_
    refine (congrArg _ e₁).trans ((hμ T δ V₁ V₂ hδ hδπ (hV₁ ▸ hdis) ?_).trans e₂.symm)
    rw [hV₁, hV₂, himg]
  · obtain ⟨T, φ, ψ, hφ, hφs, -, hψ, hψd, hψ0, hT⟩ := hP.exists_tube g hg
    obtain ⟨j, hj⟩ := hρ.exists_mk_union_ruled T
    refine ⟨j, fun S hS => ?_⟩
    obtain ⟨F, hF⟩ := hS.exists_complementLink
    obtain ⟨q, hq⟩ := exists_isGermOf (isInterior_of_boundarylessManifold F)
    obtain ⟨w₀, hw₀, hthin₀⟩ := exists_pos_forall_isBandFamily hq.1
    -- a solid torus off a thickening of the link
    let L₀ : FramedLink (𝓡 3) K'.sphereComplement :=
      ⟨bandSet (thinBand w₀ q), _, _, hthin₀ w₀ hw₀ le_rfl, rfl⟩
    obtain ⟨d, hd, hdis⟩ := exists_pos_disjoint_tube T
      (C := g.symm '' (Subtype.val '' (L₀ : Set K'.sphereComplement)))
      ((L₀.isCompact_coe.image continuous_subtype_val).image g.symm.continuous).isClosed (by
        refine disjoint_left.2 ?_
        rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩ h
        exact y.2 (hg ▸ ⟨_, h, g.apply_symm_apply _⟩))
    refine ⟨ψ d, hψ0 ▸ strictMono_of_deriv_pos hψd hd, fun u hu => ?_⟩
    obtain ⟨r, ⟨hr, hrd⟩, rfl⟩ := intermediate_value_Ioo hd.le hψ.continuous.continuousOn
      (by rwa [hψ0] : u ∈ Ioo (ψ 0) (ψ d))
    obtain ⟨k, b, hb, hk, hsupp, hval⟩ :=
      exists_isGermOf_germParallel g hg T hP.smooth hφ hφs hψ hψd hT hr
    have hFb : Disjoint F.image (bandLink hb).image := by
      refine disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨i, s, rfl⟩ := Canon.FramedLink.mem_image.1 hy
      obtain ⟨i', s', e⟩ := Canon.FramedLink.mem_image.1 hy'
      refine disjoint_left.1 hdis (mem_image_of_mem _ (mem_image_of_mem _
        (⟨i, s, 0, by simp, ?_⟩ : (F.band i s).proj ∈ bandSet (thinBand w₀ q))))
        ⟨(2 * Real.pi * s', (r : ℂ)), ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [thinBand_apply, mul_zero]
        exact hq.core i s
      · rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.le]
      · have h := hval i' s' 0
        rw [mul_zero, Real.exp_zero, mul_one] at h
        exact h.symm.trans (congrArg (fun y : K'.sphereComplement => g.symm y) e)
    have hU := hq.union (isGermOf_bandLink hb) hFb
    obtain ⟨w₁, hw₁, hthin₁⟩ := exists_pos_forall_isBandFamily hU.1
    obtain ⟨w, hw, hww₀, hww₁, hwd⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ w₀ ∧ w ≤ w₁ ∧
        r * Real.exp (k * w) < d := by
      have h1 : ∀ᶠ w in 𝓝 (0 : ℝ), r * Real.exp (k * w) < d :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hrd)
      obtain ⟨w, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := ((((h1.and (gt_mem_nhds hw₀)).and
        (gt_mem_nhds hw₁)).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin : Ioi 0 ∈ 𝓝[>] (0 : ℝ))).exists
      exact ⟨w, h5, h3.le, h4.le, h2⟩
    have hfam₁ := hthin₀ w hw hww₀
    have hfam₂ := hthin₁ w hw hww₁
    obtain ⟨V₁, hV₁, e₁⟩ := hΨ F ⟨bandSet (thinBand w q), _, _, hfam₁, rfl⟩
      ((linkClass_eq_germClass hq).trans (germClass_eq hq.1 hw hfam₁ _ rfl))
    obtain ⟨V₂, hV₂, e₂⟩ := hΨ (F.union (bandLink hb) hFb)
      ⟨bandSet (thinBand w (Fin.append q b)), _, _, hfam₂, rfl⟩
      ((linkClass_eq_germClass hU).trans (germClass_eq hU.1 hw hfam₂ _ rfl))
    have hUs : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' (F.union (bandLink hb) hFb).support =
        tangentMap (𝓡 3) (𝓡 3) Canon.toSphereThree '' (germParallel P (ψ r) ∪ S) := by
      rw [Canon.FramedLink.support_union, image_union, image_union, hsupp, hF, union_comm]
    rw [spaceClass_eq hF, spaceClass_eq hUs, e₁, e₂]
    refine hj V₁ V₂ (r * Real.exp (-(k * w))) (r * Real.exp (k * w)) d (by positivity) ?_ hwd ?_ ?_
    · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith [mul_pos hk hw])) hr
    · rw [hV₁]
      refine hdis.mono_left (image_mono (image_mono ?_))
      rintro _ ⟨i, s, t, ht, rfl⟩
      refine ⟨i, s, w / w₀ * t, ?_, ?_⟩
      · rw [abs_mul, abs_of_pos (div_pos hw hw₀)]
        exact mul_le_one₀ ((div_le_one hw₀).2 hww₀) (abs_nonneg t) ht
      · rw [thinBand_apply, thinBand_apply, ← mul_assoc, mul_div_cancel₀ _ hw₀.ne']
    · rw [hV₁, hV₂, ← image_bandSet_thinBand T hr hk hval hw, ← image_union, ← image_union]
      refine congrArg (fun s => g.symm '' (Subtype.val '' s)) ?_
      exact (congrArg bandSet (thinBand_append w q b)).trans (bandSet_append _ _)

end Skein

end
