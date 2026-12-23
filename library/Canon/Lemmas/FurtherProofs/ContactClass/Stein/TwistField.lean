/-
The turning field of a twisted open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TwistTransport

/-!
# The turning field of a twisted open book

The turning field of a cut trivialisation of an open book is not defined on the cuts.  It can be
changed near them into a smooth field of the whole manifold, so that the smooth transport through
each cut is constant along it.

## Main results

* `FurtherProofs.ContactClass.IsCutTrivialisation.exists_twistField`
-/

open scoped Manifold ContDiff Topology
open Set Complex Function

noncomputable section

namespace FurtherProofs.ContactClass

/-- A map to the plane whose differential is injective on the planes `Re ζ = const` is constant
along a smooth field on which `Re ζ` has a given speed. -/
theorem exists_constantField {O : Set (ℝ × ℂ)} (hO : IsOpen O) {σ : ℝ × ℂ → ℂ}
    (hσ : ContDiffOn ℝ ∞ σ O) (h : ∀ q ∈ O, ∀ e, fderiv ℝ σ q e = 0 → e.2.re = 0 → e = 0) (s : ℝ) :
    ∃ E : ℝ × ℂ → ℝ × ℂ, ContDiffOn ℝ ∞ E O ∧ ∀ q ∈ O, fderiv ℝ σ q (E q) = 0 ∧ (E q).2.re = s := by
  let T : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℂ × ℝ := fun q =>
    (ContinuousLinearMap.inl ℝ ℂ ℝ).comp (fderiv ℝ σ q) +
      (ContinuousLinearMap.inr ℝ ℂ ℝ).comp (reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hT : ∀ q e, T q e = (fderiv ℝ σ q e, e.2.re) := fun q e => by simp [T]
  have hT' : ∀ q ∈ O, (T q).IsInvertible := by
    intro q hq
    have hinj : Injective (T q) := (injective_iff_map_eq_zero _).2 fun e he => by
      rw [hT, Prod.mk_eq_zero] at he
      exact h q hq e he.1 he.2
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (T q).toLinearMap hinj
      (by simp [finrank_real_complex])).toContinuousLinearEquiv, rfl⟩
  refine ⟨fun q => (T q).inverse (0, s), fun q hq => ?_, fun q hq => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ T q := (contDiffAt_const.clm_comp
      ((hσ.contDiffAt (hO.mem_nhds hq)).fderiv_right (m := ∞) (by simp))).add contDiffAt_const
    exact (((hT' q hq).contDiffAt_map_inverse.comp q h1).clm_apply
      contDiffAt_const).contDiffWithinAt
  · have h1 := (hT' q hq).self_apply_inverse (0, s)
    rwa [hT, Prod.mk.injEq] at h1

/-- Smooth fields of the product of the line and the plane are smooth sections. -/
theorem contMDiffAt_section_prodSelf {E : ℝ × ℂ → ℝ × ℂ} {q : ℝ × ℂ} (hE : ContDiffAt ℝ ∞ E q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)).tangent ∞
      (fun q => (⟨q, E q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (ℝ × ℂ))) q := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ).tangent ∞
      (fun q => (⟨q.1, (E q).1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) q := by
    rw [Bundle.contMDiffAt_totalSpace]
    simp only [trivializationAt_model_space_apply]
    exact ⟨contMDiffAt_fst, contMDiffAt_prodSelf (contDiffAt_fst.comp q hE)⟩
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent ∞
      (fun q => (⟨q.2, (E q).2⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) q := by
    rw [Bundle.contMDiffAt_totalSpace]
    simp only [trivializationAt_model_space_apply]
    exact ⟨contMDiffAt_snd, contMDiffAt_prodSelf (contDiffAt_snd.comp q hE)⟩
  exact ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘(ℝ, ℂ))
    (M' := ℂ) (n := ∞)).contMDiffAt).comp q (h1.prodMk h2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Near the image of a point, a local diffeomorphism carries a smooth field to a smooth field. -/
private theorem exists_local_image {U : ℝ × ℂ → M} {q : ℝ × ℂ}
    (hU : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ U q) {O : Set (ℝ × ℂ)}
    (hO : IsOpen O) (hq : q ∈ O) {E : ℝ × ℂ → ℝ × ℂ} (hE : ContDiffOn ℝ ∞ E O) :
    ∃ W ∈ 𝓝 (U q), ∃ g : M → ℝ × ℂ, (∀ y ∈ W, g y ∈ O ∧ U (g y) = y) ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) U
        (g y) (E (g y))⟩ : TangentBundle (𝓡 3) M)) W := by
  obtain ⟨Φ, hqΦ, hΦ⟩ := hU
  have hW : IsOpen (Φ.target ∩ Φ.symm ⁻¹' (O ∩ Φ.source)) :=
    Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target (hO.inter Φ.open_source)
  have hUq : U q = Φ q := hΦ hqΦ
  refine ⟨_, hW.mem_nhds ?_, Φ.symm, fun y hy => ⟨hy.2.1, (hΦ hy.2.2).trans (Φ.right_inv hy.1)⟩,
    fun y hy => ?_⟩
  · rw [hUq]
    have h : Φ.symm (Φ q) = q := Φ.left_inv hqΦ
    exact ⟨Φ.map_source hqΦ, by rw [mem_preimage, h]; exact ⟨hq, hqΦ⟩⟩
  · have hon : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ U Φ.source :=
      Φ.contMDiffOn_toFun.congr hΦ
    have ht := (hon.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
      Φ.open_source.uniqueMDiffOn).contMDiffAt (x := (⟨Φ.symm y, E (Φ.symm y)⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (ℝ × ℂ))) ((Φ.open_source.preimage
          (FiberBundle.continuous_proj (ℝ × ℂ) (TangentSpace _))).mem_nhds hy.2.2)
    have hs := ht.comp y ((contMDiffAt_section_prodSelf
      (hE.contDiffAt (hO.mem_nhds hy.2.1))).comp y
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy.1)))
    refine (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hW.mem_nhds hy] with z hz
    have h : U (Φ.symm z) = z := (hΦ hz.2.2).trans (Φ.right_inv hz.1)
    exact Bundle.TotalSpace.ext h.symm (heq_of_eq
      (DFunLike.congr_fun (mfderivWithin_of_isOpen Φ.open_source hz.2.2) _).symm)

variable {n : ℕ} {κ : Type*} {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L} {c δ : ℝ} {θ : κ → ℝ} {U : κ → ℝ × ℂ → M} {A : κ → ℂ → M}
  {γ : κ → ℝ × ℂ → ℂ} {τ : M → M} {v : (x : M) → TangentSpace (𝓡 3) x}

/-- The growth of the angle of the pages in the coordinates of a solid torus. -/
theorem IsCutTrivialisation.mfderiv_angle_torus (h : IsCutTrivialisation o L π T c δ θ U A γ τ v)
    {p : κ} {a : ℝ} {ζ : ℂ} (hζ : ζ ∈ cutBox δ)
    (hπ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) π (U p (a, ζ))) (e : ℝ × ℂ) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (U p (a, ζ))
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (U p) (a, ζ) e)) =
        (c * e.2.re : ℝ) * (I * π (U p (a, ζ))) := by
  have h1 := mfderiv_comp_apply (a, ζ) hπ
    ((h.isLocalDiffeomorphAt_torus p a hζ).contMDiffAt.mdifferentiableAt (by simp)) e
  have h2 : π ∘ U p =ᶠ[𝓝 (a, ζ)] fun q : ℝ × ℂ => exp ((θ p + c * q.2.re : ℝ) * I) := by
    filter_upwards [(isOpen_univ.prod (isOpen_cutBox δ)).mem_nhds ⟨trivial, hζ⟩] with q hq
    exact (h.angle_torus p q.1 q.2 hq.2).trans (Circle.coe_exp _)
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => θ p + c * q.2.re)
      (c • reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (a, ζ) :=
    ((reCLM.hasFDerivAt.comp (a, ζ) hasFDerivAt_snd).const_mul c).const_add _
  have h4 := ((ofRealCLM.hasFDerivAt.comp (a, ζ) h3).mul_const I).cexp.fderiv
  refine h1.symm.trans ?_
  rw [h2.mfderiv_eq, mfderiv_prodSelf]
  refine (DFunLike.congr_fun h4 e).trans ?_
  have h5 : π (U p (a, ζ)) = exp ((θ p + c * ζ.re : ℝ) * I) := h2.self_of_nhds
  rw [h5]
  simp
  ring

/-- **The turning field of a twisted open book.**  There is a smooth field on the manifold which is
the rotation in the tubes about the binding, along which the angle of the pages grows at unit speed,
and along which the transport through each cut is constant, as is the given transport away from the
cuts. -/
theorem IsCutTrivialisation.exists_twistField [T2Space M] [CompactSpace M] [Finite κ]
    (h : IsCutTrivialisation o L π T c δ θ U A γ τ v)
    (hπ : ∀ x ∉ L.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x) {r : κ → ℝ} {σ : κ → ℝ × ℂ → ℂ}
    (hr : ∀ p, r p ∈ Ioo 0 δ) (hσ : ∀ p, IsTwistCoordinate (γ p) (r p) (σ p)) :
    ∃ R : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, R x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ i q, ‖q.2‖ ≤ 1 → R (T i q) = FarFloer.Contact.turningVelocity T i q) ∧
      (∀ x ∉ L.carrier, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (R x)) = I * π x) ∧
      (∀ x ∉ L.carrier, ∀ p s, |s| < r p → π x = Circle.exp (θ p + c * s) →
        mfderiv (𝓡 3) (𝓡 3) (twistTransport (U p) (A p) (r p) (σ p) τ) x (R x) = 0) ∧
      ∀ x ∉ L.carrier, (∀ p s, |s| ≤ 3 / 4 * r p → π x ≠ Circle.exp (θ p + c * s)) →
        mfderiv (𝓡 3) (𝓡 3) τ x (R x) = 0 := by
  let t : (x : M) → Set (TangentSpace (𝓡 3) x) := fun x => {w |
    (∀ i q, T i q = x → ‖q.2‖ ≤ 1 → w = FarFloer.Contact.turningVelocity T i q) ∧
    (x ∉ L.carrier → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x w) = I * π x) ∧
    (x ∉ L.carrier → ∀ p s, |s| < r p → π x = Circle.exp (θ p + c * s) →
      mfderiv (𝓡 3) (𝓡 3) (twistTransport (U p) (A p) (r p) (σ p) τ) x w = 0) ∧
    (x ∉ L.carrier → (∀ p s, |s| ≤ 3 / 4 * r p → π x ≠ Circle.exp (θ p + c * s)) →
      mfderiv (𝓡 3) (𝓡 3) τ x w = 0)}
  have ht : ∀ x, Convex ℝ (t x) := by
    rintro x w ⟨h1, h2, h3, h4⟩ w' ⟨h1', h2', h3', h4'⟩ a b - - hab
    refine ⟨fun i q hq hq' => ?_, fun hx => ?_, fun hx p s hs hxs => ?_, fun hx hx' => ?_⟩
    · rw [h1 i q hq hq', h1' i q hq hq']
      exact Convex.combo_self hab (FarFloer.Contact.turningVelocity T i q)
    · rw [map_add, map_smul, map_smul]
      exact (congrArg₂ (fun z z' : ℂ => a • z + b • z') (h2 hx) (h2' hx)).trans
        (Convex.combo_self hab (I * π x))
    · rw [map_add, map_smul, map_smul, h3 hx p s hs hxs, h3' hx p s hs hxs, smul_zero, smul_zero,
        add_zero]
    · rw [map_add, map_smul, map_smul, h4 hx hx', h4' hx hx', smul_zero, smul_zero, add_zero]
  let K : κ → Set ℂ := fun p => Icc (-(r p / 2)) (r p / 2) ×ℂ Icc (-(3 / 4)) (3 / 4)
  have hK : ∀ p, K p ⊆ twistBox (r p) := fun p ζ hζ =>
    ⟨(abs_le.2 hζ.1).trans_lt (half_lt_self (hr p).1), (abs_le.2 hζ.2).trans_lt (by norm_num)⟩
  have hC : IsClosed (⋃ p, U p '' (univ ×ˢ K p)) := isClosed_iUnion_of_finite fun p =>
    h.isClosed_image_torus p (isCompact_Icc.reProdIm isCompact_Icc)
      fun ζ hζ => twistBox_subset (hr p).2.le (hK p hζ)
  have hcut : ∀ y ∉ ⋃ p, U p '' (univ ×ˢ K p), y ∉ cuts U := fun y hy ⟨p, a, ha⟩ =>
    hy (mem_iUnion.2 ⟨p, (a, 0), ⟨trivial, by simpa using (half_pos (hr p).1).le, by norm_num⟩, ha⟩)
  obtain ⟨R, hR⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _) t ht fun x₀ => by
    by_cases hx₀ : x₀ ∈ ⋃ p, U p '' (univ ×ˢ K p)
    · obtain ⟨p, ⟨a, ζ⟩, ⟨-, hζ⟩, rfl⟩ := mem_iUnion.1 hx₀
      obtain ⟨E, hE, hE'⟩ := exists_constantField (isOpen_univ.prod (isOpen_twistBox (r p)))
        (hσ p).contDiffOn (fun q hq => (hσ p).eq_zero_of_fderiv q.1 q.2 hq.2) c⁻¹
      have hO : IsOpen (univ ×ˢ (twistBox (r p) ∩ {ζ | |ζ.re| < 3 / 4 * r p}) : Set (ℝ × ℂ)) :=
        isOpen_univ.prod ((isOpen_twistBox (r p)).inter
          (isOpen_lt (continuous_abs.comp continuous_re) continuous_const))
      obtain ⟨W, hW, g, hg, hgs⟩ := exists_local_image
        (h.isLocalDiffeomorphAt_torus p a (twistBox_subset (hr p).2.le (hK p hζ))) hO
        ⟨trivial, hK p hζ, (abs_le.2 hζ.1).trans_lt (by linarith [(hr p).1])⟩
        (hE.mono (prod_mono subset_rfl inter_subset_left))
      refine ⟨W, hW, _, hgs, fun y hy => ?_⟩
      obtain ⟨hq, hy'⟩ := hg y hy
      generalize g y = q at hq hy' ⊢
      subst hy'
      obtain ⟨b, ζ'⟩ := q
      have hζ' := twistBox_subset (hr p).2.le hq.2.1
      have hπU := h.angle_torus p b ζ' hζ'
      have hL := h.torus_notMem_carrier p b hζ'
      refine ⟨fun i q' hq' hq1 => absurd ?_ (h.torus_notMem p b ζ' hζ'), fun _ => ?_,
        fun _ p' s hs hys => ?_, fun _ h0 => absurd hπU (h0 p ζ'.re (le_of_lt hq.2.2))⟩
      · rw [← hq']
        exact mem_iUnion.2 ⟨i, q', ⟨trivial, by simpa using hq1⟩, rfl⟩
      · refine (h.mfderiv_angle_torus hζ' ((hπ _ hL).mdifferentiableAt (by simp)) _).trans ?_
        rw [(hE' (b, ζ') ⟨trivial, hq.2.1⟩).2, mul_inv_cancel₀ h.speed_pos.ne', ofReal_one, one_mul]
      · obtain rfl := h.eq_of_angle_eq' hζ'.1 (hs.trans (hr p').2) (hπU.symm.trans hys)
        exact (h.mfderiv_torus_eq_zero_iff hζ' ((h.contMDiffAt_twistTransport (hr p).2.le (hσ p)
          (hπ _ hL).continuousAt hL hs hys).mdifferentiableAt (by simp))
            ((hσ p).contDiffOn.contDiffAt ((isOpen_univ.prod (isOpen_twistBox (r p))).mem_nhds
              ⟨trivial, hq.2.1⟩)) ((hσ p).norm_mem b ζ' hq.2.1)
                (h.twistTransport_comp_eventuallyEq (hr p).2.le (hσ p) b hq.2.1) _).2
                  (hE' (b, ζ') ⟨trivial, hq.2.1⟩).1
    · refine ⟨_, hC.isOpen_compl.mem_nhds hx₀, v, h.contMDiffOn_field.mono hcut,
        fun y hy => ⟨?_, fun hyL => h.mfderiv_angle y (not_or.2 ⟨hyL, hcut y hy⟩),
          fun hyL p s hs hys => ?_, fun hyL _ => h.mfderiv_transport y (not_or.2 ⟨hyL, hcut y hy⟩)⟩⟩
      · rintro i q rfl hq
        exact h.field_tube i q hq
      · exact h.mfderiv_twistTransport_field (hr p).2.le (hσ p) (hπ y hyL).continuousAt hyL hs hys
          fun a ζ h1 h2 h3 => hy (mem_iUnion.2
            ⟨p, (a, ζ), ⟨trivial, abs_le.1 h1, abs_le.1 h2⟩, h3⟩)
  exact ⟨R, R.contMDiff, fun i q hq => (hR _).1 i q rfl hq, fun x => (hR x).2.1,
    fun x => (hR x).2.2.1, fun x => (hR x).2.2.2⟩

end FurtherProofs.ContactClass
