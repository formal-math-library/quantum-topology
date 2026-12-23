/-
Straightening two collars of one sphere by an isotopy of the ball inside it.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereGerm

/-!
# Straightening collars

An inner collar of the boundary sphere of a ball and, after an embedding of the ball, an outer
collar of its image are matched by an isotopy of the ball supported near its sphere and fixed on
it: afterwards the two are the two sides of one bicollar, up to a change of directions.

## Main results

* `FloerLinks.LinkedBall.exists_straightening`: the isotopy and the change of directions.
-/

open Set Metric Function Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The radial extension `x ↦ ‖x‖ • s (x / ‖x‖)` of a map of directions. -/
def radialExtension (s : E4 → E4) (x : E4) : E4 := ‖x‖ • s (‖x‖⁻¹ • x)

/-- The radial extension is positively homogeneous. -/
theorem radialExtension_smul (s : E4 → E4) {a : ℝ} (ha : 0 < a) (x : E4) :
    radialExtension s (a • x) = a • radialExtension s x := by
  simp only [radialExtension, norm_smul, Real.norm_of_nonneg ha.le, smul_smul, mul_inv]
  rw [mul_right_comm a⁻¹, inv_mul_cancel₀ ha.ne', one_mul]

/-- On a unit vector the radial extension is the map. -/
theorem radialExtension_of_norm_eq_one (s : E4 → E4) {x : E4} (hx : ‖x‖ = 1) :
    radialExtension s x = s x := by simp [radialExtension, hx]

/-- The radial derivative of a homogeneous map is its value. -/
theorem fderiv_radialExtension_self {s : E4 → E4} {x : E4}
    (hd : DifferentiableAt ℝ (radialExtension s) x) :
    fderiv ℝ (radialExtension s) x x = radialExtension s x := by
  have h1 : HasDerivAt (fun a : ℝ => a • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 : HasDerivAt (fun a : ℝ => radialExtension s (a • x)) (fderiv ℝ (radialExtension s) x x)
      1 := by
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) h1 (one_smul ℝ x).symm
    exact h
  have h3 : HasDerivAt (fun a : ℝ => a • radialExtension s x) (radialExtension s x) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (radialExtension s x)
  refine h2.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with a ha
  exact radialExtension_smul s ha x

/-- **Straightening.**  Let `G` embed the closed ball, let `Kf` be the coordinates of an inner
collar of its sphere and `Kg` those of an outer collar of the image sphere.  An isotopy `Θ`
supported in a thin shell, fixed on the sphere and keeping the ball, carries `Kf` followed by `G`
to `Kg` near the sphere, up to the radial extension `N` of a bijection of the directions. -/
theorem exists_straightening {G Kf Kg : OpenPartialHomeomorph E4 E4}
    (hG : closedBall (0 : E4) 1 ⊆ G.source) (hGs : ContDiffOn ℝ ∞ G G.source)
    (hGs' : ContDiffOn ℝ ∞ G.symm G.target)
    (hf : sphere (0 : E4) 1 ⊆ Kf.source) (hfs : ContDiffOn ℝ ∞ Kf Kf.source)
    (hfs' : ContDiffOn ℝ ∞ Kf.symm Kf.target)
    (hfS : Kf '' sphere (0 : E4) 1 = sphere (0 : E4) 1)
    (hfin : ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), ‖x‖ ≤ 1 → ‖Kf x‖ ≤ 1)
    (hg : sphere (0 : E4) 1 ⊆ Kg.source) (hgs : ContDiffOn ℝ ∞ Kg Kg.source)
    (hgs' : ContDiffOn ℝ ∞ Kg.symm Kg.target)
    (hgS : Kg '' sphere (0 : E4) 1 = G '' sphere (0 : E4) 1)
    (hgout : ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), 1 ≤ ‖x‖ → Kg x ∉ G '' ball (0 : E4) 1)
    {r : ℝ} (hr : r < 1) :
    ∃ Θ : ℝ → E4 → E4, ∃ s : E4 → E4, Manifold.IsSupportedFamily {x | r < ‖x‖ ∧ ‖x‖ < 2} Θ ∧
      (∀ t, ∀ x ∈ sphere (0 : E4) 1, Θ t x = x) ∧ (∀ t x, ‖Θ t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      BijOn s (sphere (0 : E4) 1) (sphere (0 : E4) 1) ∧
      (∀ p ∈ sphere (0 : E4) 1, Kg (s p) = G (Kf p)) ∧
      ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), x ∈ Kf.source ∧ Kf x ∈ G.source ∧
        radialExtension s x ∈ Kg.source ∧ ContDiffAt ℝ ∞ (radialExtension s) x ∧
        Θ 1 (Kf x) ∈ G.source ∧ G (Θ 1 (Kf x)) = Kg (radialExtension s x) := by
  have hsc : sphere (0 : E4) 1 ⊆ closedBall (0 : E4) 1 := sphere_subset_closedBall
  set s : E4 → E4 := fun p => Kg.symm (G (Kf p)) with hs
  have hval : ∀ p ∈ sphere (0 : E4) 1, G (Kf p) ∈ Kg.target ∧ Kf p ∈ sphere (0 : E4) 1 ∧
      Kg (s p) = G (Kf p) ∧ s p ∈ sphere (0 : E4) 1 := fun p hp => by
    have hKp : Kf p ∈ sphere (0 : E4) 1 := hfS ▸ mem_image_of_mem _ hp
    obtain ⟨q, hq, hqe⟩ : G (Kf p) ∈ Kg '' sphere (0 : E4) 1 := hgS ▸ mem_image_of_mem _ hKp
    have hsq : s p = q := by rw [hs]; simp only [← hqe, Kg.left_inv (hg hq)]
    exact ⟨hqe ▸ Kg.map_source (hg hq), hKp, hsq.symm ▸ hqe, hsq.symm ▸ hq⟩
  have hbij : BijOn s (sphere (0 : E4) 1) (sphere (0 : E4) 1) := by
    refine ⟨fun p hp => (hval p hp).2.2.2, fun p hp q hq e => ?_, fun q hq => ?_⟩
    · refine Kf.injOn (hf hp) (hf hq) (G.injOn (hG (hsc (hval p hp).2.1))
        (hG (hsc (hval q hq).2.1)) ?_)
      rw [← (hval p hp).2.2.1, e, (hval q hq).2.2.1]
    · obtain ⟨y, hy, hye⟩ : Kg q ∈ G '' sphere (0 : E4) 1 := hgS ▸ mem_image_of_mem _ hq
      obtain ⟨p, hp, rfl⟩ : y ∈ Kf '' sphere (0 : E4) 1 := hfS.symm ▸ hy
      exact ⟨p, hp, Kg.injOn (hg (hval p hp).2.2.2) (hg hq) ((hval p hp).2.2.1.trans hye)⟩
  -- the open set on which the change of directions is defined
  set Vs := Kf.source ∩ Kf ⁻¹' (G.source ∩ G ⁻¹' Kg.target) with hVs
  have hVso : IsOpen Vs := Kf.isOpen_inter_preimage (G.isOpen_inter_preimage Kg.open_target)
  have hsd : ContDiffOn ℝ ∞ s Vs :=
    hgs'.comp (hGs.comp (hfs.mono fun x hx => hx.1) fun x hx => hx.2.1) fun x hx => hx.2.2
  have hVsS : sphere (0 : E4) 1 ⊆ Vs := fun p hp =>
    ⟨hf hp, hG (hsc (hval p hp).2.1), (hval p hp).1⟩
  set N := radialExtension s with hN
  have hNS : ∀ p ∈ sphere (0 : E4) 1, N p = s p := fun p hp =>
    radialExtension_of_norm_eq_one s (mem_sphere_zero_iff_norm.1 hp)
  have hdir : ContDiffOn ℝ ∞ (fun x : E4 => ‖x‖⁻¹ • x) {0}ᶜ := fun x hx =>
    (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id).contDiffWithinAt
  set VN := ({0}ᶜ : Set E4) ∩ (fun x : E4 => ‖x‖⁻¹ • x) ⁻¹' Vs with hVN
  have hVNo : IsOpen VN := hdir.continuousOn.isOpen_inter_preimage isOpen_compl_singleton hVso
  have hNd : ∀ x ∈ VN, ContDiffAt ℝ ∞ N x := fun x hx =>
    (contDiffAt_norm ℝ hx.1).smul (ContDiffAt.comp (f := fun x : E4 => ‖x‖⁻¹ • x) x
      (hsd.contDiffAt (hVso.mem_nhds hx.2))
      (hdir.contDiffAt (isOpen_compl_singleton.mem_nhds hx.1)))
  have hVNS : sphere (0 : E4) 1 ⊆ VN := fun p hp => ⟨ne_zero_of_mem_sphere one_ne_zero ⟨p, hp⟩,
    show ‖p‖⁻¹ • p ∈ Vs by simp [mem_sphere_zero_iff_norm.1 hp, hVsS hp]⟩
  -- the germ on the sphere
  set M : E4 → E4 := fun q => G.symm (Kg q) with hM
  set VM := Kg.source ∩ Kg ⁻¹' G.target with hVM
  have hVMo : IsOpen VM := Kg.isOpen_inter_preimage G.open_target
  have hMd : ContDiffOn ℝ ∞ M VM := hGs'.comp (hgs.mono inter_subset_left) fun x hx => hx.2
  have hMS : ∀ q ∈ sphere (0 : E4) 1, q ∈ VM ∧ M q ∈ sphere (0 : E4) 1 := fun q hq => by
    obtain ⟨y, hy, hye⟩ : Kg q ∈ G '' sphere (0 : E4) 1 := hgS ▸ mem_image_of_mem _ hq
    refine ⟨⟨hg hq, show Kg q ∈ G.target from hye ▸ G.map_source (hG (hsc hy))⟩, ?_⟩
    rw [hM]
    simp only [← hye, G.left_inv (hG (hsc hy))]
    exact hy
  set VΨ := VN ∩ N ⁻¹' VM with hVΨ
  have hVΨo : IsOpen VΨ := ContinuousOn.isOpen_inter_preimage
    (fun x hx => (hNd x hx).continuousAt.continuousWithinAt) hVNo hVMo
  set Φ : E4 → E4 := fun y => M (N (Kf.symm y)) with hΦ
  set W := Kf.target ∩ Kf.symm ⁻¹' VΨ with hW
  have hWo : IsOpen W := Kf.isOpen_inter_preimage_symm hVΨo
  have hΦd : ContDiffOn ℝ ∞ Φ W := fun y hy => by
    have h1 : ContDiffAt ℝ ∞ (N ∘ Kf.symm) y :=
      (hNd _ hy.2.1).comp y (hfs'.contDiffAt (Kf.open_target.mem_nhds hy.1))
    exact (ContDiffAt.comp (g := M) (f := N ∘ Kf.symm) y
      (hMd.contDiffAt (hVMo.mem_nhds hy.2.2)) h1).contDiffWithinAt
  have hWS : ∀ p ∈ sphere (0 : E4) 1, Kf p ∈ W ∧ Φ (Kf p) = Kf p := fun p hp => by
    refine ⟨⟨Kf.map_source (hf hp), ?_⟩, ?_⟩
    · show Kf.symm (Kf p) ∈ VΨ
      rw [Kf.left_inv (hf hp)]
      exact ⟨hVNS hp, show N p ∈ VM by rw [hNS p hp]; exact (hMS _ (hval p hp).2.2.2).1⟩
    · rw [hΦ]
      simp only [Kf.left_inv (hf hp), hNS p hp, hM, (hval p hp).2.2.1,
        G.left_inv (hG (hsc (hval p hp).2.1))]
  have hsW : sphere (0 : E4) 1 ⊆ W := fun y hy => by
    obtain ⟨p, hp, rfl⟩ : y ∈ Kf '' sphere (0 : E4) 1 := hfS.symm ▸ hy
    exact (hWS p hp).1
  have hfix : ∀ y ∈ sphere (0 : E4) 1, Φ y = y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ : y ∈ Kf '' sphere (0 : E4) 1 := hfS.symm ▸ hy
    exact (hWS p hp).2
  have hbd : ∀ {K : OpenPartialHomeomorph E4 E4}, ContDiffOn ℝ ∞ K K.source →
      ContDiffOn ℝ ∞ K.symm K.target → ∀ x ∈ K.source, Bijective (fderiv ℝ K x) := by
    intro K hK hK' x hx
    have h1 := ((hK.contDiffAt (K.open_source.mem_nhds hx)).differentiableAt (by simp))
    have h2 := ((hK'.contDiffAt (K.open_target.mem_nhds (K.map_source hx))).differentiableAt
      (by simp))
    have h3 : (fderiv ℝ K.symm (K x)).comp (fderiv ℝ K x) = ContinuousLinearMap.id ℝ E4 := by
      rw [← fderiv_comp x h2 h1, Filter.EventuallyEq.fderiv_eq
        (show K.symm ∘ K =ᶠ[𝓝 x] id from
          eventually_of_mem (K.open_source.mem_nhds hx) fun y hy => K.left_inv hy), fderiv_id]
    have hi : Injective (fderiv ℝ K x) := fun v w e => by
      have := congrArg (fderiv ℝ K.symm (K x)) e
      rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h3] at this
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ K x).toLinearMap) hi⟩
  have hrad : ∀ y ∈ sphere (0 : E4) 1, 0 < ⟪y, fderiv ℝ Φ y y⟫ := fun y hy => by
    obtain ⟨p, hp, rfl⟩ : y ∈ Kf '' sphere (0 : E4) 1 := hfS.symm ▸ hy
    have hp1 := mem_sphere_zero_iff_norm.1 hp
    have hy1 := mem_sphere_zero_iff_norm.1 hy
    have hfd := (hfs.contDiffAt (Kf.open_source.mem_nhds (hf hp))).differentiableAt (by simp)
    have ha : 0 < ⟪Kf p, fderiv ℝ Kf p p⟫ := inner_fderiv_self_pos hp1 hfd
      (hbd hfs hfs' p (hf hp))
      (fun x hx => mem_sphere_zero_iff_norm.1 (hfS ▸ mem_image_of_mem _ hx))
      (eventually_nhdsSet_iff_forall.1 hfin p hp)
    set q := s p with hq
    have hqS : q ∈ sphere (0 : E4) 1 := (hval p hp).2.2.2
    have hMq : M q = Kf p := by
      rw [hM]
      simp only [hq, (hval p hp).2.2.1, G.left_inv (hG (hsc (hval p hp).2.1))]
    have hMdq := (hMd.contDiffAt (hVMo.mem_nhds (hMS q hqS).1)).differentiableAt (by simp)
    have hMb : Bijective (fderiv ℝ M q) := by
      have h1 := ((hgs.contDiffAt (Kg.open_source.mem_nhds (hg hqS))).differentiableAt (by simp))
      have h2 := ((hGs'.contDiffAt (G.open_target.mem_nhds (hMS q hqS).1.2)).differentiableAt
        (by simp))
      rw [show M = G.symm ∘ Kg from rfl, fderiv_comp q h2 h1]
      exact (hbd (K := G.symm) hGs' hGs _ (hMS q hqS).1.2).comp (hbd hgs hgs' q (hg hqS))
    have hb : 0 < ⟪M q, fderiv ℝ M q q⟫ := by
      refine inner_fderiv_self_pos_of_outer (mem_sphere_zero_iff_norm.1 hqS) hMdq hMb
        (fun x hx => mem_sphere_zero_iff_norm.1 (hMS x hx).2) ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hgout q hqS,
        hVMo.mem_nhds (hMS q hqS).1] with x hx hxV h1
      exact not_lt.1 fun hlt => hx h1 ⟨M x, mem_ball_zero_iff.2 hlt, G.right_inv hxV.2⟩
    have hNp : DifferentiableAt ℝ N p := (hNd p (hVNS hp)).differentiableAt (by simp)
    have hΨ : fderiv ℝ (fun x => M (N x)) p p = fderiv ℝ M q q := by
      have e : N p = q := hNS p hp
      rw [show (fun x => M (N x)) = M ∘ N from rfl, fderiv_comp p (e ▸ hMdq) hNp,
        ContinuousLinearMap.comp_apply, fderiv_radialExtension_self hNp]
      show fderiv ℝ M (N p) (N p) = _
      rw [e]
    have hΦdy := (hΦd.contDiffAt (hWo.mem_nhds (hWS p hp).1)).differentiableAt (by simp)
    have hcomp : fderiv ℝ Φ (Kf p) (fderiv ℝ Kf p p) = fderiv ℝ M q q := by
      rw [← hΨ, ← ContinuousLinearMap.comp_apply, ← fderiv_comp p hΦdy hfd,
        Filter.EventuallyEq.fderiv_eq (show Φ ∘ Kf =ᶠ[𝓝 p] fun x => M (N x) from
          eventually_of_mem (Kf.open_source.mem_nhds (hf hp)) fun x hx => by
            show M (N (Kf.symm (Kf x))) = M (N x)
            rw [Kf.left_inv hx])]
    set a := ⟪Kf p, fderiv ℝ Kf p p⟫ with hadef
    have hdec : fderiv ℝ Kf p p = a • Kf p + (fderiv ℝ Kf p p - a • Kf p) := by module
    have ht : ⟪Kf p, fderiv ℝ Φ (Kf p) (fderiv ℝ Kf p p - a • Kf p)⟫ = 0 := by
      have := inner_fderiv_tangent hy1 hΦdy
        (fun x hx => by rw [hfix x hx]; exact mem_sphere_zero_iff_norm.1 hx)
        (v := fderiv ℝ Kf p p - a • Kf p) (by
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hy1, ← hadef]; ring)
      rwa [hfix _ hy] at this
    rw [← hcomp, hMq, hdec, map_add, map_smul, inner_add_right, inner_smul_right, ht,
      add_zero] at hb
    exact (mul_pos_iff_of_pos_left ha).1 hb
  obtain ⟨Θ, hΘ, hΘfix, hΘball, hΘgerm⟩ :=
    exists_supportedFamily_sphereGerm hWo hsW hΦd hfix hrad hr
  refine ⟨Θ, s, hΘ, hΘfix, hΘball, hbij, fun p hp => (hval p hp).2.2.1,
    eventually_nhdsSet_iff_forall.2 fun p hp => ?_⟩
  have hp' := mem_sphere_zero_iff_norm.1 hp
  have hKc : ContinuousAt Kf p := Kf.continuousAt (hf hp)
  have h1 : ∀ᶠ x in 𝓝 p, Θ 1 (Kf x) = Φ (Kf x) :=
    hKc.eventually (eventually_nhdsSet_iff_forall.1 hΘgerm _ (hval p hp).2.1)
  filter_upwards [h1, Kf.open_source.mem_nhds (hf hp),
    hKc.preimage_mem_nhds (G.open_source.mem_nhds (hG (hsc (hval p hp).2.1))),
    hKc.preimage_mem_nhds (hWo.mem_nhds (hWS p hp).1)] with x hx hxs hxG hxW
  obtain ⟨-, hxV⟩ := hxW
  have hxV' : x ∈ VΨ := by rwa [mem_preimage, Kf.left_inv hxs] at hxV
  have hΦx : Φ (Kf x) = M (N x) := by rw [hΦ]; simp only [Kf.left_inv hxs]
  refine ⟨hxs, hxG, hxV'.2.1, hNd x hxV'.1, ?_, ?_⟩
  · rw [hx, hΦx]; exact G.map_target hxV'.2.2
  · rw [hx, hΦx]; exact G.right_inv hxV'.2.2

end FloerLinks.LinkedBall

end
