/-
The bundle of a link near the component on which an arc ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelGround
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.ModelTorus
import Canon.Lemmas.FurtherProofs.SingularModel.Meridian
import Canon.Lemmas.FurtherProofs.SingularModel.ModelSubmersion
import Canon.Lemmas.FurtherProofs.SingularModel.TorusRoots

/-!
# The bundle near the component which a meridian disk meets

A meridian disk of a link gives a link with an arc: the boundary of the disk is a further component,
and a radius is the arc.  Near the component which the disk meets the bundle of a model connection
is that of the two coordinates of a solid torus.  The solid torus may have any framing.

## Main result

* `FurtherProofs.Orbifold.exists_isHopfAlong_of_isModelledBy`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter SingularInstanton Metric Function TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SingularModel

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n}
  {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)} {Φ : ℍ[ℝ] → ℂ × ℂ}
  {Ψ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Near the component which a meridian disk meets the first number of its model map has no zeros,
and the second one vanishes on the component only. -/
private theorem exists_nhds (D : MeridianDisk K i t v) (h : IsModelMap D.arcLink Φ)
    (hD : ∀ z, ‖z‖ ≤ 1 → Φ (diskMap D z) = (1 - (‖z‖ : ℂ) ^ 2, z))
    (hK : ∀ j s, K j s ≠ D 0 → -(Φ (toQuaternion (K j s))).1 ∈ Complex.slitPlane) :
    ∃ O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen O ∧ range (K i) ⊆ O ∧
      (∀ y ∈ closure O, ∀ᶠ q in 𝓝 (toQuaternion y), q ∈ D.arcLink.complement → Φ q ∈ twoCone) ∧
      ∀ y ∈ O, (Φ (toQuaternion y)).1 ≠ 0 ∧ ((Φ (toQuaternion y)).2 = 0 ↔ y ∈ range (K i)) := by
  let Q (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℍ[ℝ] := toQuaternion y
  have hQ : Continuous Q := contDiff_toQuaternion.continuous.comp continuous_subtype_val
  have hK0 : D 0 = K i t := D.apply_zero
  have hK1 (s) : (Φ (Q (K i s))).1 ≠ 0 := fun h0 => by
    by_cases hs : K i s = D 0
    · have h1 : Φ (Q (K i s)) = (1 - (‖(0 : ℂ)‖ : ℂ) ^ 2, 0) :=
        (congrArg (fun y => Φ (Q y)) hs).trans (hD 0 (by simp))
      simp [h1] at h0
    · exact Complex.slitPlane_ne_zero (hK i s hs) (neg_eq_zero.2 h0)
  have hK2 (s) : (Φ (Q (K i s))).2 = 0 := by
    obtain ⟨T, hT, hT0, -⟩ := h.link i.castSucc s
    rw [D.arcLink_link_castSucc] at hT0
    obtain rfl | rfl := hT
    exacts [hT0, absurd hT0 (hK1 s)]
  let W := {y | ∀ᶠ q in 𝓝 (Q y), q ∈ D.arcLink.complement → Φ q ∈ twoCone} ∩
    ({y | (Φ (Q y)).1 ≠ 0} ∩ (⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (K j))ᶜ)
  have hW : IsOpen W := (isOpen_setOfPred_eventually_nhds.preimage hQ).inter
    ((isOpen_ne_fun (h.contDiff.continuous.comp hQ).fst continuous_const).inter
      ((toFinite _).isClosed_biUnion fun j _ => (K.isCompact_range j).isClosed).isOpen_compl)
  obtain ⟨O, hO, hKO, hOW⟩ := normal_exists_closure_subset (K.isCompact_range i).isClosed hW (by
    rintro _ ⟨s, rfl⟩
    refine ⟨h.eventually_mem _ (.inl ⟨i.castSucc, s, by rw [D.arcLink_link_castSucc]⟩), hK1 s, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro j hj ⟨r, hr⟩
    exact hj (K.injective hr).1)
  refine ⟨O, hO, hKO, fun y hy => (hOW hy).1, fun y hy => ?_⟩
  have hy' := hOW (subset_closure hy)
  refine ⟨hy'.2.1, fun h0 => ?_, ?_⟩
  · by_contra hyK
    have h1 : Q y ∉ D.arcLink.complement := fun h1 => (hy'.1.self_of_nhds h1).2.1 h0
    have h2 : Q y ∈ D.arcLink.singularSet := by
      by_contra h2
      exact h1 ⟨(norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 y.2), h2⟩
    have hQi : Injective Q := fun a b hab =>
      Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective hab)
    obtain ⟨j, s, hs⟩ | ⟨z, hz, hz1⟩ := (mem_singularSet_arcLink D).1 h2
    · have hs : y = K j s := hQi hs
      refine hy'.2.2 (mem_iUnion₂.2 ⟨j, ?_, s, hs.symm⟩)
      rintro rfl
      exact hyK ⟨s, hs.symm⟩
    · have hz' : y = D z := hQi hz
      have hz2 : ‖z‖ ≤ 1 := by
        obtain hz1 | ⟨h3, h4, h5⟩ := hz1
        · exact hz1.le
        · rwa [show z = (z.re : ℂ) from Complex.ext rfl h3, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg h4]
      have h3 := hD z hz2
      rw [← show Q y = diskMap D z from hz] at h3
      obtain rfl : z = 0 := (congrArg Prod.snd h3).symm.trans h0
      exact hyK ⟨t, (hz'.trans hK0).symm⟩
  · rintro ⟨s, rfl⟩
    exact hK2 s

/-- Across a solid torus round the component the second number has a simple zero. -/
private theorem exists_hasFDerivAt (D : MeridianDisk K i t v) (h : IsModelMap D.arcLink Φ)
    (hΨ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ)
    (hΦ : ∀ a, (Φ (toQuaternion (Ψ (a, 0)))).1 ≠ 0 ∧ (Φ (toQuaternion (Ψ (a, 0)))).2 = 0)
    (hK : Ψ (1, 0) ∈ range (K i)) : ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => (Φ (toQuaternion (Ψ (1, z)))).2) L 0 ∧ Injective L := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨s, hs⟩ := hK
  let w (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ := (Φ (toQuaternion y)).2
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ w :=
    (h.contDiff.comp contDiff_toQuaternion).snd.contMDiff.comp contMDiff_coe_sphere
  have h1 : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) w (Ψ (1, 0))) := by
    obtain ⟨T, hT, hT0, hT1⟩ := h.exists_surjective_mfderiv i.castSucc s
    rw [D.arcLink_link_castSucc, hs] at hT0 hT1
    obtain rfl | rfl := hT
    exacts [hT1, absurd hT0 (hΦ 1).1]
  have hW : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (w ∘ Ψ) := hw.comp hΨ.contMDiff
  have h2 : DifferentiableAt ℝ (fun z => w (Ψ (1, z))) 0 :=
    (hW.comp (contMDiff_const.prodMk contMDiff_id)).contDiff.differentiable (by simp) 0
  refine ⟨_, h2.hasFDerivAt, LinearMap.injective_iff_surjective.2 fun c => ?_⟩
  obtain ⟨u, hu⟩ := h1 c
  obtain ⟨ξ, hξ⟩ := ((hΨ (1, 0)).mfderivToContinuousLinearEquiv (by simp)).surjective u
  have h3 : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (w ∘ Ψ) (1, 0) ξ = c := by
    rw [mfderiv_comp (1, 0) (hw.mdifferentiable (by simp) _)
      (hΨ.contMDiff.mdifferentiable (by simp) _)]
    exact (congrArg _ hξ).trans hu
  have h4 : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun a : Circle => (w ∘ Ψ) (a, 0)) 1 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ) ξ.1 + (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (fun z => (w ∘ Ψ) (1, z)) 0 : ℂ →L[ℝ] ℂ) ξ.2 = c :=
    (mfderiv_prod_eq_add_apply (hW.mdifferentiable (by simp) _)).symm.trans h3
  have h5 : (fun a : Circle => (w ∘ Ψ) (a, 0)) = fun _ => 0 := funext fun a => (hΦ a).2
  rw [h5, mfderiv_const, mfderiv_eq_fderiv] at h4
  exact ⟨ξ.2, (zero_add _).symm.trans h4⟩

/-- Along the component the first number has no square root. -/
private theorem exists_sq_ne_fst (D : MeridianDisk K i t v) (hΦ : ContDiff ℝ ∞ Φ)
    (hD : ∀ z, ‖z‖ ≤ 1 → Φ (diskMap D z) = (1 - (‖z‖ : ℂ) ^ 2, z))
    (hK : ∀ j s, K j s ≠ D 0 → -(Φ (toQuaternion (K j s))).1 ∈ Complex.slitPlane)
    (hc : (fderiv ℝ Φ (diskMap D 0) (toQuaternion
      (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t))).1.im ≠ 0)
    {c : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hc' : Continuous c) (hci : Injective c)
    (hcK : range c = range (K i)) {s : Circle → ℂ} (hs : Continuous s) :
    ∃ a, s a ^ 2 ≠ (Φ (toQuaternion (c a))).1 := by
  choose a ha using fun r => hcK.ge (mem_range_self r)
  have hac : Continuous a := (hc'.isClosedEmbedding hci).isEmbedding.continuous_iff.2 (by
    simpa only [comp_def, ha] using (K.contMDiff i).continuous)
  have h0 : Φ (toQuaternion (K i t)) = (1 - (‖(0 : ℂ)‖ : ℂ) ^ 2, 0) :=
    (congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Φ (toQuaternion y))
      D.apply_zero.symm).trans (hD 0 (by simp))
  have h1 : HasDerivAt (fun r => Φ (toQuaternion (K i r))) (fderiv ℝ Φ (diskMap D 0) (toQuaternion
      (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t))) t := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have h1 : DifferentiableAt ℝ (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t :=
      (contMDiff_coe_sphere.comp (K.contMDiff i)).contDiff.differentiable (by simp) t
    have h2 := (hΦ.differentiable (by simp) (toQuaternion (K i t))).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_toQuaternion h1.hasDerivAt)
    rwa [← D.apply_zero] at h2
  obtain ⟨r, hr⟩ := exists_sq_ne (f := fun r => (Φ (toQuaternion (K i r))).1) (s := s ∘ a) (t := t)
    (by simp [h0]) (by simp [h0]) (fun r hr => hK i r fun h => by
      obtain ⟨-, m, hm⟩ := K.injective (h.trans D.apply_zero)
      have h2 : 0 < (m : ℝ) :=
        pos_of_mul_pos_left (hm ▸ sub_pos.2 hr.1) Real.two_pi_pos.le
      have h3 : (m : ℝ) < 1 :=
        lt_of_mul_lt_mul_right (by linarith [hr.2]) Real.two_pi_pos.le
      norm_cast at h2 h3
      omega) h1.fst hc (hs.comp hac)
      fun r => congrArg s (hci (by rw [ha, ha, K.periodic]))
  exact ⟨a r, by rwa [ha]⟩

/-- **The bundle near the component which a meridian disk meets** is that of the two coordinates of
a solid torus. -/
theorem exists_isHopfAlong_of_isModelledBy (D : MeridianDisk K i t v)
    {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame (𝓡 3) (ConeManifold C) 3}
    {F : QuaternionBundle T}
    (hF : ∀ {A}, IsSingularModel D.arcLink A → F.IsModelledBy D.arcLink A) :
    ∃ O, IsOpen O ∧ range (K i) ⊆ O ∧
      ∀ {Ψ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
        IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ → Injective Ψ →
        Ψ '' {x | ‖x.2‖ ≤ 1} ⊆ O → (range fun a => Ψ (a, 0)) = range (K i) →
        (∀ a k, Ψ (a, 0) ∈ C.source k →
          IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (C.equation k ∘ Ψ) Prod.snd (a, 0)) →
        ∃ j : OpenPartialHomeomorph (Circle × ℂ) (ConeManifold C), (∀ x, ‖x.2‖ ≤ 1 → x ∈ j.source) ∧
          (∀ x ∈ j.source, j x = Ψ x) ∧
          ∀ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
            o.Preserves (sphereOrientation 3) Ψ → F.IsHopfAlong o (fun x => (x.2, x.1)) j := by
  let Q (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℍ[ℝ] := toQuaternion y
  have hQ : Continuous Q := contDiff_toQuaternion.continuous.comp continuous_subtype_val
  obtain ⟨Φ, h, hD, hK, hcross⟩ := exists_isModelMap D
  obtain ⟨O, hO, hKO, hOc, hOΦ⟩ := exists_nhds D h hD hK
  obtain ⟨A, hA, hAΦ⟩ := h.exists_isSingularModel_eqOn (K := Q '' closure O)
    (isClosed_closure.isCompact.image hQ).isClosed (by
      rintro _ ⟨y, hy, rfl⟩
      exact hOc y hy)
  obtain ⟨ζ, S, R, T', F', j₀, U₀, hζ, hCζ, hF', hjs, hjt, hj, hjT, hU₀, hF₀⟩ := hF hA
  refine ⟨O, hO, hKO, fun {Ψ} hΨ hΨi hΨO hΨK hΨC => ?_⟩
  have hΨ' := hΨ.contMDiff.continuous
  -- a slightly larger solid torus
  obtain ⟨r, hr, hrO⟩ : ∃ r : ℝ, 1 < r ∧ ∀ x : Circle × ℂ, ‖x.2‖ ≤ r → Ψ x ∈ O := by
    have h1 : ∀ᶠ r : ℝ in 𝓝 1, ∀ x ∈ (univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1,
        Ψ (x.1, r • x.2) ∈ O :=
      (isCompact_univ.prod (isCompact_closedBall 0 1)).eventually_forall_of_forall_eventually
        fun x hx => ContinuousAt.eventually_mem (f := fun p : ℝ × Circle × ℂ =>
          Ψ (p.2.1, p.1 • p.2.2)) (by fun_prop) (hO.mem_nhds (hΨO ⟨x, by simpa using hx, by simp⟩))
    obtain ⟨r, h1, hr⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 1))).exists
    have hr0 : 0 < r := one_pos.trans hr
    refine ⟨r, hr, fun x hx => ?_⟩
    have h2 := h1 (x.1, r⁻¹ • x.2) ⟨mem_univ _, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
        inv_mul_le_iff₀ hr0, mul_one]
      exact hx⟩
    rwa [smul_inv_smul₀ hr0.ne'] at h2
  let c (z : ℂ) : ℂ := (r / max r ‖z‖ : ℝ) • z
  have hr0 (z : ℂ) : 0 < max r ‖z‖ := (one_pos.trans hr).trans_le (le_max_left _ _)
  have hc : Continuous c := (continuous_const.div (continuous_const.max continuous_norm)
    fun z => (hr0 z).ne').smul continuous_id
  have hc1 (z) : ‖c z‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (one_pos.trans hr).le (hr0 z).le),
      div_mul_eq_mul_div, div_le_iff₀ (hr0 z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (one_pos.trans hr).le
  have hc2 {z} (hz : ‖z‖ ≤ r) : c z = z := by
    simp [c, max_eq_left hz, (one_pos.trans hr).ne']
  have hc0 (z) : c z = 0 ↔ z = 0 :=
    smul_eq_zero_iff_right (div_ne_zero (one_pos.trans hr).ne' (hr0 z).ne')
  have hcore (a) : Ψ (a, 0) ∈ range (K i) := hΨK ▸ mem_range_self a
  have hcoreΦ (a) : (Φ (Q (Ψ (a, 0)))).1 ≠ 0 ∧ (Φ (Q (Ψ (a, 0)))).2 = 0 :=
    (hOΦ _ (hKO (hcore a))).imp_right fun h => h.2 (hcore a)
  have hcore' (x : Circle × ℂ) : Ψ x ∈ range (K i) ↔ x.2 = 0 := by
    rw [← hΨK]
    refine ⟨fun ⟨a, ha⟩ => (congrArg Prod.snd (hΨi ha)).symm, fun hx => ⟨x.1, ?_⟩⟩
    rw [← hx]
  have hzero {x : Circle × ℂ} (hx : ‖x.2‖ ≤ r) : (Φ (Q (Ψ x))).2 = 0 ↔ x.2 = 0 :=
    (hOΦ _ (hrO x hx)).2.trans (hcore' x)
  obtain ⟨L, hL, hL0⟩ := exists_hasFDerivAt D h hΨ hcoreΦ (hcore 1)
  obtain ⟨s, k, hs, hsu⟩ := exists_sq_mul_eq (u := fun x => Φ (Q (Ψ (x.1, c x.2))))
    (h.contDiff.continuous.comp (hQ.comp (hΨ'.comp
      (continuous_fst.prodMk (hc.comp continuous_snd)))))
    (fun x => (hOΦ _ (hrO _ (hc1 _))).1) (fun x => (hzero (hc1 _)).trans (hc0 _)) (fun s hs => by
      simpa [(hc0 0).2 rfl] using exists_sq_ne_fst D h.contDiff hD hK hcross
        (hΨ'.comp (continuous_id.prodMk continuous_const)) (fun a b hab =>
          congrArg Prod.fst (hΨi hab)) hΨK hs) (L := L) (hL.congr_of_eventuallyEq (by
        filter_upwards [closedBall_mem_nhds (0 : ℂ) (one_pos.trans hr)] with z hz
        rw [hc2 (mem_closedBall_zero_iff.1 hz)])) hL0
  have he := isEquation_definingFunction hζ
  have hΓ {x : Circle × ℂ} (hx : x.2 = 0) : Ψ x ∈ D.arcLink.link.carrier := by
    obtain ⟨s, hs⟩ := (hcore' x).2 hx
    exact mem_iUnion.2 ⟨i.castSucc, s, by rw [D.arcLink_link_castSucc, hs]⟩
  have hζΨ {x : Circle × ℂ} (hx : ‖x.2‖ < r) : IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (fun y => ζ.toFun (toQuaternion (Ψ y))) Prod.snd x := by
    obtain ⟨a, z⟩ := x
    obtain rfl | hz := eq_or_ne z 0
    · obtain ⟨k, hk⟩ := C.exists_mem_source (Ψ (a, 0))
      exact ((hCζ k _ hk).comp hΨ.contMDiff).symm.trans (hΨC a k hk)
    · refine .of_ne_zero (.of_forall (he.contMDiff.comp hΨ.contMDiff)) (.of_forall contMDiff_snd)
        ?_ hz
      rw [Ne, he.eq_zero_iff]
      intro h1
      obtain ⟨l, q, hq⟩ := mem_iUnion.1 h1
      obtain ⟨T, hT, hT0, -⟩ := h.link l q
      rw [hq] at hT0
      obtain rfl | rfl := hT
      exacts [hz ((hzero hx.le).1 hT0), (hOΦ _ (hrO _ hx.le)).1 hT0]
  obtain ⟨j, hjr, hjΨ, hj'⟩ := hF'.exists_isHopfAlong (V := {x | ‖x.2‖ < r}) (Φ := Φ) hΨ hΨi
    (isOpen_lt continuous_snd.norm continuous_const) (fun x => hζΨ) h.contDiff
      (fun a x hx => hAΦ a ⟨_, subset_closure (hrO x hx.le), rfl⟩) (fun x hx hxΓ => ⟨fun h0 => by
        obtain ⟨l, q, hq⟩ := mem_iUnion.1 (hΓ h0)
        exact hxΓ.2 (.inl ⟨l, q, congrArg Q hq.symm⟩),
          (hOc _ (subset_closure (hrO x hx.le))).self_of_nhds hxΓ⟩) (.inl rfl) hs (k := k)
            fun x hx hx0 => (hsu x hx0).trans
              (congrArg (fun z => Φ (Q (Ψ (x.1, z)))) (hc2 (le_of_lt hx)))
  refine ⟨j.trans j₀, fun x hx => ?_, fun x hx => ?_, fun o ho => (hj' o ho).trans hjT hU₀ hF₀⟩
  · simpa [hjs, hjr] using hx.trans_lt hr
  · exact (hj (j x)).trans (hjΨ x)

end FurtherProofs.Orbifold
