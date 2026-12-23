/-
Paths of framings, followed by unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AxisPhase
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseFamily
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RayAngle

/-!
# Paths of framings as paths of quaternions

A path of framings rests on the circles of one side of a surface and ends in the ball in which the
fan starts as it begins. Up to changes that keep the planes of the last two vectors, the framings on
the way are turned by unit quaternions, which are one on the circles and at the zero in the chart.

## Main results

* `FurtherProofs.KuperbergFramed.exists_quaternion_of_path`: the quaternions.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion ComplexConjugate Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {p : M} {σ δ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : VecThree → M}

/-- A change of a framing that keeps the plane of the last two vectors and its side keeps the zeros
of the combing on this side. -/
theorem unitNormal_eq_iff_of_plane (hσ : σ = 1 ∨ σ = -1) {T : EndThree}
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ w, T w 0 = c * w 0) (hG : ∀ w, G p w = F p (T w)) :
    unitNormal G h p 0 = σ ↔ unitNormal F h p 0 = σ := by
  obtain ⟨c, hc, hT⟩ := hT
  have h1 (w) : (F p).symm w 0 = c * (G p).symm w 0 := by
    have h2 : (F p).symm w = T ((G p).symm w) := by
      rw [LinearEquiv.symm_apply_eq, ← hG, LinearEquiv.apply_symm_apply]
    rw [h2, hT]
  have h2 (w) : (G p).symm w 0 = c⁻¹ * (F p).symm w 0 := by rw [h1, inv_mul_cancel_left₀ hc.ne']
  rw [unitNormal_eq_iff hσ, unitNormal_eq_iff hσ]
  constructor
  · rintro ⟨h3, h4⟩
    obtain ⟨h5, h6⟩ := isCombingZero_of_symm_apply_zero h2 h3
    refine ⟨h5, ?_⟩
    rw [h6, mul_left_comm]
    exact mul_pos (inv_pos.2 hc) h4
  · rintro ⟨h3, h4⟩
    obtain ⟨h5, h6⟩ := isCombingZero_of_symm_apply_zero h1 h3
    refine ⟨h5, ?_⟩
    rw [h6, mul_left_comm]
    exact mul_pos hc h4

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **A path of framings as a path of unit quaternions**, up to changes that keep the planes of the
last two vectors. -/
theorem exists_quaternion_of_path (hσ : σ = 1 ∨ σ = -1) (hγ : ∀ j, Continuous (γ j))
    (hχ : Continuous χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z) (hδ : 0 < δ)
    (hK : Continuous fun q : (unitInterval × M) × VecThree =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hKf : ∀ t, IsFraming o (K t)) (h1 : IsSidePinned h σ γ χ δ (K 1))
    (hball : ∀ v ∈ startBall σ, K 1 (χ v) = K 0 (χ v)) (hrest : ∀ t j z, K t (γ j z) = K 0 (γ j z))
    (hp₀ : ∀ t, unitNormal (K t) h (χ !₂[0, σ / 2, 0]) 0 = σ) :
    ∃ (q : unitInterval × M → ℍ[ℝ]) (T : unitInterval × M → EndThree), Continuous q ∧
      (∀ z, Quaternion.normSq (q z) = 1) ∧ (∀ p, q (0, p) = 1) ∧ (∀ t j z, q (t, γ j z) = 1) ∧
      (∀ t, q (t, χ !₂[0, σ / 2, 0]) = 1) ∧ (∀ v ∈ startBall σ, q (1, χ v) = 1) ∧
      (∀ t p w, K 0 p (rotor (q (t, p)) w) = K t p (T (t, p) w)) ∧ (∀ z, 0 < (T z).det) ∧
      (∀ z, ∃ c : ℝ, 0 < c ∧ ∀ w, T z w 0 = c * w 0) ∧
      IsSideHomotopic o h σ γ χ (K 1) (frameMul (K 0) fun p => rotor (q (1, p))) := by
  have hk : Continuous fun z : unitInterval × M => frameRatio (K 0) (K z.1) z.2 :=
    continuous_frameRatio hK (hKf 0)
  have hkdet (z : unitInterval × M) : 0 < (frameRatio (K 0) (K z.1) z.2).det :=
    det_frameRatio_pos ((hKf 0).2 _) ((hKf _).2 _)
  obtain ⟨T, hT, hTdet, hTi, -, hT0, hT1⟩ := exists_gramSchmidt_path
    ((EuclideanSpace.basisFun (Fin 3) ℝ).reindex (Equiv.swap 0 2)) hk hkdet
  have hk1 (t p) (h : K t p = K 0 p) : frameRatio (K 0) (K t) p = 1 := by
    ext1 v
    rw [frameRatio_apply, h, LinearEquiv.symm_apply_apply]
    rfl
  have hTone (s t p) (h : K t p = K 0 p) : T (s, t, p) = 1 :=
    hT1 _ (.inr fun u v => by simp [hk1 t p h])
  have hTc (z) : ∃ c : ℝ, 0 < c ∧ ∀ v, T z v 0 = c * v 0 := by
    obtain ⟨c, hc, h⟩ := hT0 z
    exact ⟨c, hc, fun v => by simpa [EuclideanSpace.inner_single_left] using h v⟩
  let R : unitInterval × M → EndThree := fun z => frameRatio (K 0) (K z.1) z.2 * T (1, z)
  have hRc : Continuous R := hk.mul (hT.comp (Continuous.prodMk_right 1))
  have hR (z) : ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R z = rotor q := by
    refine exists_rotor_of_inner ?_ fun u v => by simpa [R] using hTi (1, z) u v
    have h : (R z).det = (frameRatio (K 0) (K z.1) z.2).det * (T (1, z)).det :=
      LinearMap.det_comp _ _
    exact h ▸ mul_pos (hkdet z) (hTdet _)
  have hRone (t p) (h : K t p = K 0 p) : R (t, p) = 1 := by simp [R, hk1 t p h, hTone 1 t p h]
  obtain ⟨Q, hQ, hQR, hQ0⟩ := exists_lift_rotor_path hRc hR fun p => hRone 0 p rfl
  have hQK (t p w) : K 0 p (rotor (Q (t, p)) w) = K t p (T (1, t, p) w) := by
    rw [← (hQR (t, p)).2]
    exact (K 0 p).apply_symm_apply _
  set p₀ := χ !₂[0, σ / 2, 0] with hp₀def
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  -- at the zero in the chart only turns about the first axis are left
  have him (t) : (Q (t, p₀)).imJ = 0 ∧ (Q (t, p₀)).imK = 0 := by
    obtain ⟨h2, h3⟩ := (unitNormal_eq_iff hσ).1 (hp₀ 0)
    refine imJ_imK_of_rotor_star (hQR _).1 (n := unitNormal (K 0) h p₀) ⟨?_, ?_⟩ ?_ ?_
    · simp [unitNormal, gradVec_apply, h2.1]
    · simp [unitNormal, gradVec_apply, h2.2]
    · rwa [hp₀ 0]
    · have hb (p) : Function.Bijective (rotor (Q (t, p))) := bijective_of_det_pos (by
        rw [det_rotor, (hQR _).1]
        norm_num)
      have h4 := unitNormal_of_rotor (h := h) (hQR (t, p₀)).1
        (frameMul_apply (K 0) (fun p => rotor (Q (t, p))) (hb p₀))
      rw [← h4, hp₀ 0, unitNormal_eq_iff_of_plane hσ (hTc (1, t, p₀)) fun w =>
        (frameMul_apply (K 0) (fun p => rotor (Q (t, p))) (hb p₀) w).trans (hQK t p₀ w), hp₀ t]
  let f : unitInterval → ℂ := fun t => ⟨(Q (t, p₀)).re, (Q (t, p₀)).imI⟩
  have hfQ (t) : Q (t, p₀) = (f t : ℍ[ℝ]) := by ext <;> simp [f, him t]
  have hf1 (t) : ‖f t‖ = 1 := by
    have h2 := (hQR (t, p₀)).1
    rw [Quaternion.normSq_def', (him t).1, (him t).2] at h2
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk]
    linarith
  obtain ⟨ψ, hψ, hψ0, hψe⟩ := exists_angle_path (X := Unit) (U := univ) (f := fun z => f z.1)
    (Continuous.continuousOn (continuous_complex_mk (Quaternion.continuous_re.comp (by fun_prop))
      (Quaternion.continuous_imI.comp (by fun_prop))))
    (fun t _ _ => norm_ne_zero_iff.1 (by rw [hf1]; exact one_ne_zero))
    fun _ _ => by
      rw [hf1]
      simp [f, hQ0, Complex.ext_iff]
  have hQψ (t) : Q (t, p₀) = ((Circle.exp (ψ (t, ())) : ℂ) : ℍ[ℝ]) := by
    rw [hfQ, hψe t () trivial, hf1, Complex.ofReal_one, one_mul, Circle.coe_exp]
  -- a turn about the first axis near this zero
  obtain ⟨l, hl0, hl1, -⟩ := exists_continuous_zero_one_of_isClosed (s := ⋃ j, range (γ j))
    (t := χ '' startBall σ) (isClosed_iUnion_of_finite fun j => (isCompact_range (hγ j)).isClosed)
    ((isCompact_closedBall _ _).image hχ).isClosed <| by
      refine disjoint_left.2 ?_
      rintro _ hp ⟨v, hv, rfl⟩
      obtain ⟨j, z, hz⟩ := mem_iUnion.1 hp
      exact hoff v (norm_le_one_of_mem_startBall hσ hv) j z hz.symm
  let a : unitInterval × M → ℝ := fun z => -(ψ (z.1, ()) * l z.2)
  have hψc : Continuous fun t => ψ (t, ()) :=
    hψ.comp_continuous (by fun_prop) fun _ => ⟨trivial, trivial⟩
  have ha : Continuous a := ((hψc.comp continuous_fst).mul (l.continuous.comp continuous_snd)).neg
  let E : unitInterval × M → ℍ[ℝ] := fun z => ((Circle.exp (a z) : ℂ) : ℍ[ℝ])
  have hE : Continuous E := continuous_coeComplex.comp (by fun_prop)
  have hE1 (z) : Quaternion.normSq (E z) = 1 := normSq_coe_circle _
  have hEw (z w) : rotor (E z) w = !₂[w 0, Real.cos (2 * a z) * w 1 - Real.sin (2 * a z) * w 2,
      Real.sin (2 * a z) * w 1 + Real.cos (2 * a z) * w 2] := by
    rw [← rotor_axisTurn_single, axisTurn_eq_coe]
  have hEdet (z) : 0 < (rotor (E z)).det := by
    rw [det_rotor, hE1]
    norm_num
  have hEψ (t) (p) (hp : l p = 1) :
      ((Circle.exp (ψ (t, ())) : ℂ) : ℍ[ℝ]) * E (t, p) = 1 := by
    simp only [E, a, hp, mul_one]
    rw [← Quaternion.coeComplex_mul, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero, Circle.coe_one, Quaternion.coeComplex_one]
  have hc : !₂[0, σ / 2, 0] ∈ startBall σ := Metric.mem_closedBall_self (by norm_num)
  refine ⟨fun z => Q z * E z, fun z => T (1, z) * rotor (E z), hQ.mul hE, fun z => ?_, fun p => ?_,
    fun t j z => ?_, fun t => ?_, fun v hv => ?_, fun t p w => ?_, fun z => ?_, fun z => ?_, ?_⟩
  · rw [map_mul, (hQR z).1, hE1, one_mul]
  · simp [E, a, hψ0, hQ0]
  · have h2 : l (γ j z) = 0 := hl0 (mem_iUnion.2 ⟨j, z, rfl⟩)
    have h3 : Q (t, γ j z) = 1 := eq_one_of_rotor_eq_one (s := univ) isPreconnected_univ
      (q := fun t => Q (t, γ j z)) (by fun_prop) (fun t _ => (hQR _).1)
      (fun t _ => (hQR _).2.symm.trans (hRone t _ (hrest t j z))) (mem_univ 0) (mem_univ t) (hQ0 _)
    simp [E, a, h2, h3]
  · show Q (t, p₀) * E (t, p₀) = 1
    rw [hQψ, hEψ t p₀ (hl1 (mem_image_of_mem _ hc))]
  · have hlv (v) (hv : v ∈ startBall σ) : l (χ v) = 1 := hl1 (mem_image_of_mem _ hv)
    have h2 (v) (hv : v ∈ startBall σ) : rotor (Q (1, χ v)) = 1 :=
      (hQR _).2.symm.trans (hRone 1 _ (hball v hv))
    refine eq_one_of_rotor_eq_one (convex_closedBall _ _).isPreconnected
      (q := fun v => Q (1, χ v) * E (1, χ v)) (by fun_prop)
      (fun v _ => by rw [map_mul, (hQR _).1, hE1, one_mul]) (fun v hv => ?_) hc hv ?_
    · have h3 := congrArg rotor (hEψ 1 (χ v) (hlv v hv))
      rw [← hQψ, rotor_mul, rotor_one, h2 _ hc, one_mul] at h3
      rw [rotor_mul, h2 v hv, h3, one_mul]
    · show Q (1, p₀) * E (1, p₀) = 1
      rw [hQψ, hEψ 1 p₀ (hlv _ hc)]
  · rw [rotor_mul_apply, hQK]
    rfl
  · have h2 : (T (1, z) * rotor (E z)).det = (T (1, z)).det * (rotor (E z)).det :=
      LinearMap.det_comp _ _
    exact h2 ▸ mul_pos (hTdet _) (hEdet z)
  · obtain ⟨c, hc, h⟩ := hTc (1, z)
    refine ⟨c, hc, fun w => ?_⟩
    show T (1, z) (rotor (E z) w) 0 = c * w 0
    rw [h, hEw]
    rfl
  · have h2 (s) : Continuous fun p => T (s, 1, p) := hT.comp (by fun_prop)
    have h3 (s) : IsFraming o (frameMul (K 1) fun p => T (s, 1, p)) :=
      isFraming_frameMul (hKf 1) (h2 s) fun p => hTdet _
    have h4 (s) : IsSidePinned h σ γ χ δ (frameMul (K 1) fun p => T (s, 1, p)) :=
      h1.frameMul (fun p => hTdet _) (fun p => hTc _) fun v hv => hTone s 1 _ (hball v hv)
    refine IsSideHomotopic.trans (F' := frameMul (K 1) fun p => T (1, 1, p)) ⟨δ, hδ,
      fun s => frameMul (K 1) fun p => T (s, 1, p), continuous_frameMul_family
        (k := fun s p => T (s, 1, p)) (hKf 1) (hT.comp (f := fun z : unitInterval × M =>
          (z.1, (1 : unitInterval), z.2)) (by fun_prop)) fun s p => hTdet _,
      funext fun p => frameMul_eq_self (hT1 _ (.inl rfl)), rfl, fun s => ⟨h3 s, h4 s⟩⟩ ?_
    have h5 : (frameMul (K 0) fun p => rotor (Q (1, p) * E (1, p))) =
        twistFrame (frameMul (K 1) fun p => T (1, 1, p)) fun p => a (1, p) / π := by
      refine funext fun p => LinearEquiv.ext fun w => ?_
      have h6 : 0 < (rotor (Q (1, p) * E (1, p))).det := by
        rw [det_rotor, map_mul, (hQR _).1, hE1]
        norm_num
      have h7 : 2 * π * (a (1, p) / π) = 2 * a (1, p) := by
        field_simp
      rw [frameMul_apply (K 0) _ (bijective_of_det_pos h6), rotor_mul_apply, hQK, hEw, ← h7,
        ← planeTurn_apply]
      exact (frameMul_apply (K 1) (fun p => T (1, 1, p)) (bijective_of_det_pos (hTdet _)) _).symm
    rw [h5]
    exact (isSideHomotopic_twistFrame (h3 1) hδ (h4 1) (by fun_prop)).symm

end FurtherProofs.KuperbergFramed
