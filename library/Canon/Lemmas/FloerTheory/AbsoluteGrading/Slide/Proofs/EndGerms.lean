/-
The ends of a planar model, seen from a point of the plane at infinity.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel

/-!
# The ends of a planar model

In a planar model of a surface cut along bands a point `c` off the punctures is sent to infinity
by `z ↦ (z - c)⁻¹`.  All ends, the one at infinity included, become points of the plane, and each
side of a band is seen near its point through a germ of a diffeomorphism read in polar coordinates.
The two sides of one band give germs of opposite orientations.

## Main definitions

* `FloerTheory.AbsoluteGrading.endValue`: the point of an end.

## Main results

* `FloerTheory.AbsoluteGrading.exists_endGerm`: the germ of a side.
* `FloerTheory.AbsoluteGrading.det_endGerm_mul_neg`: the orientations of the two sides.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter

noncomputable section

namespace FloerTheory.AbsoluteGrading

open Canon (PlanarModel coreCompl coreSide)
open Canon.AxisPunctures (complement)

variable {n : ℕ} {c : ℂ}

/-- The point of an end when `c` is sent to infinity. -/
def endValue (c : ℂ) : Option (Fin n) → ℂ
  | some j => (((j : ℕ) : ℂ) - c)⁻¹
  | none => 0

/-- Different ends have different points. -/
theorem injective_endValue (hc : c ∈ complement n) : Injective (endValue (n := n) c) := by
  have h0 : ∀ j : Fin n, ((j : ℕ) : ℂ) - c ≠ 0 := fun j h => hc j (sub_eq_zero.1 h).symm
  rintro (_ | i) (_ | j) h <;> simp only [endValue] at h
  · rfl
  · exact absurd h.symm (inv_ne_zero (h0 j))
  · exact absurd h (inv_ne_zero (h0 i))
  · rw [inv_inj, sub_left_inj, Nat.cast_inj] at h
    exact congrArg some (Fin.ext h)

/-- The points of the plane other than the images of points off the punctures are those of the
ends. -/
theorem mem_range_endValue_iff (z : ℂ) :
    z ∈ range (endValue (n := n) c) ↔ ∀ y ∈ complement n, y ≠ c → (y - c)⁻¹ ≠ z := by
  constructor
  · rintro ⟨_ | j, rfl⟩ y hy hyc h <;> simp only [endValue] at h
    · exact hyc (sub_eq_zero.1 (inv_eq_zero.1 h))
    · exact hy j (sub_left_injective (inv_inj.1 h))
  · intro h
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨none, rfl⟩
    by_contra hr
    refine h (c + z⁻¹) (fun j hj => hr ⟨some j, ?_⟩) (by simpa using hz) (by simp)
    show (((j : ℕ) : ℂ) - c)⁻¹ = z
    rw [← hj]
    simp

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T] {g : ℕ}
  {b : Fin g → ℝ × ℝ → T}

/-- A complex function with a derivative which is not zero has real Jacobian not zero. -/
theorem det_restrictScalars_ne_zero {f : ℂ → ℂ} {a w : ℂ} (hf : HasDerivAt f a w) (ha : a ≠ 0)
    {L : ℂ →L[ℝ] ℂ} (hL : Injective L) {v : ℂ} (hw : L v = w) :
    (fderiv ℝ (f ∘ L) v).det ≠ 0 := by
  subst hw
  rw [((hf.hasFDerivAt.restrictScalars ℝ).comp v L.hasFDerivAt).fderiv]
  refine fun h0 => ?_
  have hinj : Injective (((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).comp L) :=
    Injective.comp (g := fun x : ℂ => x • a) (fun x y h => mul_right_cancel₀ ha h) hL
  exact (LinearEquiv.ofInjectiveEndo _ hinj).isUnit_det'.ne_zero h0

/-- **The germ of a side.**  Near the point of its end a side is read in polar coordinates by a
germ of a diffeomorphism. -/
theorem exists_endGerm (M : PlanarModel b n)
    (hc : c ∈ complement n) (k : Fin g × Bool) :
    ∃ (ψ : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ ψ v) ∧
      (fderiv ℝ ψ 0).det ≠ 0 ∧ ψ 0 = endValue c (M.endEquiv k) ∧
      ∀ t u : ℝ, 0 < u → u < ρ →
        ψ (u * Complex.exp ((2 * π * t : ℝ) * Complex.I)) =
          (M.invFun (b k.1 (t, coreSide k.2 * u)) - c)⁻¹ := by
  set L₀ : ℂ →L[ℝ] ℂ := if M.sign k = 1 then ContinuousLinearMap.id ℝ ℂ
    else Complex.conjCLE.toContinuousLinearMap
  have hL₀ : Injective L₀ := by
    simp only [L₀]
    split_ifs
    exacts [injective_id, Complex.conjCLE.injective]
  have hpolar : ∀ t u : ℝ, L₀ (u * Complex.exp ((2 * π * t : ℝ) * Complex.I)) =
      u * Complex.exp ((2 * π * ((M.sign k : ℤ) * t) : ℝ) * Complex.I) := fun t u => by
    rcases Int.units_eq_one_or (M.sign k) with h | h <;> simp only [L₀, h]
    · simp
    · rw [if_neg (by decide)]
      show conj _ = _
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      congr 1
      push_cast
      ring_nf
  have hside : ∀ t u : ℝ, 0 < u → u < M.radius →
      M.invFun (b k.1 (t, coreSide k.2 * u)) =
        Canon.AxisPunctures.endPoint (M.endEquiv k) u ((M.sign k : ℤ) * t) := fun t u hu hu' => by
    rw [← M.toFun_endPoint k u t hu hu',
      M.leftInvOn (Canon.AxisPunctures.endPoint_mem_complement _ hu
        (((mul_lt_mul_of_pos_right hu' (by positivity)).trans_le M.radius_le).le) _)]
  cases hl : M.endEquiv k with
  | some j =>
    have h0 : ((j : ℕ) : ℂ) + L₀ 0 - c ≠ 0 := fun h =>
      hc j (sub_eq_zero.1 (by simpa using h)).symm
    have hd : HasDerivAt (fun v : ℂ => (((j : ℕ) : ℂ) + v - c)⁻¹)
        (-1 / (((j : ℕ) : ℂ) + L₀ 0 - c) ^ 2) (L₀ 0) :=
      (((hasDerivAt_id _).const_add _).sub_const c).inv h0
    refine ⟨fun v => (((j : ℕ) : ℂ) + L₀ v - c)⁻¹, M.radius, M.radius_pos, ?_,
      det_restrictScalars_ne_zero hd (div_ne_zero (by norm_num) (pow_ne_zero _ h0)) hL₀ rfl,
      by simp [endValue], fun t u hu hu' => ?_⟩
    · have hcont : Continuous fun v => ((j : ℕ) : ℂ) + L₀ v - c := by fun_prop
      filter_upwards [hcont.continuousAt.eventually_ne h0] with v hv
      exact ((contDiffAt_const.add L₀.contDiff.contDiffAt).sub contDiffAt_const).inv hv
    · simp only [hside t u hu hu', hl, hpolar, Canon.AxisPunctures.endPoint]
  | none =>
    set L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp L₀
    have hL : Injective L := Complex.conjCLE.injective.comp hL₀
    have hd : HasDerivAt (fun w : ℂ => w * (1 - c * w)⁻¹) 1 (L 0) := by
      have h1 : HasDerivAt (fun w : ℂ => (1 - c * w)⁻¹) (-(-(c * 1)) / (1 - c * 0) ^ 2) 0 :=
        (((hasDerivAt_id (0 : ℂ)).const_mul c).const_sub 1).inv (by simp)
      rw [show L 0 = 0 from map_zero L]
      exact ((hasDerivAt_id (0 : ℂ)).mul h1).congr_deriv (by simp)
    refine ⟨fun v => L v * (1 - c * L v)⁻¹, M.radius, M.radius_pos, ?_,
      det_restrictScalars_ne_zero hd one_ne_zero hL rfl, by simp [endValue],
      fun t u hu hu' => ?_⟩
    · have hcont : Continuous fun v => 1 - c * L v := by fun_prop
      filter_upwards [hcont.continuousAt.eventually_ne (show 1 - c * L 0 ≠ 0 by simp)] with v hv
      exact L.contDiff.contDiffAt.mul ((contDiffAt_const.sub
        (contDiffAt_const.mul L.contDiff.contDiffAt)).inv hv)
    · rw [hside t u hu hu', hl, Canon.AxisPunctures.endPoint]
      show conj (L₀ _) * (1 - c * conj (L₀ _))⁻¹ = _
      rw [hpolar]
      set z : ℂ := conj ((u : ℂ) * Complex.exp ((2 * π * ((M.sign k : ℤ) * t) : ℝ) * Complex.I))
      have hz : ((u⁻¹ : ℝ) : ℂ) * Complex.exp ((2 * π * ((M.sign k : ℤ) * t) : ℝ) * Complex.I) =
          z⁻¹ := by
        simp only [z]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I, mul_inv, ← Complex.exp_neg, Complex.ofReal_inv]
        congr 2
        ring
      rw [hz]
      have hz0 : z ≠ 0 := by simp [z, hu.ne', Complex.exp_ne_zero]
      rw [show z⁻¹ - c = (1 - c * z) * z⁻¹ by
        rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hz0, mul_one], mul_inv, inv_inv, mul_comm]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A local diffeomorphism on a connected open set has one orientation there. -/
theorem det_mfderiv_mul_pos {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] {f : S → S'} {U : Set S} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U)
    (hd : ∀ x ∈ U, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det ≠ 0) {x y : S} (hx : x ∈ U)
    (hy : y ∈ U) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det *
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y : ℂ →L[ℝ] ℂ).det := by
  set J : S → ℝ := fun z => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ).det
  have hs : ∀ z ∈ U, ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z' := fun z hz =>
    eventually_of_mem (hU.mem_nhds hz) fun _ hz' => hf.contMDiffAt (hU.mem_nhds hz')
  have hcover := hUc.subset_or_subset (u := {z ∈ U | 0 < J z}) (v := {z ∈ U | J z < 0})
    (isOpen_iff_mem_nhds.2 fun z hz =>
      inter_mem (hU.mem_nhds hz.1) (FloerAnalysis.eventually_det_mfderiv_pos (hs z hz.1) hz.2))
    (isOpen_iff_mem_nhds.2 fun z hz =>
      inter_mem (hU.mem_nhds hz.1)
        (FloerAnalysis.MOV.eventually_det_mfderiv_neg (hs z hz.1) hz.2))
    (disjoint_left.2 fun z h h' => h.2.asymm h'.2)
    (fun z hz => (hd z hz).lt_or_gt.symm.imp (⟨hz, ·⟩) (⟨hz, ·⟩))
  rcases hcover with h | h
  exacts [mul_pos (h hx).2 (h hy).2, mul_pos_of_neg_of_neg (h hx).2 (h hy).2]

omit [RiemannSurface S] in
/-- A map with a left inverse near a point has Jacobian not zero there. -/
theorem det_mfderiv_ne_zero_of_leftInverse {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] {f : S → S'} {g : S' → S} {x : S}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x)) (he : g ∘ f =ᶠ[𝓝 x] id) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det ≠ 0 := fun h => by
  have h1 := FloerAnalysis.det_mfderiv_comp hg hf
  rw [he.mfderiv_eq, mfderiv_id, h, mul_zero] at h1
  exact one_ne_zero ((LinearMap.det_id (M := ℂ) (A := ℝ)).symm.trans h1)

/-- The Jacobian of `z ↦ ε z.im exp (2 π i z.re)`. -/
theorem hasFDerivAt_sidePolar {ε : ℝ} (hε : ε * ε = 1) (z : ℂ) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt
      (fun w : ℂ => ((ε * w.im : ℝ) : ℂ) * Complex.exp ((2 * π * w.re : ℝ) * Complex.I)) D z ∧
        D.det = -(2 * π * z.im) := by
  refine ⟨_, ((Complex.ofRealCLM.hasFDerivAt.comp z
    (Complex.imCLM.hasFDerivAt.const_mul ε)).mul ((Complex.ofRealCLM.hasFDerivAt.comp z
      (Complex.reCLM.hasFDerivAt.const_mul (2 * π))).mul_const Complex.I).cexp), ?_⟩
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.exp_re, Complex.exp_im]
  linear_combination (-(2 * π * z.im) * (ε * ε)) * Real.sin_sq_add_cos_sq (2 * π * z.re) -
    (2 * π * z.im) * hε

variable [IsManifold (𝓡 2) ∞ T] [T2Space T]

/-- **The two sides of a band give germs of opposite orientations.** -/
theorem det_endGerm_mul_neg (d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T)
    (hb : ∀ i, Canon.IsAnnularBand (𝓡 2) (b i)) (hd : Pairwise (Disjoint on fun i => range (b i)))
    (M : PlanarModel b n) (i : Fin g) {ψ : Bool → ℂ → ℂ}
    (hψ : ∀ s, ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (ψ s) v)
    (hdet : ∀ s, (fderiv ℝ (ψ s) 0).det ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hval : ∀ (s : Bool) (t u : ℝ), 0 < u → u < ρ →
      ψ s (u * Complex.exp ((2 * π * t : ℝ) * Complex.I)) =
        (M.invFun (b i (t, coreSide s * u)) - c)⁻¹) :
    (fderiv ℝ (ψ true) 0).det * (fderiv ℝ (ψ false) 0).det < 0 := by
  set Z : Set ℂ := complement n \ {c}
  have hZo : IsOpen Z := Canon.AxisPunctures.isOpen_complement.sdiff isClosed_singleton
  have hZc : IsPreconnected Z := by
    have hZ : Z = (insert c (range fun k : Fin n => ((k : ℕ) : ℂ)))ᶜ := by
      ext z
      simp [Z, complement, eq_comm, and_comm]
    rw [hZ]
    exact (((finite_range _).insert c).countable.isPathConnected_compl_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank
        (one_lt_two.trans_eq Complex.finrank_real_complex.symm))).isConnected.isPreconnected
  set Ω : Set S := d ⁻¹' (coreCompl b ∩ M.invFun ⁻¹' Z)
  have hΩo : IsOpen Ω := (M.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
    (Canon.isOpen_coreCompl hb) hZo).preimage d.continuous
  have hΩc : IsPreconnected Ω := by
    have hΩ : Ω = d.symm '' (M.toFun '' Z) := by
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        exact ⟨d y, ⟨M.invFun (d y), hy', M.rightInvOn hy⟩, d.symm_apply_apply y⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [mem_preimage, d.apply_symm_apply]
        refine ⟨M.mapsTo_toFun hz.1, ?_⟩
        show M.invFun (M.toFun z) ∈ Z
        rwa [M.leftInvOn hz.1]
    rw [hΩ]
    exact (hZc.image _ (M.contMDiffOn_toFun.continuousOn.mono sdiff_subset)).image _
      d.symm.continuous.continuousOn
  set G : S → ℂ := fun y => (M.invFun (d y) - c)⁻¹
  have hG : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G Ω := fun y hy => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => M.invFun (d y)) y :=
      ((M.contMDiffOn_invFun.contMDiffAt ((Canon.isOpen_coreCompl hb).mem_nhds hy.1))).comp y
        d.contMDiff.contMDiffAt
    exact ((contDiffAt_id.sub contDiffAt_const).inv
      (sub_ne_zero.2 hy.2.2)).contMDiffAt.comp (f := fun y => M.invFun (d y)) y h1
  have hGd : ∀ y ∈ Ω, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G y : ℂ →L[ℝ] ℂ).det ≠ 0 := fun y hy => by
    have hz : G y ≠ 0 := inv_ne_zero (sub_ne_zero.2 hy.2.2)
    have hH : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => d.symm (M.toFun (c + z⁻¹))) (G y) := by
      refine d.symm.contMDiff.contMDiffAt.comp (G y)
        (((M.contMDiffOn_toFun.contMDiffAt ?_)).comp (G y)
          (contDiffAt_const.add (contDiffAt_id.inv hz)).contMDiffAt)
      refine Canon.AxisPunctures.isOpen_complement.mem_nhds ?_
      simpa [G] using hy.2.1
    refine det_mfderiv_ne_zero_of_leftInverse ((hG.contMDiffAt (hΩo.mem_nhds hy)).mdifferentiableAt
      (by simp)) (hH.mdifferentiableAt (by simp)) ?_
    filter_upwards [hΩo.mem_nhds hy] with x hx
    simp [G, M.rightInvOn hx.1]
  set B : ℂ → S := fun z => d.symm (b i (z.re, z.im))
  have hB : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B :=
    d.symm.contMDiff.comp ((hb i).contMDiff.comp
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.contMDiff)
  have hBd : ∀ z, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B z : ℂ →L[ℝ] ℂ).det ≠ 0 := fun z => by
    have h : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B z) := by
      have h0 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (fun z : ℂ => (z.re, z.im)) z :=
        (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).differentiableAt.mdifferentiableAt
      have h1 := (hb i).contMDiff.mdifferentiableAt (x := (z.re, z.im)) (by simp)
      rw [show B = d.symm ∘ (b i ∘ fun z : ℂ => (z.re, z.im)) from rfl,
        mfderiv_comp z (d.symm.mdifferentiable (by simp) _) (h1.comp z h0),
        mfderiv_comp z h1 h0, mfderiv_eq_fderiv,
        show fderiv ℝ (fun z : ℂ => (z.re, z.im)) z = (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)
          from (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).fderiv]
      exact ((d.symm.isLocalDiffeomorph _).bijective_mfderiv (by simp)).comp
        (((hb i).bijective_mfderiv _).comp Complex.equivRealProdCLM.bijective)
    exact (LinearEquiv.ofBijective (M := ℂ) (M₂ := ℂ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B z).toLinearMap h).isUnit_det'.ne_zero
  -- the Jacobians near the centres
  have hev : ∀ s, ∀ᶠ v in 𝓝 (0 : ℂ),
      0 < (fderiv ℝ (ψ s) v).det * (fderiv ℝ (ψ s) 0).det := fun s => by
    have hd1 : ContinuousAt (fderiv ℝ (ψ s)) 0 :=
      ((hψ s).self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
    exact continuousAt_const.eventually_lt
      (((ContinuousLinearMap.continuous_det.continuousAt).comp hd1).mul continuousAt_const)
      (mul_self_pos.2 (hdet s))
  have hsmall : ∀ᶠ v in 𝓝 (0 : ℂ), (∀ s, 0 < (fderiv ℝ (ψ s) v).det * (fderiv ℝ (ψ s) 0).det) ∧
      ∀ s, ContDiffAt ℝ ∞ (ψ s) v :=
    (eventually_all.2 hev).and (eventually_all.2 hψ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  obtain ⟨r, hr, hrlt⟩ : ∃ r : ℝ, 0 < r ∧ r < min ε (min ρ M.radius) :=
    ⟨_, half_pos (lt_min hε (lt_min hρ M.radius_pos)),
      half_lt_self (lt_min hε (lt_min hρ M.radius_pos))⟩
  simp only [lt_min_iff] at hrlt
  obtain ⟨hrε, hrρ, hrM⟩ := hrlt
  have hcore : ∀ (s : Bool) (t u : ℝ), 0 < u → u < ρ → d (B ⟨t, coreSide s * u⟩) ∈ coreCompl b :=
    fun s t u hu _ => by
      simpa [B] using Canon.apply_mem_coreCompl hb hd i (q := (t, coreSide s * u))
        (mul_ne_zero (Canon.coreSide_ne_zero s) hu.ne')
  -- the Jacobian of the chart and the band along the two sides
  have key : ∀ s : Bool, ∃ z, B z ∈ Ω ∧ ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (B z) : ℂ →L[ℝ] ℂ).det *
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B z : ℂ →L[ℝ] ℂ).det) * (fderiv ℝ (ψ s) 0).det * coreSide s
        < 0 := by
    intro s
    -- a point where the chart does not meet the point sent to infinity
    obtain ⟨t, ht⟩ : ∃ t : ℝ, M.invFun (b i (t, coreSide s * r)) ≠ c := by
      by_contra! h
      have h2 := (hb i).injective_mod (0, coreSide s * r) (1 / 2, coreSide s * r) (by
        rw [← M.rightInvOn (Canon.apply_mem_coreCompl hb hd i (q := ((0 : ℝ), coreSide s * r))
            (mul_ne_zero (Canon.coreSide_ne_zero s) hr.ne')), h 0,
          ← M.rightInvOn (Canon.apply_mem_coreCompl hb hd i (q := ((1 / 2 : ℝ), coreSide s * r))
            (mul_ne_zero (Canon.coreSide_ne_zero s) hr.ne')), h (1 / 2)])
      obtain ⟨-, m, hm⟩ := h2
      have hm' : (((2 * m : ℤ)) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_inj.1 hm'
      omega
    set z : ℂ := ⟨t, coreSide s * r⟩
    have hzΩ : B z ∈ Ω := by
      refine ⟨hcore s t r hr hrρ, M.mapsTo_invFun (hcore s t r hr hrρ), ?_⟩
      show M.invFun (d (B z)) ≠ c
      simpa [B, z] using ht
    refine ⟨z, hzΩ, ?_⟩
    have hzim : z.im = coreSide s * r := rfl
    set P : ℂ → ℂ := fun w =>
      ((coreSide s * w.im : ℝ) : ℂ) * Complex.exp ((2 * π * w.re : ℝ) * Complex.I)
    obtain ⟨D, hD, hDdet⟩ := hasFDerivAt_sidePolar (Canon.coreSide_mul_self s) z
    have hPz : P z = (r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
      simp only [P, z, ← mul_assoc, Canon.coreSide_mul_self, one_mul]
    have hmem : P z ∈ Metric.ball (0 : ℂ) ε := by
      rw [hPz, mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        mul_one, Real.norm_of_nonneg hr.le]
      exact hrε
    obtain ⟨hsign, hsm⟩ := hball _ hmem
    have heq : G ∘ B =ᶠ[𝓝 z] ψ s ∘ P := by
      have hc' : Continuous fun w : ℂ => coreSide s * w.im := by fun_prop
      have h0 : coreSide s * z.im = r := by
        rw [hzim, ← mul_assoc, Canon.coreSide_mul_self, one_mul]
      filter_upwards [hc'.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (a := 0) (b := ρ)
        (by rw [h0]; exact hr) (by rw [h0]; exact hrρ))] with w hw
      show (M.invFun (d (d.symm (b i (w.re, w.im)))) - c)⁻¹ = ψ s (P w)
      rw [d.apply_symm_apply, hval s w.re _ hw.1 hw.2, ← mul_assoc, Canon.coreSide_mul_self,
        one_mul]
    have hcomp := FloerAnalysis.det_mfderiv_comp
      ((hG.contMDiffAt (hΩo.mem_nhds hzΩ)).mdifferentiableAt (by simp))
      (hB.mdifferentiableAt (x := z) (by simp))
    rw [heq.mfderiv_eq, mfderiv_eq_fderiv,
      fderiv_comp z ((hsm s).differentiableAt (by simp)) hD.differentiableAt, hD.fderiv] at hcomp
    have hc2 : ((fderiv ℝ (ψ s) (P z)).comp D).det = (fderiv ℝ (ψ s) (P z)).det * D.det :=
      LinearMap.det_comp _ _
    erw [← hcomp]
    erw [hc2]
    rw [hDdet, hzim]
    have := hsign s
    have hs := Canon.coreSide_mul_self s
    have hkey : 0 < 2 * π * r * ((fderiv ℝ (ψ s) (P z)).det * (fderiv ℝ (ψ s) 0).det) :=
      mul_pos (by positivity) this
    linear_combination hkey - (2 * π * r * ((fderiv ℝ (ψ s) (P z)).det *
      (fderiv ℝ (ψ s) 0).det)) * hs
  obtain ⟨z, hz, h1⟩ := key true
  obtain ⟨z', hz', h2⟩ := key false
  have hJ := det_mfderiv_mul_pos hΩo hΩc hG hGd hz hz'
  have hJB := det_mfderiv_mul_pos isOpen_univ isPreconnected_univ hB.contMDiffOn
    (fun x _ => hBd x) (mem_univ z) (mem_univ z')
  simp only [coreSide, cond_true, cond_false, mul_one, mul_neg, neg_lt_zero] at h1 h2
  nlinarith [mul_pos (neg_pos.2 h1) h2, mul_pos hJ hJB]

end FloerTheory.AbsoluteGrading
