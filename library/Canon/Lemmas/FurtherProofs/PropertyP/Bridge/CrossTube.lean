/-
A complex structure on the cylinder over a three-manifold is changed in a solid torus so that a
fibre becomes a complex curve.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ConjugateFields
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps

/-!
# Changes of a complex structure next to a knot

Complex structures on the cylinder over a framed three-manifold, the same at all times, are
functions `v` with values in the quaternions such that `v x * v x = -1`.  On a closed connected
surface any two of them are homotopic off a disc.  If a solid torus meets the surface in this disc
only, the function is changed there, along all parallels of the core, by what is missing in the
disc, and then it is homotopic to any given one on the surface.

## Main definitions and results

* `FurtherProofs.PropertyP.IsCrossTube`: solid tori which cross a surface once.
* `FurtherProofs.PropertyP.IsCollar.exists_field`: the change of the function.
* `FurtherProofs.PropertyP.IsCollar.exists_normal`: the positive normal of a fibre of a map to the
  circle.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {E : N → ℂ} {J : S × ℝ → N} {ρ : ℝ}

/-- A solid torus `T` which meets the surface `j` in one disc, with its projection `π` to the
surface.  Over the open part `D` of the disc it lies in the closed set `C`. -/
structure IsCrossTube (j : S → N) (T C : Set N) (D : Set S) (π : N → S) : Prop where
  isOpen : IsOpen T
  isClosed : IsClosed C
  subset : C ⊆ T
  isOpen_disc : IsOpen D
  nonempty : D.Nonempty
  mem : ∀ s ∈ D, j s ∈ T
  apply_eq : ∀ s, j s ∈ T → π (j s) = s
  contMDiffAt : ∀ x ∈ T, ContMDiffAt (𝓡 3) (𝓡 2) ∞ π x
  apply_mem : ∀ x ∈ T, j (π x) ∈ T
  mem_closed : ∀ x ∈ T, π x ∈ D → x ∈ C

namespace IsCollar

/-- A function without zeros on the surface which is homotopic to `1` extends, with the homotopy. -/
theorem exists_extension [Nonempty S] (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (hE1 : ∀ x, ‖E x‖ = 1)
    {Φ : ℝ × S → ℍ[ℝ]} (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ) (h0 : ∀ p, Φ p ≠ 0)
    (h1 : ∀ s, Φ (0, s) = 1) :
    ∃ W : ℝ × N → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ W ∧ (∀ p, W p ≠ 0) ∧
      (∀ x, W (0, x) = 1) ∧ ∀ s, W (1, J (s, 0)) = Φ (1, s) := by
  classical
  have hρ0 := hJ.pos
  obtain ⟨r, hrJ, hr⟩ := hJ.exists_projection hρ.le
  set b : ℂ → ℝ := fun z => Real.smoothTransition
    ((z.re - Real.cos (ρ / 2)) / (1 - Real.cos (ρ / 2))) with hb
  have hbs : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp
    ((Complex.reCLM.contDiff.sub contDiff_const).div_const _)
  have hcos : Real.cos ρ < Real.cos (ρ / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hρ.le (by linarith)
  have hcos1 : Real.cos (ρ / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have hb0 : ∀ z : ℂ, z.re ≤ Real.cos (ρ / 2) → b z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hb1 : b 1 = 1 := by
    simp only [hb, Complex.one_re]
    rw [div_self (by linarith), Real.smoothTransition.one]
  have hlt : ∀ x, |Complex.arg (E x)| < ρ ↔ Real.cos ρ < (E x).re := fun x => by
    have h2 := Complex.cos_arg (norm_ne_zero_iff.1 ((hE1 x).trans_ne one_ne_zero))
    rw [hE1, div_one, ← Real.cos_abs] at h2
    rw [← h2]
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hρ0.le, hρ.le⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩).symm
  have hrec : Continuous fun p : ℝ × N => (E p.2).re :=
    Complex.continuous_re.comp (hE.continuous.comp continuous_snd)
  refine ⟨fun p => if |Complex.arg (E p.2)| < ρ then Φ (p.1 * b (E p.2), r p.2) else 1, fun p => ?_,
    fun p => ?_, fun x => ?_, fun s => ?_⟩
  · by_cases hp : |Complex.arg (E p.2)| < ρ
    · have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
          (fun p : ℝ × N => Φ (p.1 * b (E p.2), r p.2)) p :=
        (hΦ _).comp p ((contMDiffAt_fst.mul (hbs.contMDiff.contMDiffAt.comp p
          (hE.contMDiffAt.comp p contMDiffAt_snd))).prodMk ((hr _ hp).2.comp p contMDiffAt_snd))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hrec).mem_nhds ((hlt _).1 hp)] with q hq
      exact if_pos ((hlt _).2 hq)
    · refine (contMDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hrec continuous_const).mem_nhds
        ((not_lt.1 fun h => hp ((hlt _).2 h)).trans_lt hcos)] with q hq
      rw [hb0 _ hq.le, mul_zero, h1, ite_self]
  · beta_reduce
    split_ifs
    exacts [h0 _, one_ne_zero]
  · simp [h1]
  · have h2 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hρ0, hρ0⟩
    have h3 : E (J (s, 0)) = 1 := by simp [hJ.apply_eq s 0 h2]
    simp only [h3, Complex.arg_one, abs_zero, hρ0, if_true, hb1, mul_one, hrJ s 0 h2]

/-- **The change of a complex structure** in a solid torus which crosses the surface once:
afterwards it is homotopic to one with given values on the surface. -/
theorem exists_field [CompactSpace S] [ConnectedSpace S] [T2Space S] [IsManifold (𝓡 2) ∞ S]
    (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi) (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E)
    (hE1 : ∀ x, ‖E x‖ = 1) {T C : Set N} {D : Set S} {π : N → S}
    (hT : IsCrossTube (fun s => J (s, 0)) T C D π) {v : N → ℍ[ℝ]}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ x, v x * v x = -1) {n : S → ℍ[ℝ]}
    (hn : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn1 : ∀ s, n s * n s = -1) {p : ℍ[ℝ]} (hp : p * p = -1)
    (hpT : ∀ x ∈ T, v x ≠ p) :
    ∃ V : ℝ × N → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ V ∧ (∀ p, V p * V p = -1) ∧
      (∀ x ∉ T, V (0, x) = v x) ∧ ∀ s, V (1, J (s, 0)) = n s := by
  classical
  have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ fun s => J (s, 0) :=
    hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦD⟩ := exists_conj_off (I := 𝓡 2) (by simp) (hv.comp hj)
    (fun s => hv1 _) hn hn1 hT.isOpen_disc hT.nonempty
  obtain ⟨W, hW, hW0, hW1, hWΦ⟩ := hJ.exists_extension hρ hE hE1 hΦ hΦ0 hΦ1
  have hU : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ fun s => Φ (1, s) :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hconj : ∀ {a u : ℍ[ℝ]}, u ≠ 0 → a * a = -1 → u * a * u⁻¹ * (u * a * u⁻¹) = -1 :=
    fun {a u} h0 ha => by
      rw [mul_assoc (u * a), ← mul_assoc u⁻¹, ← mul_assoc u⁻¹, inv_mul_cancel₀ h0, one_mul,
        ← mul_assoc, mul_assoc u, ha, mul_neg_one, neg_mul, mul_inv_cancel₀ h0]
  -- the field in the solid torus
  let g : N → ℍ[ℝ] := fun x => 1 - v x * -p
  have hp' : -p * -p = -1 := by rw [neg_mul_neg, hp]
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g := fun x =>
    contMDiffAt_const.sub (contMDiffAt_mul (hv x) contMDiffAt_const)
  have hg0 : ∀ x ∈ T, g x ≠ 0 := fun x hx =>
    one_sub_mul_ne_zero (hv1 x) fun h => hpT x hx (neg_injective h).symm
  have hgp : ∀ x, SemiconjBy (g x) (-p) (v x) := fun x => semiconjBy_one_sub_mul (hv1 x) hp'
  let R : N → ℍ[ℝ] := fun x => g x * (g (J (π x, 0)))⁻¹ * (Φ (1, π x))⁻¹
  have hR : ∀ x ∈ T, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ R x ∧ R x ≠ 0 := fun x hx => by
    have h1 := hT.contMDiffAt x hx
    have h2 := hg0 _ (hT.apply_mem x hx)
    exact ⟨contMDiffAt_mul (contMDiffAt_mul (hg x) (contMDiffAt_inv ((hg _).comp x
      ((hj _).comp x h1)) h2)) (contMDiffAt_inv ((hU _).comp x h1) (hΦ0 _)),
      mul_ne_zero (mul_ne_zero (hg0 x hx) (inv_ne_zero h2)) (inv_ne_zero (hΦ0 _))⟩
  let w : N → ℍ[ℝ] := fun x => if x ∈ T then R x * n (π x) * (R x)⁻¹ else v x
  have hwC : ∀ x ∉ C, w x = v x := fun x hx => by
    by_cases hxT : x ∈ T
    · have h1 : SemiconjBy (R x) (n (π x)) (v x) := ((hgp x).mul_left
        (hgp _).inv_symm_left₀).mul_left (hΦD _ fun h => hx (hT.mem_closed x hxT h)).inv_symm_left₀
      simp only [w, if_pos hxT, h1.eq, mul_inv_cancel_right₀ (hR x hxT).2]
    · exact if_neg hxT
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w := fun x => by
    by_cases hx : x ∈ T
    · refine (contMDiffAt_mul (contMDiffAt_mul (hR x hx).1 ((hn _).comp x (hT.contMDiffAt x hx)))
        (contMDiffAt_inv (hR x hx).1 (hR x hx).2)).congr_of_eventuallyEq ?_
      filter_upwards [hT.isOpen.mem_nhds hx] with y hy
      exact if_pos hy
    · refine (hv x).congr_of_eventuallyEq ?_
      filter_upwards [hT.isClosed.isOpen_compl.mem_nhds fun h => hx (hT.subset h)] with y hy
      exact hwC y hy
  have hw1 : ∀ x, w x * w x = -1 := fun x => by
    by_cases hx : x ∈ T
    · simp only [w, if_pos hx]
      exact hconj (hR x hx).2 (hn1 _)
    · simp only [w, if_neg hx, hv1]
  refine ⟨fun p => W p * w p.2 * (W p)⁻¹, fun p => contMDiffAt_mul (contMDiffAt_mul (hW p)
    ((hw _).comp p contMDiffAt_snd)) (contMDiffAt_inv (hW p) (hW0 p)),
    fun p => hconj (hW0 p) (hw1 _), fun x hx => ?_, fun s => ?_⟩
  · simp only [hW1, one_mul, inv_one, mul_one, w, if_neg hx]
  · have h1 : SemiconjBy (Φ (1, s)) (w (J (s, 0))) (n s) := by
      by_cases hs : J (s, 0) ∈ T
      · have h2 : R (J (s, 0)) = (Φ (1, s))⁻¹ := by
          simp only [R, hT.apply_eq s hs, mul_inv_cancel₀ (hg0 _ hs), one_mul]
        simp only [w, if_pos hs, h2, hT.apply_eq s hs, inv_inv]
        rw [SemiconjBy, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hΦ0 _), one_mul]
      · simp only [w, if_neg hs]
        exact hΦD s fun h => hs (hT.mem s h)
    simp only [hWΦ]
    rw [h1.eq, mul_inv_cancel_right₀ (hΦ0 _)]

/-- **The positive normal** of the fibre, in a frame of the three-manifold. -/
theorem exists_normal [IsManifold (𝓡 3) ∞ N] (hJ : IsCollar E J ρ)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
    ∃ n : S → ℍ[ℝ], ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ n ∧ ∀ s, n s * n s = -1 ∧
      0 < (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E (J (s, 0)) ((n s).imI • f 0 (J (s, 0)) +
        (n s).imJ • f 1 (J (s, 0)) + (n s).imK • f 2 (J (s, 0)))).im := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  let d : Fin 3 → S → ℝ := fun i s => (frameDeriv f i E (J (s, 0))).im
  have hd : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (d i) := fun i => Complex.imCLM.contDiff.comp_contMDiff
    ((contMDiff_frameDeriv (contMDiffOn_univ.1 (hf.contMDiffOn i)) hE).comp
      (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)))
  let m : S → ℍ[ℝ] := fun s => d 0 s • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + d 1 s • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) +
    d 2 s • (⟨0, 0, 0, 1⟩ : ℍ[ℝ])
  have hm : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ m := (((hd 0).smul contMDiff_const).add
    ((hd 1).smul contMDiff_const)).add ((hd 2).smul contMDiff_const)
  have hmI : ∀ s, m s = ⟨0, d 0 s, d 1 s, d 2 s⟩ := fun s => by ext <;> simp [m]
  have hm0 : ∀ s, m s ≠ 0 := fun s h => by
    have hd0 : ∀ i, d i s = 0 := by
      rw [hmI] at h
      have h1 := (Quaternion.ext_iff.1 h).2
      exact fun i => by fin_cases i; exacts [h1.1, h1.2.1, h1.2.2]
    have h1 : (Complex.imLm ∘ₗ (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E (J (s, 0))).toLinearMap :
        TangentSpace (𝓡 3) (J (s, 0)) →ₗ[ℝ] ℝ) = 0 :=
      (hf.toBasisAt (mem_univ (J (s, 0)))).ext fun i => by
        rw [hf.toBasisAt_coe]
        exact hd0 i
    have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => J (s, t) :=
      hJ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have h3 := ((hE.mdifferentiableAt (x := J (s, 0)) (by simp)).hasMFDerivAt.comp (0 : ℝ)
      (h2.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    have h4 : HasDerivAt (fun t => (E (J (s, t))).im) (Real.cos 0) 0 := by
      refine (Real.hasDerivAt_sin 0).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
      rw [hJ.apply_eq s t ht, Complex.exp_ofReal_mul_I_im]
    have h5 := (Complex.imCLM.hasFDerivAt.comp (0 : ℝ) h3).hasDerivAt.unique h4
    rw [Real.cos_zero] at h5
    exact zero_ne_one ((LinearMap.congr_fun h1 (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun t : ℝ => J (s, t)) 0 (1 : ℝ))).symm.trans h5)
  refine ⟨fun s => ‖m s‖⁻¹ • m s, fun s => ContMDiffAt.smul (((contDiffAt_norm ℝ
    (hm0 s)).comp_contMDiffAt (hm s)).inv₀ (norm_ne_zero_iff.2 (hm0 s))) (hm s),
    fun s => ⟨normalize_mul_self (by simp [hmI]) (hm0 s), ?_⟩⟩
  have h3 : ∀ a b c : ℝ, (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E (J (s, 0)) (a • f 0 (J (s, 0)) +
      b • f 1 (J (s, 0)) + c • f 2 (J (s, 0)))).im = a * d 0 s + b * d 1 s + c * d 2 s :=
    fun a b c => by
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      show (a • frameDeriv f 0 E (J (s, 0)) + b • frameDeriv f 1 E (J (s, 0)) +
        c • frameDeriv f 2 E (J (s, 0))).im = _
      simp [d]
  have h4 : ‖m s‖ * ‖m s‖ = d 0 s ^ 2 + d 1 s ^ 2 + d 2 s ^ 2 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', hmI]
    simp
  rw [h3, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    show (m s).imI = d 0 s by rw [hmI], show (m s).imJ = d 1 s by rw [hmI],
    show (m s).imK = d 2 s by rw [hmI]]
  have h5 : ‖m s‖⁻¹ * (‖m s‖ * ‖m s‖) = ‖m s‖ :=
    inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (hm0 s)) _
  rw [h4] at h5
  simp only [smul_eq_mul]
  linarith [norm_pos_iff.2 (hm0 s)]

end IsCollar

end FurtherProofs.PropertyP
