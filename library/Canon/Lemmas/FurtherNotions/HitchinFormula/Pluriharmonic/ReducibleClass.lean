/-
Pluriharmonic functions near the reducible classes of genus two.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Cone
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.ReducibleFamily
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Slices
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Twist
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Pluriharmonic functions near the reducible classes

In homogeneous coordinates of the moduli space for `(2, 2, 0)` the reducible classes that are not
central form a hypersurface, and the families of representations at these classes are branched along
it.  So a pluriharmonic function on the irreducible locus whose negative part is integrable has a
logarithm there, up to a bounded function.  The coordinates by the determinants of the Szegő kernel
show this off the classes with spinors, and the twists carry it to all classes.

## Main results

* `FurtherNotions.HitchinFormula.exists_log_of_abelianRep`: the logarithm, off the classes with spinors.
* `FurtherNotions.HitchinFormula.exists_projectiveFrame_log`: the logarithm at all reducible classes
  that are not central.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Filter Metric Topology MeasureTheory
open scoped ContDiff Matrix MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} {x : Fin 3 → ℂ} {m : Fin 3 → ℂ → ℂ}

/-- **A pluriharmonic function near a reducible class** that is not central and has no spinors is a
multiple of a logarithm, up to a bounded function. -/
theorem exists_log_of_abelianRep {Q : QuantumModuli 2 2 0} {hh : IsTeichmullerPoint h}
    (F : ProjectiveFrame Q h hh 4) (hx : Szego.IsTriple (markingHom h) x m)
    (hF : ∀ p, Q.proj p ∉ spinorLocus h →
      F.toFun p = F.toFun p 0 • szegoCoordinates h x (Q.proj p))
    {κ : (Fin 4 → ℂ) → SpecialUnitaryModuli 2 2 0}
    (hκ : ∀ (a : ℂ) p, a ≠ 0 → κ (a • F.toFun p) = Q.proj p) (hκc : ContinuousOn κ {0}ᶜ)
    {f : (Fin 4 → ℂ) → ℝ} (hf : ∀ z, z ≠ 0 → κ z ∈ irreducibleModuli 2 2 0 → IsPluriharmonicAt f z)
    (hfs : ∀ (a : ℂ) z, a ≠ 0 → f (a • z) = f z)
    {c s ε : Fin 2 × Fin 2 → ℝ} {hε : ∀ x, ε x * ε x = 1} {x₀ : Fin 2 × Fin 2} {r : ℝ} (hr : 0 < r)
    (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1) (hs : 0 < s (0, 0)) {G : Tip.AbelianCoord → Tip.Rep}
    (hG : ∀ y ∈ ball (0 : Tip.AbelianCoord) r, Tip.IsRegularCoord c s y ∧
      Tip.IsSlit (Tip.abelianFamily c s y) ∧
        Tip.quad (G y) = Tip.shift hε x₀ (Tip.toRep (Tip.abelianFamily c s y)))
    (hGm : ∀ N ∈ 𝓝 (0 : Tip.AbelianCoord), ∀ᶠ m in
      𝓝 (Quotient.mk'' (G 0) : SpecialUnitaryModuli 2 2 0), ∃ y ∈ N, Quotient.mk'' (G y) = m)
    (hD : Quotient.mk'' (G 0) ∉ spinorLocus h)
    (hint : IntegrableAtFilter (fun y =>
      min (f (szegoCoordinates h x (Quotient.mk'' (G y)))) 0) (𝓝 (0 : Tip.AbelianCoord)))
    {z₀ : Fin 4 → ℂ} (hz₀ : z₀ ≠ 0) (hz : κ z₀ = Quotient.mk'' (G 0)) :
    ∃ (a C : ℝ) (d : (Fin 4 → ℂ) → ℝ), (∀ᶠ z in 𝓝 z₀, ContinuousAt d z) ∧ (∀ z, 0 ≤ d z) ∧
      ∀ᶠ z in 𝓝 z₀, (d z = 0 ↔ κ z ∉ irreducibleModuli 2 2 0) ∧
        (κ z ∈ irreducibleModuli 2 2 0 → |f z - a * Real.log (d z)| ≤ C) := by
  have hc0 : ∀ m, szegoCoordinates h x m 0 = 1 := fun m => rfl
  have hc1 : ∀ m, szegoCoordinates h x m ≠ 0 := fun m h0 => one_ne_zero ((hc0 m).symm.trans
    (congrFun h0 0))
  have hco : ∀ m ∉ spinorLocus h, κ (szegoCoordinates h x m) = m := by
    intro m hm
    obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj Q).surjective m
    have h1 := hF p hm
    have h2 : F.toFun p 0 ≠ 0 := fun h0 => F.ne_zero p (by rw [h1, h0, zero_smul])
    rw [(eq_inv_smul_iff₀ h2).2 h1.symm, hκ _ p (inv_ne_zero h2)]
  have hsc : ∀ z, z ≠ 0 → κ z ∉ spinorLocus h → z 0 ≠ 0 ∧ z = z 0 • szegoCoordinates h x (κ z) := by
    intro z h0 h1
    obtain ⟨a, ha⟩ := exists_smul_of_classMap_eq F hκ (hc1 (κ z)) h0 (hco _ h1)
    have h2 : z 0 = a := by rw [ha, Pi.smul_apply, hc0, smul_eq_mul, mul_one]
    exact ⟨fun h3 => h0 (by rw [ha, ← h2, h3, zero_smul]), by rw [h2]; exact ha⟩
  -- the affine coordinates along the family
  let Φ : ((Fin 2 × Fin 2 → ℝ) × ℂ) ≃L[ℝ] Tip.AbelianCoord :=
    (ContinuousLinearEquiv.refl ℝ _).prodCongr Complex.basisOneI.equivFunL
  have hΦ : ∀ y, Φ y = (y.1, ![y.2.re, y.2.im]) := fun y => rfl
  let A : (Fin 4 → ℂ) →L[ℂ] (Fin 3 → ℂ) := ContinuousLinearMap.pi fun i => .proj i.succ
  let q : (Fin 2 × Fin 2 → ℝ) × ℂ → Fin 3 → ℂ := fun y =>
    A (szegoCoordinates h x (Quotient.mk'' (G (Φ y))))
  have hqc : ∀ m, Fin.cons 1 (A (szegoCoordinates h x m)) = szegoCoordinates h x m :=
    fun m => funext fun i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl
  have h0r := mem_ball_self (x := (0 : Tip.AbelianCoord)) hr
  have hDo := (isClosed_spinorLocus le_rfl hh).isOpen_compl
  -- the domain
  have hN : ∀ᶠ y in 𝓝 (0 : Tip.AbelianCoord), y ∈ ball (0 : Tip.AbelianCoord) r ∧
      Quotient.mk'' (G y) ∉ spinorLocus h :=
    (isOpen_ball.eventually_mem h0r).and
      ((continuousAt_mk_abelianRep hG h0r).eventually (hDo.mem_nhds hD))
  have hΦ0 : Tendsto Φ (𝓝 0) (𝓝 0) := Φ.continuous.tendsto' 0 0 (map_zero _)
  obtain ⟨F', hF', hF0, hFη, hFt⟩ := exists_hasFDerivAt_szegoCoordinates hG hh hx hcs hs hr hD
  have hq' : HasFDerivAt q
      ((A.restrictScalars ℝ).comp (F'.comp (Φ : _ →L[ℝ] Tip.AbelianCoord))) 0 :=
    (A.restrictScalars ℝ).hasFDerivAt.comp 0 (HasFDerivAt.comp 0
      (g := fun y => szegoCoordinates h x (Quotient.mk'' (G y))) (by rwa [map_zero]) Φ.hasFDerivAt)
  have hne : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
  have hdet : ∀ k, ContDiffAt ℝ ∞ (fun y =>
      szegoDet h (x (k + 1)) (x (k + 2)) (Quotient.mk'' (G y))) 0 := fun k =>
    (isEntrySmoothAt_szegoDet (T := ℝ) (h := fun _ => h) (t := 0) le_rfl (fun _ => hh)
      (fun _ _ _ => contDiffAt_const) hD (hx.mem _) (hx.mem _)
      fun γ => hx.moebius_ne (hne k) γ).comp (τ := fun _ => 0) contDiffAt_const
        (Tip.contDiffAt_entries (Tip.contDiffAt_quad_abelianRep hG h0r))
  have hq : ContDiffAt ℝ 2 q 0 := contDiffAt_pi.2 fun k =>
    Complex.conjCLE.contDiff.contDiffAt.comp 0 (ContDiffAt.comp 0
      (g := fun y => szegoDet h (x (k + 1)) (x (k + 2)) (Quotient.mk'' (G y)))
      (by rw [map_zero]; exact (hdet k).of_le (WithTop.coe_le_coe.2 le_top)) Φ.contDiff.contDiffAt)
  have hinj : ∀ y ∈ Φ ⁻¹' {y | y ∈ ball (0 : Tip.AbelianCoord) r ∧
      Quotient.mk'' (G y) ∉ spinorLocus h}, ∀ y' ∈ Φ ⁻¹' {y | y ∈ ball (0 : Tip.AbelianCoord) r ∧
      Quotient.mk'' (G y) ∉ spinorLocus h}, q y = q y' ↔ y' = y ∨ y' = (y.1, -y.2) := by
    intro y hy y' hy'
    have h1 : q y = q y' ↔ Φ y' = Φ y ∨ Φ y' = ((Φ y).1, -(Φ y).2) := by
      rw [← mk_abelianRep_eq_iff hcs hG hy.1 hy'.1,
        ← (injOn_szegoCoordinates hh hx).eq_iff hy.2 hy'.2]
      exact ⟨fun h0 => by rw [← hqc, ← hqc (Quotient.mk'' (G (Φ y')))]; exact congrArg _ h0,
        fun h0 => congrArg A h0⟩
    have h2 : ((Φ y).1, -(Φ y).2) = Φ (y.1, -y.2) := by simp [hΦ]
    rw [h1, h2, Φ.injective.eq_iff, Φ.injective.eq_iff]
  have hopen : ∀ N ∈ 𝓝 (0 : (Fin 2 × Fin 2 → ℝ) × ℂ), q '' N ∈ 𝓝 (q 0) := by
    intro N hN
    have h1 : Continuous fun v : Fin 3 → ℂ => (Fin.cons 1 v : Fin 4 → ℂ) := by fun_prop
    have h2 : κ (Fin.cons 1 (q 0)) = Quotient.mk'' (G 0) := by
      rw [hqc, hco, map_zero]
      rwa [map_zero]
    have h3 : Tendsto (fun v : Fin 3 → ℂ => κ (Fin.cons 1 v)) (𝓝 (q 0))
        (𝓝 (Quotient.mk'' (G 0))) := by
      rw [← h2]
      exact (hκc.continuousAt (isOpen_compl_singleton.mem_nhds (hqc _ ▸ hc1 _))).comp
        (f := fun v : Fin 3 → ℂ => (Fin.cons 1 v : Fin 4 → ℂ)) h1.continuousAt
    have h4 : Φ '' N ∈ 𝓝 0 := by
      rw [← map_zero Φ]
      exact Φ.toHomeomorph.isOpenMap.image_mem_nhds hN
    filter_upwards [h3.eventually (hGm _ h4), h3.eventually (hDo.mem_nhds hD)] with v h5 h6
    obtain ⟨_, ⟨y, hy, rfl⟩, hyv⟩ := h5
    refine ⟨y, hy, ?_⟩
    have h7 := (hsc (Fin.cons 1 v) (fun h0 => one_ne_zero (congrFun h0 0)) h6).2
    rw [← hyv, Fin.cons_zero, one_smul] at h7
    exact congrArg A h7.symm
  have hirr : ∀ y, Φ y ∈ ball (0 : Tip.AbelianCoord) r →
      (Quotient.mk'' (G (Φ y)) ∈ irreducibleModuli 2 2 0 ↔ y.2 ≠ 0) := fun y hy =>
    (mk_abelianRep_mem_iff hG hy).trans Complex.basisOneI.equivFunL.map_eq_zero_iff.not
  have hfq : ∀ᶠ y in 𝓝 (0 : (Fin 2 × Fin 2 → ℝ) × ℂ), y.2 ≠ 0 →
      IsPluriharmonicAt (fun v => f (Fin.cons 1 v)) (q y) := by
    filter_upwards [hΦ0 hN] with y hy hy0
    have h1 := (hirr y hy.1).2 hy0
    refine IsPluriharmonicAt.comp (κ := fun v : Fin 3 → ℂ => (Fin.cons 1 v : Fin 4 → ℂ)) ?_ ?_
    · rw [hqc]
      exact hf _ (hc1 _) (by rwa [hco _ hy.2])
    · exact contDiffAt_pi.2 (Fin.cases contDiffAt_const fun i => (contDiff_apply ℂ ℂ i).contDiffAt)
  have hint' : IntegrableAtFilter (fun y => min (f (Fin.cons 1 (q y))) 0) (𝓝 0)
      ((volume : Measure (Fin 2 × Fin 2 → ℝ)).prod (volume : Measure ℂ)) := by
    obtain ⟨N, hN, hNi⟩ := hint
    have h1 : MeasurePreserving Φ ((volume : Measure (Fin 2 × Fin 2 → ℝ)).prod
        (volume : Measure ℂ)) volume :=
      (MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi
    refine ⟨Φ ⁻¹' N, hΦ0 hN, ?_⟩
    have h2 := (h1.integrableOn_comp_preimage Φ.toHomeomorph.measurableEmbedding).2 hNi
    simpa only [q, hqc, Function.comp_def] using h2
  obtain ⟨a, C, d, hd, hd0, hdf⟩ := exists_log_of_slices (μ := volume) (q := q)
    (f := fun v => f (Fin.cons 1 v)) (by
      rw [← Module.finrank_mul_finrank ℝ ℂ (Fin 3 → ℂ), Complex.finrank_real_complex,
        Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]
      simp) hq (fun η => by
        rw [hq'.fderiv]
        exact (congrArg A (hFη _)).trans (map_zero A)) (fun t ht => by
        rw [hq'.fderiv] at ht
        have h1 : A (F' (t, 0)) = 0 := by
          rw [← ht]
          change _ = A (F' (Φ (t, 0)))
          rw [show Φ (t, 0) = (t, 0) from Prod.ext rfl (map_zero Complex.basisOneI.equivFunL)]
        exact hFt t (funext (Fin.cases (hF0 _) fun i => congrFun h1 i)))
        (hΦ0 hN) hinj hopen hfq hint'
  -- the result in homogeneous coordinates
  have hz₀D : κ z₀ ∉ spinorLocus h := by rwa [hz]
  have hκ₀ := hκc.continuousAt (isOpen_compl_singleton.mem_nhds hz₀)
  have hz0 : ContinuousAt (fun z : Fin 4 → ℂ => z 0) z₀ := (continuous_apply 0).continuousAt
  have h1 : ∀ᶠ z in 𝓝 z₀, z ≠ 0 ∧ κ z ∉ spinorLocus h ∧ z 0 ≠ 0 :=
    (isOpen_ne.eventually_mem hz₀).and ((hκ₀.eventually (hDo.mem_nhds hz₀D)).and
      (hz0.eventually_ne (hsc _ hz₀ hz₀D).1))
  have h2 : ∀ z, z ≠ 0 → κ z ∉ spinorLocus h → (z 0)⁻¹ • z = szegoCoordinates h x (κ z) :=
    fun z h0 h1 => ((eq_inv_smul_iff₀ (hsc z h0 h1).1).2 (hsc z h0 h1).2.symm).symm
  have h3 : ∀ z : Fin 4 → ℂ, z 0 ≠ 0 → ContinuousAt (fun z : Fin 4 → ℂ => A ((z 0)⁻¹ • z)) z :=
    fun z h0 => A.continuous.continuousAt.comp
      (((continuous_apply 0).continuousAt.inv₀ h0).smul continuousAt_id)
  refine ⟨a, C, fun z => d (A ((z 0)⁻¹ • z)), ?_, fun z => hd0 _, ?_⟩
  · have h4 : A ((z₀ 0)⁻¹ • z₀) = q 0 := by
      rw [h2 z₀ hz₀ hz₀D, hz]
      simp only [q, map_zero]
    filter_upwards [(h3 z₀ (hsc _ hz₀ hz₀D).1).eventually (h4 ▸ hd), h1] with z h5 h6
    exact h5.comp (f := fun z : Fin 4 → ℂ => A ((z 0)⁻¹ • z)) (h3 z h6.2.2)
  · have h4 : Φ '' {y | Φ y ∈ ball (0 : Tip.AbelianCoord) r ∧ (d (q y) = 0 ↔ y.2 = 0) ∧
        (y.2 ≠ 0 → |f (Fin.cons 1 (q y)) - a * Real.log (d (q y))| ≤ C)} ∈ 𝓝 0 := by
      rw [← map_zero Φ]
      exact Φ.toHomeomorph.isOpenMap.image_mem_nhds
        ((hΦ0.eventually (hN.mono fun y hy => hy.1)).and hdf)
    filter_upwards [hκ₀.eventually (hz ▸ hGm _ h4), h1] with z h5 h6
    obtain ⟨_, ⟨y, ⟨hy, h7, h8⟩, rfl⟩, hyz⟩ := h5
    have h9 : q y = A ((z 0)⁻¹ • z) := by rw [h2 z h6.1 h6.2.1, ← hyz]
    have h10 : f (Fin.cons 1 (q y)) = f z := by
      rw [← hfs (z 0)⁻¹ z (inv_ne_zero h6.2.2), h2 z h6.1 h6.2.1, ← hyz]
      exact congrArg f (hqc _)
    rw [h10, h9] at h8
    rw [h9] at h7
    rw [← hyz, hirr y hy, h7, not_not]
    exact ⟨Iff.rfl, h8⟩

/-- **Pluriharmonic functions near the reducible classes**: in suitable homogeneous coordinates a
pluriharmonic function on the irreducible locus whose negative part is integrable near the reducible
classes that are not central is a multiple of a logarithm near each of these, up to a bounded
function. -/
theorem exists_projectiveFrame_log (Q : QuantumModuli 2 2 0)
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∃ F : ProjectiveFrame Q h hh 4,
      ∀ {κ : (Fin 4 → ℂ) → SpecialUnitaryModuli 2 2 0} {H : SpecialUnitaryModuli 2 2 0 → ℝ},
        (∀ (a : ℂ) p, a ≠ 0 → κ (a • F.toFun p) = Q.proj p) → ContinuousOn κ {0}ᶜ →
        (∀ z, z ≠ 0 → κ z ∈ irreducibleModuli 2 2 0 → IsPluriharmonicAt (fun z => H (κ z)) z) →
        IsAbelianIntegrable (fun m => min (H m) 0) →
        ∀ {z₀ : Fin 4 → ℂ} {ρ₀ : Tip.Rep}, z₀ ≠ 0 → κ z₀ = Quotient.mk'' ρ₀ →
          Tip.IsCommuting (Tip.quad ρ₀) → Tip.imaginaryParts (Tip.quad ρ₀) ≠ 0 →
          ∃ (a C : ℝ) (d : (Fin 4 → ℂ) → ℝ), (∀ᶠ z in 𝓝 z₀, ContinuousAt d z) ∧ (∀ z, 0 ≤ d z) ∧
            ∀ᶠ z in 𝓝 z₀, (d z = 0 ↔ κ z ∉ irreducibleModuli 2 2 0) ∧
              (κ z ∈ irreducibleModuli 2 2 0 → |H (κ z) - a * Real.log (d z)| ≤ C) := by
  have := nonempty_irrTotal Q
  obtain ⟨U, x, β, F, hU, h0, hF, hx, hs, hβ⟩ := exists_isProjectiveFamily_szego Q
    (T := ℝ) (h := fun _ => h) (fun _ => hh) (fun _ _ _ => contDiff_const) 0
  obtain ⟨P, hP⟩ := hF.exists_eq 0 h0
  obtain ⟨m, hm⟩ := hx 0 h0
  let Ψ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Q.BundleLift (QuantumModuli.IsTwist χ) := fun χ =>
    (nonempty_bundleLift_isTwist_genusTwo χ).some
  choose A hA using fun χ => P.exists_twistMatrix rfl (Ψ χ)
  refine ⟨P, fun {κ H} hκ hκc hH hint {z₀ ρ₀} hz₀ hz hc hρ₀ => ?_⟩
  obtain ⟨b, p₀, rfl⟩ := P.exists_eq_smul rfl z₀
  have hb : b ≠ 0 := fun h0 => hz₀ (by rw [h0, zero_smul])
  obtain ⟨χ, hχ⟩ := P.exists_twist_ne_zero hA p₀ 0
  rw [hκ b p₀ hb] at hz
  have hD : Q.proj ((Ψ χ).toHomeomorph p₀) ∉ spinorLocus h := fun h1 => hχ (by
    rw [← hA, hP]
    exact (hs 0 h0 _).base_eq_zero _ rfl h1)
  -- the family at the twisted class
  obtain ⟨σ, hσ, T, hT, hTm⟩ := exists_twistRep χ
  have hz' := (hTm _ ρ₀).2 (hz ▸ (Ψ χ).rel_proj p₀)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, Tip.dotIm (Tip.quad (T ρ₀) x₀) (Tip.quad (T ρ₀) x₀) ≠ 0 := by
    by_contra! h1
    refine hρ₀ ?_
    ext1 x
    have h2 := h1 x
    rw [hT, Tip.shift_apply, add_zero, Tip.dotIm, add_eq_zero_iff_of_nonneg (add_nonneg
      (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _), add_eq_zero_iff_of_nonneg
        (mul_self_nonneg _) (mul_self_nonneg _)] at h2
    have h3 : σ x ≠ 0 := fun h0 => by simpa [h0] using hσ x
    simp only [mul_self_eq_zero, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul, mul_eq_zero, h3, false_or] at h2
    exact sub_eq_zero.2 (by ext <;> simp [h2])
  obtain ⟨ε, c, s, hε, ρ₁, hρ₁, hcs, hs', hsl, hq₁⟩ := Tip.exists_quad_eq_shift (by
    rw [hT, (Tip.isSymmetry_shift hσ 0).isCommuting_iff]; exact hc) hx₀
  obtain ⟨r, hr, G, hG0, hG, hGm⟩ := Tip.exists_abelianRep hcs hs' hsl hq₁
  have hG₀ : Quotient.mk'' (G 0) = Q.proj ((Ψ χ).toHomeomorph p₀) := by rw [hG0, hρ₁, hz']
  -- the family at the class
  have hσε : ∀ x, σ x * ε x * (σ x * ε x) = 1 := fun x => by
    linear_combination ε x * ε x * hσ x + hε x
  have hint' := hint c s (fun x => σ x * ε x) hσε x₀ r (fun y => T (G y)) hr hcs hs' fun y hy =>
    ⟨(hG y hy).1, (hG y hy).2.1, by
      rw [hT, (hG y hy).2.2]
      funext x
      rw [Tip.shift_apply, Tip.shift_apply, Tip.shift_apply, smul_smul, add_zero]⟩
  -- the function in the twisted coordinates
  have hAu := P.isUnit_twistMatrix hA χ
  have hAi : ∀ (a : ℂ) q, (A χ)⁻¹ *ᵥ a • P.toFun ((Ψ χ).toHomeomorph q) = a • P.toFun q := by
    intro a q
    rw [hA, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hAu), Matrix.one_mulVec]
  have hΨ : ∀ z : Fin 4 → ℂ, z ≠ 0 → ∃ (a : ℂ) (q : Q.Total), a ≠ 0 ∧
      z = a • P.toFun ((Ψ χ).toHomeomorph q) := by
    intro z hz
    obtain ⟨a, q, rfl⟩ := P.exists_eq_smul rfl z
    exact ⟨a, (Ψ χ).toHomeomorph.symm q, fun h0 => hz (by rw [h0, zero_smul]),
      by rw [Homeomorph.apply_symm_apply]⟩
  have hirr : ∀ q, Q.proj ((Ψ χ).toHomeomorph q) ∈ irreducibleModuli 2 2 0 ↔
      Q.proj q ∈ irreducibleModuli 2 2 0 := by
    refine fun q => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · obtain ⟨q', hq'⟩ := (Ψ χ).restrict.surjective ⟨_, h1⟩
      have h2 := congrArg Subtype.val hq'
      rw [(Ψ χ).restrict_apply] at h2
      exact (Ψ χ).toHomeomorph.injective h2 ▸ q'.2
    · rw [← (Ψ χ).restrict_apply ⟨q, h1⟩]
      exact ((Ψ χ).restrict ⟨q, h1⟩).2
  have hPs : ∀ p, Q.proj p ∉ spinorLocus h →
      P.toFun p = P.toFun p 0 • szegoCoordinates h x (Q.proj p) := fun p hp => by
    rw [hP]
    exact (hs 0 h0 _).eq_smul p rfl hp
  have hκT : ∀ y, Quotient.mk'' (G y) ∉ spinorLocus h →
      κ ((A χ)⁻¹ *ᵥ szegoCoordinates h x (Quotient.mk'' (G y))) = Quotient.mk'' (T (G y)) := by
    intro y hy
    obtain ⟨p, hp⟩ := (isOpenQuotientMap_proj Q).surjective (Quotient.mk'' (G y))
    obtain ⟨q, rfl⟩ := (Ψ χ).toHomeomorph.surjective p
    have h1 := hPs _ (hp ▸ hy)
    have h2 : P.toFun ((Ψ χ).toHomeomorph q) 0 ≠ 0 := fun h0 =>
      P.ne_zero _ (h1.trans (by rw [h0, zero_smul]))
    rw [← hp, (eq_inv_smul_iff₀ h2).2 h1.symm, hAi, hκ _ q (inv_ne_zero h2)]
    exact (hTm _ _).1 (hp ▸ (Ψ χ).rel_proj q)
  have hint'' : IntegrableAtFilter (fun y => min (H (κ ((A χ)⁻¹ *ᵥ
      szegoCoordinates h x (Quotient.mk'' (G y))))) 0) (𝓝 (0 : Tip.AbelianCoord)) := by
    obtain ⟨N, hN, hNi⟩ := hint'
    have h1 := continuousAt_mk_abelianRep hG (mem_ball_self hr)
    obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (h1.preimage_mem_nhds
      ((isClosed_spinorLocus le_rfl hh).isOpen_compl.mem_nhds (by rwa [hG₀]))))
    exact ⟨ball 0 δ, ball_mem_nhds 0 hδ, (hNi.mono_set fun y hy => (hδN hy).1).congr_fun
      (fun y hy => by beta_reduce; rw [hκT y (hδN hy).2]) measurableSet_ball⟩
  obtain ⟨a, C, d, hd, hd0, hdf⟩ := exists_log_of_abelianRep P hm hPs hκ hκc
    (f := fun z => H (κ ((A χ)⁻¹ *ᵥ z))) (fun z hz hzi => by
      obtain ⟨a, q, ha, rfl⟩ := hΨ z hz
      rw [hκ _ _ ha, hirr] at hzi
      refine IsPluriharmonicAt.comp (f := fun z => H (κ z)) (κ := fun z => (A χ)⁻¹ *ᵥ z) ?_
        (LinearMap.toContinuousLinearMap (A χ)⁻¹.mulVecLin).contDiff.contDiffAt
      rw [hAi]
      exact hH _ (smul_ne_zero ha (P.ne_zero q)) (by rwa [hκ _ _ ha])) (fun a z ha => by
      by_cases hz : z = 0
      · rw [hz, smul_zero]
      · obtain ⟨b, q, hb, rfl⟩ := hΨ z hz
        rw [smul_smul, hAi, hAi, hκ _ _ hb, hκ _ _ (mul_ne_zero ha hb)])
      hr hcs hs' hG (by rwa [hG0]) (by rwa [hG₀]) hint'' (z₀ := A χ *ᵥ b • P.toFun p₀)
      (by rw [Matrix.mulVec_smul, ← hA]; exact smul_ne_zero hb (P.ne_zero _))
      (by rw [Matrix.mulVec_smul, ← hA, hκ _ _ hb, hG₀])
  have hAc : Continuous fun z : Fin 4 → ℂ => A χ *ᵥ z :=
    Continuous.matrix_mulVec continuous_const continuous_id
  refine ⟨a, C, fun z => d (A χ *ᵥ z), ?_, fun z => hd0 _, ?_⟩
  · filter_upwards [hAc.continuousAt.eventually hd] with z hz
    exact hz.comp (f := fun z => A χ *ᵥ z) hAc.continuousAt
  · filter_upwards [hAc.continuousAt.eventually hdf, isOpen_ne.eventually_mem hz₀] with z h1 h2
    obtain ⟨a', q, rfl⟩ := P.exists_eq_smul rfl z
    have ha : a' ≠ 0 := fun h0 => h2 (by rw [h0, zero_smul])
    have h3 : A χ *ᵥ a' • P.toFun q = a' • P.toFun ((Ψ χ).toHomeomorph q) := by
      rw [Matrix.mulVec_smul, ← hA]
    rw [h3, hAi, hκ _ _ ha, hirr, ← hκ _ q ha] at h1
    rwa [h3]

end FurtherNotions.HitchinFormula
