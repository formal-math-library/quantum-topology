/-
Fields twisted in a thin tube of a knot and made to run against the cores of a surgery.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Balance
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Coordinates
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Disc
import Canon.Bridge.Proofs.Surgery.AlongExchange
import Canon.EulerStructure.Charge
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SmoothAdapted
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeDirection

/-!
# Twists in thin tubes

A knot with a tube has a thin tube of period one, run backwards.  When this misses the new solid
tori of a surgery, a field and its twist along the knot are homotopic to two fields against the
cores, of which the second is the first turned over in the thin tube through the radial vectors.

## Main definitions

* `FurtherTheory.ChargeChern.knotTube`: the thin tube.

## Main results

* `FurtherTheory.ChargeChern.exists_homotopy_against`
* `FurtherTheory.ChargeChern.exists_twistedFields`
-/

noncomputable section

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function Metric Canon Canon.FieldDegree Canon.Link.IsSurgeryGluing

namespace FurtherTheory.ChargeChern

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- Sums of two continuous families of tangent vectors over one map are continuous. -/
theorem continuous_add_family {α : Type*} [TopologicalSpace α] {f : α → M} {X Y : α → E3}
    (hX : Continuous fun a => (⟨f a, X a⟩ : TangentBundle (𝓡 3) M))
    (hY : Continuous fun a => (⟨f a, Y a⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun a => (⟨f a, X a + Y a⟩ : TangentBundle (𝓡 3) M) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨hp, h1⟩ := (FiberBundle.continuousAt_totalSpace _ _).1 (hX.continuousAt (x := a))
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨hp, ?_⟩
  set e := trivializationAt E3 (TangentSpace (𝓡 3) : M → Type _) (f a)
  have h2 := ((FiberBundle.continuousAt_totalSpace _ _).1 (hY.continuousAt (x := a))).2
  refine (h1.add h2).congr ?_
  filter_upwards [hp.preimage_mem_nhds (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' _))] with b hb
  show (e ⟨f b, (X b : TangentSpace (𝓡 3) (f b))⟩).2 + (e ⟨f b, Y b⟩).2 =
    (e ⟨f b, (X b + Y b : E3)⟩).2
  exact ((e.linear ℝ hb).map_add _ _).symm

/-- The ends of a homotopy through fields without zeros represent one Euler structure. -/
theorem mk_eq_of_homotopy {H : unitInterval → M → E3}
    (hc : Continuous fun q : unitInterval × M => (⟨q.2, H q.1 q.2⟩ : TangentBundle (𝓡 3) M))
    (hne : ∀ s x, H s x ≠ 0) {u v : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : _root_.SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hv : _root_.SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (h0 : ∀ x, H 0 x = (u x : E3)) (h1 : ∀ x, H 1 x = (v x : E3)) :
    _root_.SmoothEulerStructure.mk u hu = _root_.SmoothEulerStructure.mk v hv := by
  refine Quotient.sound fun x => ⟨fun t y => H (projIcc 0 1 zero_le_one t) y, ?_, ?_, ?_⟩
  · exact (hc.comp (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk
      continuous_snd)).continuousOn
  · exact fun t _ y _ => ⟨hne _ y, fun hy => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy; exact hy.elim⟩
  · exact fun y _ => ⟨(congrArg (fun t => H t y) (projIcc_left zero_le_one)).trans (h0 y),
      (congrArg (fun t => H t y) (projIcc_right zero_le_one)).trans (h1 y)⟩

/-- **A homotopy to a field against the cores, constant off the tori of radius two.** -/
theorem exists_homotopy_against {o : ManifoldOrientation (𝓡 3) M} {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
    {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) (hu0 : ∀ x, u x ≠ 0) :
    ∃ H : unitInterval → M → E3,
      (Continuous fun q : unitInterval × M => (⟨q.2, H q.1 q.2⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ s x, H s x ≠ 0) ∧ (∀ x, H 0 x = (u x : E3)) ∧
      (∀ s x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → σ i p ≠ x) → H s x = (u x : E3)) ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
        H 1 (σ i p) = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (-1, 0) := by
  have := g.t2Space
  have hsys := g.isTubeSystem_solid
  let e := UnknotTube.splitEquiv
  let c : Fin L.numComponents → ℝ × ℂ → E3 := fun i p => coordField (σ i) u p
  have hc : ∀ i, Continuous (c i) := fun i => continuous_iff_continuousAt.2 fun p =>
    g.continuousAt_coordField i (q := id) continuousAt_id
      (hu.comp (hsys.isLocalDiffeomorph i).contMDiff.continuous).continuousAt
  have hcu : ∀ i p, differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (e (c i p)) = (u (σ i p) : E3) :=
    fun i p => by
      simp only [c, coordField, e, ContinuousLinearEquiv.apply_symm_apply]
      exact g.differential_solid_inverse i p _
  have hc0 : ∀ i p, c i p ≠ 0 := fun i p h => hu0 (σ i p) (by
    show (u (σ i p) : E3) = 0
    rw [← hcu, h, map_zero, map_zero]
    rfl)
  have hper : ∀ i t z, c i (t + 1, z) = c i (t, z) := fun i t z => by
    apply e.injective
    apply (g.differential_solid_bijective i (t, z)).1
    have h1 := hcu i (t + 1, z)
    rw [hsys.differential_add_one] at h1
    exact h1.trans
      ((congrArg (fun x => (u x : E3)) (hsys.periodic i t z)).trans (hcu i (t, z)).symm)
  choose K hKc hK0 hKper hKc0 hK1 using fun i => exists_periodic_homotopy_const (hc i) (hc0 i)
    (hper i) neg_axis_ne_zero
  let χ : ℂ → unitInterval := fun z => projIcc 0 1 zero_le_one (2 - ‖z‖)
  have hχ : Continuous χ := continuous_projIcc.comp (by fun_prop)
  obtain ⟨H, hHc, hH, hHu⟩ := hsys.exists_field_extension (X := unitInterval) hu
    (fun i q => e (K i (q.1 * χ q.2.2, q.2)))
    (fun i => e.continuous.comp ((hKc i).comp
      ((continuous_fst.mul (hχ.comp (by fun_prop))).prodMk continuous_snd)))
    (fun i s t z => by simp only [hKper]) fun i s p hp => by
      have hz : χ p.2 = 0 := projIcc_of_le_left _ (by linarith)
      simp only [hz, mul_zero, hKc0]
      exact hcu i p
  refine ⟨H, hHc, fun s x => ?_, fun x => ?_, hHu, fun i p hp => ?_⟩
  · by_cases hx : ∃ i p, ‖p.2‖ < 2 ∧ σ i p = x
    · obtain ⟨i, p, hp, rfl⟩ := hx
      rw [hH i s p hp.le]
      intro h0
      exact hK0 i _ (e.injective ((((g.differential_solid_bijective i p).1
        (h0.trans (map_zero _).symm))).trans (map_zero e).symm))
    · push Not at hx
      rw [hHu s x hx]
      exact hu0 x
  · by_cases hx : ∃ i p, ‖p.2‖ < 2 ∧ σ i p = x
    · obtain ⟨i, p, hp, rfl⟩ := hx
      rw [hH i 0 p hp.le]
      simp only [zero_mul, hKc0]
      exact hcu i p
    · push Not at hx
      exact hHu 0 x hx
  · have hz : χ p.2 = 1 := projIcc_of_right_le _ (by linarith)
    rw [hH i 1 p (by linarith)]
    simp only [hz, one_mul, hK1]
    congr 1
    simp [e, FieldDegree.axis, FieldDegree.vec]

/-! ### The thin tube -/

variable {l : Knot.Link (𝓡 3) M 1} (V : Knot.Tube l)

/-- The thin tube of period one of a knot, run backwards. -/
def knotTube (κ : ℝ) (_ : Fin 1) (p : ℝ × ℂ) : M :=
  V 0 (-(2 * π * p.1), Knot.radialShrink κ (conj p.2))

/-- The thin tube is a system of tubes. -/
theorem isTubeSystem_knotTube {κ : ℝ} (hκ : 0 ≤ κ) : IsTubeSystem (knotTube V κ) := by
  convert ((V.squeeze (fun _ => κ) fun _ => hκ).rev).isTubeSystem_periodOne using 1
  funext j p
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [knotTube, Knot.Tube.periodOne]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the thin tube along a line, in the tube of the knot. -/
theorem differential_knotTube_line {κ : ℝ} (hκ : 0 ≤ κ) {γ : ℝ → ℝ × ℂ} {p δ w : ℝ × ℂ}
    (hp : γ 0 = p) (hγ : HasDerivAt γ δ 0)
    (hw : HasDerivAt (fun x => (-(2 * π * (γ x).1), Knot.radialShrink κ (conj (γ x).2))) w 0)
    (j : Fin 1) :
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (knotTube V κ j) p δ =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (-(2 * π * p.1), Knot.radialShrink κ (conj p.2)) w : E3)
    := by
  subst hp
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℂ => (-(2 * π * q.1), Knot.radialShrink κ (conj q.2)) :=
    (contDiff_const.mul contDiff_fst).neg.prodMk (Knot.contDiff_radialShrink
      (g := fun _ : ℝ × ℂ => κ) contDiff_const (Complex.conjCLE.contDiff.comp contDiff_snd)
      fun _ => hκ)
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (knotTube V κ j) (γ 0) :=
    ((V.contMDiff_self 0).comp hA.contMDiff).mdifferentiableAt (by simp)
  have hV : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0)
      (-(2 * π * (γ 0).1), Knot.radialShrink κ (conj (γ 0).2)) :=
    (V.contMDiff_self 0).mdifferentiableAt (by simp)
  have h1 := hs.hasMFDerivAt.comp (0 : ℝ) hγ.hasFDerivAt.hasMFDerivAt
  have h2 := hV.hasMFDerivAt.comp (0 : ℝ) hw.hasFDerivAt.hasMFDerivAt
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  have h4 : differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (knotTube V κ j) (γ 0) ((1 : ℝ) • δ) =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0)
        (-(2 * π * (γ 0).1), Knot.radialShrink κ (conj (γ 0).2)) ((1 : ℝ) • w) : E3) := h3
  rwa [one_smul, one_smul] at h4

omit [IsManifold (𝓡 3) ∞ M] in
/-- The thin tube runs against the tube of the knot. -/
theorem differential_knotTube_axial {κ : ℝ} (hκ : 0 ≤ κ) (j : Fin 1) (p : ℝ × ℂ) :
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (knotTube V κ j) p ((2 * π)⁻¹, 0) =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (-(2 * π * p.1), Knot.radialShrink κ (conj p.2))
        (-1, 0) : E3) := by
  refine differential_knotTube_line V hκ (γ := fun x => (p.1 + x * (2 * π)⁻¹, p.2)) (by simp)
    (((by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * π)⁻¹).const_add p.1 :
      HasDerivAt (fun x : ℝ => p.1 + x * (2 * π)⁻¹) (2 * π)⁻¹ 0)).prodMk
      (hasDerivAt_const _ _)) ?_ j
  have h1 : HasDerivAt (fun x : ℝ => -(2 * π * (p.1 + x * (2 * π)⁻¹))) (-1) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const (2 * π)⁻¹).const_add p.1).const_mul (2 * π)).neg
    exact this.congr_deriv (by rw [one_mul]; field_simp)
  exact h1.prodMk (hasDerivAt_const (0 : ℝ) (Knot.radialShrink κ (conj p.2)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The radial vectors of the thin tube in the tube of the knot. -/
theorem differential_knotTube_radial {κ : ℝ} (hκ : 0 ≤ κ) (j : Fin 1) (p : ℝ × ℂ) :
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (knotTube V κ j) p (0, p.2) =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (-(2 * π * p.1), Knot.radialShrink κ (conj p.2))
        (0, (((1 + κ * Complex.normSq p.2)⁻¹ : ℝ) : ℂ) * Knot.radialShrink κ (conj p.2)) : E3) := by
  set z := p.2 with hz
  set q : ℝ := 1 + κ * Complex.normSq z with hqdef
  have hq : 0 < q := by have := mul_nonneg hκ (Complex.normSq_nonneg z); linarith
  have hline : HasDerivAt (fun x : ℝ => z + (x : ℂ) * z) z 0 := by
    simpa only [id_eq, one_smul, Complex.real_smul, Complex.ofReal_one, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add z
  refine differential_knotTube_line V hκ (γ := fun x => (p.1, z + (x : ℂ) * z)) (by simp [hz])
    ((hasDerivAt_const (0 : ℝ) p.1).prodMk hline) ?_ j
  refine (hasDerivAt_const (0 : ℝ) (-(2 * π * p.1))).prodMk ?_
  have e : ∀ x : ℝ, Knot.radialShrink κ (conj (z + (x : ℂ) * z)) =
      (((1 + x) * √q / √(1 + κ * ((1 + x) ^ 2 * Complex.normSq z)) : ℝ) : ℂ) *
        Knot.radialShrink κ (conj z) := by
    intro x
    have h1 : conj (z + (x : ℂ) * z) = ((1 + x : ℝ) : ℂ) * conj z := by
      simp only [map_add, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    have h2 : ((√q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
    have h3 : Complex.normSq (((1 + x : ℝ) : ℂ) * conj z) = (1 + x) ^ 2 * Complex.normSq z := by
      rw [map_mul Complex.normSq, Complex.normSq_ofReal, Complex.normSq_conj, sq]
    simp only [Knot.radialShrink, h1, h3, Complex.normSq_conj, ← hqdef, Complex.real_smul]
    push_cast
    field_simp
  have hN : HasDerivAt (fun x : ℝ => 1 + κ * ((1 + x) ^ 2 * Complex.normSq z))
      (κ * (2 * Complex.normSq z)) 0 := by
    simpa using (((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const
      (Complex.normSq z)).const_mul κ).const_add 1
  have hs0 : (1 : ℝ) + κ * ((1 + (0 : ℝ)) ^ 2 * Complex.normSq z) = q := by simp [q]
  have hd := (((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const √q).div
    (hN.sqrt (by rw [hs0]; exact hq.ne')) (by rw [hs0]; exact (Real.sqrt_pos.2 hq).ne')
  simp only [e]
  refine (hd.congr_deriv ?_).ofReal_comp.mul_const _
  simp only [id_eq, hs0, Real.sq_sqrt hq.le]
  have hs : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  field_simp
  rw [Real.sq_sqrt hq.le, hqdef]
  ring

/-- A field with two nonnegative radial parts, the first positive, is not zero. -/
private theorem combination_ne_zero {lam a b : ℝ} {x y : ℝ} {w : ℂ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hw : w = 0 → 0 < x ∧ 0 < y) (ha : w ≠ 0 → 0 < a ∨ a = 0 ∧ x < 0 ∧ y < 0) (hb : 0 ≤ b)
    (hy : y ≠ 0 ∨ w ≠ 0 ∧ b ≠ 0) :
    (1 - lam) • (x, (a : ℂ) * w) + lam • (y, (b : ℂ) * w) ≠ (0 : ℝ × ℂ) := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← add_mul,
    ← Complex.ofReal_add, mul_eq_zero, Complex.ofReal_eq_zero] at h1 h2
  rcases eq_or_lt_of_le hlam.2 with rfl | hl
  · simp only [sub_self, zero_mul, zero_add, one_mul] at h1 h2
    rcases hy with hy | ⟨hw0, hb0⟩
    · exact hy h1
    · exact h2.elim hb0 hw0
  by_cases hw0 : w = 0
  · obtain ⟨hx, hy'⟩ := hw hw0
    nlinarith [mul_pos (sub_pos.2 hl) hx, mul_nonneg hlam.1 hy'.le]
  · have h2' := h2.resolve_right hw0
    rcases ha hw0 with ha | ⟨rfl, hx, hy'⟩
    · nlinarith [mul_pos (sub_pos.2 hl) ha, mul_nonneg hlam.1 hb]
    · nlinarith [mul_pos (sub_pos.2 hl) (neg_pos.2 hx), mul_nonneg hlam.1 (neg_nonneg.2 hy'.le)]

/-- **A field and its twist, against the cores and turned in the thin tube.** -/
theorem exists_twistedFields [T2Space M] {o : ManifoldOrientation (𝓡 3) M} {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
    {u v : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : _root_.SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hv : _root_.SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (htw : Manifold3.IsChargeStructure.IsTwistOn univ V u v) {κ : ℝ} (hκ : 1 ≤ κ)
    (hoff : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → ∀ j q, σ i p ≠ knotTube V κ j q) :
    ∃ u' v' : NonsingularVectorField 3 M,
      _root_.SmoothEulerStructure.mk u hu = _root_.SmoothEulerStructure.mk u'.toFun
        (SeibergWitten.TorsionSide.isRelativeVectorField_nonsingular u') ∧
      _root_.SmoothEulerStructure.mk v hv = _root_.SmoothEulerStructure.mk v'.toFun
        (SeibergWitten.TorsionSide.isRelativeVectorField_nonsingular v') ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 →
        (u' (σ i p) : E3) = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (-1, 0)) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 →
        (v' (σ i p) : E3) = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (-1, 0)) ∧
      (∀ j p, (u' (knotTube V κ j p) : E3) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (knotTube V κ j) p ((2 * π)⁻¹, 0)) ∧
      (∀ j (p : ℝ × ℂ), (v' (knotTube V κ j p) : E3) =
        Real.cos (π * max 0 (min 1 (3 - 4 * ‖p.2‖))) •
            differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (knotTube V κ j) p ((2 * π)⁻¹, 0) +
          Real.sin (π * max 0 (min 1 (3 - 4 * ‖p.2‖))) •
            differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (knotTube V κ j) p (0, p.2)) ∧
      ∀ x, (∀ j (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 4 → x ≠ knotTube V κ j p) →
        (v' x : E3) = (u' x : E3) := by
  have hκ0 : 0 ≤ κ := le_trans zero_le_one hκ
  have hsys := isTubeSystem_knotTube V hκ0
  obtain ⟨H, hHc, hH0, hHu, hHoff, hH1⟩ := exists_homotopy_against g hu.1 hu.2.1
  let ρ : ℂ → ℝ := fun z => max 0 (min 1 (3 - 4 * ‖z‖))
  have hρ : ∀ z, ρ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let c₀ : ℝ := (2 * π)⁻¹
  let P : ℂ → ℝ × ℂ := fun z =>
    (Real.cos (π * ρ z) - 1) • (c₀, (0 : ℂ)) + Real.sin (π * ρ z) • ((0 : ℝ), z)
  have hP0 : ∀ z : ℂ, 3 / 4 ≤ ‖z‖ → P z = 0 := fun z hz => by
    have : ρ z = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [P, this]
  obtain ⟨E, hEc, hE, hEoff⟩ := hsys.exists_field_extension (X := Unit)
    (u := fun x => (0 : TangentSpace (𝓡 3) x))
    (Bundle.Trivialization.continuous_zeroSection ℝ) (fun _ q => P q.2.2)
    (fun _ => by fun_prop) (fun _ _ _ _ => rfl) fun j _ p hp => by
      rw [hP0 p.2 (by linarith)]
      exact map_zero _
  have hEall : ∀ j p, E () (knotTube V κ j p) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (knotTube V κ j) p (P p.2) := fun j p => by
    by_cases hp : ‖p.2‖ ≤ 2
    · exact hE j () p hp
    · rw [hP0 p.2 (by linarith [not_le.1 hp]), map_zero]
      refine hEoff () _ fun i q hq e => ?_
      rw [(hsys.eq_imp i j q p e).2.1] at hq
      exact hp hq.le
  have hEzero : ∀ x, (∀ j (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 4 → x ≠ knotTube V κ j p) → E () x = 0 := by
    intro x hx
    by_cases h : ∃ j p, knotTube V κ j p = x
    · obtain ⟨j, p, rfl⟩ := h
      rw [hEall, hP0 p.2 (le_of_not_ge fun h => hx j p h rfl), map_zero]
    · push Not at h
      exact hEoff () x fun j p _ => h j p
  have hlt : ∀ z : ℂ, ‖Knot.radialShrink κ (conj z)‖ < 1 := fun z => by
    have h := Knot.mul_normSq_radialShrink_lt hκ0 (conj z)
    rw [Complex.normSq_eq_norm_sq] at h
    rw [← sq_lt_one_iff₀ (norm_nonneg _)]
    exact lt_of_le_of_lt (le_mul_of_one_le_left (sq_nonneg _) hκ) h
  have huV : ∀ (x : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (u (V 0 (x, w)) : E3) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (x, w) ((-1 : ℝ), (0 : ℂ)) := fun x w hw =>
    (htw.2.1 x w hw).1.trans (Knot.Tube.mfderiv_prod_eq_self _ _ _ _)
  have hvV : ∀ (x : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (v (V 0 (x, w)) : E3) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (x, w)
        (Real.cos (π * ‖w‖), ((Real.sin (π * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) := fun x w hw =>
    (htw.2.1 x w hw).2.trans (Knot.Tube.mfderiv_prod_eq_self _ _ _ _)
  -- the homotopy is straight on the thin tube
  have hHC : ∀ s j p, H s (knotTube V κ j p) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (knotTube V κ j) p (c₀, 0) := fun s j p => by
    rw [hHoff s _ fun i q hq => hoff i q hq j p, differential_knotTube_axial V hκ0]
    exact huV _ _ (hlt _).le
  have hTC : ∀ s j (p : ℝ × ℂ), H s (knotTube V κ j p) + E () (knotTube V κ j p) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (knotTube V κ j) p
        (Real.cos (π * ρ p.2) • (c₀, (0 : ℂ)) + Real.sin (π * ρ p.2) • ((0 : ℝ), p.2)) :=
    fun s j p => by
      rw [hHC, hEall, ← map_add]
      congr 1
      simp only [P, sub_smul, one_smul]
      abel
  let T : unitInterval → M → E3 := fun s x => H s x + E () x
  have hTc : Continuous fun q : unitInterval × M => (⟨q.2, T q.1 q.2⟩ : TangentBundle (𝓡 3) M) :=
    continuous_add_family hHc (hEc.comp (continuous_const.prodMk continuous_snd))
  have hT0 : ∀ s x, T s x ≠ 0 := by
    intro s x
    by_cases h : ∃ j p, knotTube V κ j p = x
    · obtain ⟨j, p, rfl⟩ := h
      show H s _ + E () _ ≠ 0
      rw [hTC]
      intro h0
      have h1 := (bijective_differential (hsys.isLocalDiffeomorph j p) (by simp)).1
        (h0.trans (map_zero _).symm)
      simp [Prod.ext_iff, c₀, Real.pi_ne_zero] at h1
      rcases h1 with ⟨h1, h2 | h2⟩
      · have := Real.sin_sq_add_cos_sq (π * ρ p.2)
        rw [h1, show Real.sin (π * ρ p.2) = 0 by exact_mod_cast h2] at this
        norm_num at this
      · simp [ρ, h2] at h1
    · push Not at h
      show H s x + E () x ≠ 0
      rw [hEoff () x fun j p _ => h j p]
      exact fun e => hH0 s x ((add_zero _).symm.trans e)
  have hcont : ∀ s : unitInterval, Continuous fun x : M =>
      (⟨x, H s x⟩ : TangentBundle (𝓡 3) M) := fun s =>
    hHc.comp (continuous_const.prodMk continuous_id)
  let u' : NonsingularVectorField 3 M := ⟨fun x => H 1 x, hcont 1, hH0 1⟩
  let v' : NonsingularVectorField 3 M :=
    ⟨fun x => T 1 x, hTc.comp (continuous_const.prodMk continuous_id), hT0 1⟩
  let G : NonsingularVectorField 3 M :=
    ⟨fun x => T 0 x, hTc.comp (continuous_const.prodMk continuous_id), hT0 0⟩
  refine ⟨u', v', mk_eq_of_homotopy hHc hH0 hu _ hHu fun _ => rfl, ?_, fun i p hp => hH1 i p hp.le,
    fun i p hp => ?_, fun j p => hHC 1 j p, fun j p => ?_, fun x hx => ?_⟩
  · refine Eq.trans ?_ (mk_eq_of_homotopy hTc hT0
      (SeibergWitten.TorsionSide.isRelativeVectorField_nonsingular G) _ (fun _ => rfl)
      fun _ => rfl)
    -- the segment from the twist to the turned field
    let vv : M → E3 := fun x => v x
    let K : unitInterval → M → E3 := fun s x => (1 - (s : ℝ)) • vv x + (s : ℝ) • T 0 x
    refine mk_eq_of_homotopy (H := K) (continuous_add_family
      (NonsingularVectorField.continuous_smul_family (hv.1.comp continuous_snd)
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
      (NonsingularVectorField.continuous_smul_family (G.continuous_toFun.comp continuous_snd)
        (continuous_subtype_val.comp continuous_fst))) (fun s x => ?_) hv _
      (fun x => (by simp [K] : K 0 x = vv x)) fun x => (by simp [K] : K 1 x = T 0 x)
    intro h0
    have key : ∀ (D : ℝ × ℂ →L[ℝ] E3), Injective D → ∀ a b : ℝ × ℂ, (v x : E3) = D a →
        T 0 x = D b → (1 - (s : ℝ)) • a + (s : ℝ) • b = 0 := fun D hD a b ha hb =>
      hD (by rw [map_add, map_smul, map_smul, map_zero, ← hb]; exact ha ▸ h0)
    by_cases h : ∃ j p, knotTube V κ j p = x
    · obtain ⟨j, p, rfl⟩ := h
      set w := Knot.radialShrink κ (conj p.2) with hw
      have hT : T 0 (knotTube V κ j p) = (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0)
          (-(2 * π * p.1), w)) (-Real.cos (π * ρ p.2),
            ((Real.sin (π * ρ p.2) * (1 + κ * Complex.normSq p.2)⁻¹ : ℝ) : ℂ) * w) := by
        show H 0 _ + E () _ = _
        rw [hTC, map_add, map_smul, map_smul, differential_knotTube_axial V hκ0,
          differential_knotTube_radial V hκ0]
        let D : ℝ × ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) (-(2 * π * p.1), w)
        show Real.cos (π * ρ p.2) • D (-1, 0) + Real.sin (π * ρ p.2) • D _ = D _
        rw [← map_smul, ← map_smul, ← map_add]
        refine congrArg D (Prod.ext (by simp) ?_)
        simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Complex.real_smul, ← mul_assoc,
          ← Complex.ofReal_mul, hw]
      have hz : w = 0 → p.2 = 0 := fun h => by
        have := Knot.radialShrink_injective hκ0 (h.trans (Knot.radialShrink_zero κ).symm)
        simpa using this
      have hpi : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 0 ≤ Real.sin (π * t) := fun t ht =>
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
          (mul_le_of_le_one_right Real.pi_pos.le ht.2)
      refine combination_ne_zero s.2 (fun h => ?_) (fun h => ?_) ?_ ?_
        (key _ (V.mfderiv_self_injective 0 _) _ _ (hvV _ _ (hlt p.2).le) hT)
      · simp [hz h, ρ]
      · refine .inl (div_pos (Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos (norm_pos_iff.2 h)) ?_) (norm_pos_iff.2 h))
        exact mul_lt_of_lt_one_right Real.pi_pos (hlt p.2)
      · have := mul_nonneg hκ0 (Complex.normSq_nonneg p.2)
        exact mul_nonneg (hpi _ (hρ _)) (inv_nonneg.2 (by linarith))
      · by_cases hc : Real.cos (π * ρ p.2) = 0
        · refine .inr ⟨fun h => ?_, mul_ne_zero (fun hs => ?_) (inv_ne_zero ?_)⟩
          · simp [hz h, ρ] at hc
          · have := Real.sin_sq_add_cos_sq (π * ρ p.2)
            rw [hs, hc] at this
            norm_num at this
          · have := mul_nonneg hκ0 (Complex.normSq_nonneg p.2)
            linarith
        · exact .inl (neg_ne_zero.2 hc)
    · push Not at h
      have hT : T 0 x = (u x : E3) := by
        show H 0 x + E () x = _
        exact (congrArg (H 0 x + ·) (hEoff () x fun j p _ => h j p)).trans
          ((add_zero (H 0 x)).trans (hHu x))
      by_cases hV : x ∈ V.closedTube
      · obtain ⟨j, ⟨a, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hV
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rw [mem_closedBall_zero_iff] at hw
        have hw0 : w ≠ 0 := fun e => by
          subst e
          refine h 0 (-(a / (2 * π)), 0) ?_
          show V 0 _ = V 0 _
          congr 2
          · field_simp
          · simp
        refine combination_ne_zero s.2 (fun h => absurd h hw0) (fun _ => ?_) le_rfl
          (.inl (by norm_num : (-1 : ℝ) ≠ 0)) (key _ (V.mfderiv_self_injective 0 _) _ _
            (hvV a w hw) (hT.trans ((huV a w hw).trans (congrArg _ (by simp)))))
        rcases eq_or_lt_of_le hw with h1 | h1
        · exact .inr ⟨by simp [h1], by simp [h1], by norm_num⟩
        · exact .inl (div_pos (Real.sin_pos_of_pos_of_lt_pi
            (mul_pos Real.pi_pos (norm_pos_iff.2 hw0))
            (mul_lt_of_lt_one_right Real.pi_pos h1)) (norm_pos_iff.2 hw0))
      · refine hu.2.1 x ?_
        have e : (1 - (s : ℝ)) • vv x + (s : ℝ) • T 0 x = 0 := h0
        rw [hT, show vv x = (u x : E3) from htw.2.2 x (mem_univ _) hV] at e
        erw [← add_smul, sub_add_cancel, one_smul] at e
        exact e
  · show H 1 _ + E () _ = _
    rw [hEzero _ fun j q _ e => hoff i p (by linarith) j q e, hH1 i p hp.le, add_zero]
  · show H 1 _ + E () _ = _
    rw [hTC, map_add, map_smul, map_smul]
  · show H 1 x + E () x = H 1 x
    rw [hEzero x hx, add_zero]

end FurtherTheory.ChargeChern
