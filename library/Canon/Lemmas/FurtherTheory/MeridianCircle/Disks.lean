/-
The meridian disks of a link in 3-space are the fibre discs of its tubes.
-/
import Canon.InstantonFloer.Meridian
import Canon.Knot.Tube
import Canon.Lemmas.Knot.DiscCircle
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubePreserves

/-!
# Meridian disks and fibre discs of tubes

The fibre disc of a tube over a parameter is a meridian disk of the link.  Conversely the boundary
circle of every meridian disk of a link in `ℝ³` is that of a fibre disc: some tube has a small
concentric part of the disk as a fibre, and a diffeomorphism of `ℝ³` that fixes the link carries
the boundary of that part to the boundary of the disk.

## Main results

* `FurtherTheory.fibreDisk`: the fibre disc of a tube as a meridian disk.
* `FurtherTheory.exists_tube_univBall`: in `ℝ³` a small part of a meridian disk is a fibre disc.
* `FurtherTheory.exists_tube_circle`: in `ℝ³` the boundary circle of a meridian disk bounds a
  fibre disc of a tube.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open Knot SingularInstanton

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The differential of a fibre disc of a tube is that of the tube in the directions of the
disc. -/
theorem mfderiv_fibre_apply (T : Tube L) (i : Fin n) (t : ℝ) (w u : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => T i (t, w)) w u =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((0, u) : ℝ × ℂ) := by
  have h : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => T i (t, w)) w =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w)).comp
        ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ)) :=
    Link.mfderiv_comp_map_of_hasFDerivAt (f := T i) (g := fun w : ℂ => ((t, w) : ℝ × ℂ))
      ((T.contMDiff_self i).mdifferentiableAt (by simp))
      ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))
  exact congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u) h

/-- The velocity of a component of a link is that of a tube along its core. -/
theorem mfderiv_core_apply_one (T : Tube L) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((1, 0) : ℝ × ℂ) := by
  have h : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T i (s, 0)) t =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) :=
    Link.mfderiv_comp_map_of_hasFDerivAt (f := T i) (g := fun s : ℝ => ((s, 0) : ℝ × ℂ))
      ((T.contMDiff_self i).mdifferentiableAt (by simp))
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t))
  have hcore : (fun s => T i (s, 0)) = L i := funext (T.core i)
  rw [hcore] at h
  exact congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ 1) h

/-- The velocity with which the radius of the fibre disc along the positive real axis leaves the
component. -/
def fibreNormal (T : Tube L) (i : Fin n) (t : ℝ) : TangentSpace (𝓡 3) (L i t) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => T i (t, w)) 0 (1 : ℂ)

/-- The fibre disc of a tube over the parameter `t` of a component is a meridian disk of the link
at the point with that parameter. -/
def fibreDisk (T : Tube L) (i : Fin n) (t : ℝ) : MeridianDisk L i t (fibreNormal T i t) where
  toFun w := T i (t, w)
  contMDiff' := (T.contMDiff_self i).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun w : ℂ => ((t, w) : ℝ × ℂ)).contMDiff
  mfderiv_injective' w _ u u' e :=
    congrArg Prod.snd (T.mfderiv_self_injective i (t, w)
      ((mfderiv_fibre_apply T i t w u).symm.trans (e.trans (mfderiv_fibre_apply T i t w u'))))
  injOn' _ _ _ _ e := T.disc_eq_of_apply_eq e
  apply_zero' := T.core i t
  eq_zero_of_apply_eq' w _ j s e := (T.injective (e.trans (T.core j s).symm)).2.1
  mfderiv_ne' w e := by
    have h := (mfderiv_fibre_apply T i t 0 w).symm.trans (e.trans (mfderiv_core_apply_one T i t))
    exact zero_ne_one (congrArg Prod.fst (T.mfderiv_self_injective i (t, 0) h))
  mfderiv_one' := rfl

/-- The points of the fibre disc of a tube. -/
@[simp] theorem fibreDisk_apply (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    fibreDisk T i t w = T i (t, w) := rfl

variable {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (L i t)}

/-- The concentric part of radius `r` of a meridian disk. -/
def innerDisk (D : MeridianDisk L i t v) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    MeridianDisk L i t (r • v) :=
  have hd : ∀ w u w' : ℂ, r • w = w' → mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => D (r • w)) w u =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D w' (r • u) := by
    rintro w u _ rfl
    exact congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u)
      (Link.mfderiv_comp_map_of_hasFDerivAt (f := D) (g := fun w : ℂ => r • w)
        (D.mdifferentiableAt _) ((hasFDerivAt_id w).const_smul r))
  have hn : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖r • w‖ ≤ 1 := fun w hw => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_one₀ hr1 (norm_nonneg w) hw
  { toFun := fun w => D (r • w)
    contMDiff' := D.contMDiff.comp (contDiff_id.const_smul r).contMDiff
    mfderiv_injective' := fun w hw u u' e => smul_right_injective ℂ hr.ne'
      (D.mfderiv_injective (hn w hw) ((hd w u _ rfl).symm.trans (e.trans (hd w u' _ rfl))))
    injOn' := fun w hw w' hw' e => smul_right_injective ℂ hr.ne'
      (D.injOn (mem_closedBall_zero_iff.2 (hn w (mem_closedBall_zero_iff.1 hw)))
        (mem_closedBall_zero_iff.2 (hn w' (mem_closedBall_zero_iff.1 hw'))) e)
    apply_zero' := by rw [smul_zero, D.apply_zero]
    eq_zero_of_apply_eq' := fun w hw j s e =>
      (smul_eq_zero.1 (D.eq_zero_of_apply_eq (hn w hw) e)).resolve_left hr.ne'
    mfderiv_ne' := fun w e => D.mfderiv_ne (r • w) ((hd 0 w 0 (smul_zero r)).symm.trans e)
    mfderiv_one' := (hd 0 1 0 (smul_zero r)).trans ((map_smul (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0) r
      (1 : ℂ)).trans (congrArg (r • ·) D.mfderiv_one)) }

/-- The points of the concentric part of a meridian disk. -/
@[simp] theorem innerDisk_apply (D : MeridianDisk L i t v) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (w : ℂ) : innerDisk D r hr hr1 w = D (r • w) := rfl

end Manifold

section Space

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (L i t)}

/-- A component of a link in `ℝ³` has a disc bundle map whose fibre over the parameter `t` is a
given meridian disk over `t`. -/
theorem exists_discBundle (D : MeridianDisk L i t v) :
    ∃ Φ : ℝ × ℂ → E3, ContDiff ℝ ∞ Φ ∧ (∀ s z, Φ (s + 2 * Real.pi, z) = Φ (s, z)) ∧
      (∀ s, Φ (s, 0) = L i s) ∧
      (∀ s, ∃ e : (ℝ × ℂ) ≃L[ℝ] E3, (e : ℝ × ℂ →L[ℝ] E3) = fderiv ℝ Φ (s, 0)) ∧
      ∀ z, Φ (t, z) = D z := by
  have hD : ContDiff ℝ ∞ D := contMDiff_iff_contDiff.1 D.contMDiff
  have hγ := L.contDiff i
  have hγ' : ContDiff ℝ ∞ (deriv (L i)) := (contDiff_infty_iff_deriv.1 hγ).2
  obtain ⟨u, hu⟩ := NormalFrame.exists_forall_ne_smul_deriv hγ
  set B := NormalFrame.discMap (L i) u
  have hB : ContDiff ℝ ∞ B := NormalFrame.contDiff_discMap hγ u
  have hBd : ∀ p, HasFDerivAt B (fderiv ℝ B p) p := fun p =>
    (hB.differentiable (by simp) p).hasFDerivAt
  have hB1 : ∀ s, fderiv ℝ B (s, 0) (1, 0) = deriv (L i) s := fun s => by
    rw [(NormalFrame.hasFDerivAt_discMap_zero hγ u s).fderiv]
    simp
  -- the differential of the disk at its centre, in the coordinates of the bundle
  obtain ⟨e, he⟩ := NormalFrame.exists_equiv_fderiv_discMap hγ (L.deriv_ne_zero i t)
    fun r => hu r t
  set N : ℂ →L[ℝ] ℝ × ℂ := (e.symm : E3 →L[ℝ] ℝ × ℂ).comp (fderiv ℝ D 0)
  set l : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℂ).comp N
  set g : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp N
  have hsplit : ∀ s (a : ℝ) (z : ℂ), fderiv ℝ B (s, 0) (a, z) =
      a • deriv (L i) s + fderiv ℝ B (s, 0) (0, z) := fun s a z => by
    rw [← hB1, ← map_smul, ← map_add]
    simp
  have hN : ∀ z, fderiv ℝ D 0 z = l z • deriv (L i) t + fderiv ℝ B (t, 0) (0, g z) := fun z => by
    rw [← hsplit, ← he]
    exact (e.apply_symm_apply _).symm
  have hg : ∀ z, g z = 0 → z = 0 := fun z hz => by
    have h := hN z
    rw [hz, Prod.mk_zero_zero, map_zero, add_zero] at h
    have hM : ∀ w, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 w = fderiv ℝ D 0 w := fun w =>
      congrArg (fun φ : ℂ →L[ℝ] E3 => φ w) mfderiv_eq_fderiv
    have hL : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) = deriv (L i) t :=
      (congrArg (fun φ : ℝ →L[ℝ] E3 => φ 1) mfderiv_eq_fderiv).trans fderiv_apply_one_eq_deriv
    have hl : l z = 0 := by
      by_contra hl
      refine D.mfderiv_ne ((l z)⁻¹ • z) ((hM _).trans (Eq.trans ?_ hL.symm))
      rw [map_smul, h, inv_smul_smul₀ hl]
    rw [hl, zero_smul] at h
    exact D.mfderiv_injective (w := 0) (by simp)
      ((hM z).trans (h.trans ((hM 0).trans (map_zero _)).symm))
  have hbr : ∀ z, fderiv ℝ D 0 z - fderiv ℝ B (t, 0) (0, g z) - l z • deriv (L i) t = 0 :=
    fun z => by
      rw [hN]
      abel
  set Φ : ℝ × ℂ → E3 := fun p => B (p.1, g p.2) + l p.2 • deriv (L i) p.1 +
    (D p.2 - B (t, g p.2) - l p.2 • deriv (L i) t)
  have hΦd : ∀ s, HasFDerivAt Φ ((fderiv ℝ B (s, 0)).comp
      (((ContinuousLinearMap.fst ℝ ℝ ℂ) + l.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
        (g.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) (s, 0) := fun s => by
    have hl : HasFDerivAt (fun p : ℝ × ℂ => l p.2) (l.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
        ((s, 0) : ℝ × ℂ) := (l.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
    have hg' : HasFDerivAt (fun p : ℝ × ℂ => g p.2) (g.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
        ((s, 0) : ℝ × ℂ) := (g.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
    have hB0 : ∀ r : ℝ, HasFDerivAt B (fderiv ℝ B (r, 0)) (r, g (((s, 0) : ℝ × ℂ).2)) := fun r => by
      rw [map_zero]
      exact hBd (r, 0)
    have h1 := (hB0 s).comp ((s, 0) : ℝ × ℂ)
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℂ))).prodMk hg')
    have h2 := hl.smul (((hγ'.differentiable (by simp)) s).hasFDerivAt.comp ((s, 0) : ℝ × ℂ)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℂ))))
    have h3 := ((hD.differentiable (by simp)) 0).hasFDerivAt.comp ((s, 0) : ℝ × ℂ)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℂ)))
    have h4 := (hB0 t).comp ((s, 0) : ℝ × ℂ) ((hasFDerivAt_const t ((s, 0) : ℝ × ℂ)).prodMk hg')
    have h5 := hl.smul_const (deriv (L i) t)
    refine ((h1.add h2).add ((h3.sub h4).sub h5)).congr_fderiv
      (ContinuousLinearMap.ext fun p => ?_)
    show fderiv ℝ B (s, 0) (p.1, g p.2) + (l 0 • fderiv ℝ (deriv (L i)) s p.1 +
      l p.2 • deriv (L i) s) + (fderiv ℝ D 0 p.2 - fderiv ℝ B (t, 0) (0, g p.2) -
        l p.2 • deriv (L i) t) = fderiv ℝ B (s, 0) (p.1 + l p.2, g p.2)
    rw [hbr, hsplit s (p.1 + l p.2), hsplit s p.1, map_zero, zero_smul, add_smul]
    abel
  have hper : Function.Periodic (L i) (2 * Real.pi) := L.periodic i
  have hper' : ∀ s, deriv (L i) (s + 2 * Real.pi) = deriv (L i) s := fun s => by
    rw [← deriv_comp_add_const, funext hper]
  refine ⟨Φ, ?_, fun s z => ?_, fun s => ?_, fun s => ?_, fun z => ?_⟩
  · have hl : ContDiff ℝ ∞ fun p : ℝ × ℂ => l p.2 := l.contDiff.comp contDiff_snd
    have hgs : ContDiff ℝ ∞ fun p : ℝ × ℂ => g p.2 := g.contDiff.comp contDiff_snd
    exact ((hB.comp (contDiff_fst.prodMk hgs)).add (hl.smul (hγ'.comp contDiff_fst))).add
      (((hD.comp contDiff_snd).sub (hB.comp (contDiff_const.prodMk hgs))).sub
        (hl.smul contDiff_const))
  · simp only [Φ, hper', B, NormalFrame.discMap_add_two_pi hper]
  · simp only [Φ, map_zero, zero_smul, B, NormalFrame.discMap_zero, D.apply_zero]
    simp
  · refine ⟨(LinearMap.linearEquivOfInjective (fderiv ℝ Φ (s, 0) : ℝ × ℂ →ₗ[ℝ] E3)
      ?_ ?_).toContinuousLinearEquiv, ContinuousLinearMap.ext fun p => rfl⟩
    · rw [(hΦd s).fderiv]
      obtain ⟨e', he'⟩ := NormalFrame.exists_equiv_fderiv_discMap hγ (L.deriv_ne_zero i s)
        fun r => hu r s
      refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      have h0 : fderiv ℝ B (s, 0) (p.1 + l p.2, g p.2) = 0 := hp
      rw [← he'] at h0
      have h1 := e'.map_eq_zero_iff.1 h0
      have h2 := hg _ (congrArg Prod.snd h1)
      have h3 : p.1 + l p.2 = 0 := congrArg Prod.fst h1
      rw [h2, map_zero, add_zero] at h3
      exact Prod.ext h3 h2
    · rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
        finrank_euclideanSpace_fin]
  · simp only [Φ]
    abel

/-- A small concentric part of a meridian disk in `ℝ³` is a fibre of a tube. -/
theorem exists_tube_univBall (D : MeridianDisk L i t v) : ∃ (T : Tube L) (r : ℝ), 0 < r ∧ r ≤ 1 ∧
    ∀ w : ℂ, T i (t, w) = D (OpenPartialHomeomorph.univBall (0 : ℂ) r w) := by
  have h : ∀ k, ∃ Φ : ℝ × ℂ → E3, ContDiff ℝ ∞ Φ ∧
      (∀ s z, Φ (s + 2 * Real.pi, z) = Φ (s, z)) ∧ (∀ s, Φ (s, 0) = L k s) ∧
      (∀ s, ∃ e : (ℝ × ℂ) ≃L[ℝ] E3, (e : ℝ × ℂ →L[ℝ] E3) = fderiv ℝ Φ (s, 0)) ∧
      (k = i → ∀ z, Φ (t, z) = D z) := fun k => by
    by_cases hk : k = i
    · subst hk
      obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := exists_discBundle D
      exact ⟨Φ, h1, h2, h3, h4, fun _ => h5⟩
    · obtain ⟨u, hu⟩ := NormalFrame.exists_forall_ne_smul_deriv (L.contDiff k)
      exact ⟨_, NormalFrame.contDiff_discMap (L.contDiff k) u,
        NormalFrame.discMap_add_two_pi (L.periodic k) u, NormalFrame.discMap_zero (L k) u,
        fun s => NormalFrame.exists_equiv_fderiv_discMap (L.contDiff k) (L.deriv_ne_zero k s)
          fun r => hu r s, fun e => absurd e hk⟩
  choose Φ h1 h2 h3 h4 h5 using h
  obtain ⟨ε, hε, hε1, T, hT⟩ := Tube.exists_eq_comp_univBall L Φ h1 h2 h3 h4 one_pos
  exact ⟨T, ε, hε, hε1, fun w => by rw [hT, h5 i rfl]⟩

/-- A small concentric circle of a meridian disk in `ℝ³` bounds a fibre disc of a tube. -/
theorem exists_tube_innerCircle (D : MeridianDisk L i t v) :
    ∃ (T : Tube L) (r : ℝ), 0 < r ∧ r ≤ 1 ∧ ∀ w : ℂ, ‖w‖ = 1 → T i (t, w) = D (r • w) := by
  obtain ⟨T, ε, hε, hε1, hT⟩ := exists_tube_univBall D
  have h1 : 1 < √2 := by
    rw [Real.lt_sqrt] <;> norm_num
  refine ⟨T, ε / √2, by positivity, ?_, fun w hw => ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · have h := univBall_zero_apply_of_norm_eq_one (r := ε / √2) (by positivity) hw
    rw [div_mul_cancel₀ ε (by positivity)] at h
    rw [hT, h]

/-- The boundary circle of a meridian disk in `ℝ³` bounds a fibre disc of a tube. -/
theorem exists_tube_circle (D : MeridianDisk L i t v) :
    ∃ T : Tube L, ∀ w : ℂ, ‖w‖ = 1 → T i (t, w) = D w := by
  obtain ⟨T, r, hr, hr1, hT⟩ := exists_tube_innerCircle D
  -- the concentric circles form an isotopy off the link
  set ρ : ℝ → ℝ := fun u => r + (1 - r) * Real.smoothTransition u
  have hρ : ContDiff ℝ ∞ ρ :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hρ0 : ∀ u, 0 < ρ u := fun u => by
    have := mul_nonneg (sub_nonneg.2 hr1) (Real.smoothTransition.nonneg u)
    simp only [ρ]
    linarith
  have hρ1 : ∀ u, ρ u ≤ 1 := fun u => by
    have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one u) (sub_nonneg.2 hr1)
    simp only [ρ]
    linarith
  let C : ∀ u, MeridianDisk L i t (ρ u • v) := fun u => innerDisk D (ρ u) (hρ0 u) (hρ1 u)
  let F : ℝ → Link (𝓡 3) E3 (n + 1) := fun u => L.snoc (C u).circle (C u).apply_ne_circle
  have hF : (F 0).IsotopicB (F 1) := by
    refine ⟨F, fun k => ?_, rfl, rfl⟩
    refine Fin.lastCases ?_ (fun k => ?_) k
    · have h : (fun p : ℝ × ℝ => F p.1 (Fin.last n) p.2) =
          fun p => D (ρ p.1 • Complex.exp (p.2 * Complex.I)) := funext fun p => by
        simp only [F, Link.snoc_last]
        rfl
      rw [h]
      have hexp : ContDiff ℝ ∞ fun θ : ℝ => Complex.exp (θ * Complex.I) :=
        Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
      exact D.contMDiff.comp (Link.contMDiff_prod_iff_contDiff.2
        ((hρ.comp contDiff_fst).smul (hexp.comp contDiff_snd)))
    · have h : (fun p : ℝ × ℝ => F p.1 k.castSucc p.2) = fun p => L k p.2 := funext fun p => by
        simp only [F, Link.snoc_castSucc]
      rw [h]
      exact (L.contMDiff k).comp contMDiff_snd
  obtain ⟨Φ, -, hΦ⟩ := hF.exists_mapDiffeo
  have hL : L.mapDiffeo Φ = L := Link.ext fun k s => by
    have h := congrArg (fun K : Link (𝓡 3) E3 (n + 1) => K k.castSucc s) hΦ
    simpa only [Link.mapDiffeo_apply, F, Link.snoc_castSucc] using h
  have hC : ∀ w : ℂ, ‖w‖ = 1 → Φ (D (r • w)) = D w := fun w hw => by
    have h := congrArg (fun K : Link (𝓡 3) E3 (n + 1) => K (Fin.last n) w.arg) hΦ
    simp only [Link.mapDiffeo_apply, F, Link.snoc_last] at h
    have hw' : Complex.exp (w.arg * Complex.I) = w := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rwa [hw, Complex.ofReal_one, one_mul] at this
    have h' : Φ (D (ρ 0 • Complex.exp (w.arg * Complex.I))) =
      D (ρ 1 • Complex.exp (w.arg * Complex.I)) := h
    simpa [hw', ρ] using h'
  have hmap : ∀ {L' : Link (𝓡 3) E3 n}, L.mapDiffeo Φ = L' →
      ∃ T' : Tube L', ∀ p, T' i p = Φ (T i p) := by
    rintro _ rfl
    exact ⟨T.mapDiffeo Φ, fun _ => rfl⟩
  obtain ⟨T', hT'⟩ := hmap hL
  exact ⟨T', fun w hw => by rw [hT', hT w hw, hC w hw]⟩

end Space

end FurtherTheory
