/-
Tubes around closed curves that wind around the axis.
-/
import Canon.Lemmas.Homfly.Satellite.TubeExistence
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.Braid.Cable.Holonomy

/-!
# Tubes around closed braids

A strand `P` that closes up after `k` turns around the axis has a tube that is affine in the radius
and monotone in the height (`Homfly.cableTube k P ε`): the point at radius `ρ`, height `h` and
angle `θ` goes to the angle `k θ`, at the radius and height of the strand there moved by
`ε (ρ - 3/2)` and `ε arctan h`.  For small `ε` these tubes around the squashed strands of a loop
of configurations, one for each cycle, are an embedding family
(`Homfly.exists_isEmbeddingFamily_cableTube`); they carry the vertical field to vertical fields.

## Main definitions

* `Homfly.cableTube`: the tube of a strand that closes up after some turns.

## Main results

* `Homfly.cableTube_cyl`, `Homfly.fderiv_cableTube_vertical`.
* `Homfly.exists_isEmbeddingFamily_cableTube`.
-/

noncomputable section

namespace Homfly

open Set Function Annulus AnnulusLoop
open Braid (IsConfLoop)
open Braid.ClosedBraid (cyl cyl_eq_cyl contDiff_cyl cyl_add_int_mul_two_pi)
open scoped ContDiff

/-- The tube along the strand `P` that closes up after `k` turns: affine in the distance from the
axis, monotone in the height. -/
def cableTube (k : ℕ) (P : ℝ → ℝ × ℝ) (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  cyl ((P (k * Complex.arg (shadow p))).1 + ε * (axisDist p - 3 / 2),
    (P (k * Complex.arg (shadow p))).2 + ε * Real.arctan (p 2)) (k * Complex.arg (shadow p))

variable {k : ℕ} {P : ℝ → ℝ × ℝ} {ε : ℝ}

/-- The tube in cylindrical coordinates. -/
theorem cableTube_cyl (hP : ∀ φ, P (φ + k * (2 * Real.pi)) = P φ) {ρ : ℝ} (hρ : 0 < ρ)
    (h θ : ℝ) : cableTube k P ε (cyl (ρ, h) θ) =
      cyl ((P (k * θ)).1 + ε * (ρ - 3 / 2), (P (k * θ)).2 + ε * Real.arctan h) (k * θ) := by
  have e : (Complex.arg (shadow (cyl (ρ, h) θ)) : Real.Angle) = (θ : Real.Angle) := by
    rw [← Complex.arg_mul_cos_add_sin_mul_I_coe_angle hρ (θ : Real.Angle), Real.Angle.cos_coe,
      Real.Angle.sin_coe]
    congr 2
    apply Complex.ext <;>
      simp [shadow, cyl, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re]
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
  obtain ⟨l, hl⟩ := e
  have hper : Periodic (fun θ : ℝ => P (k * θ)) (2 * Real.pi) := fun t => by
    simp only [mul_add, hP]
  have hPk : ∀ t : ℝ, P (k * (t + l * (2 * Real.pi))) = P (k * t) := fun t => hper.int_mul l t
  rw [cableTube, axisDist_cyl hρ.le, eq_add_of_sub_eq hl,
    show 2 * Real.pi * l + θ = θ + l * (2 * Real.pi) by ring, hPk,
    show (k : ℝ) * (θ + l * (2 * Real.pi)) = k * θ + ((k * l : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, cyl_add_int_mul_two_pi]
  simp [cyl]

/-- The tube is smooth off the axis. -/
theorem contDiffAt_cableTube (hPs : ContDiff ℝ ∞ P)
    (hP : ∀ φ, P (φ + k * (2 * Real.pi)) = P φ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : 0 < axisDist p) : ContDiffAt ℝ ∞ (cableTube k P ε) p := by
  have hlin : ContDiff ℝ ∞ fun θ : ℝ => (k : ℝ) * θ := contDiff_const.mul contDiff_id
  have hs : ContDiff ℝ ∞ shadow := by
    rw [show shadow = fun q : EuclideanSpace ℝ (Fin 3) => (q 0 : ℂ) + (q 1 : ℂ) * Complex.I by
      funext q; apply Complex.ext <;> simp [shadow]]
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 contDiff_id 0)).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 contDiff_id 1)).mul contDiff_const)
  have hw : shadow p ≠ 0 := by
    rw [← norm_pos_iff, norm_shadow, sq, sq]
    exact hp
  have harg : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Periodic g (2 * Real.pi) →
      ContDiffAt ℝ ∞ (fun q => g (Complex.arg (shadow q))) p := fun hg hgp =>
    (contDiffAt_periodic_arg hg hgp hw).comp p hs.contDiffAt
  have hd : ContDiffAt ℝ ∞ axisDist p := ContDiffAt.sqrt (by fun_prop)
    (by rw [← axisDist_mul_self]; positivity)
  have hA := harg (hPs.fst.comp hlin) fun t => by simp only [comp_apply, mul_add, hP]
  have hB := harg (hPs.snd.comp hlin) fun t => by simp only [comp_apply, mul_add, hP]
  have hC := harg (Real.contDiff_cos.comp hlin) fun t => by
    simp only [comp_apply, mul_add, Real.cos_add_nat_mul_two_pi]
  have hS := harg (Real.contDiff_sin.comp hlin) fun t => by
    simp only [comp_apply, mul_add, Real.sin_add_nat_mul_two_pi]
  have hh : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => Real.arctan (q 2)) p :=
    (Real.contDiff_arctan.comp ((contDiff_piLp 2).1 contDiff_id 2)).contDiffAt
  have hR := hA.add ((contDiffAt_const (c := ε)).mul (hd.sub (contDiffAt_const (c := (3 / 2 : ℝ)))))
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [cableTube, cyl] using hR.mul hC
  · simpa [cableTube, cyl] using hR.mul hS
  · simpa [cableTube, cyl] using hB.add ((contDiffAt_const (c := ε)).mul hh)

/-- The differential of the tube carries the vertical vector to a positive multiple of itself. -/
theorem fderiv_cableTube_vertical (hPs : ContDiff ℝ ∞ P)
    (hP : ∀ φ, P (φ + k * (2 * Real.pi)) = P φ) {ρ : ℝ} (hρ : 0 < ρ) (h θ : ℝ) :
    fderiv ℝ (cableTube k P ε) (cyl (ρ, h) θ) vertical = (ε / (1 + h ^ 2)) • vertical := by
  have hG := ((contDiffAt_cableTube (ε := ε) hPs hP (p := cyl (ρ, h) θ)
    (by rw [axisDist_cyl hρ.le]; exact hρ)).differentiableAt (by simp)).hasFDerivAt
  have hc : HasDerivAt (fun s => cyl (ρ, s) θ) vertical h := by
    refine hasDerivAt_of_coord fun i => ?_
    fin_cases i <;> simp [cyl, vertical]
    exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id' _]
  have hQ : HasDerivAt (fun s => cyl ((P (k * θ)).1 + ε * (ρ - 3 / 2),
      (P (k * θ)).2 + ε * Real.arctan s) (k * θ)) ((ε / (1 + h ^ 2)) • vertical) h := by
    refine hasDerivAt_of_coord fun i => ?_
    fin_cases i <;> simp [cyl, vertical]
    exacts [hasDerivAt_const _ _, hasDerivAt_const _ _,
      by simpa [div_eq_mul_inv] using
        ((Real.hasDerivAt_arctan h).const_mul ε).const_add (P (k * θ)).2]
  have h1 := hG.comp_hasDerivAt h hc
  exact h1.unique (hQ.congr_of_eventuallyEq
    (.of_forall fun s => cableTube_cyl (ε := ε) hP hρ s θ))

/-- The Jacobian determinant of the tube is positive where the image is off the axis. -/
theorem det_fderiv_cableTube_pos (hPs : ContDiff ℝ ∞ P)
    (hP : ∀ φ, P (φ + k * (2 * Real.pi)) = P φ) (hk : 0 < k) (hε : 0 < ε) {ρ : ℝ} (hρ : 0 < ρ)
    (h θ : ℝ) (hR : 0 < (P (k * θ)).1 + ε * (ρ - 3 / 2)) :
    0 < (fderiv ℝ (cableTube k P ε) (cyl (ρ, h) θ)).det := by
  set c := cyl (ρ, h) θ with hcdef
  set R := (P (k * θ)).1 + ε * (ρ - 3 / 2) with hRdef
  set A := fderiv ℝ (cableTube k P ε) c
  have hG : HasFDerivAt (cableTube k P ε) A c :=
    ((contDiffAt_cableTube hPs hP (by rw [hcdef, axisDist_cyl hρ.le]; exact hρ)
      ).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {γ' v : EuclideanSpace ℝ (Fin 3)}
      {Q : ℝ → EuclideanSpace ℝ (Fin 3)} {s₀ : ℝ}, HasDerivAt γ γ' s₀ → γ s₀ = c →
        HasDerivAt Q v s₀ → (∀ᶠ s in nhds s₀, cableTube k P ε (γ s) = Q s) → A γ' = v :=
    fun hγ hγ0 hQ he => ((hγ0.symm ▸ hG).comp_hasDerivAt _ hγ).unique
      (hQ.congr_of_eventuallyEq he)
  have hr : A !₂[Real.cos θ, Real.sin θ, 0] =
      !₂[ε * Real.cos (k * θ), ε * Real.sin (k * θ), 0] := by
    refine key (γ := fun s => cyl (s, h) θ) (s₀ := ρ) ?_ rfl
      (Q := fun s => cyl ((P (k * θ)).1 + ε * (s - 3 / 2),
        (P (k * θ)).2 + ε * Real.arctan h) (k * θ)) ?_ ?_
    · refine hasDerivAt_of_coord fun i => ?_
      fin_cases i <;> simp [cyl]
      exacts [by simpa using (hasDerivAt_id' ρ).mul_const (Real.cos θ),
        by simpa using (hasDerivAt_id' ρ).mul_const (Real.sin θ), hasDerivAt_const _ _]
    · have hl : HasDerivAt (fun s => (P (k * θ)).1 + ε * (s - 3 / 2)) ε ρ := by
        simpa using (((hasDerivAt_id' ρ).sub_const (3 / 2)).const_mul ε).const_add (P (k * θ)).1
      refine hasDerivAt_of_coord fun i => ?_
      fin_cases i <;> simp [cyl]
      exacts [hl.mul_const _, hl.mul_const _, hasDerivAt_const _ _]
    · filter_upwards [lt_mem_nhds hρ] with s hs
      exact cableTube_cyl hP hs h θ
  have hlin : ContDiff ℝ ∞ fun s : ℝ => (k : ℝ) * s := contDiff_const.mul contDiff_id
  obtain ⟨a, ha⟩ : ∃ a, HasDerivAt (fun s : ℝ => (P (k * s)).1 + ε * (ρ - 3 / 2)) a θ :=
    ⟨deriv (fun s : ℝ => (P (k * s)).1) θ,
      ((hPs.fst.comp hlin).differentiable (by simp) θ).hasDerivAt.add_const _⟩
  obtain ⟨b, hb⟩ : ∃ b, HasDerivAt (fun s : ℝ => (P (k * s)).2 + ε * Real.arctan h) b θ :=
    ⟨deriv (fun s : ℝ => (P (k * s)).2) θ,
      ((hPs.snd.comp hlin).differentiable (by simp) θ).hasDerivAt.add_const _⟩
  have hθ : A !₂[-(ρ * Real.sin θ), ρ * Real.cos θ, 0] =
      !₂[a * Real.cos (k * θ) - R * k * Real.sin (k * θ),
        a * Real.sin (k * θ) + R * k * Real.cos (k * θ), b] := by
    refine key (γ := fun s => cyl (ρ, h) s) (s₀ := θ) ?_ rfl
      (Q := fun s => cyl ((P (k * s)).1 + ε * (ρ - 3 / 2), (P (k * s)).2 + ε * Real.arctan h)
        (k * s)) ?_ (.of_forall fun s => cableTube_cyl hP hρ h s)
    · refine hasDerivAt_of_coord fun i => ?_
      fin_cases i <;> simp [cyl]
      exacts [by simpa using (Real.hasDerivAt_cos θ).const_mul ρ,
        (Real.hasDerivAt_sin θ).const_mul _, hasDerivAt_const _ _]
    · have hk' : HasDerivAt (fun s : ℝ => (k : ℝ) * s) k θ := by
        simpa using (hasDerivAt_id' θ).const_mul (k : ℝ)
      refine hasDerivAt_of_coord fun i => ?_
      fin_cases i
      · have := ha.mul ((Real.hasDerivAt_cos _).comp θ hk')
        simp [cyl]
        refine this.congr_deriv ?_
        simp [R]
        ring
      · have := ha.mul ((Real.hasDerivAt_sin _).comp θ hk')
        simp [cyl]
        refine this.congr_deriv ?_
        simp [R]
        ring
      · simpa [cyl] using hb
  have hz : A vertical = (ε / (1 + h ^ 2)) • vertical := fderiv_cableTube_vertical hPs hP hρ h θ
  let bs := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[Real.cos θ, Real.sin θ, 0], !₂[-(ρ * Real.sin θ), ρ * Real.cos θ, 0], vertical]
  have he : bs.det e = ρ := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [bs, e, Module.Basis.toMatrix_apply, vertical]
    linear_combination ρ * Real.sin_sq_add_cos_sq θ
  have h3 : bs.det ((A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ e) =
      ε * R * k * (ε / (1 + h ^ 2)) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [bs, e, Module.Basis.toMatrix_apply, hr, hθ, hz]
    simp [vertical]
    ring_nf
    linear_combination ε ^ 2 * R * k * (1 + h ^ 2)⁻¹ * Real.sin_sq_add_cos_sq ((k : ℝ) * θ)
  rw [Module.Basis.det_comp, he] at h3
  have hpos : 0 < ε * R * k * (ε / (1 + h ^ 2)) := by
    have : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have : 0 < 1 + h ^ 2 := by positivity
    positivity
  rw [← h3] at hpos
  exact (pos_iff_pos_of_mul_pos hpos).2 hρ

/-! ### The tubes of a loop of configurations -/

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- A squashed strand closes up after as many turns as its cycle has slots. -/
theorem squashPos_add_period (h : IsConfLoop π r z) (a : Fin n) (φ : ℝ) :
    squashPos r z a (φ + Function.minimalPeriod π a * (2 * Real.pi)) = squashPos r z a φ := by
  simp only [squashPos, Braid.shift_nat_mul h.shift_r, Braid.shift_nat_mul h.shift_z,
    Braid.ClosedBraid.pow_minimalPeriod_apply]

/-- The squashed strands stay apart from each other and from the two bounding cylinders by a
common distance. -/
theorem exists_squashPos_gap (h : IsConfLoop π r z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ φ a,
      (1 + δ ≤ (squashPos r z a φ).1 ∧ (squashPos r z a φ).1 + δ ≤ 2) ∧
        ∀ b, a ≠ b → δ ≤ |(squashPos r z a φ).1 - (squashPos r z b φ).1| +
          |(squashPos r z a φ).2 - (squashPos r z b φ).2| := by
  have hc : ∀ a, Continuous (squashPos r z a) := fun a => (contDiff_squashPos h a).continuous
  obtain ⟨δ, hδ, hgap⟩ := Braid.exists_gap
    (Sum.elim (Sum.elim (fun a : Fin n => fun φ => (squashPos r z a φ).1 - 1)
      (fun a : Fin n => fun φ => 2 - (squashPos r z a φ).1))
      (fun q : {q : Fin n × Fin n // q.1 ≠ q.2} => fun φ =>
        |(squashPos r z q.1.1 φ).1 - (squashPos r z q.1.2 φ).1| +
          |(squashPos r z q.1.1 φ).2 - (squashPos r z q.1.2 φ).2|))
    (α := 0) (β := 2 * Real.pi)
    (by
      rintro ((a | a) | q)
      exacts [((hc a).fst.sub continuous_const).continuousOn,
        (continuous_const.sub (hc a).fst).continuousOn,
        (((hc _).fst.sub (hc _).fst).abs.add ((hc _).snd.sub (hc _).snd).abs).continuousOn])
    (by
      rintro ((a | a) | q) φ -
      · exact sub_pos.2 (one_lt_squash (h.pos a φ))
      · exact sub_pos.2 (squash_lt_two (h.pos a φ))
      · rcases not_and_or.1 fun e : (squashPos r z q.1.1 φ).1 = (squashPos r z q.1.2 φ).1 ∧
            (squashPos r z q.1.1 φ).2 = (squashPos r z q.1.2 φ).2 =>
          q.2 (squashPos_injective h φ (Prod.ext e.1 e.2)) with e | e
        · exact add_pos_of_pos_of_nonneg (abs_pos.2 (sub_ne_zero.2 e)) (abs_nonneg _)
        · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.2 (sub_ne_zero.2 e)))
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun φ a => ?_⟩
  obtain ⟨l, φ₀, hφ₀, rfl⟩ := Braid.exists_int_mul_add_mem_Ico φ
  have hs : ∀ c, squashPos r z c (φ₀ + l * (2 * Real.pi)) = squashPos r z ((π ^ l) c) φ₀ :=
    fun c => by simp only [squashPos, h.shift_r_int, h.shift_z_int]
  have hmem : φ₀ ∈ Icc 0 (2 * Real.pi) := Ico_subset_Icc_self hφ₀
  simp only [hs]
  have h1 := hgap (.inl (.inl ((π ^ l) a))) φ₀ hmem
  have h2 := hgap (.inl (.inr ((π ^ l) a))) φ₀ hmem
  simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
  have hmin := min_le_left δ 1
  refine ⟨⟨by linarith, by linarith⟩, fun b hab => ?_⟩
  exact hmin.trans (hgap (.inr ⟨((π ^ l) a, (π ^ l) b), fun e => hab ((π ^ l).injective e)⟩) φ₀
    hmem)

variable {F : Set ℂ} {m : ℕ} {f : Fin m → Fin n}

/-- **The tubes of a closed braid.**  For small `ε` the tubes of the squashed strands through base
slots of the cycles are an embedding family of the annulus. -/
theorem exists_isEmbeddingFamily_cableTube (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)
    (h : IsConfLoop π r z) (hf : ∀ k : Fin n, ∃! c : Fin m, π.SameCycle (f c) k) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → IsEmbeddingFamily (fun _ => region) F fun c =>
      cableTube (Function.minimalPeriod π (f c)) (squashPos r z (f c)) ε := by
  obtain ⟨δ, hδ, hδ1, hgap⟩ := exists_squashPos_gap h
  refine ⟨δ / 6, by positivity, fun ε hε hε₀ => ?_⟩
  have hs := fun c => contDiff_squashPos h (f c)
  have hp := fun c => squashPos_add_period h (f c)
  have hdisp : ∀ p ∈ thickening region,
      |ε * (axisDist p - 3 / 2)| ≤ ε * (1 / 2) ∧ |ε * Real.arctan (p 2)| ≤ ε * 2 := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_thickening_region_axisDist.1 hp
    rw [abs_mul, abs_mul, abs_of_pos hε]
    constructor <;> refine mul_le_mul_of_nonneg_left ?_ hε.le <;> rw [abs_le] <;>
      constructor <;> linarith [Real.arctan_lt_pi_div_two (p 2),
        Real.neg_pi_div_two_lt_arctan (p 2), Real.pi_le_four]
  have hrad : ∀ c, ∀ p ∈ thickening region, ∀ φ,
      1 < (squashPos r z (f c) φ).1 + ε * (axisDist p - 3 / 2) ∧
        (squashPos r z (f c) φ).1 + ε * (axisDist p - 3 / 2) < 2 := fun c p hp φ => by
    have := (hgap φ (f c)).1
    have := abs_le.1 (hdisp p hp).1
    constructor <;> linarith
  refine ⟨fun c p hpm => ?_, fun c p hpm => ?_, fun i j p hpm q hqm e => ?_, fun c p hpm => ?_⟩
  · exact (contDiffAt_cableTube (hs c) (hp c) (by
      linarith [(mem_thickening_region_axisDist.1 hpm).1])).contDiffWithinAt
  · have hρ : 0 < axisDist p := by linarith [(mem_thickening_region_axisDist.1 hpm).1]
    refine preservesAt_euclidean_of_det_pos ?_
    rw [← cyl_axisDist_arg p]
    exact det_fderiv_cableTube_pos (hs c) (hp c) (Braid.ClosedBraid.minimalPeriod_pos π (f c))
      hε hρ _ _ (zero_lt_one.trans (hrad c p hpm _).1)
  · simp only [cableTube] at e
    set θ := Complex.arg (shadow p)
    set θ' := Complex.arg (shadow q)
    obtain ⟨e1, l, hl⟩ := cyl_eq_cyl (zero_lt_one.trans (hrad i p hpm _).1)
      (zero_lt_one.trans (hrad j q hqm _).1) e
    have hj : squashPos r z (f j) (Function.minimalPeriod π (f j) * θ') =
        squashPos r z ((π ^ (-l)) (f j)) (Function.minimalPeriod π (f i) * θ) := by
      rw [show (Function.minimalPeriod π (f j) : ℝ) * θ' =
        Function.minimalPeriod π (f i) * θ + ((-l : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; linarith]
      simp only [squashPos, h.shift_r_int, h.shift_z_int]
    rw [hj, Prod.mk.injEq] at e1
    have hd := hdisp p hpm
    have hd' := hdisp q hqm
    by_cases hab : f i = (π ^ (-l)) (f j)
    · obtain rfl : i = j :=
        ((hf (f i)).unique ⟨(0 : ℤ), rfl⟩ ⟨-l, hab.symm⟩)
      obtain ⟨d, hd⟩ := Braid.ClosedBraid.minimalPeriod_dvd_of_zpow_apply π (f i) hab.symm
      refine ⟨rfl, ?_⟩
      rw [← hab] at e1
      have hρ : axisDist p = axisDist q := by
        have := mul_left_cancel₀ hε.ne' (add_left_cancel e1.1)
        linarith
      have hh : p 2 = q 2 :=
        Real.arctan_injective (mul_left_cancel₀ hε.ne' (add_left_cancel e1.2))
      have hk : (0 : ℝ) < Function.minimalPeriod π (f i) :=
        Nat.cast_pos.2 (Braid.ClosedBraid.minimalPeriod_pos π (f i))
      have hθ : θ' = θ + ((d : ℤ) : ℝ) * (2 * Real.pi) := by
        refine mul_left_cancel₀ hk.ne' ?_
        have hdr : ((-l : ℤ) : ℝ) =
            (Function.minimalPeriod π (f i) : ℝ) * (d : ℝ) := by
          rw [hd]; push_cast; ring
        push_cast at hdr
        linear_combination hdr * (2 * Real.pi) - hl
      rw [← cyl_axisDist_arg p, ← cyl_axisDist_arg q, show Complex.arg (shadow q) = θ' from rfl,
        hθ, cyl_add_int_mul_two_pi, hρ, hh]
    · exfalso
      have hg := (hgap (Function.minimalPeriod π (f i) * θ) (f i)).2 _ hab
      have a1 : |(squashPos r z (f i) (Function.minimalPeriod π (f i) * θ)).1 -
          (squashPos r z ((π ^ (-l)) (f j)) (Function.minimalPeriod π (f i) * θ)).1| ≤ ε * 1 := by
        rw [show (squashPos r z (f i) (Function.minimalPeriod π (f i) * θ)).1 -
          (squashPos r z ((π ^ (-l)) (f j)) (Function.minimalPeriod π (f i) * θ)).1 =
          ε * (axisDist q - 3 / 2) - ε * (axisDist p - 3 / 2) by linarith [e1.1]]
        exact (abs_sub _ _).trans (by linarith [hd.1, hd'.1])
      have a2 : |(squashPos r z (f i) (Function.minimalPeriod π (f i) * θ)).2 -
          (squashPos r z ((π ^ (-l)) (f j)) (Function.minimalPeriod π (f i) * θ)).2| ≤ ε * 4 := by
        rw [show (squashPos r z (f i) (Function.minimalPeriod π (f i) * θ)).2 -
          (squashPos r z ((π ^ (-l)) (f j)) (Function.minimalPeriod π (f i) * θ)).2 =
          ε * Real.arctan (q 2) - ε * Real.arctan (p 2) by linarith [e1.2]]
        exact (abs_sub _ _).trans (by linarith [hd.2, hd'.2])
      linarith
  · exact cyl_mem_thickening hF (hrad c p hpm _).1 (hrad c p hpm _).2 _

end Homfly
