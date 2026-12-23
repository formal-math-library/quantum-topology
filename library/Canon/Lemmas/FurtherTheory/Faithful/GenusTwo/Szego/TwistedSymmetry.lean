/-
The symmetry of the Szegő kernels with a second pole.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.TwistedKernel

/-!
# The symmetry of the kernels with a second pole

If the two points of the separating pair are exchanged, then the kernel with a second pole becomes
the negative of its adjugate with the two variables exchanged.  So it is holomorphic and automorphic
in both variables.

## Main results

* `FurtherTheory.Faithful.IsTwistedKernel.swap`
* `FurtherTheory.Faithful.IsTwistedKernel.moebius_right`
* `FurtherTheory.Faithful.IsTwistedKernel.exists_differentiableAt`
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {T T' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {u v : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {c d : Matrix (Fin 2) (Fin 2) ℂ} {p q w z : ℂ}

/-- A matrix is determined by the determinants of its columns with the standard vectors. -/
theorem eq_neg_adjugate {a b : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ k l, columnWedge k l 1 b + columnWedge k l a 1 = 0) : b = -a.adjugate := by
  have e : ∀ k l (a b : Matrix (Fin 2) (Fin 2) ℂ), columnWedge k l a b = a 0 k * b 1 l -
    a 1 k * b 0 l := fun _ _ _ _ => rfl
  simp only [e] at h
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  · linear_combination -h10
  · linear_combination -h11
  · linear_combination h00
  · linear_combination h01

/-- The negative of the adjugate as a linear map. -/
def negAdjugate : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.id - (Matrix.traceLinearMap (Fin 2) ℂ ℂ).smulRight 1)

theorem negAdjugate_apply (a : Matrix (Fin 2) (Fin 2) ℂ) : negAdjugate a = -a.adjugate := by
  have h : negAdjugate a = a - a.trace • 1 := rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

/-- **The residue theorem** for a form with poles at `q` and `w` that vanishes at `p` and one with
poles at `p` and `z` that vanishes at `q`. -/
theorem IsTwoPoleForm.swap (hu : IsTwoPoleForm ι (spinorFactor ι ρ) q c w u) (hup : u p = 0)
    (hv : IsTwoPoleForm ι (spinorFactor ι ρ) p d z v) (hvq : v q = 0) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (hz : z ∈ upperHalfPlaneSet)
    (hqp : ∀ γ, moebius (ι γ) q ≠ p) (hwp : ∀ γ, moebius (ι γ) w ≠ p)
    (hqw : ∀ γ, moebius (ι γ) q ≠ w) (hqz : ∀ γ, moebius (ι γ) q ≠ z)
    (hzp : ∀ γ, moebius (ι γ) z ≠ p) (hwz : ∀ γ, moebius (ι γ) w ≠ z) :
    v w = -(u z).adjugate := by
  have hpq := moebius_ne_of_forall_ne hp hqp
  have hpw := moebius_ne_of_forall_ne hp hwp
  have hwq := moebius_ne_of_forall_ne hw hqw
  have hzq := moebius_ne_of_forall_ne hz hqz
  have hpz := moebius_ne_of_forall_ne hp hzp
  have hzw := moebius_ne_of_forall_ne hz hwz
  have hF : ∀ x ∈ ({p, q, w, z} : Finset ℂ), x ∈ upperHalfPlaneSet := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  refine eq_neg_adjugate fun k l => ?_
  have hwz' : w ≠ z := by simpa [moebius_one hw] using hwz 1
  have hne : ∀ {x y : ℂ}, x ∈ upperHalfPlaneSet → (∀ γ, moebius (ι γ) x ≠ y) → x ≠ y :=
    fun hx hxy => by simpa [moebius_one hx] using hxy 1
  set r : ℂ → ℂ := fun x => if x = w then columnWedge k l 1 (v w) else
    if x = z then columnWedge k l (u z) 1 else 0 with hr
  have h1 : ∀ {x a}, HasResidue (fun z => columnWedge k l (u z) (v z)) x a → a = r x →
      ∃ s, AnalyticAt ℂ s x ∧ ∀ᶠ z in 𝓝[≠] x, columnWedge k l (u z) (v z) = r x / (z - x) + s z :=
    fun ⟨B, hB, hfB⟩ ha => ⟨B, hB, hfB.mono fun z hz => by
      beta_reduce at hz
      rw [hz, smul_eq_mul, div_eq_inv_mul, ha]⟩
  have h2 := sum_residue_eq_zero (F := {p, q, w, z}) (r := r)
    (q := fun z => columnWedge k l (u z) (v z)) h hF ?_ (fun y hy hn => ?_)
      (fun γ y hy hn => ?_) fun x hx => ?_
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair hwz', hr] at h2
    simpa [hne hp hpw, hne hp hpz, hne hq hqw, hne hq hqz, hwz'.symm] using h2
    · simp [hne hq hqw, hne hq hqz]
    · simp [hne hp hpq, hne hp hpw, hne hp hpz]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) γ hγ
    exacts [hfree γ _ hp hγ, (hpq γ hγ).elim, (hpw γ hγ).elim, (hpz γ hγ).elim,
      (hqp γ hγ).elim, hfree γ _ hq hγ, (hqw γ hγ).elim, (hqz γ hγ).elim,
      (hwp γ hγ).elim, (hwq γ hγ).elim, hfree γ _ hw hγ, (hwz γ hγ).elim,
      (hzp γ hγ).elim, (hzq γ hγ).elim, (hzw γ hγ).elim, hfree γ _ hz hγ]
  · exact ((columnWedge k l).analyticAt_bilinear _).comp₂
      (hu.analyticAt h hq hw hy (hn q (by simp)) (hn w (by simp)))
      (hv.analyticAt h hp hz hy (hn p (by simp)) (hn z (by simp)))
  · exact wedge_mul_deriv (s := fun z => columnCLM k (u z)) (t := fun z => columnCLM l (v z)) hy
      (hu.isAutomorphic.columnCLM_moebius k γ hy) (hv.isAutomorphic.columnCLM_moebius l γ hy)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine h1 (hv.hasResidue_left.clm₂ (columnWedge k l).flip (hu.analyticAt h hq hw hp hqp hwp))
        ?_
      simp [hr, hne hp hpw, hne hp hpz, hup]
    · refine h1 (hu.hasResidue_left.clm₂ (columnWedge k l) (hv.analyticAt h hp hz hq hpq hzq)) ?_
      simp [hr, hne hq hqw, hne hq hqz, hvq]
    · exact h1 (hu.hasResidue_right.clm₂ (columnWedge k l) (hv.analyticAt h hp hz hw hpw hzw))
        (if_pos rfl).symm
    · refine h1 (hv.hasResidue_right.clm₂ (columnWedge k l).flip
        (hu.analyticAt h hq hw hz hqz hwz)) ?_
      simp [hr, hwz'.symm]

/-- **The symmetry of the kernels with a second pole.** -/
theorem IsTwistedKernel.swap (hT : IsTwistedKernel ι ρ p q T) (hT' : IsTwistedKernel ι ρ q p T')
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι γ) q ≠ z)
    (hzp : ∀ γ, moebius (ι γ) z ≠ p) (hqw : ∀ γ, moebius (ι γ) q ≠ w)
    (hwp : ∀ γ, moebius (ι γ) w ≠ p) (hwz : ∀ γ, moebius (ι γ) w ≠ z) :
    T' w z = -(T z w).adjugate := by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  have hpz := moebius_ne_of_forall_ne hp hzp
  have hzq := moebius_ne_of_forall_ne hz hqz
  obtain ⟨c, hc⟩ := hT.exists_isTwoPoleForm w hw hqw hwp
  obtain ⟨d, hd⟩ := hT'.exists_isTwoPoleForm z hz hpz hzq
  exact hc.swap (hT.apply_left w hw hqw hwp) hd (hT'.apply_left z hz hpz hzq) h hfree hp hq hw hz
    hpq.moebius_ne hwp hqw hqz hzp hwz

/-- The points off the orbits of `p` and `q` are permuted by the group. -/
theorem moebius_ne_moebius {δ : Γ} (hz : z ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet)
    (hqz : ∀ γ, moebius (ι γ) q ≠ z) (γ : Γ) : moebius (ι γ) q ≠ moebius (ι δ) z := fun e =>
  hqz (δ⁻¹ * γ) (by rw [map_mul, moebius_mul _ _ hq, e, map_inv, moebius_inv_moebius _ hz])

/-- The kernel is automorphic in the first point. -/
theorem IsTwistedKernel.moebius_left (hT : IsTwistedKernel ι ρ p q T) (γ : Γ)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hqw : ∀ γ, moebius (ι γ) q ≠ w)
    (hwp : ∀ γ, moebius (ι γ) w ≠ p) :
    T (moebius (ι γ) z) w = automorphyFactor (ι γ) z • ((ρ γ).1 * T z w) := by
  obtain ⟨c, hc⟩ := hT.exists_isTwoPoleForm w hw hqw hwp
  exact (spinorFactor_mul_eq_iff hz).1 (hc.isAutomorphic γ z hz)

/-- **The kernel is automorphic in the second point.** -/
theorem IsTwistedKernel.moebius_right (hT : IsTwistedKernel ι ρ p q T)
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (γ : Γ)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι γ) q ≠ z)
    (hzp : ∀ γ, moebius (ι γ) z ≠ p) (hqw : ∀ γ, moebius (ι γ) q ≠ w)
    (hwp : ∀ γ, moebius (ι γ) w ≠ p) (hwz : ∀ γ, moebius (ι γ) w ≠ z) :
    T z (moebius (ι γ) w) = automorphyFactor (ι γ) w • (T z w * star (ρ γ).1) := by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  have hqp := hpq.symm h hfree
  have hpw := moebius_ne_of_forall_ne hp hwp
  have hpz := moebius_ne_of_forall_ne hp hzp
  have hwq := moebius_ne_of_forall_ne hw hqw
  have hzq := moebius_ne_of_forall_ne hz hqz
  have hzw := moebius_ne_of_forall_ne hz hwz
  have hγw := moebius_mem (ι γ) hw
  obtain ⟨T', hT'⟩ := hqp.exists_isTwistedKernel h hfree
  rw [hT'.swap hT hqp h hfree hw hz hpw hwq hpz hzq hzw,
    hT'.swap hT hqp h hfree hγw hz (moebius_ne_moebius hw hp hpw)
      (moebius_ne_of_forall_ne hγw (moebius_ne_moebius hw hq hqw)) hpz hzq
      (moebius_ne_moebius hw hz hzw), hT'.moebius_left γ hw hz hpz hzq, Matrix.adjugate_smul,
    Matrix.adjugate_mul_distrib, ← star_eq_adjugate]
  simp

/-- A bundle as a constant family. -/
theorem isSpinorFamily_const (h : IsProperCocompact ι)
    (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    IsSpinorFamily (univ : Set ℝ) 0 (fun _ => ι) fun _ => ρ :=
  ⟨mem_univ _, h, fun _ _ _ => ⟨_, contDiffAt_const, fun _ _ => rfl⟩,
    fun _ _ _ => ⟨_, contDiffAt_const, fun _ _ => rfl⟩⟩

/-- Near a point off the orbits of `p` and `q` all points are off them. -/
theorem IsSeparatingPair.eventually_moebius_ne (hpq : IsSeparatingPair ι ρ p q)
    (h : IsProperCocompact ι) (hz : z ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι γ) q ≠ z)
    (hzp : ∀ γ, moebius (ι γ) z ≠ p) : ∀ᶠ y in 𝓝 z, y ∈ upperHalfPlaneSet ∧
      (∀ γ, moebius (ι γ) q ≠ y) ∧ ∀ γ, moebius (ι γ) y ≠ p := by
  filter_upwards [eventually_forall_moebius_ne_nhds h hpq.right_mem hz hqz,
    eventually_forall_moebius_ne_nhds h hpq.left_mem hz
      (moebius_ne_of_forall_ne hpq.left_mem hzp)] with y h1 h2
  exact ⟨h1.1, h1.2, moebius_ne_of_forall_ne h1.1 h2.2⟩

/-- **The pole of the kernel on the diagonal.** -/
theorem IsTwistedKernel.exists_differentiableAt (hT : IsTwistedKernel ι ρ p q T)
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hz : z ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι γ) q ≠ z)
    (hzp : ∀ γ, moebius (ι γ) z ≠ p) : ∃ B : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ᶠ y in 𝓝 (z, z), DifferentiableAt ℂ B y) ∧
        ∀ᶠ y : ℂ × ℂ in 𝓝 (z, z), y.1 ≠ y.2 → T y.1 y.2 = (y.1 - y.2)⁻¹ • 1 + B y := by
  have hs := isSpinorFamily_const h ρ
  have hqp := hpq.symm h hfree
  obtain ⟨T', hT'⟩ := hqp.exists_isTwistedKernel h hfree
  have hT0 : ∀ᶠ x in 𝓝[univ] (0 : ℝ), IsTwistedKernel ι ρ p q T := Eventually.of_forall fun _ => hT
  obtain ⟨B, hB, hTB⟩ := hs.exists_contDiffAt_twistedKernel hfree hpq hT0 hz hqz hzp
  have hc : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => ((0 : ℝ), y.1, y.2)) (z, z) := by fun_prop
  rw [univ_prod_univ, nhdsWithin_univ] at hTB
  have hTB' : ∀ᶠ y : ℂ × ℂ in 𝓝 (z, z), y.1 ≠ y.2 →
      T y.1 y.2 = (y.1 - y.2)⁻¹ • 1 + B (0, y.1, y.2) := hc.continuousAt.eventually hTB
  have hB' : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => B (0, y.1, y.2)) (z, z) :=
    (contDiffAt_of_entries hB).comp (z, z) hc
  refine ⟨_, eventually_differentiableAt_of_ne (hB'.of_le (by simp)) ?_, hTB'⟩
  have h1 := (hpq.isTwistFamily h hfree).isFactorFamily.eventually_moebius_ne hz hz
    fun γ hγ e => hγ (hfree γ z hz e)
  have hc' : ContinuousAt (fun y : ℂ × ℂ => (((0 : ℝ), y.2), y.1)) (z, z) := by fun_prop
  rw [univ_prod_univ, univ_prod_univ, nhdsWithin_univ] at h1
  have h2 := hpq.eventually_moebius_ne h hz hqz hzp
  filter_upwards [hc'.eventually h1, (continuousAt_fst (p := (z, z))).eventually h2,
    (continuousAt_snd (p := (z, z))).eventually h2, eventually_eventually_nhds.2 hTB']
    with y hy h3 h4 h5 hne
  have h6 : ∀ γ, moebius (ι γ) y.2 ≠ y.1 := fun γ => by
    by_cases hγ : γ = 1
    · rw [hγ, map_one, moebius_one h4.1]
      exact hne.symm
    · exact hy γ hγ
  have h7 : DifferentiableAt ℂ (fun y : ℂ × ℂ => T y.1 y.2) (y.1, y.2) := by
    have h8 := ((hs.isSmoothWithin_matrix hfree hpq hT0 h4.1 h4.2.1 h4.2.2).1 y.1 h3.1 h3.2.1
      h6).contDiffAt (by simp)
    have h9 : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => ((0 : ℝ), y.1, y.2)) (y.1, y.2) := by fun_prop
    obtain ⟨c, hc⟩ := hT.exists_isTwoPoleForm y.2 h4.1 h4.2.1 h4.2.2
    refine differentiableAt_prod_of_dzbar_eq_zero ((h8.comp (y.1, y.2) h9).differentiableAt
      (by simp)) (dzbar_eq_zero_of_differentiableAt (hc.differentiableAt y.1 h3.1 h3.2.1 h6))
        (dzbar_eq_zero_of_differentiableAt ?_)
    have hp := hpq.left_mem
    have h10 := moebius_ne_of_forall_ne hp h3.2.2
    have h11 := moebius_ne_of_forall_ne h3.1 h3.2.1
    obtain ⟨d, hd⟩ := hT'.exists_isTwoPoleForm y.1 h3.1 h10 h11
    have h12 := moebius_ne_of_forall_ne h3.1 h6
    refine (negAdjugate.differentiableAt.comp y.2 (hd.differentiableAt y.2 h4.1
      (moebius_ne_of_forall_ne hp h4.2.2) h12)).congr_of_eventuallyEq ?_
    filter_upwards [hpq.eventually_moebius_ne h h4.1 h4.2.1 h4.2.2,
      eventually_forall_moebius_ne_nhds h h3.1 h4.1 h12] with v hv hv'
    rw [Function.comp_apply, negAdjugate_apply, hT'.swap hT hqp h hfree hv.1 h3.1
      (moebius_ne_of_forall_ne hp hv.2.2) (moebius_ne_of_forall_ne hv.1 hv.2.1) h10 h11 hv'.2]
  have h8 : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1 - p.2) y := by fun_prop
  refine (h7.sub ((h8.inv (sub_ne_zero.2 hne)).smul_const
    (1 : Matrix (Fin 2) (Fin 2) ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [h5, (continuousAt_fst.ne_iff_eventually_ne continuousAt_snd).1 hne] with x hx hx'
  exact (sub_eq_of_eq_add' (hx hx')).symm

end FurtherTheory.Faithful

end
