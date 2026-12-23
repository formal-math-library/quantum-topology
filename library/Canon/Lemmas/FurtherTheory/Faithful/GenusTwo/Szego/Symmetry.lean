/-
The symmetry of the Szegő kernel.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Basic
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Forms
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Residue

/-!
# The symmetry of the Szegő kernel

The Szegő kernel as a function of one point is holomorphic except for simple poles at the translates
of the other point.  The residue theorem for the determinant of two of its columns gives its
symmetry `S(w, z) = -adj S(z, w)`, and for one column and a spinor that there are no spinors.

## Main results

* `FurtherTheory.Faithful.IsSzegoKernel.swap`: the symmetry.
* `FurtherTheory.Faithful.IsSzegoKernel.eq_zero_of_isSpinor`: a bundle with a Szegő kernel has no
  spinors.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z w : ℂ}

/-- A point is a translate of another one if and only if the other one is a translate of it. -/
theorem forall_moebius_ne_comm (hz : z ∈ upperHalfPlaneSet)
    (hn : ∀ γ, moebius (ι γ) w ≠ z) (γ : Γ) : moebius (ι γ) z ≠ w := fun he =>
  hn γ⁻¹ (by rw [← he, map_inv, moebius_inv_moebius _ hz])

/-- The Szegő kernel is holomorphic in the first point. -/
theorem IsSzegoKernel.analyticAt_left (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (ι γ) w ≠ z)
    (i j : Fin 2) : AnalyticAt ℂ (fun z => S z w i j) z := by
  have hev := eventually_forall_moebius_ne (F := {w}) h (by simpa using hw) hz (by simpa using hn)
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hev, isOpen_upperHalfPlaneSet.mem_nhds hz] with z' hz' hzU
  exact (hS.differentiableAt z' hzU w hw (by simpa using hz') i j).comp z' (f := fun z => (z, w))
    (by fun_prop)

/-- The Szegő kernel is holomorphic in the second point. -/
theorem IsSzegoKernel.analyticAt_right (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (ι γ) w ≠ z)
    (i j : Fin 2) : AnalyticAt ℂ (fun w => S z w i j) w := by
  have hev := eventually_forall_moebius_ne (F := {z}) h (by simpa using hz) hw
    (by simpa using forall_moebius_ne_comm hz hn)
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hev, isOpen_upperHalfPlaneSet.mem_nhds hw] with w' hw' hwU
  exact (hS.differentiableAt z hz w' hwU (forall_moebius_ne_comm hwU (by simpa using hw'))
    i j).comp w' (f := fun w => (z, w)) (by fun_prop)

/-- The pole of the Szegő kernel in the first point. -/
theorem IsSzegoKernel.exists_pole_left (hS : IsSzegoKernel ι ρ S) (hw : w ∈ upperHalfPlaneSet) :
    ∃ B : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, AnalyticAt ℂ (fun z => B z i j) w) ∧
      ∀ᶠ z in 𝓝[≠] w, S z w = (z - w)⁻¹ • 1 + B z := by
  obtain ⟨B, hB, hBS⟩ := hS.pole w hw
  have hc : Tendsto (fun z : ℂ => (z, w)) (𝓝 w) (𝓝 (w, w)) := by
    exact Continuous.tendsto (by fun_prop) w
  refine ⟨fun z => B z w, fun i j => ?_, ?_⟩
  · rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hc.eventually (hB i j)] with z hz
    exact hz.comp z (f := fun z => (z, w)) (by fun_prop)
  · exact eventually_nhdsWithin_iff.2 (hc.eventually hBS)

/-- The pole of the Szegő kernel in the second point. -/
theorem IsSzegoKernel.exists_pole_right (hS : IsSzegoKernel ι ρ S) (hz : z ∈ upperHalfPlaneSet) :
    ∃ B : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, AnalyticAt ℂ (fun w => B w i j) z) ∧
      ∀ᶠ w in 𝓝[≠] z, S z w = (z - w)⁻¹ • 1 + B w := by
  obtain ⟨B, hB, hBS⟩ := hS.pole z hz
  have hc : Tendsto (fun w : ℂ => (z, w)) (𝓝 z) (𝓝 (z, z)) := by
    exact Continuous.tendsto (by fun_prop) z
  refine ⟨fun w => B z w, fun i j => ?_, ?_⟩
  · rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hc.eventually (hB i j)] with w hw
    exact hw.comp w (f := fun w => (z, w)) (by fun_prop)
  · exact eventually_nhdsWithin_iff.2 ((hc.eventually hBS).mono fun w hw hne => hw (Ne.symm hne))

/-- The determinant of two vectors under a matrix. -/
theorem wedge_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    wedge (M.mulVec u) (M.mulVec v) = M.det * wedge u v := by
  simp only [wedge, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- The determinant of multiples. -/
theorem wedge_smul_smul (a b : ℂ) (u v : Fin 2 → ℂ) :
    wedge (a • u) (b • v) = a * b * wedge u v := by
  simp only [wedge, Pi.smul_apply, smul_eq_mul]
  ring

/-- The determinant of two forms of weight one is an invariant form. -/
theorem wedge_mul_deriv {s t : ℂ → Fin 2 → ℂ} {γ : Γ} (hz : z ∈ upperHalfPlaneSet)
    (hs : s (moebius (ι γ) z) = automorphyFactor (ι γ) z • (ρ γ).1.mulVec (s z))
    (ht : t (moebius (ι γ) z) = automorphyFactor (ι γ) z • (ρ γ).1.mulVec (t z)) :
    wedge (s (moebius (ι γ) z)) (t (moebius (ι γ) z)) * deriv (moebius (ι γ)) z =
      wedge (s z) (t z) := by
  rw [hs, ht, wedge_smul_smul, wedge_mulVec, (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).2,
    one_mul, deriv_moebius_eq _ hz, mul_right_comm, ← sq,
    mul_inv_cancel₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hz)), one_mul]

/-- A simple pole with a holomorphic numerator. -/
theorem exists_simplePole {q g k : ℂ → ℂ} (hg : AnalyticAt ℂ g w) (hk : AnalyticAt ℂ k w)
    (hq : ∀ᶠ z in 𝓝[≠] w, q z = (z - w)⁻¹ * g z + k z) :
    ∃ s, AnalyticAt ℂ s w ∧ ∀ᶠ z in 𝓝[≠] w, q z = g w / (z - w) + s z := by
  obtain ⟨p, hp⟩ := hg
  refine ⟨fun z => dslope g w z + k z, AnalyticAt.add
    ⟨_, hp.has_fpower_series_dslope_fslope⟩ hk, ?_⟩
  filter_upwards [hq, self_mem_nhdsWithin] with z hz hne
  rw [hz, dslope_of_ne _ hne, slope_def_field]
  have := sub_ne_zero.2 hne
  field_simp
  ring

/-- The columns of the Szegő kernel are forms of weight one in the first point. -/
theorem IsSzegoKernel.mulVec_left (hS : IsSzegoKernel ι ρ S) (γ : Γ) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (v : Fin 2 → ℂ) :
    (S (moebius (ι γ) z) w).mulVec v =
      automorphyFactor (ι γ) z • (ρ γ).1.mulVec ((S z w).mulVec v) := by
  rw [hS.left γ z hz w hw, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- A vector-valued function is holomorphic if a matrix-valued one is. -/
theorem analyticAt_mulVec {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) z) (v : Fin 2 → ℂ) (i : Fin 2) :
    AnalyticAt ℂ (fun z => (M z).mulVec v i) z := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((hM i 0).mul analyticAt_const).add ((hM i 1).mul analyticAt_const)

/-- The determinant of two holomorphic vectors is holomorphic. -/
theorem analyticAt_wedge {s t : ℂ → Fin 2 → ℂ} (hs : ∀ i, AnalyticAt ℂ (fun z => s z i) z)
    (ht : ∀ i, AnalyticAt ℂ (fun z => t z i) z) : AnalyticAt ℂ (fun z => wedge (s z) (t z)) z :=
  ((hs 0).mul (ht 1)).sub ((hs 1).mul (ht 0))

/-- The determinant of two vectors is antisymmetric. -/
theorem wedge_comm (u v : Fin 2 → ℂ) : wedge u v = -wedge v u := by
  simp only [wedge]
  ring

/-- The determinant of a column of the Szegő kernel and a vector has a simple pole. -/
theorem IsSzegoKernel.exists_pole_wedge (hS : IsSzegoKernel ι ρ S) (hw : w ∈ upperHalfPlaneSet)
    (v : Fin 2 → ℂ) {t : ℂ → Fin 2 → ℂ} (ht : ∀ i, AnalyticAt ℂ (fun z => t z i) w) :
    ∃ s, AnalyticAt ℂ s w ∧
      ∀ᶠ z in 𝓝[≠] w, wedge ((S z w).mulVec v) (t z) = wedge v (t w) / (z - w) + s z := by
  obtain ⟨B, hB, hBS⟩ := hS.exists_pole_left hw
  refine exists_simplePole (g := fun z => wedge v (t z))
    (analyticAt_wedge (fun i => analyticAt_const) ht)
    (analyticAt_wedge (analyticAt_mulVec hB v) ht) (hBS.mono fun z hz => ?_)
  rw [hz, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **A bundle with a Szegő kernel has no spinors.** -/
theorem IsSzegoKernel.eq_zero_of_isSpinor (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {s : ℂ → Fin 2 → ℂ}
    (hs : IsSpinor ι ρ s) (hw : w ∈ upperHalfPlaneSet) : s w = 0 := by
  have hsa : ∀ z ∈ upperHalfPlaneSet, ∀ i, AnalyticAt ℂ (fun z => s z i) z := fun z hz i =>
    (differentiableOn_pi.1 hs.differentiableOn i).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have key : ∀ v, wedge v (s w) = 0 := fun v => by
    have := sum_residue_eq_zero (F := {w}) (q := fun z => wedge ((S z w).mulVec v) (s z))
      (r := fun _ => wedge v (s w)) h (fun x hx => Finset.mem_singleton.1 hx ▸ hw)
      (fun x hx y hy γ he => hfree γ w hw
        ((Finset.mem_singleton.1 hx ▸ he).trans (Finset.mem_singleton.1 hy)))
      (fun z hz hn => analyticAt_wedge (s := fun z => (S z w).mulVec v) (t := s)
        (analyticAt_mulVec (M := fun z => S z w)
          (hS.analyticAt_left h hz hw (hn w (Finset.mem_singleton_self w))) v) (hsa z hz))
      (fun γ z hz _ => wedge_mul_deriv (s := fun z => (S z w).mulVec v) (t := s) hz
        (hS.mulVec_left γ hz hw v) (hs.equivariant γ z hz))
      (fun x hx => by
        obtain rfl := Finset.mem_singleton.1 hx
        exact hS.exists_pole_wedge hw v (hsa x hw))
    rwa [Finset.sum_singleton] at this
  ext i
  fin_cases i
  · simpa [wedge] using key ![0, 1]
  · simpa [wedge] using key ![1, 0]

/-- **The symmetry of the Szegő kernel.** -/
theorem IsSzegoKernel.swap (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) : S w z = -(S z w).adjugate := by
  by_cases hn : ∀ γ, moebius (ι γ) w ≠ z
  swap
  · push Not at hn
    obtain ⟨γ, rfl⟩ := hn
    have h1 := hS.orbit γ⁻¹ _ hz
    rw [map_inv, moebius_inv_moebius _ hw] at h1
    rw [hS.orbit γ w hw, h1, Matrix.adjugate_zero, neg_zero]
  have hne : z ≠ w := fun he => hn 1 (by rw [map_one, moebius_one hw, he])
  have hn' := forall_moebius_ne_comm hz hn
  have key : ∀ v v', wedge v ((S w z).mulVec v') + wedge ((S z w).mulVec v) v' = 0 := fun v v' => by
    have := sum_residue_eq_zero (F := {w, z})
      (q := fun x => wedge ((S x w).mulVec v) ((S x z).mulVec v'))
      (r := fun x => if x = w then wedge v ((S w z).mulVec v') else wedge ((S z w).mulVec v) v') h
      (fun x hx => ?_) (fun x hx y hy γ he => ?_) (fun x hx hxn => ?_) (fun γ x hx _ => ?_)
      fun x hx => ?_
    · rwa [Finset.sum_pair hne.symm, if_pos rfl, if_neg hne] at this
    · rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [hw, Finset.mem_singleton.1 hx ▸ hz]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [hfree γ _ hw he, absurd he (hn γ), absurd he (hn' γ), hfree γ _ hz he]
    · exact analyticAt_wedge (s := fun x => (S x w).mulVec v) (t := fun x => (S x z).mulVec v')
        (analyticAt_mulVec (M := fun x => S x w) (hS.analyticAt_left h hx hw (hxn w (by simp))) v)
        (analyticAt_mulVec (M := fun x => S x z) (hS.analyticAt_left h hx hz (hxn z (by simp))) v')
    · exact wedge_mul_deriv (s := fun x => (S x w).mulVec v) (t := fun x => (S x z).mulVec v') hx
        (hS.mulVec_left γ hx hw v) (hS.mulVec_left γ hx hz v')
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp only [if_pos]
        exact hS.exists_pole_wedge hw v (t := fun y => (S y z).mulVec v')
          (analyticAt_mulVec (M := fun y => S y z) (hS.analyticAt_left h hw hz hn') v')
      · obtain ⟨s, hs, hs'⟩ := hS.exists_pole_wedge hz v' (t := fun y => (S y w).mulVec v)
          (analyticAt_mulVec (M := fun y => S y w) (hS.analyticAt_left h hz hw hn) v)
        refine ⟨fun y => -s y, hs.neg, hs'.mono fun y hy => ?_⟩
        rw [if_neg hne, wedge_comm, hy, wedge_comm v']
        ring
  have e := fun i j : Fin 2 => key (Pi.single i 1) (Pi.single j 1)
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp [wedge] at e00 e01 e10 e11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  · linear_combination -e10
  · linear_combination -e11
  · linear_combination e00
  · linear_combination e01

end FurtherTheory.Faithful
