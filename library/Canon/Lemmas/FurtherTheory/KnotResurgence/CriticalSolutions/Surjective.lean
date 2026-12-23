/-
The solutions of the gluing equations of a knot exterior along its meridian are critical points.
-/
import Canon.KnotResurgence.GaloisFamily
import Canon.Lemmas.FurtherTheory.KnotResurgence.CriticalSolutions.ClosedWeights
import Canon.Lemmas.FurtherTheory.KnotResurgence.CriticalSolutions.LoopWeight
import Canon.Lemmas.FurtherTheory.KnotResurgence.MeridianPeripheral
import Canon.Lemmas.FurtherProofs.StokesIntegrality.ExteriorGroup
import Canon.Lemmas.FurtherProofs.StokesIntegrality.MeridianCocycle

/-!
# Solutions of the gluing equations of a knot exterior

For a triangulation of the exterior of a knot of the 3-sphere and a loop that runs along the
meridian, the matrix `(A B)` of a Neumann–Zagier datum takes every integral value.  So the
logarithms of every solution of the equations can be chosen such that they solve the equations of
the critical points.  In particular the Galois conjugates of the shapes are critical.

## Main results

* `FurtherTheory.CriticalSolutions.exists_mulVec_add_mulVec_eq`
* `FurtherTheory.CriticalSolutions.mem_criticalShapes_iff_equation`
* `FurtherTheory.CriticalSolutions.galoisOrbit_subset_criticalShapes`
-/

noncomputable section

open Finset SpineCalculus TuraevViro
open scoped Manifold Real

namespace FurtherTheory.CriticalSolutions

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {N : Knot.Tube K} {T : GluedTetrahedra ↥N.exterior} {L : T.CuspLoop}

/-- **Weights with equal rows**: that of the meridian loop is zero, and those of the edges are
equal. -/
theorem eq_zero_and_exists_eq_of_rows (hT : T.IsOneCusped) (hL : N.IsMeridianLoop T L) {A : Type*}
    [AddCommGroup A] (k : T.Edge → A) (a : A)
    (hrow : ∀ t j, ∑ e, (T.edgeCount e t j : ℤ) • k e + L.cornerCount t j • a =
      ∑ e, (T.edgeCount e t 1 : ℤ) • k e + L.cornerCount t 1 • a) :
    a = 0 ∧ ∃ d, ∀ e, k e = d := by
  have ⟨_, _, hs, _⟩ := hL
  obtain ⟨μ, hμ⟩ := exists_represents hs
  obtain ⟨φ, hφ⟩ := Peripheral.exists_functional_meridian N
    (KnotResurgence.isTorusCusped_of_isOneCusped hT) hL hμ
  have ha : (2 : ℕ) • a = 0 := two_nsmul_eq_zero_of_dual (ι := Unit) hT.1 (fun _ => L)
    (fun _ => hφ.elim (fun h => ⟨φ, fun _ => by simpa using h⟩)
      fun h => ⟨-φ, fun _ => by simp [h]⟩) k (fun _ => a)
    (fun t j => by simpa using (hrow t j).trans (hrow t 0).symm) ()
  obtain ⟨x, γ, ⟨hinj, u, v, huv⟩, hγ⟩ := hL
  let C : L.SimpleCurve := ⟨x, γ, u, v, hinj, fun i s =>
    (γ.extend_apply (GluedTetrahedra.CuspLoop.time i s).2).symm.trans (huv i s)⟩
  obtain ⟨ψ, hψ⟩ := FurtherProofs.StokesIntegrality.exists_pathCocycle_isMeridianPath N
  have ha0 : a = 0 := eq_zero_of_odd hT k ha hrow ψ C (by
    rcases hψ γ hγ with h | h <;> · show ¬ 2 ∣ ψ.toFun γ; omega)
  obtain ⟨d, hd, hside⟩ := exists_sideSum_eq hT L k ha hrow
  refine ⟨ha0, d, fun e => sub_eq_zero.1 (eq_zero_of_closed hT C
    (fun χ hχ => FurtherProofs.StokesIntegrality.exists_potential N χ hγ hχ) hd
      (fun t b => ?_) e)⟩
  rw [hside, ha0, smul_zero]

/-- **The matrix `(A B)` takes every integral value.** -/
theorem exists_mulVec_add_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (hT : T.IsOneCusped)
    (hL : N.IsMeridianLoop T L) {tet : ι ≃ T.Tet} {A B : Matrix ι ι ℤ} {ν : ι → ℤ}
    (h : T.HasNeumannZagierRows tet L A B ν) (m : ι → ℤ) :
    ∃ k l, A.mulVec k + B.mulVec l = m := by
  obtain ⟨e, i₀, hrow⟩ := h
  let R : AddSubgroup (ι → ℤ) := A.mulVecLin.toAddMonoidHom.range ⊔ B.mulVecLin.toAddMonoidHom.range
  -- the classes of the unit vectors are weights with equal rows
  let c (i : ι) : (ι → ℤ) ⧸ R := QuotientAddGroup.mk' R (Pi.single i 1)
  have hc : ∀ v : ι → ℤ, QuotientAddGroup.mk' R v = ∑ i, v i • c i := fun v => by
    simp only [c, ← map_zsmul, ← map_sum]
    congr 1
    ext i
    simp [Pi.single_apply]
  have hA : ∀ s, ∑ i, A i s • c i = 0 := fun s => (hc fun i => A i s).symm.trans
    ((QuotientAddGroup.eq_zero_iff _).2 (le_sup_left (a := A.mulVecLin.toAddMonoidHom.range)
      ⟨Pi.single s 1, by ext; simp⟩))
  have hB : ∀ s, ∑ i, B i s • c i = 0 := fun s => (hc fun i => B i s).symm.trans
    ((QuotientAddGroup.eq_zero_iff _).2 (le_sup_right (b := B.mulVecLin.toAddMonoidHom.range)
      ⟨Pi.single s 1, by ext; simp⟩))
  let κ (x : T.Edge) : (ι → ℤ) ⧸ R := if e.symm x = i₀ then 0 else c (e.symm x)
  have key : ∀ (X : Matrix ι ι ℤ) (j : Fin 3), (∀ i s,
      (i ≠ i₀ → X i s = (T.edgeCount (e i) (tet s) j : ℤ) - T.edgeCount (e i) (tet s) 1) ∧
        (i = i₀ → X i s = L.cornerCount (tet s) j - L.cornerCount (tet s) 1)) →
      (∀ s, ∑ i, X i s • c i = 0) → ∀ t,
        ∑ x, (T.edgeCount x t j : ℤ) • κ x + L.cornerCount t j • c i₀ =
          ∑ x, (T.edgeCount x t 1 : ℤ) • κ x + L.cornerCount t 1 • c i₀ := by
    intro X j hX h0 t
    obtain ⟨s, rfl⟩ := tet.surjective t
    have h1 : ∀ i ∈ univ.erase i₀, X i s • c i = (T.edgeCount (e i) (tet s) j : ℤ) • κ (e i) -
        (T.edgeCount (e i) (tet s) 1 : ℤ) • κ (e i) := fun i hi => by
      rw [(hX i s).1 (ne_of_mem_erase hi), sub_smul]
      simp [κ, ne_of_mem_erase hi]
    have h2 := h0 s
    rw [← add_sum_erase _ _ (mem_univ i₀), sum_congr rfl h1, (hX i₀ s).2 rfl, sub_smul,
      sum_sub_distrib, sum_erase _ (by simp [κ]), sum_erase _ (by simp [κ]),
      e.sum_comp fun x => (T.edgeCount x (tet s) j : ℤ) • κ x,
      e.sum_comp fun x => (T.edgeCount x (tet s) 1 : ℤ) • κ x] at h2
    linear_combination (norm := abel) h2
  obtain ⟨h0, d, hd⟩ := eq_zero_and_exists_eq_of_rows hT hL κ (c i₀) fun t j => by
    fin_cases j
    · exact key A 0 (fun i s => ⟨fun hi => (((hrow i).1 hi).1 s).1,
        fun hi => (((hrow i).2 hi).1 s).1⟩) hA t
    · rfl
    · exact key B 2 (fun i s => ⟨fun hi => (((hrow i).1 hi).1 s).2,
        fun hi => (((hrow i).2 hi).1 s).2⟩) hB t
  have hall : ∀ i, c i = 0 := fun i => by
    by_cases hi : i = i₀
    · rw [hi, h0]
    · simpa [κ, hi] using (hd (e i)).trans (hd (e i₀)).symm
  have hm := hc m
  simp only [hall, smul_zero, sum_const_zero] at hm
  obtain ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, h⟩ :=
    AddSubgroup.mem_sup.1 ((QuotientAddGroup.eq_zero_iff _).1 hm)
  exact ⟨k, l, h⟩

variable [DecidableEq T.Tet] {D : NeumannZagierDatum T.Tet}

/-- **Every solution of the gluing equations is the shape of a critical point.** -/
theorem mem_criticalShapes_iff_equation (hL : N.IsMeridianLoop T L)
    (hD : T.IsNeumannZagierDatum L D) (z : T.Tet → ℂ) :
    z ∈ D.criticalShapes ↔ (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
      ∀ i, (∏ t, z t ^ D.A i t * (1 - 1 / z t) ^ D.B i t) = (-1 : ℂ) ^ D.ν i := by
  refine ⟨fun h => ⟨(D.mem_criticalShapes_iff.1 h).1, D.equation_of_mem_criticalShapes h⟩,
    fun ⟨hz, he⟩ => D.mem_criticalShapes_iff.2 ⟨hz, ?_⟩⟩
  have hu : ∀ t, 1 - 1 / z t ≠ 0 := fun t h =>
    (hz t).2 ((div_eq_one_iff_eq (hz t).1).1 (sub_eq_zero.1 h).symm).symm
  -- any logarithms solve the equations up to periods
  have hn : ∀ i, ∃ n : ℤ, π * Complex.I * D.ν i =
      ∑ t, (D.A i t * Complex.log (z t) + D.B i t * Complex.log (1 - 1 / z t)) +
        n * (2 * π * Complex.I) := fun i => by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← he i, Complex.exp_sum]
    refine prod_congr rfl fun t _ => ?_
    rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_log (hz t).1,
      Complex.exp_log (hu t)]
  choose n hn using hn
  obtain ⟨k, l, hkl⟩ := exists_mulVec_add_mulVec_eq hD.1 hL hD.2.2.1 n
  refine ⟨fun t => Complex.log (z t) + k t * (2 * π * Complex.I),
    fun t => Complex.log (1 - 1 / z t) + l t * (2 * π * Complex.I), fun t => ?_, fun i => ?_⟩
  · simp only [Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    exact ⟨Complex.exp_log (hz t).1, Complex.exp_log (hu t)⟩
  · have hi : (n i : ℂ) = ∑ t, ((D.A i t : ℂ) * k t + D.B i t * l t) := by
      rw [← hkl]
      simp [Matrix.mulVec, dotProduct, sum_add_distrib]
    rw [hn i, hi, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring

/-- **The Galois conjugates of the shapes are critical.** -/
theorem galoisOrbit_subset_criticalShapes (hL : N.IsMeridianLoop T L)
    (hD : T.IsNeumannZagierDatum L D) : D.galoisOrbit ⊆ D.criticalShapes := by
  rintro z ⟨σ, hσ⟩
  obtain rfl : z = fun t => σ (D.z t) := funext hσ
  refine (mem_criticalShapes_iff_equation hL hD _).2 ⟨fun t => ⟨?_, ?_⟩, fun i => ?_⟩
  · exact (map_ne_zero σ).2 (D.z_ne t).1
  · exact fun h => (D.z_ne t).2 (σ.injective (h.trans (map_one σ).symm))
  · simpa using congrArg σ (D.equation i)

end FurtherTheory.CriticalSolutions

end
