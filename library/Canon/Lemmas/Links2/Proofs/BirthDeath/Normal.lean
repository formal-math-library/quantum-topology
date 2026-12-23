import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling
import Canon.Lemmas.Links2.Proofs.BirthDeath.Point

/-!
# Births in normal coordinates

`HandleCalculus.BirthModel.IsNormalBirth h T s` says that the family `h (t, p)` of functions of
`n + 1` coordinates has at the time `0` and the origin the derivatives of
`u³ / 3 + t u + ∑ sᵢ vᵢ²`. If no coefficient `sᵢ` is zero this is a birth–death point, and every
birth–death point of a smooth family has this form in some chart, after a change of the units of
time and of the values.

## Main results

* `Published2.Links.BirthDeath.isBirthDeathPoint_iff_exists_isNormalBirth`
* `Published2.Links.BirthDeath.isBirthDeathPoint_iff_of_isNormalBirth`
-/

open Set Filter Topology Canon.BirthJet Published2.BirthDeath HandleCalculus.BirthModel
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BirthDeath

variable {n : ℕ}

private theorem isBirthJet_iff {h : ℝ × Space n → ℝ} {T : Set (Space n)} {s : Fin n → ℝ}
    (hh : IsNormalBirth h T s) : IsBirthJet h (0, 0) ↔ ∀ i, s i ≠ 0 := by
  have hU : IsOpen ((univ : Set ℝ) ×ˢ T) := hh.isOpen_domain
  have hz : ((0 : ℝ), (0 : Space n)) ∈ (univ : Set ℝ) ×ˢ T := ⟨trivial, hh.zero_mem⟩
  have hd (v : Space n) (i : Fin (n + 1)) :
      spaceD (dir v h) (0, 0) (basisVector i) = diag s 0 i * v i := by
    rw [spaceD_dir_comm hU hh.smooth hz]
    have hv := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr v
    conv_lhs => rw [← hv]
    rw [map_sum, Finset.sum_eq_single i]
    · simp [hh.hessian, mul_comm]
    · intro j _ hj
      simp [hh.hessian, hj]
    · simp
  have hk (v : Space n) : spaceD (dir v h) (0, 0) = 0 ↔ ∀ i, diag s 0 i * v i = 0 := by
    refine ⟨fun h0 i => by rw [← hd, h0]; rfl, fun h0 => ?_⟩
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.ext fun i => ?_)
    simpa [hd] using h0 i
  have h0 : IsDegenerateJet h (0, 0) (basisVector 0) :=
    ⟨by simp, hh.critical, (hk _).2 fun i => Fin.cases (by simp) (fun i => by simp) i⟩
  constructor
  · intro hb i hi
    obtain ⟨a, ha⟩ := IsBirthJet.eq_smul hU hh.smooth hz hb h0 (v := basisVector i.succ)
      ⟨by simp, hh.critical, (hk _).2 fun j => Fin.cases (by simp) (fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp [hi]
        · simp [hj]) j⟩
    simpa using congrArg (fun v : Space n => v i.succ) ha
  · intro hs
    refine ⟨⟨_, h0⟩, ?_⟩
    rintro ⟨v, ⟨hv, -, h1⟩, h2⟩
    have h3 : v = v 0 • basisVector 0 := by
      ext i
      refine Fin.cases (by simp) (fun i => ?_) i
      simpa [hs i] using (hk v).1 h1 i.succ
    set a := v 0
    have ha : a ≠ 0 := fun ha => hv (by rw [h3, ha, zero_smul])
    rw [h3] at h2
    refine h2.elim (fun h2 => ?_) fun h2 => ?_
    · rw [dir_dir_dir_smul hU hh.smooth hz, hh.third] at h2
      simp [ha] at h2
    · have h4 : dir (a • basisVector 0) h = a • dir (basisVector 0) h := by
        funext q
        simp [dir]
      have h5 := hh.time
      rw [timeD] at h2 h5
      rw [h4, fderiv_const_smul_field] at h2
      simp [h5, ha] at h2

/-- **A family in normal coordinates has a birth–death point at the origin exactly when no
coefficient is zero.** -/
theorem isBirthDeathPoint_iff_of_isNormalBirth {h : ℝ × Space n → ℝ} {T : Set (Space n)}
    {s : Fin n → ℝ} (hh : IsNormalBirth h T s) :
    IsBirthDeathPoint (𝓡 (n + 1)) (fun t p => h (t, p)) 0 0 ↔ ∀ i, s i ≠ 0 :=
  isBirthDeathPoint_iff_isBirthJet.trans <| (and_iff_right <| hh.smooth.contDiffAt <|
    hh.isOpen_domain.mem_nhds ⟨trivial, hh.zero_mem⟩).trans (isBirthJet_iff hh)

/-- A change of the units of time and of the values does not make birth–death points. -/
private theorem isBirthDeathPoint_of_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : ℝ → E → ℝ} {c κ t : ℝ} {y : E} (hc : c ≠ 0)
    (hG : ContDiffAt ℝ ∞ (fun q : ℝ × E => G q.1 q.2) (t, y))
    (h : IsBirthDeathPoint 𝓘(ℝ, E) (fun s x => c * G (t + κ * s) x) 0 y) :
    IsBirthDeathPoint 𝓘(ℝ, E) G t y := by
  rw [isBirthDeathPoint_iff_fderiv] at h ⊢
  obtain ⟨-, h0, v, hv, h1, h2, h3⟩ := h
  have e (s : ℝ) : fderiv ℝ (fun x => c * G s x) = c • fderiv ℝ (G s) :=
    fderiv_const_smul_field c
  simp only [e, mul_zero, add_zero] at h0 h1 h2 h3
  refine ⟨hG, (smul_eq_zero.1 h0).resolve_left hc, v, hv, ?_, fun h4 => h2 ?_, fun h4 => h3 ?_⟩
  · rw [← h1, show fderiv ℝ (c • fderiv ℝ (G t)) = c • fderiv ℝ (fderiv ℝ (G t)) from
      fderiv_const_smul_field (f := fderiv ℝ (G t)) c]
    ext u
    simp [hc]
  · rw [iteratedDeriv_const_mul_field, h4, mul_zero]
  · have h5 := deriv_comp_mul_left κ (fun s => c * fderiv ℝ (G (t + s)) y v) 0
    have h6 := deriv_comp_const_add (fun s => c * fderiv ℝ (G s) y v) t 0
    exact h5.trans
      (by rw [mul_zero, h6, add_zero, deriv_const_mul_field, h4, mul_zero, smul_zero])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]

/-- **The birth–death points of a smooth family are the points at which it is normal with non-zero
coefficients** in some chart, after a change of the units of time and of the values. -/
theorem isBirthDeathPoint_iff_exists_isNormalBirth {F : ℝ → M → ℝ} {t : ℝ} {x : M}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) :
    IsBirthDeathPoint (𝓡 (n + 1)) F t x ↔
      ∃ φ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M, x ∈ φ.source ∧ φ x = 0 ∧
        ∃ c κ : ℝ, c ≠ 0 ∧ κ ≠ 0 ∧ ∃ s : Fin n → ℝ, (∀ i, s i ≠ 0) ∧
          IsNormalBirth (fun q => c * F (t + κ * q.1) (φ.symm q.2)) φ.target s := by
  constructor
  · intro h
    obtain ⟨s, c, κ, φ, hs, hc, hκ, hφ, hx, h0, hn⟩ := HandleCalculus.exists_isNormalBirth hF
      (isBirthDeathPoint_iff_isBirthPoint.1 h).2
    exact ⟨φ, hφ, hx, h0, c, κ, hc.ne', hκ, s, fun i hi => by simpa [hi] using hs i, hn⟩
  · rintro ⟨φ, hφ, hx, h0, c, κ, hc, -, s, hs, hn⟩
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Space n => F q.1 (φ.symm q.2)) (t, 0) :=
      (Canon.contDiffOn_familyInChart hF hφ).contDiffAt
        ((isOpen_univ.prod φ.open_target).mem_nhds ⟨trivial, h0 ▸ φ.map_source hx⟩)
    have h2 := isBirthDeathPoint_of_scale (G := fun s y => F s (φ.symm y)) (κ := κ) hc h1
      ((isBirthDeathPoint_iff_of_isNormalBirth hn).2 hs)
    refine isBirthDeathPoint_iff_isBirthPoint.2 ⟨hF _, φ, hφ, hx, ?_⟩
    rw [h0]
    exact (isBirthDeathPoint_iff_isBirthJet.1 h2).2

end Published2.Links.BirthDeath
