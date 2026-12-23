/-
Coordinates of the cusps of a faithful representation of a group with peripheral copies of `ℤ²`.
-/
import Canon.Lemmas.Hyperbolic.Endgame.Cusps

/-!
# The cusps of a faithful representation

Let a group have finitely many subgroups isomorphic to `ℤ²`, none conjugate into another or
properly into itself, and every subgroup isomorphic to `ℤ²` conjugate into one of them.  Under a
faithful representation with free and properly discontinuous image each is the group of all
translations at its fixed point, and in suitable coordinates the horoballs above height one at
these points meet only trivially.

## Main results

* `Hyperbolic.exists_cuspSystem`: the coordinates.
-/

noncomputable section

open Matrix Complex
open scoped MatrixGroups

namespace Hyperbolic

open UpperHalfSpace

/-- An upper triangular matrix conjugates translations to translations. -/
theorem moebius_mul_translation_of_lowerLeft_eq_zero {h : SL(2, ℂ)} (h0 : h 1 0 = 0) (v : ℂ) :
    moebius h * translation v = translation (h 0 0 ^ 2 * v) * moebius h := by
  refine IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ ?_
  · show (h • translation v p).z = (translation _ (h • p)).z
    rw [smul_z_of_lower_left_eq_zero h h0, translation_apply_z, translation_apply_z,
      smul_z_of_lower_left_eq_zero h h0]
    ring
  · show (h • translation v p).t = (translation _ (h • p)).t
    rw [smul_t_of_lower_left_eq_zero h h0, translation_apply_t, translation_apply_t,
      smul_t_of_lower_left_eq_zero h h0]

/-- A translation seen in a dilated coordinate. -/
theorem moebius_mul_dilationMatrix_translation (P : SL(2, ℂ)) {T : ℝ} (hT : 0 < T) (v : ℂ) :
    moebius (P * dilationMatrix T hT) * translation (v / T) *
      (moebius (P * dilationMatrix T hT))⁻¹ = moebius P * translation v * (moebius P)⁻¹ := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have h := moebius_mul_translation_of_lowerLeft_eq_zero (dilationMatrix_lower_left T hT) (v / T)
  rw [dilationMatrix_upper_left_sq, mul_div_cancel₀ v hT'] at h
  rw [map_mul]
  calc moebius P * moebius (dilationMatrix T hT) * translation (v / T) *
        (moebius P * moebius (dilationMatrix T hT))⁻¹
      = moebius P * (moebius (dilationMatrix T hT) * translation (v / T)) *
          (moebius (dilationMatrix T hT))⁻¹ * (moebius P)⁻¹ := by group
    _ = _ := by rw [h]; group

/-- **The cusps of a faithful representation.** -/
theorem exists_cuspSystem {G : Type*} [Group G] (ρ : G →* UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hρ : Function.Injective ρ) (hρo : ρ.range ≤ orientationPreserving)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ ρ.range ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite)
    (hfree : ∀ g ∈ ρ.range, ∀ p : UpperHalfSpace, g p = p → g = 1)
    {n : ℕ} (α : Fin n → (Multiplicative (ℤ × ℤ) →* G)) (hα : ∀ i, Function.Injective (α i))
    (hsep : ∀ g i j, (α i).range.map (MulAut.conj g).toMonoidHom ≤ (α j).range →
      i = j ∧ (α j).range ≤ (α i).range.map (MulAut.conj g).toMonoidHom)
    (hperiph : ∀ H : Subgroup G, Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ j g, H.map (MulAut.conj g).toMonoidHom ≤ (α j).range) :
    ∃ (P : Fin n → SL(2, ℂ)) (u w : Fin n → ℂ), (∀ i, LinearIndependent ℝ ![u i, w i]) ∧
      (∀ i (m : ℤ × ℤ) p, ρ (α i (Multiplicative.ofAdd m)) (P i • p) =
        P i • translation (m.1 * u i + m.2 * w i) p) ∧
      ∀ i j g p q, 1 < p.t → 1 < q.t → ρ g (P i • p) = P j • q →
        i = j ∧ g ∈ (α i).range := by
  set Γ := ρ.range
  have hmem : ∀ g, ρ g ∈ Γ := fun g => ⟨g, rfl⟩
  let e : Fin n → Fin 2 → G := fun i => ![α i (Multiplicative.ofAdd (1, 0)),
    α i (Multiplicative.ofAdd (0, 1))]
  have he : ∀ i (x : ℤ × ℤ), α i (Multiplicative.ofAdd x) = e i 0 ^ x.1 * e i 1 ^ x.2 := fun i x => by
    simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_zpow, ← map_mul,
      ← ofAdd_zsmul, ← ofAdd_add]
    congr 2
    ext <;> simp
  have hcom : ∀ i, ρ (e i 0) * ρ (e i 1) = ρ (e i 1) * ρ (e i 0) := fun i => by
    simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_mul, mul_comm]
  have hind : ∀ i (a b : ℤ), ρ (e i 0) ^ a * ρ (e i 1) ^ b = 1 → a = 0 ∧ b = 0 := fun i a b h => by
    rw [← map_zpow, ← map_zpow, ← map_mul, ← he i (a, b), map_eq_one_iff ρ hρ,
      map_eq_one_iff _ (hα i), ofAdd_eq_one, Prod.mk_eq_zero] at h
    exact h
  choose P₀ u₀ w₀ hli hu hw using fun i =>
    exists_cuspCoordinate hpd hfree (hmem (e i 0)) (hmem (e i 1)) hρo (hcom i) (hind i)
  -- one height above all lengths, brought to one
  set T : ℝ := 1 + ∑ i, ‖u₀ i‖ with hTdef
  have hT : 0 < T := by positivity
  have huT : ∀ i, ‖u₀ i‖ ≤ T := fun i => by
    have := Finset.single_le_sum (f := fun i => ‖u₀ i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  let P : Fin n → SL(2, ℂ) := fun i => P₀ i * dilationMatrix T hT
  let u : Fin n → ℂ := fun i => u₀ i / T
  let w : Fin n → ℂ := fun i => w₀ i / T
  have hu' : ∀ i, ρ (e i 0) = moebius (P i) * translation (u i) * (moebius (P i))⁻¹ := fun i =>
    (hu i).trans (moebius_mul_dilationMatrix_translation _ hT _).symm
  have hw' : ∀ i, ρ (e i 1) = moebius (P i) * translation (w i) * (moebius (P i))⁻¹ := fun i =>
    (hw i).trans (moebius_mul_dilationMatrix_translation _ hT _).symm
  have htr : ∀ i (m : ℤ × ℤ), ρ (α i (Multiplicative.ofAdd m)) =
      moebius (P i) * translation (m.1 * u i + m.2 * w i) * (moebius (P i))⁻¹ := fun i m => by
    rw [he, map_mul, map_zpow, map_zpow, hu', hw', conj_zpow, conj_zpow, translation_zpow,
      translation_zpow, translation_add]
    group
  have hli' : ∀ i, LinearIndependent ℝ ![u i, w i] := fun i => linearIndependent_pair_div (hli i) hT.ne'
  have hu0 : ∀ i, u i ≠ 0 := fun i => (hli' i).ne_zero 0
  -- the translations at a point are its group
  have hall : ∀ i g v, ρ g = moebius (P i) * translation v * (moebius (P i))⁻¹ →
      g ∈ (α i).range := by
    intro i g v hg
    obtain ⟨H, hHΓ, ⟨eH⟩, hH⟩ := exists_cuspLattice hpd (hli' i) ((hu' i).symm ▸ hmem _)
      ((hw' i).symm ▸ hmem _)
    let H' := H.comap ρ
    have hH' : H'.map ρ = H := Subgroup.map_comap_eq_self hHΓ
    obtain ⟨j, c, hc⟩ := hperiph H'
      ⟨((Subgroup.equivMapOfInjective H' ρ hρ).trans (MulEquiv.subgroupCongr hH')).trans eH⟩
    have hαH : (α i).range ≤ H' := by
      rintro _ ⟨m, rfl⟩
      show ρ _ ∈ H
      rw [show m = Multiplicative.ofAdd m.toAdd from rfl, htr]
      exact hH _ (htr i _ ▸ hmem _)
    obtain ⟨rfl, hle⟩ := hsep c i j ((Subgroup.map_mono hαH).trans hc)
    exact (Subgroup.map_le_map_iff_of_injective (MulAut.conj c).injective).1 (hc.trans hle)
      (show ρ g ∈ H from hg ▸ hH v (hg ▸ hmem g))
  refine ⟨P, u, w, hli', fun i m p => ?_, fun i j g p q hp hq hgpq => ?_⟩
  · rw [htr]
    exact conj_translation_smul (P i) _ p
  obtain ⟨A, hA⟩ := hρo (hmem g)
  set h := (P j)⁻¹ * A * P i with hh
  have h0 : h 1 0 = 0 := lowerLeft_eq_zero_of_horoballs_meet hpd (T := 1) (hu0 j) (hu0 i)
    ((hu' j).symm ▸ hmem _) ((hu' i).symm ▸ hmem _) (hA.symm ▸ hmem g)
    (by show ‖u₀ j / T‖ ≤ 1; rw [norm_div, Complex.norm_of_nonneg hT.le, div_le_one hT]; exact huT j)
    (by show ‖u₀ i / T‖ ≤ 1; rw [norm_div, Complex.norm_of_nonneg hT.le, div_le_one hT]; exact huT i)
    hp hq (by rw [← hgpq, ← hA]; rfl)
  have hgP : ρ g = moebius (P j) * moebius h * (moebius (P i))⁻¹ := by
    simp only [← hA, hh, map_mul, map_inv]
    group
  have hle : (α i).range.map (MulAut.conj g).toMonoidHom ≤ (α j).range := by
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    set v : ℂ := (m.toAdd.1 : ℂ) * u i + m.toAdd.2 * w i
    refine hall j _ (h 0 0 ^ 2 * v) ?_
    show ρ (g * α i m * g⁻¹) = _
    rw [map_mul, map_mul, map_inv, show m = Multiplicative.ofAdd m.toAdd from rfl, htr, hgP]
    calc moebius (P j) * moebius h * (moebius (P i))⁻¹ *
          (moebius (P i) * translation v * (moebius (P i))⁻¹) *
          (moebius (P j) * moebius h * (moebius (P i))⁻¹)⁻¹
        = moebius (P j) * (moebius h * translation v) * (moebius h)⁻¹ * (moebius (P j))⁻¹ := by
          group
      _ = _ := by rw [moebius_mul_translation_of_lowerLeft_eq_zero h0]; group
  obtain ⟨rfl, -⟩ := hsep g i j hle
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := exists_eq_translation_of_lowerLeft_eq_zero hpd hfree (hu0 i)
    ((hu' i).symm ▸ hmem _) h0 (hgP ▸ hmem g)
  exact hall i g v (by rw [hgP, hv])

end Hyperbolic

end
