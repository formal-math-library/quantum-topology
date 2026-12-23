/-
A pair of pants times the circle with two exceptional fibres of order two.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.EndLists

/-!
# Crosscaps

A pair of pants times the circle with two exceptional fibres of order two may also be a circle
bundle over the Möbius strip, with another fibre.  This happens if its fibre alternates and if it is
glued to a piece whose fibre does not alternate.  So it is a crosscap of that piece.

## Main results

* `GraphManifold.exists_crosscap`: the element of the group that generates this place.
-/

open Function Set FurtherProofs.GraphManifold.LeafOrder

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

/-- Two square roots `x` and `y` of odd powers of a central element `h`, as in the group of the
Klein bottle: both invert the element `(x * y)⁻¹ * h ^ e`, which is no power of `h`. -/
theorem conj_eq_inv {G : Type*} [Group G] {h x y : G} (hx : Commute x h) (hy : Commute y h)
    {a b e : ℤ} (hxa : x ^ 2 = h ^ a) (hyb : y ^ 2 = h ^ b) (he : a + b = 2 * e) :
    x * ((x * y)⁻¹ * h ^ e) * x⁻¹ = ((x * y)⁻¹ * h ^ e)⁻¹ := by
  have h1 : x⁻¹ * x⁻¹ = h ^ (-a) := by rw [← mul_inv_rev, ← pow_two, hxa, zpow_neg]
  have h2 : y * y = h ^ b := by rw [← pow_two, hyb]
  have h3 : x * ((x * y)⁻¹ * h ^ e) * x⁻¹ = x * y⁻¹ * h ^ (e - a) := by
    calc x * ((x * y)⁻¹ * h ^ e) * x⁻¹ = x * y⁻¹ * (x⁻¹ * (h ^ e * x⁻¹)) := by group
      _ = x * y⁻¹ * (x⁻¹ * x⁻¹ * h ^ e) := by
        rw [((hx.inv_left.zpow_right e).eq).symm, mul_assoc x⁻¹]
      _ = _ := by rw [h1, ← zpow_add]; congr 2; ring
  have h4 : ((x * y)⁻¹ * h ^ e)⁻¹ = x * y⁻¹ * h ^ (b - e) := by
    calc ((x * y)⁻¹ * h ^ e)⁻¹ = h ^ (-e) * (x * y) := by group
      _ = x * y * h ^ (-e) := ((hx.mul_left hy).zpow_right _).eq.symm
      _ = x * y⁻¹ * (y * y) * h ^ (-e) := by group
      _ = _ := by rw [h2, mul_assoc, ← zpow_add]; rfl
  rw [h3, h4]
  congr 2
  omega

variable {L : Type u} [PartialOrder L] [IsLeafOrder L] {T : Type u} [Group T] {ρ : T →* (L ≃o L)}

/-- **A crosscap.**  The fibre of a pair of pants times the circle alternates, and two tori are
filled so that it winds twice around the core.  If the curve `C.symm.hom (.ofAdd ![0, 1])` on the
remaining torus does not alternate, it is the fibre of a circle bundle over the Möbius strip. -/
theorem exists_crosscap {p : PantsGroup →* T} {C : Gluing} (hh : Alternates (ρ (p (1, .ofAdd 1))))
    (hm : ∀ i ≠ 0, ∃ A : Gluing, |A.1 0 0| = 2 ∧ p (peripheral i A.meridian) = 1)
    (hz : ¬ Alternates (ρ (p (peripheral 0 (C.symm.hom (.ofAdd ![0, 1])))))) :
    ∃ (n : T) (b : ℤ), n * p (peripheral 0 (C.symm.hom (.ofAdd ![0, 1]))) * n⁻¹ =
        (p (peripheral 0 (C.symm.hom (.ofAdd ![0, 1]))))⁻¹ ∧
      p (peripheral 0 (C.symm.hom (.ofAdd ![1, 0]))) =
        n ^ 2 * p (peripheral 0 (C.symm.hom (.ofAdd ![0, 1]))) ^ b ∧
      p.range ≤ Subgroup.closure {p (peripheral 0 (C.symm.hom (.ofAdd ![0, 1]))), n} := by
  obtain ⟨j, -⟩ := not_forall.1 hz
  have hone : ¬ Alternates (1 : L ≃o L) := fun h => h j (.inl le_rfl)
  obtain ⟨φ, h2, h3, -⟩ := exists_hom_of_alternates (ρ.comp p) (h := (1, .ofAdd 1))
    (fun g => Prod.ext (by simp) (mul_comm _ _)) hh j
  set H := (φ (1, .ofAdd 1)).toAdd with hH
  set E : Fin 3 → ℤ := fun i => (φ (boundaryWord i, 1)).toAdd with hE
  have hφ (i) (v : Lattice) (hv : ¬ Alternates (ρ (p (peripheral i v)))) :
      v.toAdd 0 * E i + v.toAdd 1 * H = 0 := by
    have h4 : φ.comp (peripheral i) v = 1 := not_not.1 fun h4 => hv (h3 _ h4)
    rw [map_eq_zpow_mul_zpow, comp_peripheral_fibre] at h4
    have h5 := congrArg Multiplicative.toAdd h4
    simpa [peripheral, toAdd_zpow] using h5
  have key (i : Fin 3) (hi : i ≠ 0) : ∃ a : ℤ, Odd a ∧
      p (boundaryWord i, 1) ^ 2 = p (1, .ofAdd 1) ^ a ∧ 2 * E i = a * H := by
    obtain ⟨A, h5, h6⟩ := hm i hi
    have h8 := A.det_eq
    have h7 := hφ i _ (by rw [h6, map_one]; exact hone)
    rw [← MonoidHom.comp_apply, map_eq_zpow_mul_zpow, comp_peripheral_fibre] at h6
    simp only [Gluing.toAdd_meridian, Matrix.cons_val_zero, Matrix.cons_val_one] at h6 h7
    have h9 : p.comp (peripheral i) (.ofAdd ![1, 0]) = p (boundaryWord i, 1) := by simp [peripheral]
    rw [h9] at h6
    generalize A.1 = M at *
    have h10 : Odd (M 1 0) := by
      by_contra h10
      obtain ⟨m, hm⟩ := Int.not_odd_iff_even.1 h10
      have h11 : (2 : ℤ) ∣ 1 := by
        rcases (abs_eq two_pos.le).1 h5 with h12 | h12
        · exact ⟨M 0 1 * m - M 1 1, by rw [h12, hm] at h8; linarith⟩
        · exact ⟨M 0 1 * m + M 1 1, by rw [h12, hm] at h8; linarith⟩
      norm_num at h11
    rcases (abs_eq two_pos.le).1 h5 with h11 | h11
    · refine ⟨-M 1 0, h10.neg, ?_, by rw [h11] at h7; linarith⟩
      rw [zpow_neg, eq_inv_iff_mul_eq_one, ← h6, h11, zpow_ofNat]
    · refine ⟨M 1 0, h10, ?_, by rw [h11] at h7; linarith⟩
      rw [← inv_mul_eq_one, ← h6, h11, zpow_neg, zpow_ofNat]
  obtain ⟨a, ha, hxa, hEa⟩ := key 1 (by decide)
  obtain ⟨b, hb, hyb, hEb⟩ := key 2 (by decide)
  obtain ⟨e, he⟩ : ∃ e, a + b = 2 * e := (ha.add_odd hb).two_dvd
  have hsymm := C.toAdd_symm_hom
  have h4 := hφ 0 (C.symm.hom (.ofAdd ![0, 1])) hz
  have h5 : E 0 + E 1 + E 2 = 0 := by
    rw [hE, ← toAdd_mul, ← toAdd_mul, ← map_mul, ← map_mul]
    simp [boundaryWord, Prod.mk_one_one]
  have h6 := C.det_eq
  have hH0 : H ≠ 0 := fun h7 => h2 (Multiplicative.toAdd.injective h7)
  have h7 : C.1 0 0 = -C.1 0 1 * e := by
    have h8 : C.1 0 1 * E 0 = C.1 0 0 * H := by
      rw [hsymm] at h4
      simp at h4
      linarith
    refine mul_right_cancel₀ (mul_ne_zero two_ne_zero hH0) ?_
    linear_combination -2 * h8 + 2 * C.1 0 1 * h5 - C.1 0 1 * hEa - C.1 0 1 * hEb -
      C.1 0 1 * H * he
  have h8 : C.1 0 1 * (C.1 1 1 * e + C.1 1 0) = 1 := by
    rw [h7] at h6
    linarith
  set x := p (boundaryWord 1, 1) with hx
  set y := p (boundaryWord 2, 1) with hy
  set z := p (1, .ofAdd 1) with hz
  have hcz (w) : Commute (p (w, 1)) z :=
    (show Commute (w, (1 : Multiplicative ℤ)) (1, .ofAdd 1) from Prod.ext (by simp) (by simp)).map p
  have hψ (v) : p (peripheral 0 v) = ((x * y)⁻¹) ^ v.toAdd 0 * z ^ v.toAdd 1 := by
    rw [← MonoidHom.comp_apply, map_eq_zpow_mul_zpow, comp_peripheral_fibre]
    congr 2
    rw [hx, hy, ← map_mul, ← map_inv]
    simp [peripheral, boundaryWord]
  set f := (x * y)⁻¹ * z ^ e with hf
  have hxyz : Commute (x * y)⁻¹ z := ((hcz _).mul_left (hcz _)).inv_left
  have hfz : Commute f z := hxyz.mul_left ((Commute.refl z).zpow_left e)
  have hfm (m k : ℤ) : ((x * y)⁻¹) ^ m * z ^ k = f ^ m * z ^ (k - e * m) := by
    rw [hf, (hxyz.zpow_right e).mul_zpow, mul_assoc, ← zpow_mul, ← zpow_add]
    congr 2
    ring
  have hψ0 : p (peripheral 0 (C.symm.hom (.ofAdd ![0, 1]))) = f ^ C.1 0 1 := by
    rw [hψ, hfm, hsymm]
    simp [h7, mul_comm e]
  have h9 : C.1 0 1 * C.1 0 1 = 1 := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h8) with h9 | h9 <;> simp [h9]
  have h10 : C.1 1 1 * e + C.1 1 0 = C.1 0 1 := by
    linear_combination (-(C.1 1 1 * e + C.1 1 0)) * h9 + C.1 0 1 * h8
  have hψ1 : p (peripheral 0 (C.symm.hom (.ofAdd ![1, 0]))) = f ^ (-C.1 1 1) * z ^ C.1 0 1 := by
    rw [hψ, hfm, hsymm]
    congr 2
    · simp
    · rw [← h10]
      simp
      ring
  obtain ⟨i, hi⟩ : ∃ i, C.1 0 1 = a + 2 * i := by
    have h11 : Odd (C.1 0 1) := Int.odd_mul.1 (h9 ▸ odd_one) |>.1
    obtain ⟨i, hi⟩ := (h11.sub_odd ha).two_dvd
    exact ⟨i, by linarith⟩
  have hxz : Commute x (z ^ i) := (hcz _).zpow_right i
  have hn : (x * z ^ i) ^ 2 = z ^ C.1 0 1 := by
    rw [hxz.mul_pow, hxa, ← zpow_natCast, ← zpow_mul, ← zpow_add, hi]
    congr 1
    push_cast
    ring
  refine ⟨x * z ^ i, -C.1 1 1 * C.1 0 1, ?_, ?_, ?_⟩
  · have h11 : x * z ^ i * f * (x * z ^ i)⁻¹ = f⁻¹ := by
      rw [mul_inv_rev, mul_assoc x, ← (hfz.zpow_right i).eq, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel_right]
      exact conj_eq_inv (hcz _) (hcz _) hxa hyb he
    rw [hψ0, ← conj_zpow, h11, inv_zpow]
  · rw [hψ0, hψ1, hn, ← zpow_mul,
      show C.1 0 1 * (-C.1 1 1 * C.1 0 1) = -C.1 1 1 by linear_combination (-C.1 1 1) * h9,
      (hfz.zpow_zpow _ _).eq]
  · set K := Subgroup.closure {p (peripheral 0 (C.symm.hom (.ofAdd ![0, 1]))), x * z ^ i} with hK
    have h11 {g : T} (hg : g ^ C.1 0 1 ∈ K) : g ∈ K := by
      have h12 := zpow_mem hg (C.1 0 1)
      rwa [← zpow_mul, h9, zpow_one] at h12
    have hfK : f ∈ K := h11 (hψ0 ▸ Subgroup.subset_closure (.inl rfl))
    have hnK : x * z ^ i ∈ K := Subgroup.subset_closure (.inr rfl)
    have hzK : z ∈ K := h11 (hn ▸ pow_mem hnK 2)
    have hxK : x ∈ K := by simpa using mul_mem hnK (inv_mem (zpow_mem hzK i))
    have hyK : y ∈ K := by
      have h12 := mul_mem (inv_mem hxK) (inv_mem (mul_mem hfK (inv_mem (zpow_mem hzK e))))
      simpa [hf, mul_assoc] using h12
    rw [MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap, top_le_iff]
    exact eq_top_of_mem hzK fun
      | 1, _ => ⟨0, by simpa [peripheral] using hxK⟩
      | 2, _ => ⟨0, by simpa [peripheral] using hyK⟩

end FurtherProofs.GraphManifold
