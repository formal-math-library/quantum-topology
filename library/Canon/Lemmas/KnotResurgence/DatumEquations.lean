/-
The equations and the flattening of a Neumann–Zagier datum on its triangulation.
-/
import Canon.KnotResurgence.TriangulationDatum
import Canon.KnotResurgence.ThreeDIndex

/-!
# The equations of a Neumann–Zagier datum

The matrices of a Neumann–Zagier datum of an ideal triangulation along a peripheral curve turn the
gluing equations of the triangulation and the equation of the curve into equations in `z` and
`z'' = 1 - 1 / z` alone, and the equations of a combinatorial flattening into equations in `f` and
`f''`.  The row of the omitted edge is missing, but its equations follow from the other ones.  So an
enhanced Neumann–Zagier datum consists of the matrices of a one-cusped triangulation, a solution of
its gluing equations and a combinatorial flattening.

## Main results

* `TuraevViro.GluedTetrahedra.IsNeumannZagierDatum.equation_iff`: the equations of the datum are the
  gluing equations of all edges and the equation of the curve.
* `TuraevViro.GluedTetrahedra.exists_isNeumannZagierDatum_iff`: all data of one triangulation.
* `NeumannZagierDatum.exists_iff`: the enhanced data are the matrices of the one-cusped
  triangulations together with a solution of the gluing equations and a flattening.
-/

noncomputable section

open Finset UpperHalfSpace

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The product of the powers of the three edge parameters, with the second one eliminated. -/
theorem prod_edgeParameters_zpow {z : ℂ} (hz : z ≠ 0 ∧ z ≠ 1) (G : Fin 3 → ℤ) :
    ∏ j, edgeParameters z j ^ G j =
      (-1) ^ G 1 * (z ^ (G 0 - G 1) * (1 - 1 / z) ^ (G 2 - G 1)) := by
  have h0 := hz.1
  have h2 : 1 - 1 / z ≠ 0 := by
    rw [one_sub_div h0]
    exact div_ne_zero (sub_ne_zero.2 hz.2) h0
  have h3 : 1 / (1 - z) = -1 * (z * (1 - 1 / z))⁻¹ := by
    rw [one_sub_div h0, mul_div_cancel₀ _ h0, ← neg_sub z 1, one_div, inv_neg, neg_one_mul]
  simp only [edgeParameters, Fin.prod_univ_three, Matrix.cons_val, h3, mul_zpow, inv_zpow,
    zpow_sub₀ h0, zpow_sub₀ h2]
  field_simp

/-- The product over all edges of the triangulation of the products of the parameters around them
is one. -/
theorem prod_prod_edgeCount {z : T.Tet → ℂ} (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) :
    ∏ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1 := by
  rw [prod_comm]
  refine prod_eq_one fun t _ => ?_
  rw [prod_comm]
  simp only [prod_pow_eq_pow_sum, sum_edgeCount, prod_pow]
  have h := prod_edgeParameters_zpow (hz t) fun _ => 1
  simp only [zpow_one, sub_self, zpow_zero, mul_one] at h
  rw [h]
  norm_num

section Rows

variable {ι : Type*} [Fintype ι] {tet : ι ≃ T.Tet} {L : T.CuspLoop} {A B : Matrix ι ι ℤ}
  {ν : ι → ℤ}

/-- **The equations with the matrices of a triangulation are its gluing equations**: shapes other
than `0` and `1` satisfy them exactly when the parameters around every edge of the triangulation
have the product one and the holonomy of the curve is one. -/
theorem HasNeumannZagierRows.equation_iff (h : T.HasNeumannZagierRows tet L A B ν) {z : ι → ℂ}
    (hz : ∀ i, z i ≠ 0 ∧ z i ≠ 1) :
    (∀ i, (∏ j, z j ^ A i j * (1 - 1 / z j) ^ B i j) = (-1 : ℂ) ^ ν i) ↔
      (∀ e, ∏ t, ∏ j, edgeParameters (z (tet.symm t)) j ^ T.edgeCount e t j = 1) ∧
        L.holonomy (z ∘ tet.symm) = 1 := by
  obtain ⟨e, i₀, h⟩ := h
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  have key : ∀ (G : T.Tet → Fin 3 → ℤ) (i : ι) (c : ℤ), Even c →
      (∀ j, A i j = G (tet j) 0 - G (tet j) 1 ∧ B i j = G (tet j) 2 - G (tet j) 1) →
      ν i = c - ∑ t, G t 1 →
      ((∏ j, z j ^ A i j * (1 - 1 / z j) ^ B i j) = (-1 : ℂ) ^ ν i ↔
        ∏ t, ∏ j, edgeParameters (z (tet.symm t)) j ^ G t j = 1) := by
    intro G i c hc hG hν
    have hp : ∀ u : Finset ι, ∏ j ∈ u, (-1 : ℂ) ^ G (tet j) 1 = (-1) ^ ∑ j ∈ u, G (tet j) 1 :=
      fun u => by
        induction u using Finset.cons_induction with
        | empty => simp
        | cons t u ht ih => rw [prod_cons, sum_cons, ih, zpow_add₀ h1]
    rw [← Equiv.prod_comp tet]
    simp only [tet.symm_apply_apply, prod_edgeParameters_zpow (hz _), prod_mul_distrib, hp,
      (hG _).1, (hG _).2]
    rw [hν, ← Equiv.sum_comp tet, zpow_sub₀ h1, hc.neg_one_zpow, eq_div_iff (zpow_ne_zero _ h1),
      mul_comm]
  have hloop := key (fun t j => L.cornerCount t j) i₀ 0 Even.zero ((h i₀).2 rfl).1
    (by rw [((h i₀).2 rfl).2, zero_sub])
  have hedge : ∀ i ≠ i₀, _ := fun i hi =>
    key (fun t j => T.edgeCount (e i) t j) i 2 even_two ((h i).1 hi).1 ((h i).1 hi).2
  simp only [zpow_natCast] at hedge
  refine ⟨fun H => ⟨?_, hloop.1 (H i₀)⟩, fun ⟨H, H'⟩ i => ?_⟩
  · classical
    have hne : ∀ x ≠ e i₀, ∏ t, ∏ j, edgeParameters (z (tet.symm t)) j ^ T.edgeCount x t j = 1 := by
      intro x hx
      obtain ⟨i, rfl⟩ := e.surjective x
      exact (hedge i fun hi => hx (congrArg e hi)).1 (H i)
    have hall := prod_prod_edgeCount (T := T) fun t => hz (tet.symm t)
    rw [prod_eq_single (e i₀) (fun x _ hx => hne x hx) (by simp)] at hall
    exact fun x => (eq_or_ne x (e i₀)).elim (fun hx => hx ▸ hall) (hne x)
  · rcases eq_or_ne i i₀ with rfl | hi
    · exact hloop.2 H'
    · exact (hedge i hi).2 (H (e i))

/-- **The solutions of the Neumann–Zagier equation are the flattenings**: integer vectors with
`A f + B f'' = ν` are combinatorial flattenings `(f, 1 - f - f'', f'')` of the triangulation along
the curve. -/
theorem HasNeumannZagierRows.flattening_iff (h : T.HasNeumannZagierRows tet L A B ν)
    (hT : T.IsOrientedIdeal) (f f'' : ι → ℤ) :
    A.mulVec f + B.mulVec f'' = ν ↔ T.IsCombinatorialFlattening L fun t =>
      ![f (tet.symm t), 1 - f (tet.symm t) - f'' (tet.symm t), f'' (tet.symm t)] := by
  obtain ⟨e, i₀, h⟩ := h
  let F : T.Tet → Fin 3 → ℤ := fun t =>
    ![f (tet.symm t), 1 - f (tet.symm t) - f'' (tet.symm t), f'' (tet.symm t)]
  have hF : ∀ t, ∑ j, F t j = 1 := fun t => by
    simp only [F, Fin.sum_univ_three, Matrix.cons_val]
    ring
  have key : ∀ (G : T.Tet → Fin 3 → ℤ) (i : ι) (c : ℤ),
      (∀ j, A i j = G (tet j) 0 - G (tet j) 1 ∧ B i j = G (tet j) 2 - G (tet j) 1) →
      ν i = c - ∑ t, G t 1 →
      ((A.mulVec f + B.mulVec f'') i = ν i ↔ ∑ t, ∑ j, G t j * F t j = c) := by
    intro G i c hG hν
    have hs : ∑ t, ∑ j, G t j * F t j = (A.mulVec f + B.mulVec f'') i + ∑ t, G t 1 := by
      simp only [← Equiv.sum_comp tet, Pi.add_apply, Matrix.mulVec, dotProduct, (hG _).1, (hG _).2,
        ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [F, Fin.sum_univ_three, Matrix.cons_val, tet.symm_apply_apply]
      ring
    rw [hs, hν, eq_sub_iff_add_eq]
  have hloop := key (fun t j => L.cornerCount t j) i₀ 0 ((h i₀).2 rfl).1
    (by rw [((h i₀).2 rfl).2, zero_sub])
  have hedge : ∀ i ≠ i₀, _ := fun i hi =>
    key (fun t j => T.edgeCount (e i) t j) i 2 ((h i).1 hi).1 ((h i).1 hi).2
  refine funext_iff.trans ⟨fun H => ⟨hT, hF, ?_, hloop.1 (H i₀)⟩, fun H i => ?_⟩
  · classical
    have hne : ∀ x ≠ e i₀, ∑ t, ∑ j, (T.edgeCount x t j : ℤ) * F t j = 2 := by
      intro x hx
      obtain ⟨i, rfl⟩ := e.surjective x
      exact (hedge i fun hi => hx (congrArg e hi)).1 (H i)
    have hall : ∑ x, (∑ t, ∑ j, (T.edgeCount x t j : ℤ) * F t j - 2) = 0 := by
      rw [sum_sub_distrib, sum_comm]
      have ht : ∀ t, ∑ x, ∑ j, (T.edgeCount x t j : ℤ) * F t j = 2 := fun t => by
        rw [sum_comm]
        simp only [← sum_mul, ← Nat.cast_sum, sum_edgeCount, ← mul_sum, hF]
        norm_num
      simp only [ht, sum_const, card_univ, ← Fintype.card_congr e, ← Fintype.card_congr tet,
        sub_self]
    rw [sum_eq_single (e i₀) (fun x _ hx => by rw [hne x hx, sub_self]) (by simp)] at hall
    exact fun x => (eq_or_ne x (e i₀)).elim (fun hx => hx ▸ sub_eq_zero.1 hall) (hne x)
  · rcases eq_or_ne i i₀ with rfl | hi
    · exact hloop.2 H.2.2.2
    · exact (hedge i hi).2 (H.2.2.1 (e i))

end Rows

/-- **The equations of a Neumann–Zagier datum are the gluing equations.**  Shapes other than `0` and
`1` satisfy the equations with the matrices of the datum exactly when the parameters around every
edge of the triangulation have the product one and the holonomy of the curve is one. -/
theorem IsNeumannZagierDatum.equation_iff [DecidableEq T.Tet] {L : T.CuspLoop}
    {D : NeumannZagierDatum T.Tet} (h : T.IsNeumannZagierDatum L D) {z : T.Tet → ℂ}
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) :
    (∀ i, (∏ t, z t ^ D.A i t * (1 - 1 / z t) ^ D.B i t) = (-1 : ℂ) ^ D.ν i) ↔
      (∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) ∧ L.holonomy z = 1 :=
  h.2.2.1.equation_iff hz

/-- **The Neumann–Zagier data of a triangulation and a curve** are the tuples `(z, A, B, f)` of
shapes that solve the gluing equations of all edges and the equation of the curve, the matrices `A`
and `B` of these equations, and a combinatorial flattening. -/
theorem exists_isNeumannZagierDatum_iff {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}
    [DecidableEq T.Tet] {L : T.CuspLoop} {A B : Matrix T.Tet T.Tet ℤ} {ν f f'' : T.Tet → ℤ}
    {z : T.Tet → ℂ} :
    (∃ D, T.IsNeumannZagierDatum L D ∧ D.z = z ∧ D.A = A ∧ D.B = B ∧ D.ν = ν ∧ D.f = f ∧
        D.f'' = f'') ↔
      T.IsOneCusped ∧ L.IsPeripheralCurve ∧ (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
        (∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) ∧ L.holonomy z = 1 ∧
          T.HasNeumannZagierRows (Equiv.refl T.Tet) L A B ν ∧
            T.IsCombinatorialFlattening L fun t => ![f t, 1 - f t - f'' t, f'' t] := by
  constructor
  · rintro ⟨D, h, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h1 := (h.equation_iff D.z_ne).1 D.equation
    exact ⟨h.1, h.2.1, D.z_ne, h1.1, h1.2, h.2.2.1, h.2.2.2⟩
  · rintro ⟨hT, hL, hz, he, hl, h, hf⟩
    exact ⟨⟨A, B, ν, z, f, f'', ⟨M, _, T, Equiv.refl _, L, hT, hL, h⟩, hz,
      (h.equation_iff hz).2 ⟨he, hl⟩, (h.flattening_iff hT.1 f f'').2 hf⟩,
        ⟨hT, hL, h, hf⟩, rfl, rfl,
        rfl, rfl, rfl, rfl⟩

end TuraevViro.GluedTetrahedra

open TuraevViro in
/-- **The enhanced Neumann–Zagier data are those of the one-cusped triangulations**: `(z, A, B, f)`
is a datum exactly if `A`, `B` and `ν` are the matrices of a one-cusped oriented ideal triangulation
with a peripheral simple closed curve, the shapes `z`, none of them `0` or `1`, solve the gluing
equations of its edges and the equation of the curve, and `(f, 1 - f - f'', f'')` is a combinatorial
flattening along the curve. -/
theorem NeumannZagierDatum.exists_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℤ}
    {ν : ι → ℤ} {z : ι → ℂ} {f f'' : ι → ℤ} :
    (∃ D : NeumannZagierDatum ι, D.A = A ∧ D.B = B ∧ D.ν = ν ∧ D.z = z ∧ D.f = f ∧ D.f'' = f'') ↔
      ∃ (M : Type) (_ : TopologicalSpace M) (T : GluedTetrahedra M) (tet : ι ≃ T.Tet)
        (L : T.CuspLoop), T.IsOneCusped ∧ L.IsPeripheralCurve ∧ T.HasNeumannZagierRows tet L A B ν ∧
          (∀ i, z i ≠ 0 ∧ z i ≠ 1) ∧
          (∀ e, ∏ t, ∏ j, edgeParameters (z (tet.symm t)) j ^ T.edgeCount e t j = 1) ∧
          L.holonomy (z ∘ tet.symm) = 1 ∧
          T.IsCombinatorialFlattening L fun t =>
            ![f (tet.symm t), 1 - f (tet.symm t) - f'' (tet.symm t), f'' (tet.symm t)] := by
  constructor
  · rintro ⟨D, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨M, i, T, tet, L, hT, hL, h⟩ := D.attached
    obtain ⟨he, hl⟩ := (h.equation_iff D.z_ne).1 D.equation
    exact ⟨M, i, T, tet, L, hT, hL, h, D.z_ne, he, hl, (h.flattening_iff hT.1 _ _).1 D.flattening⟩
  · rintro ⟨M, i, T, tet, L, hT, hL, h, hz, he, hl, hf⟩
    exact ⟨⟨A, B, ν, z, f, f'', ⟨M, i, T, tet, L, hT, hL, h⟩, hz, (h.equation_iff hz).2 ⟨he, hl⟩,
      (h.flattening_iff hT.1 _ _).2 hf⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end
