import Canon.KashiwaraVergne.Solution
import Canon.Lemmas.KashiwaraVergne.Bch
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration
import Canon.Lemmas.KashiwaraVergne.TupleDegree

/-!
# The tuple of the pentagon solution

For a tangential automorphism `F = exp u` in two variables, the pentagon solution
`Φ_F = (F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}` (`KV.pentagonSolution`) is the tangential
automorphism of a tuple `KV.pentTuple u` in three variables, a Campbell–Hausdorff product of the
images of `u` under the coface maps.

## Main results

* `KV.tanExp_pentTuple`, `KV.tanExp_ins_pentTuple`: the pentagon solution and its images under
  the maps `KV.ins` as exponentials.
* `KV.dTwo_rTuple`: `d r = 0` for `r = (y, 0)`.
* `KV.raisesDegreeBy_pentagonSolution_sub`: the first-order variation of the pentagon solution,
  `Φ_{exp(u + w)} = Φ_{exp u} + d w` up to terms of higher degree.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-- Perturbation of a composite. Let `A - 1` and `B - 1` raise degrees by one, let `a` and `b`
raise degrees by `d ≥ 1`, and let `A' - A - a` and `B' - B - b` raise degrees by `d + 1`. Then
the same holds for the composites: `A B - 1` raises degrees by one, `a + b` by `d`, and
`A' B' - A B - (a + b)` by `d + 1`. -/
theorem Ass.RaisesDegreeBy.mul_sub_mul {X : Type*} {A A' a B B' b : Module.End K (Ass K X)}
    {d : ℕ} (hd : 1 ≤ d) (hA : RaisesDegreeBy 1 (A - 1)) (ha : RaisesDegreeBy d a)
    (hA' : RaisesDegreeBy (d + 1) (A' - A - a)) (hB : RaisesDegreeBy 1 (B - 1))
    (hb : RaisesDegreeBy d b) (hB' : RaisesDegreeBy (d + 1) (B' - B - b)) :
    RaisesDegreeBy 1 (A * B - 1) ∧ RaisesDegreeBy d (a + b) ∧
      RaisesDegreeBy (d + 1) (A' * B' - A * B - (a + b)) := by
  have hA0 : RaisesDegreeBy 0 A := by
    have h := (hA.mono (Nat.zero_le 1)).add raisesDegreeBy_one
    have e : A - 1 + 1 = A := LinearMap.ext fun f => by simp
    rwa [e] at h
  have hB0 : RaisesDegreeBy 0 B := by
    have h := (hB.mono (Nat.zero_le 1)).add raisesDegreeBy_one
    have e : B - 1 + 1 = B := LinearMap.ext fun f => by simp
    rwa [e] at h
  have hB'0 : RaisesDegreeBy 0 B' := by
    have h := ((hB'.mono (Nat.zero_le (d + 1))).add (hb.mono (Nat.zero_le d))).add hB0
    have e : B' - B - b + b + B = B' := LinearMap.ext fun f => by simp
    rwa [e] at h
  refine ⟨?_, ha.add hb, ?_⟩
  · have e : A * B - 1 = (A - 1) * B + (B - 1) := LinearMap.ext fun f => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.one_apply]
      abel
    rw [e]
    exact (hA.mul hB0 :).add hB
  · have e : A' * B' - A * B - (a + b) = (A - 1) * b + A * (B' - B - b) + a * (B - 1) + a * b +
        a * (B' - B - b) + (A' - A - a) * B' := LinearMap.ext fun f => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.one_apply, map_sub]
      abel
    rw [e]
    have h1 : RaisesDegreeBy (d + 1) ((A - 1) * b) := (hA.mul hb).mono (by omega)
    have h2 : RaisesDegreeBy (d + 1) (A * (B' - B - b)) := (hA0.mul hB').mono (by omega)
    have h3 : RaisesDegreeBy (d + 1) (a * (B - 1)) := (ha.mul hB :)
    have h4 : RaisesDegreeBy (d + 1) (a * b) := (ha.mul hb).mono (by omega)
    have h5 : RaisesDegreeBy (d + 1) (a * (B' - B - b)) := (ha.mul hB').mono (by omega)
    have h6 : RaisesDegreeBy (d + 1) ((A' - A - a) * B') := (hA'.mul hB'0 :)
    exact ((((h1.add h2).add h3).add h4).add h5).add h6

/-- The tuple `r = (y, 0)` is a tangential derivation. -/
theorem rTuple_mem_tder : rTuple K ∈ tder K 2 := by
  rw [mem_tder_iff]
  intro k
  fin_cases k
  · exact ⟨gen_mem_lie 1, by simp [rTuple, coeff_gen]⟩
  · exact ⟨by simp [rTuple], by simp [rTuple]⟩

/-- The tuple `t = (y, x)` is a tangential derivation. -/
theorem tTuple_mem_tder : tTuple K ∈ tder K 2 := by
  rw [mem_tder_iff]
  intro k
  fin_cases k
  · exact ⟨gen_mem_lie 1, by simp [tTuple, coeff_gen]⟩
  · exact ⟨gen_mem_lie 0, by simp [tTuple, coeff_gen]⟩

/-- `d r = 0` for `r = (y, 0)`. -/
theorem dTwo_rTuple : dTwo (rTuple K) = 0 := by
  rw [dTwo_apply]
  funext i
  fin_cases i <;>
    simp [ins, rTuple, subst_gen, coeff_gen, Finset.sum_filter, Fin.sum_univ_three]

/-- The pentagon solution of the identity is the identity. -/
theorem pentagonSolution_zero [CharZero K] : pentagonSolution (0 : Fin 2 → Ass K (Fin 2)) = 1 := by
  simp [pentagonSolution, ins_zero, tanExp_zero]

section
variable [CharZero K]

/-- The tuple in `tder_3` of the pentagon solution
`Φ_F = (F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}` of the tangential automorphism `F = exp u`. -/
noncomputable def pentTuple (u : Fin 2 → Ass K (Fin 2)) : Fin 3 → Ass K (Fin 3) :=
  bch (bch (bch (-ins ![some 0, some 0, some 1] u) (-ins ![some 0, some 1, none] u))
    (ins ![none, some 0, some 1] u)) (ins ![some 0, some 1, some 1] u)

/-- The tuple of the pentagon solution of a tangential derivation is a tangential derivation. -/
theorem pentTuple_mem_tder {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2) :
    pentTuple u ∈ tder K 3 :=
  bch_mem_tder (bch_mem_tder (bch_mem_tder (Submodule.neg_mem _ (ins_mem_tder _ hu))
    (Submodule.neg_mem _ (ins_mem_tder _ hu))) (ins_mem_tder _ hu)) (ins_mem_tder _ hu)

/-- The pentagon solution is the tangential automorphism of its tuple. -/
theorem tanExp_pentTuple {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2) :
    tanExp (pentTuple u) = pentagonSolution u := by
  have h1 : -ins ![some 0, some 0, some 1] u ∈ tder K 3 :=
    Submodule.neg_mem _ (ins_mem_tder _ hu)
  have h2 : -ins ![some 0, some 1, none] u ∈ tder K 3 :=
    Submodule.neg_mem _ (ins_mem_tder _ hu)
  have h3 : ins ![none, some 0, some 1] u ∈ tder K 3 := ins_mem_tder _ hu
  have h4 : ins ![some 0, some 1, some 1] u ∈ tder K 3 := ins_mem_tder _ hu
  have hle := tder_le_tupleDegGE_one (K := K) 3
  rw [pentTuple, tanExp_bch (hle (bch_mem_tder (bch_mem_tder h1 h2) h3)) (hle h4),
    tanExp_bch (hle (bch_mem_tder h1 h2)) (hle h3), tanExp_bch (hle h1) (hle h2),
    pentagonSolution]

/-- The image of the pentagon solution under a map `ins σ`: the product of the four factors
`F^{σ;12,3}`, `F^{σ;1,2}`, `F^{σ;2,3}`, `F^{σ;1,23}` along the composite maps of strands. -/
theorem tanExp_ins_pentTuple {n : ℕ} (σ : Fin n → Option (Fin 3)) {u : Fin 2 → Ass K (Fin 2)}
    (hu : u ∈ tder K 2) :
    tanExp (ins σ (pentTuple u)) =
      tanExp (-ins (fun i => (σ i).bind ![some 0, some 0, some 1]) u) *
        tanExp (-ins (fun i => (σ i).bind ![some 0, some 1, none]) u) *
        tanExp (ins (fun i => (σ i).bind ![none, some 0, some 1]) u) *
        tanExp (ins (fun i => (σ i).bind ![some 0, some 1, some 1]) u) := by
  have h1 : -ins (fun i => (σ i).bind ![some 0, some 0, some 1]) u ∈ tder K n :=
    Submodule.neg_mem _ (ins_mem_tder _ hu)
  have h2 : -ins (fun i => (σ i).bind ![some 0, some 1, none]) u ∈ tder K n :=
    Submodule.neg_mem _ (ins_mem_tder _ hu)
  have h3 : ins (fun i => (σ i).bind ![none, some 0, some 1]) u ∈ tder K n := ins_mem_tder _ hu
  have h4 : ins (fun i => (σ i).bind ![some 0, some 1, some 1]) u ∈ tder K n :=
    ins_mem_tder _ hu
  have hle := tder_le_tupleDegGE_one (K := K) n
  rw [pentTuple, ins_bch, ins_bch, ins_bch, ins_neg, ins_neg, ins_ins, ins_ins, ins_ins, ins_ins,
    tanExp_bch (hle (bch_mem_tder (bch_mem_tder h1 h2) h3)) (hle h4),
    tanExp_bch (hle (bch_mem_tder h1 h2)) (hle h3), tanExp_bch (hle h1) (hle h2)]

/-- Perturbation of one exponential, in the form used for composites: if `c` starts in degree
one and `e` in degree `d ≥ 1`, then `exp c - 1` raises degrees by one, the derivation of `e` by
`d`, and `exp (c + e) - exp c - e` by `d + 1`. -/
theorem raisesDegreeBy_tanExp_add_sub {n : ℕ} {c e : Fin n → Ass K (Fin n)}
    (hc : c ∈ tupleDegGE K n 1) {d : ℕ} (hd : 1 ≤ d) (he : e ∈ tupleDegGE K n d) :
    RaisesDegreeBy 1 (tanExp c - 1) ∧ RaisesDegreeBy d (tupleDer e) ∧
      RaisesDegreeBy (d + 1) (tanExp (c + e) - tanExp c - tupleDer e) := by
  refine ⟨raisesDegreeBy_tanExp_sub_one le_rfl hc, raisesDegreeBy_tupleDer he, ?_⟩
  have h := raisesDegreeBy_tanExp_sub
    (Submodule.add_mem _ hc (tupleDegGE_antitone n hd he)) hc hd
    (by rwa [add_sub_cancel_left])
  rwa [add_sub_cancel_left] at h

/-- Perturbation of `Φ_F`: if `w` starts in degree `d ≥ 1`, then
`Φ_{exp(u + w)} - Φ_{exp u} - d w` raises degrees by `d + 1`. -/
theorem raisesDegreeBy_pentagonSolution_sub {u w : Fin 2 → Ass K (Fin 2)}
    (hu : u ∈ tupleDegGE K 2 1) {d : ℕ} (hd : 1 ≤ d) (hw : w ∈ tupleDegGE K 2 d) :
    RaisesDegreeBy (d + 1) (pentagonSolution (u + w) - pentagonSolution u - tupleDer (dTwo w)) := by
  have keyp : ∀ s : Fin 3 → Option (Fin 2),
      RaisesDegreeBy 1 (tanExp (ins s u) - 1) ∧ RaisesDegreeBy d (tupleDer (ins s w)) ∧
        RaisesDegreeBy (d + 1)
          (tanExp (ins s (u + w)) - tanExp (ins s u) - tupleDer (ins s w)) := by
    intro s
    have h := raisesDegreeBy_tanExp_add_sub (ins_mem_tupleDegGE s hu) hd
      (ins_mem_tupleDegGE s hw)
    rwa [← ins_add] at h
  have keym : ∀ s : Fin 3 → Option (Fin 2),
      RaisesDegreeBy 1 (tanExp (-ins s u) - 1) ∧ RaisesDegreeBy d (tupleDer (-ins s w)) ∧
        RaisesDegreeBy (d + 1)
          (tanExp (-ins s (u + w)) - tanExp (-ins s u) - tupleDer (-ins s w)) := by
    intro s
    have hnu : -ins s u ∈ tupleDegGE K 3 1 :=
      (tupleDegGE K 3 1).neg_mem (ins_mem_tupleDegGE s hu)
    have hnw : -ins s w ∈ tupleDegGE K 3 d :=
      (tupleDegGE K 3 d).neg_mem (ins_mem_tupleDegGE s hw)
    have h := raisesDegreeBy_tanExp_add_sub hnu hd hnw
    rwa [← neg_add, ← ins_add] at h
  have e1 : tupleDer (dTwo w) = tupleDer (-ins ![some 0, some 0, some 1] w) +
      tupleDer (-ins ![some 0, some 1, none] w) + tupleDer (ins ![none, some 0, some 1] w) +
      tupleDer (ins ![some 0, some 1, some 1] w) := by
    rw [dTwo_apply, tupleDer_neg, tupleDer_neg, tupleDer_sub, tupleDer_add, tupleDer_sub]
    abel
  obtain ⟨p1, q1, r1⟩ := keym ![some 0, some 0, some 1]
  obtain ⟨p2, q2, r2⟩ := keym ![some 0, some 1, none]
  obtain ⟨p3, q3, r3⟩ := keyp ![none, some 0, some 1]
  obtain ⟨p4, q4, r4⟩ := keyp ![some 0, some 1, some 1]
  obtain ⟨p12, q12, r12⟩ := Ass.RaisesDegreeBy.mul_sub_mul hd p1 q1 r1 p2 q2 r2
  obtain ⟨p123, q123, r123⟩ := Ass.RaisesDegreeBy.mul_sub_mul hd p12 q12 r12 p3 q3 r3
  obtain ⟨-, -, r⟩ := Ass.RaisesDegreeBy.mul_sub_mul hd p123 q123 r123 p4 q4 r4
  rw [e1]
  exact r

end

end KV

