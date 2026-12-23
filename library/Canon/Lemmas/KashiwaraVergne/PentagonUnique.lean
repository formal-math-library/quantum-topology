/-
Uniqueness in the pentagon theorem of Alekseev and Torossian.
-/
import Canon.Lemmas.KashiwaraVergne.DTwoDegree
import Canon.Lemmas.KashiwaraVergne.PentagonTuple
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration
import Canon.Lemmas.KashiwaraVergne.TderKernel
import Canon.Lemmas.KashiwaraVergne.TupleDegree
import Canon.KashiwaraVergne.Solution

/-!
# Uniqueness in the pentagon theorem of Alekseev and Torossian

Proposition 7.2 of Alekseev–Torossian (the uniqueness half of their Theorem 7.1): a tangential
automorphism `F = exp u`, `u ∈ tder_2`, is determined by its pentagon solution
`Φ_F = (F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}` and by the part of degree one of `u`.

If `u' = u + w` with `w` starting in degree `d ≥ 2`, then `Φ_{exp u'} - Φ_{exp u} - d w` raises
degrees by `d + 1`, so the differential of the part of degree `d` of `w` vanishes; the
differential has no kernel on `tder_2` in degrees `≥ 2`, so `w` starts in degree `d + 1`
(`KV.mem_tupleDegGE_succ_of_pentagonSolution_eq`). Hence `w = 0`
(`KV.eq_of_pentagonSolution_eq`).
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

section

variable [CharZero K]

/-- The induction step of the uniqueness in Theorem 7.1: if two tuples of tangential derivations
with the same pentagon solution differ by a tuple `w` that starts in degree `d ≥ 2`, then `w`
starts in degree `d + 1`. -/
theorem mem_tupleDegGE_succ_of_pentagonSolution_eq {u w : Fin 2 → Ass K (Fin 2)}
    (hu : u ∈ tder K 2) (hw : w ∈ tder K 2) (h : pentagonSolution u = pentagonSolution (u + w))
    {d : ℕ} (hd : 2 ≤ d) (hwd : w ∈ tupleDegGE K 2 d) : w ∈ tupleDegGE K 2 (d + 1) := by
  have hpert := raisesDegreeBy_pentagonSolution_sub (tder_le_tupleDegGE_one 2 hu)
    (by omega : 1 ≤ d) hwd
  have hD : RaisesDegreeBy (d + 1) (tupleDer (dTwo w)) := by
    intro m f hf
    have h' := hpert m f hf
    rw [← h] at h'
    have e : (pentagonSolution u - pentagonSolution u - tupleDer (dTwo w)) f =
        -(tupleDer (dTwo w) f) := by
      simp
    rw [e] at h'
    exact (Submodule.neg_mem_iff _).1 h'
  have hrest : w - homTuple d w ∈ tupleDegGE K 2 (d + 1) := sub_homTuple_mem_tupleDegGE hwd
  have hDd : RaisesDegreeBy (d + 1) (tupleDer (dTwo (homTuple d w))) := by
    have e : dTwo (homTuple d w) = dTwo w - dTwo (w - homTuple d w) := by
      rw [map_sub]
      abel
    rw [e, tupleDer_sub]
    exact hD.sub (raisesDegreeBy_tupleDer (dTwo_mem_tupleDegGE hrest))
  have hwdt : homTuple d w ∈ tder K 2 := homTuple_mem_tder hw d
  have hwdh : homTuple d w ∈ tupleHom K 2 d := homTuple_mem_tupleHom d w
  have hd0 : dTwo (homTuple d w) = 0 :=
    eq_zero_of_raisesDegreeBy_tupleDer (dTwo_mem_tder hwdt) (dTwo_mem_tupleHom hwdh) hDd
  have hwd0 : homTuple d w = 0 := eq_zero_of_dTwo_eq_zero hd hwdt hwdh hd0
  rwa [hwd0, sub_zero] at hrest

/-- Uniqueness in Theorem 7.1 (Proposition 7.2). -/
theorem eq_of_pentagonSolution_eq {u u' : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (hu' : u' ∈ tder K 2) (h1 : u - u' ∈ tupleDegGE K 2 2)
    (h : pentagonSolution u = pentagonSolution u') : u = u' := by
  have hwt : u' - u ∈ tder K 2 := Submodule.sub_mem _ hu' hu
  have hw2 : u' - u ∈ tupleDegGE K 2 2 := by
    rw [← neg_sub]
    exact Submodule.neg_mem _ h1
  have huw : u + (u' - u) = u' := add_sub_cancel u u'
  have hall : ∀ d, u' - u ∈ tupleDegGE K 2 d := by
    intro d
    induction d with
    | zero => exact tupleDegGE_antitone 2 (Nat.zero_le 2) hw2
    | succ d ih =>
      rcases Nat.lt_or_ge d 2 with hlt | hge
      · exact tupleDegGE_antitone 2 (by omega : d + 1 ≤ 2) hw2
      · exact mem_tupleDegGE_succ_of_pentagonSolution_eq hu hwt (by rw [huw]; exact h) hge ih
  exact (sub_eq_zero.1 (eq_zero_of_forall_mem_tupleDegGE hall)).symm

end

end KV

