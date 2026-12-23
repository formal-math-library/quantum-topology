/-
The degrees of the part killed by the variable, read from the homology as a graded module.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaHomology

/-!
# The killed degrees of a graded module

A degree is killed in a graded module over `F₂[U]` when a non-zero class there is killed by `U`
or some class one degree lower is not `U` times a class one degree higher.  These degrees move
with a graded isomorphism.  For the homology of a complex with `U` onto they are the degrees of
the cycles killed by `U` that bound no element killed by `U`.

## Main definitions

* `KnotFloer.HatCone.killedDegrees`: the killed degrees.

## Main results

* `KnotFloer.HatCone.mem_killedDegrees_of_equiv`: they move with an isomorphism.
* `KnotFloer.HatCone.mem_killedDegrees_iff`: for a complex with `U` onto.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology
open scoped Polynomial

namespace KnotFloer.HatCone

open SurgeryFormula

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2)[X] V] [AddCommGroup W]
  [Module (ZMod 2)[X] W]

/-- The degrees `x` with a non-zero class of degree `x` killed by `U`, or a class of degree `x - 1`
that is not `U` times a class of degree `x + 1`. -/
def killedDegrees (P : ℤ → AddSubgroup V) : Set ℤ :=
  {x | (∃ v ∈ P x, v ≠ 0 ∧ (Polynomial.X : (ZMod 2)[X]) • v = 0) ∨
    ∃ v ∈ P (x - 1), ∀ w ∈ P (x + 1), (Polynomial.X : (ZMod 2)[X]) • w ≠ v}

/-- A graded isomorphism moves the killed degrees by its shift. -/
theorem mem_killedDegrees_of_equiv {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W}
    (φ : V ≃ₗ[(ZMod 2)[X]] W) {c : ℤ} (hφ : ∀ k v, v ∈ P k ↔ φ v ∈ Q (k + c)) (x : ℤ) :
    x + c ∈ killedDegrees Q ↔ x ∈ killedDegrees P := by
  have hi : ∀ k w, w ∈ Q (k + c) → φ.symm w ∈ P k := fun k w hw =>
    (hφ k _).2 (by rwa [φ.apply_symm_apply])
  constructor
  · rintro (⟨w, hw, hne, h0⟩ | ⟨w, hw, hw'⟩)
    · exact Or.inl ⟨φ.symm w, hi _ _ hw,
        fun e => hne (φ.symm.injective (e.trans (map_zero _).symm)),
        by rw [← map_smul, h0, map_zero]⟩
    · rw [show x + c - 1 = x - 1 + c by ring] at hw
      refine Or.inr ⟨φ.symm w, hi _ _ hw, fun v hv e => hw' (φ v) ?_ ?_⟩
      · rw [show x + c + 1 = x + 1 + c by ring]
        exact (hφ _ v).1 hv
      · rw [← map_smul, e, φ.apply_symm_apply]
  · rintro (⟨v, hv, hne, h0⟩ | ⟨v, hv, hv'⟩)
    · exact Or.inl ⟨φ v, (hφ x v).1 hv, fun e => hne (φ.injective (e.trans (map_zero _).symm)),
        by rw [← map_smul, h0, map_zero]⟩
    · refine Or.inr ⟨φ v, by rw [show x + c - 1 = x - 1 + c by ring]; exact (hφ _ v).1 hv,
        fun w hw e => hv' (φ.symm w) ?_ ?_⟩
      · rw [show x + c + 1 = x + 1 + c by ring] at hw
        exact hi _ _ hw
      · rw [← map_smul, e, φ.symm_apply_apply]

variable {B : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ}

/-- **The killed degrees of the homology of a complex with `U` onto** are those of the cycles
killed by `U` that bound no element killed by `U`. -/
theorem mem_killedDegrees_iff (hP : IsPlusComplex U δ gr) {x : ℤ} :
    x ∈ killedDegrees (homologyPiece U δ gr) ↔
      ∃ z ∈ supported (ZMod 2) (ZMod 2) {b | gr b = x},
        U z = 0 ∧ δ z = 0 ∧ ∀ u, U u = 0 → δ u ≠ z := by
  have hc := hP.commute
  have hUd : ∀ v, U (δ v) = δ (U v) := fun v => LinearMap.congr_fun hc.eq v
  constructor
  · rintro (⟨v, hv, hne, h0⟩ | ⟨v, hv, hv'⟩)
    · obtain ⟨z₀, hz₀, hs, rfl⟩ := exists_of_mem_piece hc hv
      rw [FloerAnalysis.PolynomialHomology.X_smul_cycleClass, cycleClass_eq_zero] at h0
      obtain ⟨e, he, hde⟩ := exists_homogeneous_preimage hP.differential_homogeneous
        (apply_mem_supported hP.U_homogeneous hs) (e := x - 1) (by ring) h0
      obtain ⟨e', he', hUe⟩ := exists_homogeneous_preimage hP.U_homogeneous he
        (e := x + 1) (by ring) (hP.surjective e)
      refine ⟨z₀ - δ e', sub_mem hs ?_, ?_, by rw [map_sub, hz₀, hP.sq_zero, sub_zero],
        fun u _ hu => hne ((cycleClass_eq_zero hc).2 ⟨u + e', ?_⟩)⟩
      · have := apply_mem_supported hP.differential_homogeneous he'
        rwa [add_neg_cancel_right] at this
      · rw [map_sub, hUd, hUe, hde, sub_self]
      · rw [map_add, hu, sub_add_cancel]
    · obtain ⟨c, hcyc, hs, rfl⟩ := exists_of_mem_piece hc hv
      obtain ⟨w, hw, rfl⟩ := exists_homogeneous_preimage hP.U_homogeneous hs
        (e := x + 1) (by ring) (hP.surjective c)
      refine ⟨δ w, ?_, by rw [hUd, hcyc], hP.sq_zero w, fun u hu e => ?_⟩
      · have := apply_mem_supported hP.differential_homogeneous hw
        rwa [add_neg_cancel_right] at this
      · set y := (w - u).filter (gr · = x + 1) with hy
        have hyd : δ y = 0 := by
          rw [hy, ← filter_apply hP.differential_homogeneous, map_sub, e, sub_self,
            Finsupp.filter_zero]
        refine hv' (cycleClass hc y hyd) (cycleClass_mem_piece hc (filter_mem_degree _ _)) ?_
        rw [FloerAnalysis.PolynomialHomology.X_smul_cycleClass]
        refine cycleClass_eq hc ?_
        rw [hy, ← filter_apply hP.U_homogeneous, map_sub, hu, sub_zero,
          show x + 1 + -2 = x - 1 by ring, filter_eq_of_mem_supported hs, sub_self]
        exact zero_mem _
  · rintro ⟨z, hs, hU, hd, hz⟩
    by_cases hr : z ∈ LinearMap.range δ
    · obtain ⟨w, hw, hwz⟩ := exists_homogeneous_preimage hP.differential_homogeneous hs
        (e := x + 1) (by ring) hr
      have hUw : U w ∈ supported (ZMod 2) (ZMod 2) {b | gr b = x - 1} := by
        have := apply_mem_supported hP.U_homogeneous hw
        rwa [show x + 1 + -2 = x - 1 by ring] at this
      have hdU : δ (U w) = 0 := by rw [← hUd, hwz, hU]
      refine Or.inr ⟨cycleClass hc (U w) hdU, cycleClass_mem_piece hc hUw, fun v hv e => ?_⟩
      obtain ⟨w', hw', -, rfl⟩ := exists_of_mem_piece hc hv
      rw [FloerAnalysis.PolynomialHomology.X_smul_cycleClass] at e
      obtain ⟨e₀, he₀⟩ := FloerAnalysis.PolynomialHomology.sub_mem_range hc e
      obtain ⟨e₁, rfl⟩ := hP.surjective e₀
      refine hz (w - w' + δ e₁) ?_ ?_
      · rw [map_add, map_sub, hUd, he₀]
        abel
      · rw [map_add, map_sub, hwz, hw', hP.sq_zero, sub_zero, add_zero]
    · refine Or.inl ⟨cycleClass hc z hd, cycleClass_mem_piece hc hs,
        fun h => hr ((cycleClass_eq_zero hc).1 h), ?_⟩
      rw [FloerAnalysis.PolynomialHomology.X_smul_cycleClass, cycleClass_eq_zero, hU]
      exact zero_mem _

end KnotFloer.HatCone

end
