import Canon.Lemmas.FurtherTheory.StolzTeichner.LoopProduct

/-!
# Products with loops of stable class zero

The product of a loop in an orthogonal ring spectrum with a loop of stable class zero has stable
class zero, in all degrees.

## Main results

* `FurtherTheory.naiveClass_mulLoop_eq_zero`: `x y = 0` if `y = 0`.
-/

open CategoryTheory Limits FurtherNotions
open FurtherTheory.StableConjugation

noncomputable section

namespace FurtherTheory

/-- The stable class of a constant loop is zero. -/
theorem naiveClass_const (X : OrthogonalSpectrum.{0}) {d e : ℕ} {k : ℤ} (hd : (d : ℤ) = k + e)
    (he : (-k).toNat + 2 ≤ e) : X.naiveClass k hd he ⟦GenLoop.const⟧ = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, e = (-k).toNat + j + 2 := ⟨e - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + j + 2 := by omega
  exact (naiveClass_eq X k j hd he _).trans (map_zero (colimit.ι (X.naiveLevels k) j).hom)

variable {R : OrthogonalRing} {d e n m : ℕ}

/-- The product with the stabilisation of a loop is the stabilisation of the product. -/
theorem mulLoop_stabilize (p : GenLoop (Fin d) (R.X n) (R.base n))
    (q : GenLoop (Fin e) (R.X m) (R.base m)) :
    R.mulLoop p (stabilize R.toMatrixGroupSpectrum q) =
      stabilize R.toMatrixGroupSpectrum (R.mulLoop p q) := by
  refine GenLoop.ext _ _ fun t => ?_
  refine (congrArg (R.μ n (m + 1) (n + (m + 1)) rfl (p fun i => t (Fin.castAdd (e + 1) i)))
    (R.σ_eq_μ m 1 (m + 1) rfl _ _)).trans ?_
  refine (R.μ_assoc n m 1 (n + m) (n + m + 1) rfl rfl _ _ _).symm.trans ?_
  exact (R.σ_eq_μ (n + m) 1 (n + m + 1) rfl _ _).symm

/-- The product of a loop `p` with a loop `q` of stable class zero has stable class zero. -/
theorem naiveClass_mulLoop_eq_zero {k l : ℤ} (hk : (d : ℤ) = k + n) (hl : (e : ℤ) = l + m)
    (hm : (-l).toNat + 2 ≤ m) (he : (-(k + l)).toNat + 2 ≤ n + m)
    (p : GenLoop (Fin d) (R.X n) (R.base n)) (q : GenLoop (Fin e) (R.X m) (R.base m))
    (hq : OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum l hl hm ⟦q⟧ = 0) :
    OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum (k + l) (by omega) he
      ⟦R.mulLoop p q⟧ = 0 := by
  let X : OrthogonalSpectrum.{0} := R.toMatrixGroupSpectrum
  obtain ⟨j, rfl⟩ : ∃ j, m = (-l).toNat + j + 2 := ⟨m - ((-l).toNat + 2), by omega⟩
  obtain rfl : e = l.toNat + j + 2 := by omega
  let c (i : ℕ) (r : GenLoop (Fin (l.toNat + i + 2)) (X.X ((-l).toNat + i + 2)) (X.base _)) :
      (X.naiveLevels l).obj i := Additive.ofMul ⟦r⟧
  obtain ⟨i, f, g, hf⟩ := Concrete.colimit_exists_of_rep_eq (X.naiveLevels l) (c j q)
    (0 : (X.naiveLevels l).obj j) (((naiveClass_eq X l j hl hm ⟦q⟧).symm.trans hq).trans
      (map_zero (colimit.ι (X.naiveLevels l) j).hom).symm)
  have key : ∀ i (h : j ≤ i), ∃ r, (X.naiveLevels l).map (homOfLE h) (c j q) = c i r ∧
      X.naiveClass (k + l) (by omega) (by omega) ⟦R.mulLoop p r⟧ =
        X.naiveClass (k + l) (by omega) he ⟦R.mulLoop p q⟧ := by
    intro i h
    induction i, h using Nat.le_induction with
    | base => exact ⟨q, Functor.map_id_apply (X.naiveLevels l) j _, rfl⟩
    | succ i h ih =>
      obtain ⟨r, h1, h2⟩ := ih
      refine ⟨stabilize X r, ?_, ?_⟩
      · rw [← homOfLE_comp h (Nat.le_succ i), Functor.map_comp_apply, h1]
        exact naiveLevels_map_succ X l i (c i r)
      · refine Eq.trans ?_ ((naiveClass_stabilize X (k + l) (by omega) (by omega)
          (R.mulLoop p r)).trans h2)
        exact congrArg (fun r => X.naiveClass (k + l) _ _ ⟦r⟧) (mulLoop_stabilize p r)
  obtain ⟨r, h1, h2⟩ := key i (leOfHom f)
  have h3 : c i r = 0 := h1.symm.trans (hf.trans (map_zero ((X.naiveLevels l).map g).hom))
  have h4 : GenLoop.Homotopic r GenLoop.const := Quotient.exact (congrArg Additive.toMul h3)
  have h5 : R.mulLoop p (m := (-l).toNat + i + 2) (GenLoop.const (N := Fin (l.toNat + i + 2))) =
      GenLoop.const := GenLoop.ext _ _ fun t => (R.μ_base _ _ _ _ _ (R.base _)).2
  have h6 := mulLoop_homotopic R (GenLoop.Homotopic.refl p) h4
  rw [h5] at h6
  exact h2.symm.trans ((congrArg _ (Quotient.sound h6)).trans (naiveClass_const X _ _))

end FurtherTheory
