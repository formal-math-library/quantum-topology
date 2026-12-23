import Canon.Lemmas.FurtherTheory.StolzTeichner.NaiveGroups
import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereRing
import Canon.Lemmas.StableHomotopy.FundamentalLoopsIso
import Canon.Lemmas.StableHomotopy.NegativeStems
import Canon.Lemmas.StableHomotopy.StableHopf

/-!
# Homotopy groups of the sphere ring spectrum

The naive homotopy groups of the sphere ring spectrum are trivial in negative degrees, and the group
of degree zero is infinite cyclic.

## Main results

* `FurtherTheory.sphereZeroEquiv`: the group of degree zero is `ℤ`.
* `FurtherTheory.subsingleton_sphere_of_neg`: the groups of negative degree are trivial.
-/

open CategoryTheory OnePoint MatrixGroupSpectrum SymmetricSpectrum
open scoped unitInterval

noncomputable section

namespace FurtherTheory

open NaiveGroups StableConjugation

namespace SphereRing

/-- The collapse of the cube to the sphere, the coordinates in reverse order. -/
def loop : ∀ n, GenLoop (Fin n) (sphere n) ∞
  | 0 => ⟨ContinuousMap.const _ ((0 : Fin 0 → ℝ) : sphere 0), fun _ ⟨i, _⟩ => i.elim0⟩
  | d + 1 => GenLoop.congr ∞ Fin.revPerm
      ⟨cubeToSphere d, fun t ht => (cubeToSphere_eq_infty_iff d t).2 ht⟩

theorem loop_eq_coe_iff : ∀ (n : ℕ) (t : Fin n → I) (a : Fin n → ℝ),
    loop n t = (a : sphere n) ↔
      ∀ i : Fin n, circleCoord.1 (t i.rev) = ((fun _ => a i : Fin 1 → ℝ) : sphere 1)
  | 0, _, a => iff_of_true (congrArg OnePoint.some (Subsingleton.elim _ a)) fun i => i.elim0
  | d + 1, t, a => cubeToSphere_eq_coe_iff d (fun i => t i.rev) a

theorem sphereSmash_eq_coe_iff {n : ℕ} (x : sphere n) (y : sphere 1) (a : Fin (n + 1) → ℝ) :
    MatrixGroupSpectrum.sphereSmash n 1 (n + 1) rfl x y = (a : sphere (n + 1)) ↔
      x = ((Fin.init a : Fin n → ℝ) : sphere n) ∧
        y = ((fun _ => a (Fin.last n) : Fin 1 → ℝ) : sphere 1) := by
  induction x using OnePoint.rec with
  | infty => exact iff_of_false (infty_ne_coe _) fun h => infty_ne_coe _ h.1
  | coe u => induction y using OnePoint.rec with
    | infty => exact iff_of_false (infty_ne_coe _) fun h => infty_ne_coe _ h.2
    | coe v =>
      rw [coe_injective.eq_iff, coe_injective.eq_iff]
      refine coe_injective.eq_iff.trans (funext_iff.trans (Fin.forall_fin_succ'.trans
        (and_congr (Iff.trans (forall_congr' fun i => ?_) funext_iff.symm)
          (Iff.trans ?_ funext_iff.symm))))
      · rw [concat_apply, dif_pos (show (i.castSucc : ℕ) < n from i.2)]
        rfl
      · rw [concat_apply, dif_neg (show ¬(Fin.last n : ℕ) < n from lt_irrefl n)]
        exact ⟨fun h x => (congrArg v (Subsingleton.elim _ _)).trans h, fun h => h _⟩

theorem eq_of_forall_coe_iff {Z : Type*} {x y : OnePoint Z}
    (h : ∀ a : Z, x = (a : OnePoint Z) ↔ y = (a : OnePoint Z)) : x = y := by
  induction x using OnePoint.rec with
  | infty => induction y using OnePoint.rec with
    | infty => rfl
    | coe v => exact (h v).2 rfl
  | coe u => exact ((h u).1 rfl).symm

/-- The collapses are fundamental loops of the sphere spectrum. -/
def fundamentalLoops : SequentialSpectrum.FundamentalLoops
    (underlying sphereRing.obj.toMatrixGroupSpectrum) where
  loop := loop
  suspendLoop_loop n := GenLoop.ext _ _ fun t => eq_of_forall_coe_iff fun a => by
    refine (sphereSmash_eq_coe_iff _ _ a).trans (Iff.trans (and_congr_left' (loop_eq_coe_iff n
      (fun i => t i.succ) (Fin.init a))) (Iff.trans ?_ (loop_eq_coe_iff (n + 1) t a).symm))
    rw [Fin.forall_fin_succ', Fin.rev_last]
    simp only [Fin.rev_castSucc]
    rfl
  t2Space n _ := inferInstanceAs (T2Space (OnePoint (Fin n → ℝ)))
  surjective n hn := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    intro x
    obtain ⟨t, rfl⟩ := (isQuotientMap_cubeToSphere d).surjective x
    exact ⟨fun i => t i.rev, congrArg (cubeToSphere d) (funext fun i => congrArg t i.rev_rev)⟩
  eq_of_loop_eq n v v' h := by
    cases n with
    | zero => exact Or.inr (Subsingleton.elim _ _)
    | succ d =>
      have hr : ∀ t : Fin (d + 1) → I, (fun i => t i.rev) ∈ Cube.boundary (Fin (d + 1)) →
          t ∈ Cube.boundary (Fin (d + 1)) := fun t ⟨i, hi⟩ => ⟨i.rev, hi⟩
      rcases eq_or_mem_boundary (s := fun i => v i.rev) (t := fun i => v' i.rev) h with h | ⟨h, h'⟩
      · exact Or.inr (Fin.rev_surjective.injective_comp_right h)
      · exact Or.inl ⟨hr v h, hr v' h'⟩

end SphereRing

open SphereRing

/-- The naive homotopy group of degree zero of the sphere ring spectrum is infinite cyclic. -/
def sphereZeroEquiv :
    ℤ ≃+ OrthogonalSpectrum.naiveHomotopyGroup sphereRing.obj.toMatrixGroupSpectrum 0 :=
  (MulEquiv.toAdditiveRight (MulEquiv.ofBijective (zpowersHom _ fundamentalLoops.unit)
    fundamentalLoops.bijective_zpow_unit)).trans
    (naiveHomotopyGroupEquiv sphereRing.obj.toMatrixGroupSpectrum 0).symm

/-- The naive homotopy groups of negative degree of the sphere ring spectrum are trivial. -/
theorem subsingleton_sphere_of_neg {k : ℤ} (hk : k < 0) :
    Subsingleton (OrthogonalSpectrum.naiveHomotopyGroup sphereRing.obj.toMatrixGroupSpectrum k) :=
  have := SequentialSpectrum.subsingleton_homotopyGroup_sphereSpectrum_of_neg.{0} k hk
  ((naiveHomotopyGroupEquiv sphereRing.obj.toMatrixGroupSpectrum k).toEquiv.trans
    (Additive.toMul.trans (SequentialSpectrum.homotopyGroupEquivOfIso
      (fundamentalLoops.iso SequentialSpectrum.sphereFundamentalLoops) k))).subsingleton

end FurtherTheory
