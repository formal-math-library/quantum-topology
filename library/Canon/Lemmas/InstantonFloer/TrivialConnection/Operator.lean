/-
The operators of the trivial connection over the round cylinder.
-/
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.TrivialConnection.WeightedSpaces

/-!
# The operators of the trivial connection over the round cylinder

The Hessian at the trivial connection of the Chern-Simons functional of the round sphere is `K = K₀
- 2 P`, where `P` is the projection to the 1-form, and `K^s = K₀ + Z` with the entries `-s`, `s -
2`, `-2`, `-2` of `Z`.  So the operators `d/dt + K^s`, `0 ≤ s ≤ 1`, are invertible for all small
positive weights, although constant functions lie in the kernel of `K`.

## Main definitions

* `SingularInstanton.TrivialConnection.trivialOperator`: the operator `d/dt + K^s`.

## Main results

* `SingularInstanton.TrivialConnection.bijOn_trivialOperator`: it is invertible.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open MeasureTheory Metric Filter

noncomputable section

namespace SingularInstanton.TrivialConnection

/-- The Hessian of the trivial connection for the round metric. -/
theorem extendedHessian_one_zero (u : Pair) : extendedHessian 1 0 u =
    (fun x => ∑ a, frameDeriv a (u.2 a) x, fun a x => frameDeriv (a + 1) (u.2 (a + 2)) x -
      frameDeriv (a + 2) (u.2 (a + 1)) x - (2 : ℝ) • u.2 a x - frameDeriv a u.1 x) := by
  simp [extendedHessian, starOne_one, starTwo_one, covDiv, covCurl, covDeriv, Ring.lie_def]

/-- The first field of the left-invariant frame. -/
def firstField (a : Fin 3) (_ : ℍ[ℝ]) : ℝ := if a = 0 then 1 else 0

/-- The complex structure of the first field for the round metric. -/
theorem complexStructure_one_firstField (u : Pair) : complexStructure 1 firstField u =
    (fun x => -u.2 0 x, fun a x => ![u.1 x, -u.2 2 x, u.2 1 x] a) := by
  refine Prod.ext (funext fun x => by simp [complexStructure, firstField]) (funext fun a =>
    funext fun x => ?_)
  fin_cases a <;> simp [complexStructure, firstField, starTwo_one, Matrix.one_apply]

/-- The derivative of the negative of a function. -/
theorem frameDeriv_neg_apply (a : Fin 3) (f : ℍ[ℝ] → ℍ[ℝ]) (x : ℍ[ℝ]) :
    frameDeriv a (fun y => -f y) x = -frameDeriv a f x := deriv.fun_neg

/-- The values of the function in `(d/dt + K₀ + Z) p`. -/
theorem cylinderMap_fst_apply (z₀ : ℝ) (z : Fin 3 → ℝ) (p : testSpace × (Fin 3 → testSpace)) (t : ℝ)
    (x : ℍ[ℝ]) : (cylinderMap z₀ z p).1.1 t x = deriv (fun s => p.1.1 s x) t +
      (∑ a, frameDeriv a ((p.2 a).1 t) x + z₀ • p.1.1 t x) := by
  have h : (cylinderMap z₀ z p).1 = timeMap p.1 + (∑ a, frameMap a (p.2 a) + z₀ • p.1) := rfl
  simp only [h, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply]
  rfl

/-- The values of the 1-form in `(d/dt + K₀ + Z) p`. -/
theorem cylinderMap_snd_apply (z₀ : ℝ) (z : Fin 3 → ℝ) (p : testSpace × (Fin 3 → testSpace))
    (a : Fin 3) (t : ℝ) (x : ℍ[ℝ]) : ((cylinderMap z₀ z p).2 a).1 t x =
      deriv (fun s => (p.2 a).1 s x) t + (frameDeriv (a + 1) ((p.2 (a + 2)).1 t) x -
        frameDeriv (a + 2) ((p.2 (a + 1)).1 t) x - frameDeriv a (p.1.1 t) x +
          z a • (p.2 a).1 t x) :=
  rfl

/-- The operator `d/dt + K^s` of the trivial connection on smooth sections with compact support. -/
theorem transitionOperator_testPath (s : ℝ) (p : testSpace × (Fin 3 → testSpace)) :
    transitionOperator (sphere 0 1) 1 (fun _ => 0) firstField (fun _ => 0) (fun _ => s)
      (testPath p) = testPath (cylinderMap (-s) ![s - 2, -2, -2] p) := by
  have h0 : ∀ (f : testSpace) t (x : ℍ[ℝ]), x ∉ sphere (0 : ℍ[ℝ]) 1 → f.1 t x = 0 :=
    fun f t x hx => apply_eq_zero_of_mem_testSpace f.2 t fun h => hx (mem_sphere_zero_iff_norm.2 h)
  refine funext fun t => ?_
  simp only [transitionOperator, perturbedHessian_zero_sphere, extendedHessian_one_zero,
    complexStructure_one_firstField]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · by_cases hx : x ∈ sphere (0 : ℍ[ℝ]) 1
    · refine (Set.indicator_of_mem hx _).trans (Eq.trans ?_ (cylinderMap_fst_apply _ _ p t x).symm)
      simp [timeDeriv, testPath, Fin.sum_univ_three, frameDeriv_neg_apply]
      module
    · exact (Set.indicator_of_notMem hx _).trans (h0 (cylinderMap _ _ p).1 t x hx).symm
  · by_cases hx : x ∈ sphere (0 : ℍ[ℝ]) 1
    · refine (Set.indicator_of_mem hx _).trans
        (Eq.trans ?_ (cylinderMap_snd_apply _ _ p a t x).symm)
      fin_cases a <;> simp [timeDeriv, testPath, Fin.sum_univ_three, frameDeriv_neg_apply]
      · module
      · module
      · module
    · exact (Set.indicator_of_notMem hx _).trans (h0 ((cylinderMap _ _ p).2 a) t x hx).symm

/-- The operator `d/dt + K^s` of the trivial connection. -/
abbrev trivialOperator (s : ℝ) : PairPath → PairPath :=
  transitionOperator (sphere 0 1) 1 (fun _ => 0) firstField (fun _ => 0) fun _ => s

/-- The operators of the trivial connection are closable. -/
theorem isClosable_trivialOperator (s : ℝ) : roundData.IsClosable (trivialOperator s) :=
  isClosable_transitionOperator (G := 1) (v := firstField) (B := 0) isOpen_univ
    (Set.univ_inter _).symm (fun _ _ => contDiffOn_const) (fun _ _ => Matrix.PosDef.one)
    (fun _ => contDiffOn_const) (fun _ => contDiffOn_const) contDiff_const

/-- The entries of `Z - ε` lie between `-3 + ε` and `-ε`. -/
theorem abs_le_of_mem {s ε : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    |3 / 2 + (-s - ε)| ≤ 3 / 2 - ε ∧
      ∀ a, |3 / 2 + ((![s - 2, -2, -2] : Fin 3 → ℝ) a - ε)| ≤ 3 / 2 - ε := by
  obtain ⟨h2, h3⟩ := hs
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun a => ?_⟩
  fin_cases a <;> refine abs_le.2 ⟨?_, ?_⟩ <;> simp <;> linarith

/-- For small positive weights the operators of the trivial connection are invertible. -/
theorem bijOn_trivialOperator {s ε : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 2) : Set.BijOn (roundData.extend (trivialOperator s) ε)
      (roundData.domain (trivialOperator s) ε) (roundData.values ε) := by
  obtain ⟨h2, h3⟩ := abs_le_of_mem hs h0 h1
  exact bijOn_extend (transitionOperator_testPath s) h0 (by linarith) h2 h3
    (isClosable_trivialOperator s)

/-- The operators of the trivial connection have one domain. -/
theorem domain_trivialOperator (s s' ε : ℝ) :
    roundData.domain (trivialOperator s) ε = roundData.domain (trivialOperator s') ε := by
  have key : ∀ s s', roundData.domain (trivialOperator s) ε ⊆
      roundData.domain (trivialOperator s') ε := fun s s' u ⟨w, h⟩ => by
    obtain ⟨U, h1, -⟩ := mem_values_iff.1 h.1
    obtain ⟨W, h2, -⟩ := mem_values_iff.1 h.2.1
    have h3 := ((isImage_iff (transitionOperator_testPath s) h1 h2).1 h).add_smul (s' - s) (-1)
      ![1, 0, 0]
    obtain ⟨w', h4⟩ := exists_weighted_eq ε
      (W + (s' - s) • (IsClosureImage.diagonal (-1) ![1, 0, 0]).compLp U)
    refine ⟨w', (isImage_iff (transitionOperator_testPath s') h1 h4).2 ?_⟩
    convert h3 using 1
    · ring
    · funext a
      fin_cases a <;> simp
      ring
  exact (key s s').antisymm (key s' s)

end SingularInstanton.TrivialConnection
