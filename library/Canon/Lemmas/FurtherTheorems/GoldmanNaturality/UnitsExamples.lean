/-
Pairings of cocycles that fail one condition of a symplectic structure.
-/
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.UnitsForm

/-!
# Pairings on representations in the real units

* `FurtherTheorems.GoldmanNaturality.areaPairing`: the form `dx ∧ dy` of the torus.
* `FurtherTheorems.GoldmanNaturality.scaledPairing`: a form in four variables that is not closed.
* `FurtherTheorems.GoldmanNaturality.jumpPairing`: a form that jumps at the trivial representation.
-/

open Filter Goldman Goldman.TorusLog groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GoldmanNaturality

/-- The winding numbers of an element of the group of the torus. -/
def winding (i : Fin 2) (γ : Z2) : ℝ := ![(γ.toAdd.1 : ℝ), (γ.toAdd.2 : ℝ)] i

theorem winding_mul (i : Fin 2) (γ δ : Z2) : winding i (γ * δ) = winding i γ + winding i δ := by
  fin_cases i <;> simp [winding]

/-- The form `u (genA, 1) v (genB, 1) - u (genB, 1) v (genA, 1)`. -/
def areaPairing {K : Type} [Group K] (u v : Z2 × K → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) : ℝ :=
  @id ℝ (u (genA, 1)) * @id ℝ (v (genB, 1)) - @id ℝ (u (genB, 1)) * @id ℝ (v (genA, 1))

/-- Two tori, with a coefficient at the first that depends on the second. -/
def scaledPairing (φ : Z2 × Z2 →* ℝˣ) (u v : Z2 × Z2 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) : ℝ :=
  (φ (1, genA) : ℝ) ^ 2 * areaPairing u v +
    (@id ℝ (u (1, genA)) * @id ℝ (v (1, genB)) - @id ℝ (u (1, genB)) * @id ℝ (v (1, genA)))

/-- An infinite elementary abelian `2`-group. -/
abbrev Signs : Type := Multiplicative (ℕ →₀ ZMod 2)

open Classical in
/-- A torus with a coefficient that jumps at the representations trivial on `Signs`. -/
def jumpPairing (φ : Z2 × Signs →* ℝˣ) (u v : Z2 × Signs → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) : ℝ :=
  (if ∀ t : Signs, φ (1, t) = 1 then 2 else 1) * areaPairing u v

/-- The representation that sees the sign number `n`. -/
def signRep (n : ℕ) : Z2 × Signs →* ℝˣ where
  toFun γ := Units.map (Int.castRingHom ℝ).toMonoidHom ((-1 : ℤˣ) ^ γ.2.toAdd n)
  map_one' := by simp
  map_mul' γ δ := by simp [uzpow_add]

/-- The sign representations converge to the trivial one. -/
theorem tendsto_signRep (γ : Z2 × Signs) : Tendsto (fun n => signRep n γ) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (γ.2.toAdd.support.sup id)] with n hn
  have h : γ.2.toAdd n = 0 := Finsupp.notMem_support_iff.1 fun h =>
    (Finset.le_sup (f := id) h).not_gt hn
  simp [signRep, h]

/-- No sign representation is trivial. -/
theorem signRep_ne_one (n : ℕ) : ¬ ∀ t : Signs, signRep n (1, t) = 1 := fun h => by
  have h1 : (-1 : ℝ) = 1 := by
    simpa [signRep] using congrArg Units.val (h (Multiplicative.ofAdd (Finsupp.single n 1)))
  norm_num at h1

end FurtherTheorems.GoldmanNaturality
