/-
The class of a flat connection on a manifold with Seifert blocks, read off from its transport.
-/
import Canon.Lemmas.Gauge.Holonomy.Transport
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Parameters
import Canon.Lemmas.Manifold3.SeifertBlocks.Basic

/-!
# The fibre data of a flat connection

On a manifold with Seifert blocks of the data `α`, `β`, `a`, `b` the multiplicities are
`p i = β i` and the numbers of the surgery are `q i = -α i`.  A flat connection has the class
`(m, v)` if its transport along the fibre is `(-1) ^ m` and along the circle around the `i`-th
end of the pants has the half trace `cos (π v i q i / p i)`.

## Main definitions

* `Manifold3.SeifertBlocks.fibreLoop`, `Manifold3.SeifertBlocks.ringLoop`: the loops.
* `Manifold3.SeifertBlocks.HasFibreData`: the class of a connection.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- The fibre over a point of the pants. -/
def fibreLoop (B : SeifertBlocks o α β a b) {z : ℂ} (hz : z ∈ domain) :
    Path (B.pants (0, z)) (B.pants (0, z)) where
  toFun s := B.pants ((s : ℝ) * (2 * Real.pi), z)
  continuous_toFun := continuous_iff_continuousAt.2 fun s =>
    (B.continuousAt_pants hz).comp (f := fun s : unitInterval => ((s : ℝ) * (2 * Real.pi), z))
      (by fun_prop)
  source' := by simp
  target' := by simpa using B.pants_add_int 0 hz 1

/-- The circle around the `i`-th end of the pants. -/
def ringLoop (B : SeifertBlocks o α β a b) (i : Fin 3) :
    Path (B.pants (0, ring i 0 0)) (B.pants (0, ring i 0 0)) where
  toFun s := B.pants (0, ring i 0 ((s : ℝ) * (2 * Real.pi)))
  continuous_toFun := continuous_iff_continuousAt.2 fun s =>
    (B.continuousAt_pants (ring_mem_domain i 0 _)).comp
      (f := fun s : unitInterval => ((0 : ℝ), ring i 0 ((s : ℝ) * (2 * Real.pi))))
      (Continuous.continuousAt (continuous_const.prodMk (by
        fin_cases i <;> simp only [ring] <;> fun_prop)))
  source' := by simp
  target' := by
    have h : ring i 0 (2 * Real.pi) = ring i 0 0 := by
      fin_cases i <;> simp [ring, Complex.exp_neg]
    simp [h]

/-- The connection `A` has the class `d = (m, v)`: along every fibre over the pants its transport
is `(-1) ^ m`, and along the circle around the `i`-th end it has the half trace
`cos (π v i q i / p i)`, with `p i = β i` and `q i = -α i`. -/
def HasFibreData (B : SeifertBlocks o α β a b)
    (A : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ))
    (d : ℕ × (Fin 3 → ℕ)) : Prop :=
  ∃ τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ), Gauge.IsTransport A τ ∧
    (∀ (z : ℂ) (hz : z ∈ domain),
      (τ.toFun (B.fibreLoop hz) : Matrix (Fin 2) (Fin 2) ℂ) = (-1) ^ d.1) ∧
    ∀ i, Matrix.trace (τ.toFun (B.ringLoop i) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * Gauge.SeifertLeadingTerm.halfTrace (fun i => (β i).toNat) (fun i => -α i) d.2 i : ℝ)

end Manifold3.SeifertBlocks
