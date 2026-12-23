/-
The recursion for the expansion of a parametrix of a first order system in a chart.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Symbol.Dirac
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The expansion of a parametrix

For a first order system `∑ aᵢ ∂ᵢ + b` on an open subset of `ℝⁿ` the kernel of a parametrix is
expanded at the diagonal in symbols `E k y z` in the difference `z` of the two points.  Replacing
the coefficients at `y + z` by their Taylor series at `y` turns the equation into the recursion
`∑ aᵢ y ∂ᵢ (E (k+1)) = -∑ expansionTerm (j+1) (E (k-j))`, which is solvable in symbols.

## Main definitions

* `Gauge.AxelrodSinger.Parametrix.jet f j y z`: the `j`-th derivative of `f` at `y` along `z`.
* `Gauge.AxelrodSinger.Parametrix.expansionTerm`: the part of the system of order `j`.

## Main results

* `Gauge.AxelrodSinger.Parametrix.isPolySymbol_jet`: the jets are polynomial symbols.
* `Gauge.AxelrodSinger.Parametrix.iteratedDeriv_line`: the jets are the derivatives along lines.
* `Gauge.AxelrodSinger.Parametrix.exists_expansion`: the expansion exists.
-/

open Set Filter Gauge.Symbol
open scoped ContDiff Topology Nat

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {U : Set (EuclideanSpace ℝ (Fin n))}

/-- The `j`-th derivative of `f` at `y` along `z`, all the slots filled with `z`. -/
def jet (f : EuclideanSpace ℝ (Fin n) → W) :
    ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → W
  | 0 => fun y _ => f y
  | j + 1 => fun y z => fderiv ℝ (fun x => jet f j x z) y z

/-- The jets of a smooth map are polynomial symbols. -/
theorem isPolySymbol_jet (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → W}
    (hf : ContDiffOn ℝ ∞ f U) : ∀ j, IsPolySymbol U j (jet f j)
  | 0 => IsPolySymbol.const hf
  | j + 1 => (IsPolySymbol.sum Finset.univ fun i _ =>
      ((isPolySymbol_jet hU hf j).deriv_fst hU (EuclideanSpace.single i 1)).coord i).congr
        fun y _ z => by
      show _ = fderiv ℝ (fun x => jet f j x z) y z
      conv_rhs => arg 2; rw [← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr z]
      simp [map_sum]

/-- The jets are the derivatives along the lines. -/
theorem iteratedDeriv_line (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → W}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (j : ℕ) {y z : EuclideanSpace ℝ (Fin n)} {s : ℝ}, y + s • z ∈ U →
      iteratedDeriv j (fun t => f (y + t • z)) s = jet f j (y + s • z) z := by
  intro j
  induction j with
  | zero => intro y z s _; simp [jet]
  | succ j ih =>
    intro y z s hs
    have hcont : Continuous fun t : ℝ => y + t • z := by fun_prop
    have he : iteratedDeriv j (fun t => f (y + t • z)) =ᶠ[𝓝 s]
        fun t => jet f j (y + t • z) z :=
      eventually_of_mem (hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hs))
        fun t ht => ih ht
    rw [iteratedDeriv_succ, he.deriv_eq]
    have hl : HasDerivAt (fun t : ℝ => y + t • z) z s := by
      simpa using ((hasDerivAt_id s).smul_const z).const_add y
    exact (((isPolySymbol_jet hU hf j).differentiableAt_fst hU hs z).hasFDerivAt.comp_hasDerivAt
      s hl).deriv

variable {g G : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}

/-- The part of order `j` of the system `∑ aᵢ ∂ᵢ + b` at the centre `y`, acting in the vector
variable: the Taylor term of order `j` of the symbol and of order `j - 1` of `b`. -/
def expansionTerm (a : Fin n → EuclideanSpace ℝ (Fin n) → W →L[ℝ] W)
    (b : EuclideanSpace ℝ (Fin n) → W →L[ℝ] W) (j : ℕ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → W)
    (y z : EuclideanSpace ℝ (Fin n)) : W :=
  (∑ i, ((j ! : ℝ)⁻¹ • jet (a i) j y z) (fderiv ℝ (K y) z (EuclideanSpace.single i 1))) +
    (((j - 1) ! : ℝ)⁻¹ • jet b (j - 1) y z) (K y z)

variable {a : Fin n → EuclideanSpace ℝ (Fin n) → W →L[ℝ] W}
  {b : EuclideanSpace ℝ (Fin n) → W →L[ℝ] W}

/-- The part of order `j ≥ 1` raises the degree by `j - 1`. -/
theorem isSymbol_expansionTerm (hg : IsFrozenMetric U g G)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ContDiffOn ℝ ∞ b U) {j : ℕ} (hj : 1 ≤ j) {m : ℤ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → W} (hK : IsSymbol U g m K) :
    IsSymbol U g (m - 1 + j) (expansionTerm a b j K) := by
  refine IsSymbol.add (IsSymbol.sum _ fun i _ => ?_) ?_
  · exact (hK.deriv_snd hg (EuclideanSpace.single i 1)).mapPoly
      ((isPolySymbol_jet hg.isOpen (ha i) j).smul (contDiffOn_const (c := (j ! : ℝ)⁻¹)))
  · have := hK.mapPoly ((isPolySymbol_jet hg.isOpen hb (j - 1)).smul
      (contDiffOn_const (c := ((j - 1) ! : ℝ)⁻¹)))
    rwa [show m + ((j - 1 : ℕ) : ℤ) = m - 1 + j by omega] at this

/-- **The expansion exists**: from a first term of degree `1 - n` the recursion of the system
`∑ aᵢ ∂ᵢ + b` with Clifford symbol is solved by symbols of degrees `k + 1 - n`. -/
theorem exists_expansion (hg : IsFrozenMetric U g G)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hb : ContDiffOn ℝ ∞ b U)
    (hcl : ∀ y ∈ U, ∀ i j w, a i y (a j y w) + a j y (a i y w) = (-2 * G y i j) • w)
    {E₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → W}
    (hE₀ : IsSymbol U g (1 - n) E₀) :
    ∃ E : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → W, E 0 = E₀ ∧
      (∀ k : ℕ, IsSymbol U g (k + 1 - n) (E k)) ∧
      ∀ k : ℕ, ∀ y ∈ U, ∀ z, z ≠ 0 → dirac a (E (k + 1)) y z =
        -∑ j ∈ Finset.range (k + 1), expansionTerm a b (j + 1) (E (k - j)) y z :=
  exists_parametrix_seq hg ha hcl (expansionTerm a b)
    (fun _ _ _ hj hK => isSymbol_expansionTerm hg ha hb hj hK) hE₀

end Gauge.AxelrodSinger.Parametrix

end
