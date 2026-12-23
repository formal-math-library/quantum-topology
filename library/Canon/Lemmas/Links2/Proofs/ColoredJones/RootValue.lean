import Canon.ColoredJones.RootOfUnityValue
import Canon.Lemmas.ColoredJones.OfLink
import Canon.QuantumHyperbolic.StateSum.JonesValue

/-!
# The coloured Jones value of a link and of a braid word

The number `QuantumHyperbolic.jonesValue L N` with which quantum hyperbolic invariants are compared
belongs to a link of the 3-sphere, and the official `ColoredJones.jonesValueAtRoot N m w` to a word
of braids on `m` strands.  They agree for every link with at least one component and every word
whose closure is the link, and every link has such a word.

## Main statements

* `Published2.Links.ColoredJones.jonesValue_eq_jonesValueAtRoot`
* `Published2.Links.ColoredJones.exists_jonesValue_eq`
-/

open scoped Manifold

namespace Published2.Links.ColoredJones

variable {k : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}

/-- For every braid word whose closure is the link `L`, up to isotopy in the 3-sphere, the coloured
Jones value of the link at the `N`-th root of unity is the official value of the word. -/
theorem jonesValue_eq_jonesValueAtRoot {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) (N : ℕ) :
    QuantumHyperbolic.jonesValue L N = ColoredJones.jonesValueAtRoot N m w := by
  rw [QuantumHyperbolic.jonesValue, ColoredJones.eval₂_ofLink h hL, ColoredJones.jonesValueAtRoot]
  refine congrArg (fun u => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u _) (Units.ext ?_)
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, ← Complex.exp_neg, neg_div]

variable (L) in
/-- Every link of the 3-sphere with at least one component is the closure of a braid word, which has
the same values. -/
theorem exists_jonesValue_eq : ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool))
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)),
    Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀ ∧ L₀.toSphere.IsotopicB L ∧
      ∀ N, QuantumHyperbolic.jonesValue L N = ColoredJones.jonesValueAtRoot N m w := by
  obtain ⟨L₀, hL₀⟩ := Knot.Link.exists_isotopic_toSphere L
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk L₀
  exact ⟨m, w, L₀, hw, hL₀.symm, jonesValue_eq_jonesValueAtRoot hw hL₀.symm⟩

end Published2.Links.ColoredJones
