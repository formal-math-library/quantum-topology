/-
Vacua without common zero.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Maps
import Canon.Lemmas.FurtherProofs.LaszloTheta.Values

/-!
# Vacua without common zero

At every level above a bound that depends only on the curve and on `N`, the vacua have no common
zero at the orbit vectors of the words that glue flat unitary bundles of rank `N`.

## Main results

* `LaszloTheta.IsGoodDegree.exists_apply_ne_zero`.
-/

noncomputable section

open Filter Topology
open scoped MatrixGroups
open FlatConnection LaszloLoops Module QuantumRep.SUn UpperHalfPlane

namespace LaszloTheta

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {N n r : ℕ}

/-- The bound for the level. -/
def levelBound (h : SurfaceGroupExtension g →* SL(2, ℝ)) (N n : ℕ) : ℕ :=
  N ^ 2 * n + 2 * (N * functionCount h n) ^ 3 + (N * functionCount h n) ^ 2 + (N + 1) * n

/-- **Conditions at points that no sections satisfy**, for finitely many irreducible unitary bundles
at once; the subspace of the conditions is complementary to the vectors of power series. -/
theorem IsGoodDegree.exists_isCompl (hn : IsGoodDegree h N n) (hN : 1 ≤ N)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    (hr : levelBound h N n < r) {J : Type*} [Finite J] (S : J → IrreducibleSystem g N) :
    ∃ x : Fin (r * functionCount h n) → ℍ, InDifferentOrbits h x ∧
      (∀ j i z, valueRank (polarSections h (S j).system n) z ≤
        valueRank (polarSections h (S j).system n) (x i)) ∧
      ∃ lam : Fin (r * functionCount h n) → Fin r → ℂ,
        IsCompl (conditionSpace h n x lam) (regularSeries (Fin r) 0) ∧
          (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam).ker = ⊥ ∧
            ∀ j, (sectionEquations h (S j).system n x lam).ker = ⊥ := by
  let S' : Option J → IrreducibleSystem g N := fun o =>
    o.elim ⟨1, fun _ => 1, hN, fun _ => one_mem _, isIrreducibleSystem_one _⟩ S
  obtain ⟨x, hx, hmax⟩ := hn.exists_points (r * functionCount h n) (fun j => (S' j).rank_le)
    (fun j => (S' j).unitary) fun j => (S' j).irreducible
  have hsub : Subsingleton (polarSections h (fun _ => (1 : Matrix (Fin 0) (Fin 0) ℂ)) n) :=
    ⟨fun f f' => Subtype.ext (funext fun z => Subsingleton.elim _ _)⟩
  obtain ⟨lam, -, hker⟩ := hn.exists_covectors rfl hr hx (fun j => (S' j).rank_le)
    (fun j => (S' j).unitary) (fun j => (S' j).irreducible) hmax (Nat.zero_le N)
    (R₀ := fun _ => 1) (by simp [Module.finrank_zero_of_subsingleton])
    fun j F hF => absurd (Subsingleton.elim F 0) hF
  exact ⟨x, hx, fun j => hmax (some j), lam, hn.isCompl_conditionSpace hN hI rfl hx.1 (hker none),
    hker none, fun j => hker (some j)⟩

/-- **The vacua have no common zero** at the orbit vectors of the words that glue flat unitary
bundles, at every level above a bound. -/
theorem IsGoodDegree.exists_apply_ne_zero {hN : 2 ≤ N} (hn : IsGoodDegree h N n)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    (hr : levelBound h N n < r)
    {Φ : Submodule ℂ (Fin r → LaurentSeries ℂ) → Module.Dual ℂ (vacuumModule hN r)}
    (hΦ : IsThetaForm hN r Φ) {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin N) ℂ) {w : List (RootFactor N)}
    (hw : IsGluingOf h R w) :
    ∃ φ ∈ vacuaFibre hN r h, φ (loopOrbitVector hN r w) ≠ 0 := by
  obtain ⟨D⟩ := nonempty_unitaryDecomposition hR
  obtain ⟨x, hx, -, lam, hW, -, hker⟩ := hn.exists_isCompl (Nat.le_of_succ_le hN) hI hr
      D.constituent
  exact ⟨_, hΦ.mem_vacuaFibre hW fun f c hf hc v hv => smul_mem_conditionSpace hf hc hv,
    hΦ.apply_ne_zero hI hw hx.1 hW (D.ker_sectionEquations_eq_bot hR hker)⟩

end LaszloTheta
