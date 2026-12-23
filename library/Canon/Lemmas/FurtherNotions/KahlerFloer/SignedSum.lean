/-
The signed number of strips of a Floer complex as a sum of signs.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.SignedComplex

/-!
# The signed number of strips

## Main results

* `FurtherNotions.KahlerFloer.exists_signedCount_eq_sum`
-/

open Set EmbeddedKahler HeegaardFloer
open KhovanovStudies.SymplecticKhovanov (diskSign_eq_zero)
open scoped Manifold

namespace FurtherNotions.KahlerFloer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Y L₀ L₁ : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} {D : FloerData Y η L₀ θ₀ L₁ θ₁}
  (o : CoherentOrientation {D.J} D.firstSet D.secondSet)

/-- **The signed number of strips is the sum of the signs of the rigid strips.** -/
theorem exists_signedCount_eq_sum (x y : D.Generator) :
    ∃ ε : Set C(Metric.closedBall (0 : ℂ) 1, D.M) → ℤ,
      (∀ O ∈ rigidStrips D.J D.firstSet D.secondSet x.1 y.1, ε O = 1 ∨ ε O = -1) ∧
        o.signedCount D.J x y (fun _ => True) =
          ∑ᶠ O ∈ rigidStrips D.J D.firstSet D.secondSet x.1 y.1, ε O := by
  classical
  have hfin : (rigidStrips D.J D.firstSet D.secondSet x.1 y.1).Finite :=
    finite_rigidStrips D x.2 y.2
  have hmem : ∀ {φ O}, o.diskSign (x := x) (y := y) D.J φ O ≠ 0 →
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) D.J D.firstSet D.secondSet x.1 y.1 φ := by
    intro φ O h
    by_contra h'
    exact h (by simp [CoherentOrientation.diskSign, CoherentOrientation.HasDiskSign, h'])
  have hφ : ∀ O, (Function.support fun φ => o.diskSign (x := x) (y := y) D.J φ O).Subsingleton :=
    fun O φ h ψ h' => FloerAnalysis.Stab.eq_of_mem_unparametrizedModuli (hmem h) (hmem h')
  refine ⟨fun O => ∑ᶠ φ, o.diskSign (x := x) (y := y) D.J φ O, fun O hO => ?_, ?_⟩
  · obtain ⟨φ, h, -⟩ := id hO
    have h1 := signsEveryStrip o x y φ O h hO
    have h2 : ∑ᶠ ψ, o.diskSign (x := x) (y := y) D.J ψ O = o.diskSign D.J φ O :=
      finsum_eq_single _ φ fun ψ hψ => by_contra fun h' => hψ (hφ O h' (by
        rcases h1 with h1 | h1 <;> simp [h1]))
    exact h1.imp h2.trans h2.trans
  · refine (finsum_congr fun φ => (if_pos trivial).trans ?_).trans ((finsum_sum_comm _
      (o.diskSign (x := x) (y := y) D.J) fun O _ => (hφ O).finite).trans
        (finsum_mem_eq_finite_toFinset_sum _ hfin).symm)
    refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun O => and_congr_left fun h => ?_)
    rw [Finset.mem_coe, hfin.mem_toFinset]
    exact ⟨fun _ => by_contra fun h' => h (diskSign_eq_zero o h'), fun _ => hmem h⟩

end FurtherNotions.KahlerFloer
