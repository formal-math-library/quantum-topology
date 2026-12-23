/-
When the components of chain maps vanish or are equal.
-/
import Canon.Lemmas.FloerLinks.Sweep.LoopScalar

/-!
# Components of chain maps that are zero or equal

An endomorphism of a state space that is diagonal on colourings and lowers the degree is zero.  Two
maps with one inverse on one side that go through one map are equal.

* `FoamCat.eq_of_component`: chain maps with the same components are equal.
* `FoamCat.eq_zero_of_diagonal`: **a diagonal endomorphism of negative degree is zero.**
* `FoamCat.eq_of_eq_comp`, `FoamCat.eq_of_eq_comp'`: maps with one inverse through one map.
-/

open GlFoam GlFoam.FoamBetween FloerLinks FloerLinks.RootValue FloerLinks.Monochrome
open FloerLinks.Sweep

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section Inverse

variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
  [Module.Finite R X]

/-- Maps with one left inverse that go through one map are equal. -/
theorem eq_of_eq_comp {c f f' : X →ₗ[R] Y} {g : Y →ₗ[R] X} {φ φ' : X →ₗ[R] X} (h : f = c.comp φ)
    (h' : f' = c.comp φ') (e : g.comp f = .id) (e' : g.comp f' = .id) : f = f' := by
  subst h h'
  have hi : Function.Injective (g.comp c) := OrzechProperty.injective_of_surjective_endomorphism _
    fun x => ⟨φ x, LinearMap.congr_fun e x⟩
  rw [show φ = φ' from LinearMap.ext fun x => hi ((LinearMap.congr_fun e x).trans
    (LinearMap.congr_fun e' x).symm)]

/-- Maps with one right inverse that go through one map are equal. -/
theorem eq_of_eq_comp' {c g g' : Y →ₗ[R] X} {f : X →ₗ[R] Y} {χ χ' : X →ₗ[R] X} (h : g = χ.comp c)
    (h' : g' = χ'.comp c) (e : g.comp f = .id) (e' : g'.comp f = .id) : g = g' := by
  subst h h'
  have hi : Function.Injective χ := OrzechProperty.injective_of_surjective_endomorphism _
    fun x => ⟨c (f x), LinearMap.congr_fun e x⟩
  have hs : ∀ x, c (f (χ x)) = x := fun x => hi (LinearMap.congr_fun e (χ x))
  rw [show χ = χ' from LinearMap.ext fun x => by
    conv_lhs => rw [← hs x]
    conv_rhs => rw [← hs x]
    exact (LinearMap.congr_fun e (χ x)).trans (LinearMap.congr_fun e' (χ x)).symm]

end Inverse

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {f g : GradedChainMap N D D' d}

/-- **Chain maps with the same components are equal.** -/
theorem eq_of_component (h : ∀ r r', f.component r r' = g.component r r') : f = g := by
  have e : f.toFun = g.toFun := funext (component_ext h)
  cases f
  cases g
  cases e
  rfl

/-- **An endomorphism of negative degree that is diagonal on colourings is zero.** -/
theorem eq_zero_of_diagonal {r : D.State} {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D.resolution r)} (h : ∀ γ γ', mapEntries φ γ γ' ≠ 0 → γ = γ')
    (hd : d < 0) (hdeg : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ x ∈ StateSpace.part N ℤ (D.resolution r) (j + d)) : φ = 0 := by
  classical
  let g : ColourFunction N (D.resolution r) := fun γ =>
    if hγ : γ ∈ (D.resolution r).colourings N then mapEntries φ ⟨γ, hγ⟩ ⟨γ, hγ⟩ else 0
  have val : ∀ (v : StateSpace N ℤ (D.resolution r)) γ,
      stateVector N D r (φ v) γ = stateVector N D r v γ * g γ := by
    intro v γ
    by_cases hγ : γ ∈ (D.resolution r).colourings N
    · rw [stateVector_map φ v ⟨γ, hγ⟩, Finset.sum_eq_single ⟨γ, hγ⟩
        (fun δ _ hδ => by rw [by_contra fun q => hδ (h _ _ q), mul_zero]) (by simp)]
      simp [g, hγ]
    · have hc : ¬(D.resolution r).IsColouring γ := fun hc =>
        hγ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      rw [eq_zero_of_mem_colourLattice (stateVector_mem _) hc,
        eq_zero_of_mem_colourLattice (stateVector_mem _) hc, zero_mul]
  have hM : PairsInDegree (colourBlock (Matrix.diagonal g)) d := by
    refine pairsInDegree_colourBlock fun F G hF hG => ?_
    refine ⟨StateSpace.pairingWith N ℤ G (φ (StateSpace.foamClass N ℤ F)), ?_, fun s hs => ?_⟩
    · obtain ⟨y, hy⟩ := classOfVector_surjective (φ (StateSpace.foamClass N ℤ F))
      have e : y.1 = Matrix.vecMul (colourVector N F) (Matrix.diagonal g) := funext fun γ => by
        have := val (StateSpace.foamClass N ℤ F) γ
        rw [← hy, stateVector_classOfVector, ← classOfVector_colourVector,
          stateVector_classOfVector] at this
        rw [this, Matrix.vecMul_diagonal]
      rw [← hy, pairingWith_classOfVector, e]
    · rw [StateSpace.two_mul_degree_eq_of_mem_part N ℤ (hdeg (F.toDecoratedFoam.degree N) _
        (Submodule.subset_span ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hF, by simp,
          one_smul _ _⟩)) G hG (MvPolynomial.mem_support_iff.1 hs)]
  rw [colourBlock, Matrix.submatrix_diagonal _ _ Subtype.val_injective] at hM
  have hg := hM.diagonal_eq_zero (D.hasIntegralSplitting_resolution N r) hd
  refine LinearMap.ext fun v => stateVector_injective (funext fun γ => ?_)
  rw [val, LinearMap.zero_apply, map_zero, Pi.zero_apply]
  by_cases hγ : γ ∈ (D.resolution r).colourings N
  · rw [show g γ = 0 from congrFun hg ⟨γ, hγ⟩, mul_zero]
  · simp [g, hγ]

end FoamCat
