/-
Real algebraic sets and their open subsets have small cones.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.SmallCones
import Canon.Lemmas.RealAlgebraic.AlgebraicSet

/-!
# Small cones in real algebraic sets

A real algebraic set is a neighbourhood retract of a vector space, and so it has small cones.

## Main results

* `FurtherNotions.WeightFiltration.isRetractChart_of_isEmbedding`: an open set that is embedded as an
  open subset of a neighbourhood retract is one.
* `FurtherNotions.WeightFiltration.isRetractChart_univ_of_isOpenEmbedding`,
  `FurtherNotions.WeightFiltration.nonempty_smallCones_of_isOpenEmbedding`: the same for the open
  subsets of a real algebraic set.
-/

open Topology

namespace FurtherNotions.WeightFiltration

variable {T : Type} [TopologicalSpace T] {n : ℕ} {φ : T → Fin n → ℝ} {A O : Set (Fin n → ℝ)}

/-- An open set that is embedded as an open subset of a neighbourhood retract is a retract of an
open set of a vector space. -/
theorem isRetractChart_of_isEmbedding {U : Set T} (hU : IsOpen U) (hU' : U.Nonempty)
    (hφ : IsEmbedding (U.domRestrict φ)) (hA : RealAlgebraic.IsNbhdRetract A) (hO : IsOpen O)
    (hφU : φ '' U = O ∩ A) : IsRetractChart U := by
  obtain ⟨V, hV, hAV, r, hr, hrA, hr'⟩ := hA
  have : Nonempty U := hU'.to_subtype
  let g (z : Fin n → ℝ) : U := Function.invFun (U.domRestrict φ) (r z)
  have hg (z) (hz : z ∈ V ∩ r ⁻¹' O) : U.domRestrict φ (g z) = r z := by
    obtain ⟨x, hx, hxz⟩ := hφU.ge ⟨hz.2, hrA hz.1⟩
    exact Function.invFun_eq ⟨⟨x, hx⟩, hxz⟩
  refine ⟨hU, n, φ, V ∩ r ⁻¹' O, fun z => g z,
    continuousOn_iff_continuous_domRestrict.2 hφ.continuous,
    hr.isOpen_inter_preimage hV hO, continuous_subtype_val.comp_continuousOn
      (hφ.isInducing.continuousOn_iff.2 ((hr.mono Set.inter_subset_left).congr hg)),
    fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hφU.le ⟨x, hx, rfl⟩
  have h3 : r (φ x) = φ x := hr' h2
  exact ⟨⟨hAV h2, by rwa [Set.mem_preimage, h3]⟩, congrArg Subtype.val
    ((congrArg (Function.invFun (U.domRestrict φ)) h3).trans
      (Function.leftInverse_invFun hφ.injective ⟨x, hx⟩))⟩

variable {P : Finset (MvPolynomial (Fin n) ℝ)}
  {ψ : T → {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0}}

/-- A space that is embedded as an open subset of a real algebraic set is a retract of an open set
of a vector space. -/
theorem isRetractChart_univ_of_isOpenEmbedding [Nonempty T] (hψ : IsOpenEmbedding ψ) :
    IsRetractChart (Set.univ : Set T) := by
  obtain ⟨O, hO, hOψ⟩ := isOpen_induced_iff.1 hψ.isOpen_range
  let φ (x : T) : Fin n → ℝ := ψ x
  have hφ : IsEmbedding φ := IsEmbedding.subtypeVal.comp hψ.isEmbedding
  refine isRetractChart_of_isEmbedding (φ := φ) isOpen_univ Set.univ_nonempty
    (hφ.comp IsEmbedding.subtypeVal) (RealAlgebraic.isNbhdRetract_zeroSet P) hO ?_
  rw [Set.image_univ, Set.inter_comm, ← Subtype.image_preimage_coe, hOψ, ← Set.range_comp]
  rfl

/-- A space that is embedded as an open subset of a real algebraic set has small cones. -/
theorem nonempty_smallCones_of_isOpenEmbedding (hψ : IsOpenEmbedding ψ) :
    Nonempty (SmallCones (Set.univ : Set T)) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨⟨fun _ b => isEmptyElim b, ∅, fun b => isEmptyElim b, fun _ b => isEmptyElim b,
      fun b => isEmptyElim b, fun _ b => isEmptyElim b, fun _ _ => ⟨∅, fun b => isEmptyElim b,
        fun _ b => isEmptyElim b⟩⟩⟩
  · exact (isRetractChart_univ_of_isOpenEmbedding hψ).nonempty_smallCones

end FurtherNotions.WeightFiltration
