/-
The torsion of the classes of flat connections on Seifert blocks.
-/
import Canon.Lemmas.Gauge.SeifertLeadingTerm.BlockLoops
import Canon.Lemmas.Gauge.SeifertLeadingTerm.TorsionValue
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.NoFixedVector
import Canon.Lemmas.Manifold3.SeifertBlocks.Cells.Capped

/-!
# The torsion of the classes on Seifert blocks

On the cells with enough steps on the boundary tori the torsion of a flat connection with the
data of a class is read, so its square root is the amplitude of the class.

* `Manifold3.SeifertBlocks.exists_mid`: enough steps.
* `Manifold3.SeifertBlocks.exists_isReidemeisterTorsion_of_hasFibreData`: the torsion.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks

open Gauge Gauge.SeifertTorsion Gauge.SeifertLeadingTerm Gauge.IsReidemeisterTorsion

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

omit [T2Space M] [CompactSpace M] in
/-- A turn has enough steps for the three slopes. -/
theorem exists_mid (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) :
    ∃ (n : ℕ) (mid : Fin (n + 1)), 2 * (mid : ℕ) = n + 1 ∧
      ∀ i, (B.endSlope hβ i).width ≤ ((mid : ℕ) : ℤ) := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ, ∀ i, ((B.endSlope hβ i).width).natAbs ≤ W :=
    ⟨_, fun i => Finset.le_sup (f := fun i => ((B.endSlope hβ i).width).natAbs) (Finset.mem_univ i)⟩
  refine ⟨2 * W + 1, ⟨W + 1, by omega⟩, by show 2 * (W + 1) = _; ring, fun i => ?_⟩
  show (B.endSlope hβ i).width ≤ ((W + 1 : ℕ) : ℤ)
  have := hW i
  omega

/-- **The torsion of a class.**  An irreducible flat connection with the data of a class has, for
every invariant inner product, a torsion whose square root is the amplitude of the class. -/
theorem exists_isReidemeisterTorsion_of_hasFibreData [ConnectedSpace M]
    (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
    {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hirr : A.IsIrreducible) {d : ℕ × (Fin 3 → ℕ)}
    (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i)) (hdata : B.HasFibreData A d)
    {B' : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hB' : IsInvariantInnerProduct (specialUnitaryGroup (Fin 2) ℂ) B')
    (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) :
    ∃ t, IsReidemeisterTorsion A B' h t ∧
      Real.sqrt t = amplitude (fun i => (β i).toNat) d := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨τ, hτ, hfibre, hring⟩ := hdata
  have hAd : ∀ (z : ℂ) (hz : z ∈ domain),
      adjointMatrix (τ.toFun (B.fibreLoop hz) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := fun z hz => by
    refine adjointMatrix_eq_one _ ?_
    rw [hfibre z hz]
    rcases Nat.even_or_odd d.1 with he | he
    · rw [he.neg_one_pow, Matrix.trace_one]
      norm_num
    · rw [he.neg_one_pow, Matrix.trace_neg, Matrix.trace_one]
      norm_num
  obtain ⟨n, mid, hmid, hw⟩ := B.exists_mid hβ
  exact B.exists_isReidemeisterTorsion_of_cells hβ hA hτ hd hring hB' h hmid
    (B.endSlope_le_mid hβ hw) (B.blockCellEquiv hβ hmid hw)
    (B.below_of_integerBoundary_ne_zero hβ hmid hw) fun u horth hcoc hpath =>
      { fibre := B.fibreTransport_block hβ hmid hw hpath hAd
        circle := B.exists_circleTransport_block hβ hmid hw hpath
        fixed := fun w hfix => eq_zero_of_forall_edgeTransport hA hirr hτ
          (B.blockCellEquiv hβ hmid hw) hmid (B.below_of_integerBoundary_ne_zero hβ hmid hw)
          (fun c c' _ => horth c c') hcoc hpath w hfix ((0, 0), 0) }

end Manifold3.SeifertBlocks
