/-
The Reidemeister torsion of a flat connection as Milnor's torsion of its cellular cochain complex.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.CellularCochains
import Canon.Lemmas.Gauge.TorsionInvariance.Proofs.Invariance

/-!
# The Reidemeister torsion of a flat connection is Milnor's torsion

Let `A` be a flat connection of a compact group of unitary matrices on a closed 3-manifold `M`, and
`K` a smooth triangulation of `M`.  The cochains of `K` with values in the Lie algebra have a basis
given by one oriented lift of every simplex to the universal covering and an orthonormal basis of the
Lie algebra.  Milnor's torsion of the cellular cochain complex in this basis is the Reidemeister
torsion of `A`.

* `Gauge.adjointCellBasis hp e₀ ρ f o v`: the basis of the cochains.
* `Gauge.isReidemeisterTorsion_iff_isMilnorTorsion`: the two torsions agree.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Topology.CWComplex Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n r : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {M X : Type} [TopologicalSpace M]
  [T2Space M] [TopologicalSpace X] [SimplyConnectedSpace X] {p : X → M} {Γ : Type} [Group Γ]
  [MulAction Γ X] {K : TriangulationB M}

/-- The **basis of the cellular cochains** with values in the Lie algebra, `C^q(K; g_A)`: every
simplex is lifted to the universal covering (`f`), oriented (`o`), and paired with the vectors of a
basis `v` of the Lie algebra.  The cochain of `(s, j)` has the value `v j` at the lift of `s` and
vanishes at the lifts of the other simplices. -/
def adjointCellBasis (hp : IsQuotientCoveringMap p Γ) {x₀ : M} (e₀ : p ⁻¹' {x₀})
    (ρ : FundamentalGroup M x₀ →* G) (f : @FundamentalFamily X M _ _ K.cwComplex p)
    (o : ∀ q, K.Simplex q → ℤˣ) (v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G)))
    (q : ℕ) : Module.Basis (K.Simplex q × Fin r) ℝ ((adjointCochains K hp e₀ ρ).X q) :=
  letI := K.cwComplex
  EquivariantCochains.basis _
    ((f.cellularBasis hp (fun q s => o q s.down) q).reindex Equiv.ulift) v

/-- **The Reidemeister torsion of a flat connection is Milnor's torsion of its cellular cochain
complex.**  Let `A` be a flat connection on a closed 3-manifold `M`, with holonomy `ρ` in a compact
group `G` of unitary matrices, and `B` an invariant inner product of the Lie algebra.  For every
smooth triangulation `K` of `M`, the number `t` is the torsion of `A` in the bases `h` of
`H^q(M, d_A)` exactly when it is Milnor's torsion of the cellular cochain complex `C*(K; g_A)` in the
basis of the lifted cells `f` with orientations `o`, paired with a `B`-orthonormal basis `v` of the
Lie algebra, read in the bases `h` through the de Rham isomorphisms `Φ`. -/
theorem isReidemeisterTorsion_iff_isMilnorTorsion [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {A : Connection (𝓡 3) M G} (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hA : A.IsFlat) (hK : K.IsOfClass (𝓡 3) 1) {hp : IsQuotientCoveringMap p Γ} {x₀ : M}
    {e₀ : p ⁻¹' {x₀}} {ρ : FundamentalGroup M x₀ →* G} (hρ : A.HasHolonomy x₀ ρ)
    {Φ : ∀ q, A.twistedCohomology q ≃ₗ[ℝ] (adjointCochains K hp e₀ ρ).homology q}
    (hΦ : IsDeRhamIsomorphism A K hp e₀ ρ Φ) (f : @FundamentalFamily X M _ _ K.cwComplex p)
    (o : ∀ q, K.Simplex q → ℤˣ) {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) :
    IsReidemeisterTorsion A B h t ↔ Torsion.IsMilnorTorsion (adjointCochains K hp e₀ ρ)
      (adjointCellBasis hp e₀ ρ f o v) (fun q => (h q).map (Φ q)) t := by
  have : CompactSpace M := K.toHomeomorph.compactSpace (X := K.complex.stdRealization)
  have : ConnectedSpace M := hp.surjective.connectedSpace hp.continuous
  obtain ⟨e, g, hFS, hiff⟩ :=
    exists_isFrameSystem_iff_isMilnorTorsion hG hc hB hA hK hρ hΦ hv f fun q s => o q s.down
  exact (isReidemeisterTorsion_iff_of_isFrameSystem hG hc hB hA h hFS t).trans (hiff h t)

end Gauge
