/-
The cellular cochain complex of a flat connection and a system of frames.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.AdjointRepresentation
import Canon.Lemmas.Gauge.MilnorTorsion.CellMatrix
import Canon.Lemmas.Gauge.MilnorTorsion.CoverFrames
import Canon.Lemmas.Gauge.MilnorTorsion.DeckHolonomy
import Canon.Lemmas.Gauge.MilnorTorsion.Holonomy

/-!
# The cellular cochains of a flat connection

Let `A` be a flat connection of a compact group of unitary matrices on a triangulated manifold, with
holonomy `ρ`.  The cellular cochains with coefficients in the adjoint representation of `ρ`, in the
basis given by lifts of the simplices and an orthonormal basis of the Lie algebra, are the cochains
of a system of frames.

## Main results

* `Gauge.exists_coverTransport`
* `Gauge.exists_isFrameSystem_faceBasis`
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator
open Set AlgebraicTopology EquivariantCochains Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n r : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M X : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace X] {p : X → M} {Γ : Type} [Group Γ] [MulAction Γ X]

/-- The matrix of the adjoint representation in an orthonormal basis. -/
theorem toMatrix_conjRepresentation
    {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) (ρ : Γ →* G) (γ : Γ) (a : G.units)
    (ha : (ρ γ : Matrix (Fin n) (Fin n) ℂ) = a.1.1) :
    LinearMap.toMatrix v v (conjRepresentation ρ γ) =
      Matrix.of fun i j => B (v i) (a.1.1 * v j * a.1⁻¹.1) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.of_apply]
  have hinv : (ρ γ⁻¹ : Matrix (Fin n) (Fin n) ℂ) = a.1⁻¹.1 := by
    refine Eq.symm (Units.inv_eq_of_mul_eq_one_right ?_)
    rw [← ha, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one, Submonoid.coe_one]
  have h1 := coe_conjRepresentation_apply ρ γ (v j)
  rw [ha, hinv] at h1
  rw [← h1]
  set Z := conjRepresentation ρ γ (v j)
  have h : ∑ l, v.repr Z l • (v l : Matrix (Fin n) (Fin n) ℂ) = Z := by
    refine Eq.trans ?_ (congrArg Subtype.val (v.sum_repr Z))
    rw [Submodule.coe_sum]
    rfl
  rw [← h, bilin_sum_smul hv]

omit [T2Space M] in
/-- **The parallel transport on a simply connected covering.**  A flat connection of a compact group
has on a simply connected covering a parallel transport `P` from a point `e₀`, with values in the
group: the holonomy along the image of a path from `a` to `b` is `P(a)⁻¹ P(b)`. -/
theorem exists_coverTransport [CompactSpace M] [SimplyConnectedSpace X] {A : Connection I M G}
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)))
    (hA : A.IsFlat) (hp : Continuous p) (e₀ : X) :
    ∃ (τ : PathTransport M G.units) (P : X → G.units),
      IsUnitTransport A (τ.map G.units.subtype) ∧ P e₀ = 1 ∧
      (∀ {a b : X} (c : Path a b), τ.toFun (c.map hp) = (P a)⁻¹ * P b) ∧
      ∀ {a b : X} (c : Path a b), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c.map hp).extend (Icc 0 1) →
        A.HasHolonomyAlong (c.map hp).extend ((P a)⁻¹ * P b).1.1 := by
  obtain ⟨τ, hτ⟩ := exists_isUnitTransport_units hG hc A hA
  obtain ⟨P, h1, hP⟩ := τ.exists_coverPotential hp e₀
  refine ⟨τ, P, hτ, h1, hP, fun c hcs => ?_⟩
  have hex : ∀ z : M, ∃ (U : Set M) (h : M → (Matrix (Fin n) (Fin n) ℂ)ˣ),
      IsOpen U ∧ z ∈ U ∧ IsUnitPrimitiveOn A U h := fun z => by
    obtain ⟨U, h, hU, hz, hh⟩ := exists_isUnitPrimitiveOn_units hG hc A hA z
    exact ⟨U, _, hU, hz, hh⟩
  rw [← hP c]
  exact hτ.hasHolonomyAlong hex _ hcs

omit [T2Space M] in
/-- The holonomy representation of a flat connection at a covering transformation `γ` is the value
at `γ e₀` of the parallel transport from `e₀`. -/
theorem coe_holonomy_eq_coverTransport [CompactSpace M] [SimplyConnectedSpace X]
    {A : Connection I M G} (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hA : A.IsFlat)
    {τ : PathTransport M G.units} (hτ : IsUnitTransport A (τ.map G.units.subtype))
    (hp : IsQuotientCoveringMap p Γ) {x₀ : M} (e₀ : p ⁻¹' {x₀}) {P : X → G.units} (h1 : P e₀ = 1)
    (hP : ∀ {a b : X} (c : Path a b), τ.toFun (c.map hp.continuous) = (P a)⁻¹ * P b)
    {ρ : FundamentalGroup M x₀ →* G} (hρ : A.HasHolonomy x₀ ρ) (γ : Γ) :
    (ρ ((hp.deckEquiv e₀).symm γ) : Matrix (Fin n) (Fin n) ℂ) = (P (γ • e₀.1)).1.1 := by
  obtain ⟨c, hcγ, hc'⟩ := PathTransport.coverPotential_smul_eq hp e₀ h1 hP γ
  have h2 := hτ.coe_fromPath_eq_inv hG hc hA hρ c
  set ℓ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)
  have h3 : (ρ ℓ : Matrix (Fin n) (Fin n) ℂ) * ρ ℓ⁻¹ = 1 := by
    rw [← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one, Submonoid.coe_one]
  rw [h2] at h3
  rw [hcγ, ← hc']
  have h4 := congrArg ((τ.toFun c).1.1 * ·) h3
  simpa [← mul_assoc] using h4

/-- **The cellular cochains of a flat connection are the cochains of a system of frames.**  Let `P`
be the parallel transport on the universal covering.  For lifts `f` of the cells and an orthonormal
basis `v` of the Lie algebra there is a system of frames, on the lifted simplices `P⁻¹ v_j P`, such
that the coboundary has in the basis of the cellular cochains given by `f` and `v` the matrix of
this system. -/
theorem exists_isFrameSystem_faceBasis [PathConnectedSpace X] {A : Connection I M G}
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)))
    (hB : IsInvariantInnerProduct G B) (hA : A.IsFlat) (hp : IsQuotientCoveringMap p Γ)
    {τ : PathTransport M G.units} (hτ : IsUnitTransport A (τ.map G.units.subtype)) {P : X → G.units}
    {e₀ : X} (h1 : P e₀ = 1)
    (hP : ∀ {a b : X} (c : Path a b), τ.toFun (c.map hp.continuous) = (P a)⁻¹ * P b) {ρ : Γ →* G}
    (hρ : ∀ γ : Γ, (ρ γ : Matrix (Fin n) (Fin n) ℂ) = (P (γ • e₀)).1.1)
    (T : TriangulationB M) {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0)
    (f : @Topology.CWComplex.FundamentalFamily X M _ _ T.cwComplex p) :
    ∃ (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ),
      IsFrameSystem A B T e g ∧
      (∀ q (s : T.Simplex q) (x : stdSimplex ℝ (Fin (q + 1))), (∀ i, x i ≠ 0) → ∀ j,
        e s.1 j (s.toSingular x) =
          (P (liftSimplex f q s x)).1⁻¹.1 * v j * (P (liftSimplex f q s x)).1.1) ∧
      ∀ q φ, (faceBasis hp (conjRepresentation ρ) v f (q + 1)).equivFun ((complex _
          (@Topology.CWComplex.coveringCellularChainComplex X M _ _ _ T.cwComplex p Γ _ _ hp)).d
            q (q + 1) φ) =
        coboundary (faces T) g (q + 1) q *ᵥ (faceBasis hp _ v f q).equivFun φ := by
  have : CompactSpace M := T.toHomeomorph.compactSpace (X := T.complex.stdRealization)
  obtain ⟨e, g, hFS, he, hg⟩ := hτ.exists_isFrameSystem_lift hG hc hB hA hv hp h1 hP
    (apply_liftSimplex f)
  refine ⟨e, g, hFS, he, fun q φ => faceBasis_equivFun_d hp _ v f (fun q s i γ hγ => ?_) q φ⟩
  rw [hg q s i γ hγ]
  exact (toMatrix_conjRepresentation hv _ γ (P (γ • e₀)) (hρ γ)).symm

end Gauge
