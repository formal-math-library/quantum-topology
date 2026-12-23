import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Trisection.InvariantValue
import Canon.Trisection.Proofs
import Canon.Trisection.Proofs.Loose.RegularInput

/-!
# The trisection invariant, as printed

The invariance theorem of Chaidez, Cotler and Cui, *4-Manifold invariants from Hopf algebras*, and
its corollary, for an involutory Hopf triplet over any field of characteristic zero and any unit
`ξ` whose cube is the bracket of the standard stabilising diagram: `ξ^(-g)` times the trisection
bracket of a diagram does not change under isotopies and trisection moves, and it is an invariant
of the oriented 4-manifold.

## Main results

* `FurtherProofs.invariantValueAt_eq_of_isMove`: invariance under isotopies and moves.
* `FurtherProofs.invariantValueAt_eq_of_isDiagramOf`: diagrams of diffeomorphic 4-manifolds.
* `FurtherProofs.existsUnique_isInvariantValueAt`: the invariant of a 4-manifold.
-/

open HandleCalculus Trisection
open scoped Manifold ContDiff

namespace FurtherProofs

universe u

variable {k A B C : Type u} [Field k] [CharZero k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k} {ξ : kˣ}
  (hA : Hopf.IsInvolutory k A) (hB : Hopf.IsInvolutory k B) (hC : Hopf.IsInvolutory k C)

include hA hB hC

/-- The cotraces of an involutory triplet are an input of the value of curves. -/
theorem isBracketInput_cotraces (h : Hopf.IsTriplet P Q R) :
    IsBracketInput P Q R (Hopf.regularElement k A) (Hopf.regularElement k B)
      (Hopf.regularElement k C) :=
  ⟨h, hA, hB, hC, isCotrace_regularElement hA, isCotrace_regularElement hB,
    isCotrace_regularElement hC⟩

/-- A stabilisation does not change the trisection invariant. -/
theorem invariantValueAt_eq_of_isStabilisation {T T' : Diagram} (h : IsStabilisation T T')
    {z z' : k} (hz : IsInvariantValueAt P Q R ξ T z) (hz' : IsInvariantValueAt P Q R ξ T' z') :
    z = z' := by
  obtain ⟨ht, hξ, D, hD, rfl⟩ := hz
  obtain ⟨-, -, D', hD', rfl⟩ := hz'
  have hb := isBracketInput_cotraces hA hB hC ht
  obtain ⟨T₀, D₀, hT₀, hD₀, hmul⟩ := contraction_eq_mul_of_isStabilisation hb h hD hD'
  rw [contraction_eq_stabilising hb hT₀ hD₀] at hmul
  change D'.bracket P Q R = D.bracket P Q R * Code.stabilising.bracket P Q R at hmul
  rw [hmul, DiagramMoves.genus_eq_of_isStabilisation h, ← hξ, pow_add]
  field_simp

/-- **Invariance** (Chaidez–Cotler–Cui). The trisection invariant of an involutory Hopf triplet
with the root `ξ` is the same for two trisection diagrams related by a diffeomorphism, an isotopy
or a trisection move. -/
theorem invariantValueAt_eq_of_isMove {T T' : Diagram}
    (h : IsDiffeomorphic T T' ∨ IsIsotopic T T' ∨ IsMove T T') {z z' : k}
    (hz : IsInvariantValueAt P Q R ξ T z) (hz' : IsInvariantValueAt P Q R ξ T' z') : z = z' := by
  have hb := isBracketInput_cotraces hA hB hC hz.1
  have key : ∀ {S S' : Diagram} {w w' : k}, S.genus = S'.genus →
      (∀ (D : Code S.genus) (D' : Code S'.genus), IsCode S D → IsCode S' D' →
        D.bracket P Q R = D'.bracket P Q R) →
      IsInvariantValueAt P Q R ξ S w → IsInvariantValueAt P Q R ξ S' w' → w = w' := by
    intro S S' _ _ hg hbr hw hw'
    obtain ⟨-, -, D, hD, rfl⟩ := hw
    obtain ⟨-, -, D', hD', rfl⟩ := hw'
    rw [hbr D D' hD hD', hg]
  rcases h with h | h | h | h | h
  · exact key (DiagramMoves.genus_eq_of_isDiffeomorphic h)
      (fun _ _ hD hD' => contraction_eq_of_isDiffeomorphic hb h hD hD') hz hz'
  · exact key (DiagramMoves.genus_eq_of_isIsotopic h)
      (fun _ _ hD hD' => contraction_eq_of_isIsotopic hb h hD hD') hz hz'
  · exact key (DiagramMoves.genus_eq_of_isHandleSlide h)
      (fun _ _ hD hD' => contraction_eq_of_isHandleSlide hb
        (colourFactor_regularElement_ne_zero hA hB hC) h hD hD') hz hz'
  · exact invariantValueAt_eq_of_isStabilisation hA hB hC h hz hz'
  · exact (invariantValueAt_eq_of_isStabilisation hA hB hC h hz' hz).symm

omit hA hB hC [CharZero k] in
/-- Every balanced trisection diagram has a trisection invariant. -/
theorem exists_isInvariantValueAt (h : Hopf.IsTriplet P Q R)
    (hξ : (ξ : k) ^ 3 = Code.stabilising.bracket P Q R) (T : Diagram)
    (_hk : T.k 0 = T.k 1 ∧ T.k 1 = T.k 2) : ∃ z, IsInvariantValueAt P Q R ξ T z := by
  obtain ⟨D, hD⟩ := HandleCalculus.exists_isCode T
  exact ⟨_, h, hξ, D, hD, rfl⟩

/-- Diagrams joined by these relations have one trisection invariant. -/
theorem invariantValueAt_eq_of_eqvGen {T T' : Diagram}
    (h : Relation.EqvGen (fun S S' => IsDiffeomorphic S S' ∨ IsIsotopic S S' ∨ IsMove S S') T T')
    {z z' : k} (hz : IsInvariantValueAt P Q R ξ T z) (hz' : IsInvariantValueAt P Q R ξ T' z') :
    z = z' := by
  induction h generalizing z z' with
  | rel S S' h => exact invariantValueAt_eq_of_isMove hA hB hC h hz hz'
  | refl S =>
    exact invariantValueAt_eq_of_isMove hA hB hC (Or.inr (Or.inl (DiagramMoves.isIsotopic_refl S)))
      hz hz'
  | symm S S' _ ih => exact (ih hz' hz).symm
  | trans S S' S'' _ _ ih ih' =>
    obtain ⟨D, hD⟩ := HandleCalculus.exists_isCode S'
    obtain ⟨w, hw⟩ : ∃ w, IsInvariantValueAt P Q R ξ S' w :=
      ⟨_, hz.1, hz.2.1, D, hD, rfl⟩
    exact (ih hz hw).trans (ih' hw hz')

/-- **The trisection invariant is an oriented diffeomorphism invariant** (Chaidez–Cotler–Cui): it is
the same for all trisection diagrams of closed connected oriented 4-manifolds that are diffeomorphic
with their orientations. As in the source, the three numbers of summands of a diagram are equal. -/
theorem invariantValueAt_eq_of_isDiagramOf {X X' : Manifold.OrientedManifold.{0} (𝓡 4)}
    [CompactSpace X.carrier] [ConnectedSpace X.carrier]
    (ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier) (hψ : X.orientation.Preserves X'.orientation ψ)
    {T T' : Diagram} (hT : IsDiagramOf T X) (hT' : IsDiagramOf T' X')
    (hk : ∀ i j, T.k i = T.k j) (hk' : ∀ i j, T'.k i = T'.k j) {z z' : k}
    (hz : IsInvariantValueAt P Q R ξ T z) (hz' : IsInvariantValueAt P Q R ξ T' z') : z = z' :=
  invariantValueAt_eq_of_eqvGen hA hB hC
    (eqvGen_of_isDiagramOf (exists_isTrisection_and_stably_unique_proved X).2 ψ hψ hT hT'
      fun i j => by rw [hk i j, hk' i j]) hz hz'

/-- **The trisection invariant of a 4-manifold** (Chaidez–Cotler–Cui): for an involutory Hopf
triplet over a field of characteristic zero and a unit `ξ` whose cube is the bracket of the standard
stabilising diagram, a closed connected oriented 4-manifold has exactly one number that is
`ξ^(-g)` times the trisection bracket for each of its trisection diagrams. -/
theorem existsUnique_isInvariantValueAt (h : Hopf.IsTriplet P Q R)
    (hξ : (ξ : k) ^ 3 = Code.stabilising.bracket P Q R)
    (X : Manifold.OrientedManifold.{0} (𝓡 4)) [CompactSpace X.carrier]
    [ConnectedSpace X.carrier] :
    ∃! z : k, ∀ T : Diagram, (∀ i j, T.k i = T.k j) → IsDiagramOf T X →
      IsInvariantValueAt P Q R ξ T z := by
  obtain ⟨T, h01, h12, hT⟩ := exists_balanced_diagram X
  have hk : ∀ i j, T.k i = T.k j := by
    simp [Fin.forall_fin_succ, h01, h12]
  obtain ⟨z, hz⟩ := exists_isInvariantValueAt h hξ T ⟨h01, h12⟩
  refine ⟨z, fun T' hk' hT' => ?_, fun w hw =>
    (invariantValueAt_eq_of_eqvGen hA hB hC (.refl T) hz (hw T hk hT)).symm⟩
  obtain ⟨w, hw⟩ := exists_isInvariantValueAt h hξ T' ⟨hk' 0 1, hk' 1 2⟩
  rwa [invariantValueAt_eq_of_isDiagramOf hA hB hC (Diffeomorph.refl _ _ _)
    X.orientation.preserves_diffeomorph_refl hT hT' hk hk' hz hw]

end FurtherProofs
