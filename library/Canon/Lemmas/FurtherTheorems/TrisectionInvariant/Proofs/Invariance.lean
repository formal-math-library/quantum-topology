/-
The trisection invariant of an admissible Hopf triplet over any field.
-/
import Canon.Lemmas.FurtherTheorems.TrisectionInvariant.Admissible
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Trisection.InvariantValue
import Canon.Trisection.Proofs

/-!
# Invariance of the trisection invariant

For an involutory Hopf triplet over any field and a unit `ξ` whose cube is the bracket of the
standard stabilising diagram, `ξ^(-g)` times the trisection bracket of a diagram does not change
under diffeomorphisms, isotopies and trisection moves, and it is an invariant of the oriented
4-manifold.

## Main results

* `FurtherTheorems.TrisectionInvariant.invariantValueAt_eq_of_isMove`: invariance under isotopies
  and moves.
* `FurtherTheorems.TrisectionInvariant.invariantValueAt_eq_of_isDiagramOf`: diagrams of diffeomorphic
  4-manifolds.
-/

open HandleCalculus Trisection
open scoped Manifold ContDiff

namespace FurtherTheorems.TrisectionInvariant

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k} {ξ : kˣ}

variable (hA : Hopf.IsInvolutory k A) (hB : Hopf.IsInvolutory k B) (hC : Hopf.IsInvolutory k C)

include hA hB hC

/-- The regular elements of an admissible involutory triplet are an input of the value of curves,
and no factor of a colour is zero. -/
theorem isBracketInput_of_admissible (h : Hopf.IsTriplet P Q R)
    (hξ : (ξ : k) ^ 3 = Code.stabilising.bracket P Q R) :
    IsBracketInput P Q R (Hopf.regularElement k A) (Hopf.regularElement k B)
      (Hopf.regularElement k C) ∧
    ∀ c, colourFactor (k := k) (Hopf.regularElement k A) (Hopf.regularElement k B)
      (Hopf.regularElement k C) c ≠ 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := finrank_ne_zero_of_stabilising_bracket_ne_zero h
    (hξ ▸ pow_ne_zero 3 ξ.ne_zero)
  refine ⟨⟨h, hA, hB, hC, isCotrace_regularElement hA h₁, isCotrace_regularElement hB h₂,
    isCotrace_regularElement hC h₃⟩, fun c => ?_⟩
  fin_cases c
  · exact counit_regularElement.trans_ne h₁
  · exact counit_regularElement.trans_ne h₂
  · exact counit_regularElement.trans_ne h₃

/-- A stabilisation does not change the trisection invariant. -/
theorem invariantValueAt_eq_of_isStabilisation {T T' : Diagram} (h : IsStabilisation T T')
    {z z' : k} (hz : IsInvariantValueAt P Q R ξ T z) (hz' : IsInvariantValueAt P Q R ξ T' z') :
    z = z' := by
  obtain ⟨ht, hξ, D, hD, rfl⟩ := hz
  obtain ⟨-, -, D', hD', rfl⟩ := hz'
  have hb := (isBracketInput_of_admissible hA hB hC ht hξ).1
  obtain ⟨T₀, D₀, hT₀, hD₀, hmul⟩ := contraction_eq_mul_of_isStabilisation hb h hD hD'
  rw [contraction_eq_stabilising hb hT₀ hD₀] at hmul
  change D'.bracket P Q R = D.bracket P Q R * Code.stabilising.bracket P Q R at hmul
  rw [hmul, DiagramMoves.genus_eq_of_isStabilisation h, ← hξ, pow_add]
  field_simp

/-- **Invariance** (Chaidez–Cotler–Cui).  The trisection invariant of an involutory Hopf triplet
with the root `ξ` is the same for two trisection diagrams related by a diffeomorphism, an isotopy
or a trisection move. -/
theorem invariantValueAt_eq_of_isMove {T T' : Diagram}
    (h : IsDiffeomorphic T T' ∨ IsIsotopic T T' ∨ IsMove T T') {z z' : k}
    (hz : IsInvariantValueAt P Q R ξ T z) (hz' : IsInvariantValueAt P Q R ξ T' z') : z = z' := by
  obtain ⟨hb, hf⟩ := isBracketInput_of_admissible hA hB hC hz.1 hz.2.1
  have key : ∀ {S S' : Diagram} {w w' : k}, S.genus = S'.genus →
      (∀ (D : Code S.genus) (D' : Code S'.genus), IsCode S D → IsCode S' D' →
        D.bracket P Q R = D'.bracket P Q R) →
      IsInvariantValueAt P Q R ξ S w → IsInvariantValueAt P Q R ξ S' w' → w = w' := by
    rintro S S' _ _ hg hbr ⟨-, -, D, hD, rfl⟩ ⟨-, -, D', hD', rfl⟩
    rw [hbr D D' hD hD', hg]
  rcases h with h | h | h | h | h
  · exact key (DiagramMoves.genus_eq_of_isDiffeomorphic h)
      (fun _ _ hD hD' => contraction_eq_of_isDiffeomorphic hb h hD hD') hz hz'
  · exact key (DiagramMoves.genus_eq_of_isIsotopic h)
      (fun _ _ hD hD' => contraction_eq_of_isIsotopic hb h hD hD') hz hz'
  · exact key (DiagramMoves.genus_eq_of_isHandleSlide h)
      (fun _ _ hD hD' => contraction_eq_of_isHandleSlide hb hf h hD hD') hz hz'
  · exact invariantValueAt_eq_of_isStabilisation hA hB hC h hz hz'
  · exact (invariantValueAt_eq_of_isStabilisation hA hB hC h hz' hz).symm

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
  | trans S S' S'' h _ ih ih' =>
    obtain ⟨D, hD⟩ := HandleCalculus.exists_isCode S'
    obtain ⟨w, hw⟩ : ∃ w, IsInvariantValueAt P Q R ξ S' w :=
      ⟨_, hz.1, hz.2.1, D, hD, rfl⟩
    exact (ih hz hw).trans (ih' hw hz')

/-- **The trisection invariant is an oriented diffeomorphism invariant** (Chaidez–Cotler–Cui): it is
the same for all trisection diagrams of closed connected oriented 4-manifolds that are diffeomorphic
with their orientations.  As in the source, the three numbers of summands of a diagram are equal. -/
theorem invariantValueAt_eq_of_isDiagramOf {X X' : Manifold.OrientedManifold.{0} (𝓡 4)}
    [CompactSpace X.carrier] [ConnectedSpace X.carrier]
    (ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier) (hψ : X.orientation.Preserves X'.orientation ψ)
    {T T' : Diagram} (hT : IsDiagramOf T X) (hT' : IsDiagramOf T' X')
    (hk : ∀ i j, T.k i = T.k j) (hk' : ∀ i j, T'.k i = T'.k j) {z z' : k}
    (hz : IsInvariantValueAt P Q R ξ T z) (hz' : IsInvariantValueAt P Q R ξ T' z') : z = z' :=
  invariantValueAt_eq_of_eqvGen hA hB hC
    (eqvGen_of_isDiagramOf (exists_isTrisection_and_stably_unique_proved X).2 ψ hψ hT hT'
      fun i j => by rw [hk i j, hk' i j]) hz hz'

end FurtherTheorems.TrisectionInvariant
