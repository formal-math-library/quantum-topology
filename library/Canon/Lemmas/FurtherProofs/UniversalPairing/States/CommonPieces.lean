/-
Manifolds with the same moments of all labels have a common completion with their pieces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.Coloured
import Canon.Lemmas.FurtherProofs.UniversalPairing.States.Labelling

/-!
# A common completion with all pieces

When all moments of the labels of two connected `S`-manifolds agree, for all finite groups and sets,
their fundamental groups have a common profinite completion over the components of `S`, which
identifies the points and pieces in all finite quotients.

## Main results

* `UniversalPairing.exists_isMarkedCompletion_of_labelMoment_eq`: the common completion.
-/

open BordismB

open scoped Manifold

namespace UniversalPairing

/-- Points and pieces with finitely many orbits of each kind have finitely many orbits. -/
theorem finite_orbits_sum {X W κ : Type*} {P : κ → Type*} [Group X] [MulAction X W]
    [∀ i, MulAction X (P i)] [Finite κ] [Finite (MulAction.orbitRel.Quotient X W)]
    [∀ i, Finite (MulAction.orbitRel.Quotient X (P i))] :
    Finite (MulAction.orbitRel.Quotient X (W ⊕ Σ i, P i)) := by
  refine .of_surjective (α := MulAction.orbitRel.Quotient X W ⊕
    Σ i, MulAction.orbitRel.Quotient X (P i)) (Sum.elim (fun o => Quotient.mk _ (.inl o.out))
      fun o => Quotient.mk _ (.inr ⟨o.1, o.2.out⟩)) fun o => ?_
  induction o using Quotient.inductionOn with
  | _ w =>
    obtain w | ⟨i, y⟩ := w
    · obtain ⟨x, hx⟩ := exists_smul_out_eq (X := X) w
      exact ⟨.inl (Quotient.mk _ w), (Quotient.sound (MulAction.orbitRel_apply.2
        ⟨x, congrArg Sum.inl hx⟩)).symm⟩
    · obtain ⟨x, hx⟩ := exists_smul_out_eq (X := X) y
      exact ⟨.inr ⟨i, Quotient.mk _ y⟩, (Quotient.sound (MulAction.orbitRel_apply.2
        ⟨x, congrArg (fun y : P i => (Sum.inr ⟨i, y⟩ : W ⊕ Σ i, P i)) hx⟩)).symm⟩

variable {m : ℕ} {S : ClosedOrientedManifold m} {C R : Type}
  {M : ConnectedComponents S.carrier → Type} {s t : R → ConnectedComponents S.carrier}
  [Nonempty S.carrier] {A : Bool → SigmaManifold S} (W : ∀ x, BasedMarks (A x) C M s t) {κ : Type}
  [Fintype κ] {O Q : κ → Type} {P : Bool → κ → Type}
  [∀ x i, MulAction (FundamentalGroup (A x).carrier (W x).base) (P x i)]
  (p : ∀ x, PieceMarking O Q C (FundamentalGroup (A x).carrier (W x).base) (W x).Pt (P x))

/-- **Equal moments of all labels give a common completion with all points and pieces.**  The
elements `F i` of a piece of the kind `i` fix it and generate its stabiliser. -/
theorem exists_isMarkedCompletion_of_labelMoment_eq [∀ x, ConnectedSpace (A x).carrier]
    [∀ x i, Finite (MulAction.orbitRel.Quotient
      (FundamentalGroup (A x).carrier (W x).base) (P x i))] {F : ∀ i, Set (Q i)}
    (hF : ∀ x i, ∀ q ∈ F i, ∀ y, (p x).val i q y • y = y)
    (hstab : ∀ x i y, MulAction.stabilizer (FundamentalGroup (A x).carrier (W x).base) y ≤
      Subgroup.closure ((fun q => (p x).val i q y) '' F i)) (hcol : ∀ x, (W x).col = (p x).col)
    (h : ∀ (d : ℕ) (G E : Type) [Group G] [Finite G] [MulAction G E] [Finite E] (c : E → C),
      (∀ (g : G) e, c (g • e) = c e) → ∀ (u : ∀ i, PieceWeight G E (O i) (Q i)) τ μ,
        labelMoment (fun x => (W x).labelling (p x) c u) false τ μ d =
          labelMoment (fun x => (W x).labelling (p x) c u) true τ μ d) :
    ∃ j q β, IsMarkedCompletion (p false).total (W false).boundaryHom
      (fun k z => .inl ((W false).mark k z)) (p true).total (W true).boundaryHom
        (fun k z => .inl ((W true).mark k z)) j q β := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  have : Finite (ConnectedComponents S.carrier) := finite_of_compact_of_discrete
  have := fg_fundamentalGroup (A false) (W false).base
  have := fg_fundamentalGroup (A true) (W true).base
  have key := (p false).sameExtensions_of_coloured (p true) (a := (W false).boundaryHom)
    (m := (W false).mark) (b := (W true).boundaryHom) (n := (W true).mark)
    (A₀ := (W false).marking) (B₀ := (W true).marking) (hcol false) (hcol true) (hF false)
    (hstab false) (hF true) (hstab true) fun G E _ _ _ _ D σ μ u d => by
      obtain ⟨τ, hτ⟩ := PathTransport.exists_forall_holonomyHom_eq
        (fun c : ConnectedComponents S.carrier => Quotient.out c) (fun c => Quotient.out_eq c) σ
      obtain rfl : (fun k => τ.holonomyHom (Quotient.out k)) = σ := funext hτ
      exact (labelMoment_mul_card W p false D u τ μ d).symm.trans
        ((congrArg (· * (Nat.card G : ℝ)) (h d G E D.col D.col_smul u τ μ)).trans
          (labelMoment_mul_card W p true D u τ μ d))
  have := fun x => finite_orbits_sum (X := FundamentalGroup (A x).carrier (W x).base)
    (W := (W x).Pt) (P := P x)
  exact exists_isMarkedCompletion key

end UniversalPairing
