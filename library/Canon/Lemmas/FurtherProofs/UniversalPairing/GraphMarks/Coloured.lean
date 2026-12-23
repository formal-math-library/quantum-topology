/-
Numbers of extensions to points and pieces, from moments over coloured sets.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.Weights

/-!
# Points with colours only

In `UniversalPairing.PieceMarking.sameExtensions` the moments are taken over the maps of the points
to sets with operations for the pieces.  On the points these are trivial, so it is enough to know
the moments over the equivariant maps of the points to coloured sets.

## Main definitions

* `UniversalPairing.PointValues D`: the elements of a marked set that can be values of points.

## Main results

* `UniversalPairing.PieceMarking.sameExtensions_of_coloured`
-/

open Function MulAction

namespace UniversalPairing

variable {Λ ι : Type} {O Q : Λ → Type} {O₀ Q₀ C X W Y V G E : Type} [IsEmpty O₀] [IsEmpty Q₀]
  {P P' : Λ → Type} {L M : ι → Type*} [∀ i, Group (L i)] [Group X] [MulAction X W]
  [∀ l, MulAction X (P l)] [Group Y] [MulAction Y V] [∀ l, MulAction Y (P' l)] [Group G]
  [MulAction G E]

/-- The elements of a marked set that can be values of points: their colour is that of a point, and
the operations and elements of the group are trivial. -/
def PointValues (D : Marking (Σ l, O l) (Σ l, Q l) (C ⊕ Λ) G E) : Type :=
  {e : E // (D.col e).isLeft ∧ (∀ o, D.op o e = e) ∧ ∀ q, D.val q e = 1}

namespace PointValues

variable {D : Marking (Σ l, O l) (Σ l, Q l) (C ⊕ Λ) G E}

instance : MulAction G (PointValues D) where
  smul g e := ⟨g • e.1, by
    rw [D.col_smul]
    exact e.2.1, fun o => by rw [D.op_smul, e.2.2.1], fun q => by
    rw [D.val_smul, e.2.2.2]
    group⟩
  one_smul e := Subtype.ext (one_smul G e.1)
  mul_smul g h e := Subtype.ext (mul_smul g h e.1)

instance [Finite E] : Finite (PointValues D) :=
  inferInstanceAs (Finite (Subtype _))

variable (O₀ Q₀ D) in
/-- The colours of the values of points. -/
def marking : Marking O₀ Q₀ C G (PointValues D) where
  op := isEmptyElim
  val := isEmptyElim
  col e := (D.col e.1).getLeft e.2.1
  op_smul := isEmptyElim
  val_smul := isEmptyElim
  col_smul g e := Sum.inl_injective (by
    rw [Sum.inl_getLeft, Sum.inl_getLeft]
    exact D.col_smul g e.1)

end PointValues

variable {a : ∀ i, L i →* X} {m : ∀ i, M i → W} {A : PieceMarking O Q C X W P}
  {D : Marking (Σ l, O l) (Σ l, Q l) (C ⊕ Λ) G E} {σ : ∀ i, L i →* G}

/-- The maps of the points to a marked set are their maps to the coloured set of its values of
points. -/
def pointsEquiv {A₀ : Marking O₀ Q₀ C X W} (hA : A₀.col = A.col) (μ : ∀ i, M i → PointValues D) :
    MarkedExtensions A.points a m D σ (fun i t => (μ i t).1) ≃
      MarkedExtensions A₀ a m (PointValues.marking O₀ Q₀ D) σ μ where
  toFun f := ⟨(f.1.1, f.1.2.1, fun w => ⟨f.1.2.2 w, by
      rw [f.2.map_col]
      rfl, fun o => (f.2.map_op o w).symm, fun q => by
      rw [← f.2.map_val]
      exact map_one _⟩),
    { map_smul x w := Subtype.ext (f.2.map_smul x w)
      map_op := isEmptyElim
      map_val := isEmptyElim
      map_col w := Sum.inl_injective (by
        rw [hA]
        exact (Sum.inl_getLeft _ _).trans (f.2.map_col w))
      map_hom := f.2.map_hom
      map_mark i t := Subtype.ext (f.2.map_mark i t) }⟩
  invFun f := ⟨(f.1.1, f.1.2.1, fun w => (f.1.2.2 w).1),
    { map_smul x w := congrArg Subtype.val (f.2.map_smul x w)
      map_op o w := ((f.1.2.2 w).2.2.1 o).symm
      map_val q w := (map_one _).trans ((f.1.2.2 w).2.2.2 q).symm
      map_col w := by
        have h := congrArg (Sum.inl (β := Λ)) (f.2.map_col w)
        rw [hA] at h
        exact (Sum.inl_getLeft _ _).symm.trans h
      map_hom := f.2.map_hom
      map_mark i t := congrArg Subtype.val (f.2.map_mark i t) }⟩
  left_inv f := rfl
  right_inv f := rfl

/-- Data on the boundary that are no values of points have no extension. -/
theorem exists_pointValues {μ : ∀ i, M i → E} (f : MarkedExtensions A.points a m D σ μ) :
    ∃ ν : ∀ i, M i → PointValues D, μ = fun i t => (ν i t).1 := by
  refine ⟨fun i t => (f.1.2.1 i)⁻¹ • ⟨f.1.2.2 (m i t), by
    rw [f.2.map_col]
    rfl, fun o => (f.2.map_op o _).symm, fun q => by
    rw [← f.2.map_val]
    exact map_one _⟩, funext fun i => funext fun t => ?_⟩
  exact (inv_smul_eq_iff.2 (f.2.map_mark i t)).symm

namespace PieceMarking

variable [Fintype Λ] (A) (B : PieceMarking O Q C Y V P') {b : ∀ i, L i →* Y} {n : ∀ i, M i → V}
  {R : ∀ l, Set (Q l)}

/-- **Equal moments over coloured sets give equal numbers of extensions** to points and pieces. -/
theorem sameExtensions_of_coloured [Finite ι] [Group.FG X] [Group.FG Y]
    [Finite (orbitRel.Quotient X W)] [Finite (orbitRel.Quotient Y V)]
    [∀ l, Finite (orbitRel.Quotient X (P l))] [∀ l, Finite (orbitRel.Quotient Y (P' l))]
    {A₀ : Marking O₀ Q₀ C X W} (hA : A₀.col = A.col) {B₀ : Marking O₀ Q₀ C Y V}
    (hB : B₀.col = B.col) (hR : ∀ l, ∀ q ∈ R l, ∀ p, A.val l q p • p = p)
    (hstab : ∀ l p, stabilizer X p ≤ Subgroup.closure ((fun q => A.val l q p) '' R l))
    (hR' : ∀ l, ∀ q ∈ R l, ∀ p, B.val l q p • p = p)
    (hstab' : ∀ l p, stabilizer Y p ≤ Subgroup.closure ((fun q => B.val l q p) '' R l))
    (h : ∀ (G E : Type) [Group G] [Finite G] [MulAction G E] [Finite E] (D : Marking O₀ Q₀ C G E)
      (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E) (u : ∀ l, PieceWeight G E (O l) (Q l)) (d : ℕ),
        ∑ᶠ f : MarkedExtensions A₀ a m D σ μ, A.weight u f.1.1 f.1.2.2 ^ d =
          ∑ᶠ f : MarkedExtensions B₀ b n D σ μ, B.weight u f.1.1 f.1.2.2 ^ d) :
    SameExtensions A.total a (fun i t => .inl (m i t)) B.total b fun i t => .inl (n i t) := by
  refine A.sameExtensions B hR hstab hR' hstab' fun G E _ _ _ _ D σ μ u d => ?_
  by_cases hμ : ∃ ν : ∀ i, M i → PointValues D, μ = fun i t => (ν i t).1
  · obtain ⟨ν, rfl⟩ := hμ
    let u' : ∀ l, PieceWeight G (PointValues D) (O l) (Q l) := fun l =>
      ⟨fun φ ψ => (u l).toFun φ fun o => (ψ o).1, fun g φ ψ => (u l).conj g φ fun o => (ψ o).1⟩
    rw [← finsum_comp_equiv (pointsEquiv hA ν).symm, ← finsum_comp_equiv (pointsEquiv hB ν).symm]
    exact h G (PointValues D) (PointValues.marking O₀ Q₀ D) σ ν u' d
  · have h1 : IsEmpty (MarkedExtensions A.points a m D σ μ) := ⟨fun f => hμ (exists_pointValues f)⟩
    have h2 : IsEmpty (MarkedExtensions B.points b n D σ μ) := ⟨fun f => hμ (exists_pointValues f)⟩
    rw [finsum_of_isEmpty, finsum_of_isEmpty]

end PieceMarking

end UniversalPairing
