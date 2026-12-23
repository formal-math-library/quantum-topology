import Canon.Lemmas.GeometricCanonicalBasis.FlagForget
import Mathlib.Data.Set.Piecewise

/-!
# Representations of a graph after some arrows have been turned round

When the arrows of a set `A` are turned round, the space of representations does not change:
transpose the matrices of these arrows. A flag is stable for the new orientation if the transposed
matrices of the arrows in `A` and the matrices of the other arrows map it into itself.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ} {m : ℕ}
  {ν : Fin m → I → ℕ} {T : Scheme.{u}} (A : Set Ω) [∀ a, Decidable (a ∈ A)]

variable (out inn d) in
/-- The entries of the matrices of a representation for two orientations of a graph: for the arrows
in `A` rows and columns are exchanged. -/
def reverseIndex : (Σ a, Fin (d (inn a)) × Fin (d (out a))) ≃
    Σ a, Fin (d (A.piecewise out inn a)) × Fin (d (A.piecewise inn out a)) :=
  .sigmaCongrRight fun a => if h : a ∈ A then
    (Equiv.prodComm _ _).trans ((finCongr (by simp [h])).prodCongr (finCongr (by simp [h]))) else
      (finCongr (by simp [h])).prodCongr (finCongr (by simp [h]))

variable (out inn k d) in
/-- The spaces of representations for two orientations of a graph are isomorphic by the
transposition of the matrices of the arrows in `A`. -/
noncomputable def repReverse : repSpace (A.piecewise inn out) (A.piecewise out inn) k d ≅
    repSpace out inn k d where
  hom := AffineSpace.reindex (reverseIndex out inn d A) _
  inv := AffineSpace.reindex (reverseIndex out inn d A).symm _
  hom_inv_id := by
    refine AffineSpace.hom_ext (by simp) fun b => ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
      AffineSpace.reindex_appTop_coord, Equiv.apply_symm_apply]
    simp
  inv_hom_id := by
    refine AffineSpace.hom_ext (by simp) fun b => ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
      AffineSpace.reindex_appTop_coord, Equiv.symm_apply_apply]
    simp

variable {A}

/-- The entries of the matrices of a representation after the change of orientation. -/
theorem pointMatrix_comp_repReverse
    {x : T ⟶ repSpace (A.piecewise inn out) (A.piecewise out inn) k d} {a : Ω} {p p' q q'}
    (h : reverseIndex out inn d A ⟨a, p, q⟩ = ⟨a, p', q'⟩) :
    pointMatrix (x ≫ (repReverse out inn k d A).hom) a p q = pointMatrix x a p' q' := by
  refine (congrArg (fun φ => φ.hom (AffineSpace.coord _ ⟨a, p, q⟩)) (Scheme.Hom.comp_appTop x
    (repReverse out inn k d A).hom)).trans ?_
  refine (congrArg x.appTop (AffineSpace.reindex_appTop_coord _ _ _)).trans ?_
  rw [h]
  rfl

/-- The condition that a matrix maps one flag into another can be carried along equations between
the vertices. -/
theorem mapsTo_iff_of_eq {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T} {i i' j j' : I}
    (hi : i = i') (hj : j = j') {M : Matrix (Fin (d j)) (Fin (d i)) Γ(T, ⊤)}
    {M' : Matrix (Fin (d j')) (Fin (d i')) Γ(T, ⊤)}
    (hM : ∀ p q, M' (Fin.cast (by rw [hj]) p) (Fin.cast (by rw [hi]) q) = M p q) :
    (V i).MapsTo (V j) M ↔ (V i').MapsTo (V j') M' := by
  subst hi hj
  obtain rfl : M' = M := Matrix.ext hM
  rfl

section

variable {x : T ⟶ repSpace (A.piecewise inn out) (A.piecewise out inn) k d}
  {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T} {a : Ω}

/-- For an arrow outside `A` the condition of stability is the same for both orientations. -/
theorem mapsTo_reverse_iff_of_notMem (ha : a ∉ A) :
    (V (A.piecewise inn out a)).MapsTo (V (A.piecewise out inn a)) (pointMatrix x a) ↔
      (V (out a)).MapsTo (V (inn a)) (pointMatrix (x ≫ (repReverse out inn k d A).hom) a) := by
  refine mapsTo_iff_of_eq (V := V) (A.piecewise_eq_of_notMem inn out ha)
    (A.piecewise_eq_of_notMem out inn ha) fun p q => ?_
  refine pointMatrix_comp_repReverse ?_
  simp [reverseIndex, ha]

/-- For an arrow in `A` the condition of stability is the one for the transposed matrix. -/
theorem mapsTo_reverse_iff_of_mem (ha : a ∈ A) :
    (V (A.piecewise inn out a)).MapsTo (V (A.piecewise out inn a)) (pointMatrix x a) ↔
      (V (inn a)).MapsTo (V (out a))
        (pointMatrix (x ≫ (repReverse out inn k d A).hom) a).transpose := by
  refine mapsTo_iff_of_eq (V := V) (A.piecewise_eq_of_mem inn out ha)
    (A.piecewise_eq_of_mem out inn ha) fun p q => (Matrix.transpose_apply _ _ _).trans ?_
  refine pointMatrix_comp_repReverse ?_
  simp [reverseIndex, ha]

/-- A flag is stable for the new orientation if it is stable under the matrices of the arrows
outside `A` and the transposed matrices of the arrows in `A`. -/
theorem isStableFlag_reverse_iff : IsStableFlag x V ↔
    (∀ a ∉ A, (V (out a)).MapsTo (V (inn a))
      (pointMatrix (x ≫ (repReverse out inn k d A).hom) a)) ∧
    ∀ a ∈ A, (V (inn a)).MapsTo (V (out a))
      (pointMatrix (x ≫ (repReverse out inn k d A).hom) a).transpose := by
  rw [isStableFlag_iff_mapsTo]
  refine ⟨fun H => ⟨fun a ha => (mapsTo_reverse_iff_of_notMem ha).1 (H a),
    fun a ha => (mapsTo_reverse_iff_of_mem ha).1 (H a)⟩, fun H a => ?_⟩
  by_cases ha : a ∈ A
  · exact (mapsTo_reverse_iff_of_mem ha).2 (H.2 a ha)
  · exact (mapsTo_reverse_iff_of_notMem ha).2 (H.1 a ha)

end

end ComparisonTheorems.GeometricCanonicalBasis
