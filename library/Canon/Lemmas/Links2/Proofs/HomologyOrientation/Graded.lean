import Canon.Bridge.Proofs.CGP.Torsion.EulerOrientation.Graded

/-!
# Orientations of graded vector spaces

The proofs orient a graded real vector space of finite dimension with alternating forms in
`0, …, n - 1`, where `n` is its dimension; the official homology orientations use alternating forms
in the pairs of a degree and a place.  Listing the pairs by increasing degree identifies the two.

## Main definitions

* `Published2.Links.HomologyOrientation.listing`: the listing of the pairs by increasing degree.
* `Published2.Links.HomologyOrientation.gradedEquiv`: the bijection of the orientations.

## Main results

* `Published2.Links.HomologyOrientation.gradedEquiv_orientation`: the orientation of a basis listed
  by increasing degree goes to the orientation of the graded basis.
-/

open DirectSum Module

noncomputable section

namespace Published2.Links.HomologyOrientation

variable (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
  [FiniteDimensional ℝ (⨁ i, V i)]

/-- The places in the bases of the summands of a graded space of finite dimension, listed by
increasing degree. -/
theorem exists_listing :
    ∃ ε : (Σ i, Fin (finrank ℝ (V i))) ≃ Fin (finrank ℝ (⨁ i, V i)),
      ∀ i j, (ε ⟨i, j⟩ : ℕ) = ∑ l ∈ Finset.range i, finrank ℝ (V l) + j := by
  classical
  have hV : ∀ i, FiniteDimensional ℝ (V i) := fun i =>
    FiniteDimensional.of_injective (DirectSum.lof ℝ ℕ V i) (DirectSum.of_injective i)
  let B : Basis (Σ i, Fin (finrank ℝ (V i))) ℝ (⨁ i, V i) :=
    DFinsupp.basis fun i => finBasis ℝ (V i)
  have hfin : Finite (Σ i, Fin (finrank ℝ (V i))) := Module.Finite.finite_basis B
  obtain ⟨m, hm⟩ := (Set.finite_range (Sigma.fst : (Σ i, Fin (finrank ℝ (V i))) → ℕ)).bddAbove
  have hk : ∀ i, m < i → finrank ℝ (V i) = 0 := fun i hi => by
    by_contra h
    exact hi.not_ge (hm ⟨⟨i, ⟨0, Nat.pos_of_ne_zero h⟩⟩, rfl⟩)
  obtain ⟨ε, hε, -⟩ := Canon.exists_degreeListing hk rfl
  have hN : ∑ i : Fin (m + 1), finrank ℝ (V i) = finrank ℝ (⨁ i, V i) := by
    have := Fintype.ofFinite (Σ i, Fin (finrank ℝ (V i)))
    rw [Module.finrank_eq_card_basis B, Fintype.card_congr ε, Fintype.card_fin]
  exact ⟨ε.trans (finCongr hN), hε⟩

/-- The listing of the places in the bases of the summands by increasing degree. -/
def listing : (Σ i, Fin (finrank ℝ (V i))) ≃ Fin (finrank ℝ (⨁ i, V i)) :=
  (exists_listing V).choose

/-- A place comes after all the places of smaller degree. -/
theorem val_listing (i : ℕ) (j : Fin (finrank ℝ (V i))) :
    (listing V ⟨i, j⟩ : ℕ) = ∑ l ∈ Finset.range i, finrank ℝ (V l) + j :=
  (exists_listing V).choose_spec i j

variable {V} {W : ℕ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
  (e : ∀ i, V i ≃ₗ[ℝ] W i)

/-- Orientations by forms in the numbers below the dimension are orientations by forms in the pairs
of a degree and a place, for isomorphic graded spaces. -/
def gradedEquiv :
    Orientation ℝ (⨁ i, V i) (Fin (finrank ℝ (⨁ i, V i))) ≃
      Orientation ℝ (⨁ i, W i) (Σ i, Fin (finrank ℝ (W i))) :=
  (Orientation.map _ (DFinsupp.mapRange.linearEquiv e)).trans (Orientation.reindex ℝ _
    ((listing V).symm.trans (Equiv.sigmaCongrRight fun i => finCongr (e i).finrank_eq)))

/-- The bijection respects the passage to the opposite orientation. -/
theorem gradedEquiv_neg (o : Orientation ℝ (⨁ i, V i) (Fin (finrank ℝ (⨁ i, V i)))) :
    gradedEquiv e (-o) = -gradedEquiv e o := by
  simp [gradedEquiv]

/-- A basis of homogeneous vectors that is listed by increasing degree gives the orientation of the
graded basis that its vectors form. -/
theorem gradedEquiv_orientation (b : Basis (Fin (finrank ℝ (⨁ i, V i))) ℝ (⨁ i, V i))
    {k : ℕ → ℕ} (h : ∀ i, Basis (Fin (k i)) ℝ (W i)) (hk : ∀ i, k i = finrank ℝ (W i))
    [Fintype (Σ i, Fin (finrank ℝ (W i)))]
    (hb : ∀ i (j : Fin (k i)), b (listing V ⟨i, Fin.cast ((hk i).trans (e i).finrank_eq.symm) j⟩) =
      DirectSum.of V i ((e i).symm (h i j))) :
    gradedEquiv e b.orientation =
      ((DFinsupp.basis h).reindex
        (Equiv.sigmaCongrRight fun i => finCongr (hk i))).orientation := by
  rw [gradedEquiv, Equiv.trans_apply, ← Basis.orientation_map, ← Basis.orientation_reindex]
  congr 1
  refine Basis.eq_of_apply_eq fun ⟨i, j⟩ => ?_
  have hj := hb i (Fin.cast (hk i).symm j)
  rw [Basis.reindex_apply, Basis.reindex_apply, Basis.map_apply]
  refine (congrArg (fun x => DFinsupp.mapRange.linearEquiv e (b x)) (Fin.ext rfl)).trans
    ((congrArg (DFinsupp.mapRange.linearEquiv e) hj).trans ?_)
  refine Eq.trans ?_ (AlgebraicTopology.HomologyOrientation.dfinsuppBasis_apply h i _).symm
  refine (DFinsupp.mapRange_single (hf := fun i => map_zero (e i))).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  rfl

end Published2.Links.HomologyOrientation
