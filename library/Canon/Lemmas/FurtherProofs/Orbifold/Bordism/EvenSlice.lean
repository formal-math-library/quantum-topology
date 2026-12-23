/-
Slices with generators of even degree.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OneNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Index

/-!
# Slices with generators of even degree

The degrees modulo two of the generators of instanton homology are those of the indices up to a
constant.  If all indices are even, then there are data for the same perturbation with generators of
even degree.

## Main result

* `FurtherProofs.Orbifold.FloerSlice.exists_isEven`
-/

open scoped Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open SliceDatum

/-- The degrees modulo two of a slice are those of the indices. -/
private theorem FloerSlice.degree_add (N : FloerSlice) {δ : N.Generator → ZMod 4}
    (hδ : N.datum.IsIndexDegree δ) (s t : N.Generator) :
    N.degree s + N.degree t = ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (δ s - δ t) := by
  obtain ⟨X, rfl⟩ := Quotient.exists_rep s
  obtain ⟨Y, rfl⟩ := Quotient.exists_rep t
  obtain ⟨B, hB, hX, hY⟩ := N.datum.exists_isConnection_cylinder X.2.1 Y.2.1
  obtain ⟨C, hC⟩ := N.datum.cylinder.exists_isEmbedded
  have h5 (k : Fin 1 ⊕ Fin 1) :
      (N.datum.cylinder.toEnd k).IsConstantAfter B (limits ⟦X⟧ ⟦Y⟧ k) 3 := by
    rcases k with k | k
    · exact ⟨X, rfl, fun t z ht => hX (t + -1) z (by linarith [show 3 < -1 * t from ht])⟩
    · exact ⟨Y, rfl, fun t z ht => hY (t + 1) z (by linarith [show 3 < 1 * t from ht])⟩
  have h7 := N.datum.cylinder.exists_norm_le hB h5
  have h1 := N.hasParity_cylinder.index_eq N.datum.isCylindricalAfter_family.isCylindrical
    (Sum.rec (fun _ => N.isRegular) fun _ => N.isRegular) hB h7 hC h5
  rw [← hδ hB h7 hC h5, map_intCast]
  exact h1.symm

/-- **Even slices**: if the differences of the degrees are even. -/
theorem FloerSlice.exists_isEven (N : FloerSlice) {δ : N.Generator → ZMod 4}
    (hδ : N.datum.IsIndexDegree δ) (h : ∀ s t, ∃ k, δ s - δ t = 2 * k) :
    ∃ M : FloerSlice, M.datum = N.datum ∧ M.IsEven := by
  let d : N.datum.CriticalClass → ZMod 2 := fun _ => 0
  have hd : N.datum.cylinder.HasParity (N.datum.family Unit)
      fun x => d (x (.inl 0)) + d (x (.inr 0)) := by
    refine (congrArg (N.datum.cylinder.HasParity (N.datum.family Unit))
      (funext fun x => ?_)).mp N.hasParity_cylinder
    obtain ⟨k, hk⟩ := h (x (.inl 0)) (x (.inr 0))
    refine (N.degree_add hδ _ _).trans ((congrArg _ hk).trans ?_)
    rw [map_mul, map_ofNat, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, zero_mul]
    rfl
  obtain ⟨σ, o, ho, hod⟩ := exists_isNormal (d := d) N.isRegular N.unitForm hd
  obtain ⟨M, hM⟩ := exists_floerSlice_of_isNormal N.isLocallyDouble N.isSmoothTerm_term N.isRegular
    N.isRegularTo N.exists_isSmoothTerm_detects N.exists_isSmoothTerm_isClock N.isSmooth_unitForm
      hd ⟨σ, ho⟩ hod
  exact ⟨M, congrArg Sigma.fst hM, (congrArg (fun K : Σ N : SliceDatum (𝓡 3), N.UnitForm ×
    (N.CriticalClass → ZMod 2) × N.Signs => ∀ x, K.2.2.1 x = 0) hM).mpr fun _ => rfl⟩

end FurtherProofs.Orbifold
