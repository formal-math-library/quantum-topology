/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Rows
import Canon.Lemmas.FurtherProofs.SemistableCriterion.GenericTorsor

/-!
# The rows of a torsor over a valuation ring

A torsor over a local ring has free modules of rows. Over a valuation ring these are lattices in the
rows of the torsor over the field of fractions. Two such lattices of rows of one comatrix of
determinant one agree as soon as one contains the other.

## Main results

* `HopfAlgebra.AffineTorsor.exists_basis_rows`
* `HopfAlgebra.AffineTorsor.Hom.exists_basis_mapRows`
* `HopfAlgebra.AffineTorsor.Hom.range_mapRows_eq_of_subset`
-/

noncomputable section

open Module TensorProduct

universe u

/-- The ring of a valuation on the field of fractions. -/
theorem ValuationRing.exists_valuationSubring (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [ValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] :
    ∃ 𝒱 : ValuationSubring F, (∀ x, x ∈ 𝒱 ↔ x ∈ Set.range (algebraMap 𝒪 F)) ∧
      ∀ y, 𝒱.valuation (algebraMap 𝒪 F y) < 1 ↔ ¬ IsUnit y := by
  obtain ⟨𝒱, h𝒱⟩ : ∃ 𝒱 : ValuationSubring F, ∀ x, x ∈ 𝒱 ↔ x ∈ Set.range (algebraMap 𝒪 F) :=
    ⟨(ValuationRing.valuation 𝒪 F).valuationSubring, ValuationRing.mem_integer_iff 𝒪 F⟩
  refine ⟨𝒱, h𝒱, fun y => ?_⟩
  have hy : algebraMap 𝒪 F y ∈ 𝒱 := (h𝒱 _).2 ⟨y, rfl⟩
  rw [lt_iff_le_and_ne, and_iff_right ((𝒱.valuation_le_one_iff _).2 hy), not_iff_not,
    ← 𝒱.valuation_eq_one_iff ⟨_, hy⟩]
  constructor
  · intro h
    obtain ⟨⟨z, hz⟩, h1⟩ := h.exists_right_inv
    obtain ⟨z, rfl⟩ := (h𝒱 z).1 hz
    exact .of_mul_eq_one z (IsFractionRing.injective 𝒪 F (by
      simpa using congrArg Subtype.val h1))
  · intro h
    obtain ⟨z, h1⟩ := h.exists_right_inv
    exact .of_mul_eq_one ⟨algebraMap 𝒪 F z, (h𝒱 _).2 ⟨z, rfl⟩⟩ (Subtype.ext (by
      simpa using congrArg (algebraMap 𝒪 F) h1))

namespace HopfAlgebra.AffineTorsor

variable {k H B F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [Field F] [Algebra k F] {n : ℕ} {c : Fin n → Fin n → H} {P : AffineTorsor k H B}
  {Q : AffineTorsor k H F}

/-- A basis of the rows of a torsor gives one after a map to a field. -/
theorem Hom.exists_basis_mapRows {φ : B →ₐ[k] F} (f : Hom φ P Q)
    (hc : FDComod.IsComatrix (k := k) c) {ι : Type*} (e : Basis ι B (P.rows c)) :
    ∃ E : Basis ι F (Q.rows c), (∀ i, f.mapRows (e i) = E i) ∧
      ∀ v i, E.repr (f.mapRows v) i = φ (e.repr v i) := by
  let _ := φ.toRingHom.toAlgebra
  let _ : Algebra B Q := ((algebraMap F Q).comp φ.toRingHom).toAlgebra
  have : IsScalarTower B F Q := .of_algebraMap_eq fun _ ↦ rfl
  let g : P.rows c →ₗ[B] Q.rows c :=
    { toFun := f.mapRows
      map_add' := map_add f.mapRows
      map_smul' := fun b v ↦ (f.mapRows_smul b v).trans (algebraMap_smul F b _) }
  let u := LinearEquiv.ofBijective _
    (f.bijective_liftBaseChange_rows (fun _ ↦ rfl) hc g fun _ ↦ rfl)
  have hu (v) : u (1 ⊗ₜ v) = f.mapRows v := by simp [u, g]
  refine ⟨(e.baseChange F).map u, fun i ↦ by rw [Basis.map_apply, Basis.baseChange_apply, hu],
    fun v i ↦ ?_⟩
  rw [Basis.map_repr, LinearEquiv.trans_apply, u.symm_apply_eq.2 (hu v).symm,
    Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

/-- The rows that come from a torsor in terms of a basis. -/
theorem Hom.mem_range_mapRows_iff {φ : B →ₐ[k] F} {f : Hom φ P Q} {ι : Type*} [Finite ι]
    {e : Basis ι B (P.rows c)} {E : Basis ι F (Q.rows c)} (h : ∀ i, f.mapRows (e i) = E i)
    (h' : ∀ v i, E.repr (f.mapRows v) i = φ (e.repr v i)) {v : Q.rows c} :
    v ∈ Set.range (f.mapRows (c := c)) ↔ ∀ i, E.repr v i ∈ Set.range φ := by
  have := Fintype.ofFinite ι
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨v, rfl⟩ i
    exact ⟨_, (h' v i).symm⟩
  · choose t ht using hv
    refine ⟨∑ i, t i • e i, ?_⟩
    simp only [map_sum, f.mapRows_smul, ht, h, E.sum_repr]

/-- The rows of a torsor over a local ring are free. -/
theorem exists_basis_rows [IsLocalRing B] (P : AffineTorsor k H B)
    (hc : FDComod.IsComatrix (k := k) c) : Nonempty (Basis (Fin n) B (P.rows c)) := by
  have : Module.Finite B (P.rows c) := P.isTorsor.finite_equivariantRows hc
  have : Module.Projective B (P.rows c) := P.isTorsor.projective_equivariantRows hc
  have : Module.Free B (P.rows c) := Module.free_of_flat_of_isLocalRing
  let e := Free.chooseBasis B (P.rows c)
  let φ := IsScalarTower.toAlgHom k B (IsLocalRing.ResidueField B)
  obtain ⟨E, -⟩ := (P.baseChangeHom φ).exists_basis_mapRows hc e
  have h := finrank_eq_card_basis E
  rw [finrank_rows _ hc] at h
  exact ⟨e.reindex (Fintype.equivFinOfCardEq h.symm)⟩

/-- **Lattices of determinant one**: if the rows that come from a torsor over a local ring contain
those of another one, then they agree. -/
theorem Hom.range_mapRows_eq_of_subset {B' : Type u} [CommRing B'] [Algebra k B'] [IsLocalRing B]
    (hdet : (Matrix.of c).det = 1) (hc : FDComod.IsComatrix (k := k) c) {φ : B →ₐ[k] B'}
    {P₀ : AffineTorsor k H B} {Q : AffineTorsor k H B'} (f₀ : Hom φ P₀ Q) (f : Hom φ P Q)
    (h : Set.range (f.mapRows (c := c)) ⊆ Set.range (f₀.mapRows (c := c))) :
    Set.range (f₀.mapRows (c := c)) = Set.range (f.mapRows (c := c)) := by
  obtain ⟨m, a, w, hw⟩ := P.exists_sum_volume hdet hc
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (P.volume hdet (w j)) := by
    by_contra! hn
    exact (IsLocalRing.maximalIdeal B).one_notMem (hw ▸ sum_mem fun j _ ↦
      Ideal.mul_mem_left _ _ (hn j))
  obtain ⟨u, hu⟩ := hj.exists_left_inv
  choose w' hw' using fun i ↦ h ⟨w j i, rfl⟩
  refine (subset_antisymm h ?_).symm
  rintro _ ⟨x, rfl⟩
  have h1 := Q.volume_smul_eq_sum hdet (fun i ↦ f.mapRows (w j i)) (f₀.mapRows x)
  have h2 (i) : Function.update (fun i ↦ f.mapRows (w j i)) i (f₀.mapRows x) =
      fun l ↦ f₀.mapRows (Function.update w' i x l) := by
    ext1 l
    rcases eq_or_ne l i with rfl | hl <;> simp [*]
  refine ⟨u • ∑ i, P₀.volume hdet (Function.update w' i x) • w j i, ?_⟩
  simp only [h2, Hom.volume_mapRows] at h1
  simp only [f.mapRows_smul, map_sum, ← h1, smul_smul, ← map_mul, hu, map_one, one_smul]

end HopfAlgebra.AffineTorsor
