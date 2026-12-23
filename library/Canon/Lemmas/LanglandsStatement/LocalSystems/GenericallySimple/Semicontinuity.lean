import Canon.Lemmas.FloerLinks.Detection.UnrolledRank
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Rows
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Sections of a bundle at the points of a family

The sections of an associated bundle of a family of torsors over a curve are, at every point of the
family, the kernel of one matrix over the parameters; so they are fewest at the generic point.

## Main results

* `LinearMap.exists_finrank_ker_baseChange_eq`: the kernels of a map that finitely many vectors make
  onto are those of a map between finite free modules.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_forall_finrank_sections_le`.
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R]

/-- The dimension of the kernel of a map between finite free modules after a change of base. -/
theorem finrank_ker_baseChange_add_rank {P₁ P₂ ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
    (b₁ : Basis ι₁ R P₁) (b₂ : Basis ι₂ R P₂) (β : P₁ →ₗ[R] P₂) (L : Type*) [Field L]
    [Algebra R L] : finrank L (ker (β.baseChange L)) +
      ((toMatrix b₁ b₂ β).map (algebraMap R L)).rank = Fintype.card ι₁ := by
  classical
  let b₁' := Algebra.TensorProduct.basis L b₁
  have := b₁'.finiteDimensional_of_finite
  rw [← toMatrix_baseChange, Matrix.rank_eq_finrank_range_toLin _ (Algebra.TensorProduct.basis L b₂)
    b₁', Matrix.toLin_toMatrix, add_comm, finrank_range_add_finrank_ker, finrank_eq_card_basis b₁']

/-- The kernel of a map between finite free modules is not larger near a given point. -/
theorem exists_forall_finrank_ker_baseChange_le {F P₁ P₂ ι₁ ι₂ : Type*} [Field F] [Algebra R F]
    [Fintype ι₁] [Fintype ι₂] [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
    (b₁ : Basis ι₁ R P₁) (b₂ : Basis ι₂ R P₂) (β : P₁ →ₗ[R] P₂) :
    ∃ g : R, algebraMap R F g ≠ 0 ∧ ∀ (L : Type v) [Field L] [Algebra R L], algebraMap R L g ≠ 0 →
      finrank L (ker (β.baseChange L)) ≤ finrank F (ker (β.baseChange F)) := by
  classical
  obtain ⟨p, q, h⟩ := FloerLinks.Detection.exists_submatrix_det_ne_zero
    ((toMatrix b₁ b₂ β).map (algebraMap R F))
  refine ⟨((toMatrix b₁ b₂ β).submatrix p q).det, fun h0 ↦ h ?_, fun L _ _ hL ↦ ?_⟩
  · rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0]
  · have h1 := finrank_ker_baseChange_add_rank b₁ b₂ β F
    have h2 := finrank_ker_baseChange_add_rank b₁ b₂ β L
    have h3 := Matrix.rank_submatrix_le ((toMatrix b₁ b₂ β).map (algebraMap R L)) p q
    have h4 : IsUnit (((toMatrix b₁ b₂ β).map (algebraMap R L)).submatrix p q) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.submatrix_map, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, isUnit_iff_ne_zero]
      exact hL
    rw [Matrix.rank_of_isUnit _ h4, Fintype.card_fin] at h3
    omega

/-- An element of a product is zero if its components are, after a change of base. -/
theorem eq_zero_of_baseChange_fst_snd {A B L : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [CommRing L] [Algebra R L] {w : L ⊗[R] (A × B)}
    (h1 : (fst R A B).baseChange L w = 0) (h2 : (snd R A B).baseChange L w = 0) : w = 0 := by
  have h : inl R A B ∘ₗ fst R A B + inr R A B ∘ₗ snd R A B = LinearMap.id := by ext <;> simp
  have h3 := DFunLike.congr_fun (congrArg (baseChange L) h) w
  rw [baseChange_add, baseChange_comp, baseChange_comp, baseChange_id, add_apply, comp_apply,
    comp_apply, h1, h2, map_zero, map_zero, add_zero] at h3
  exact h3.symm

/-- The kernel of a map that a free module completes to a surjection, as the kernel of a map
between free modules. -/
theorem exists_finrank_ker_baseChange_eq {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Projective R B] {a : ℕ} {D : A →ₗ[R] B}
    {ψ : (Fin a → R) →ₗ[R] B} (h : Function.Surjective (D.coprod ψ))
    [Module.Finite R (ker (D.coprod ψ))] [Module.Projective R (ker (D.coprod ψ))] :
    ∃ (n : ℕ) (β : (Fin n → R) →ₗ[R] (Fin a → R) × (Fin n → R)),
      ∀ (L : Type v) [CommRing L] [Algebra R L],
        Nonempty (ker (β.baseChange L) ≃ₗ[L] ker (D.baseChange L)) := by
  let κ := (ker (D.coprod ψ)).subtype
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' R (ker (D.coprod ψ))
  obtain ⟨i, hi⟩ := s.exists_rightInverse_of_surjective (range_eq_top.2 hs)
  let u := snd R A (Fin a → R) ∘ₗ κ
  let α := fst R A (Fin a → R) ∘ₗ κ
  have hα : D ∘ₗ α = -(ψ ∘ₗ u) := LinearMap.ext fun x ↦ eq_neg_of_add_eq_zero_left x.2
  refine ⟨n, (u ∘ₗ s).prod (LinearMap.id - i ∘ₗ s), fun L _ _ ↦ ?_⟩
  set β := (u ∘ₗ s).prod (LinearMap.id - i ∘ₗ s)
  obtain ⟨h1, h2⟩ := ClassicalLanglands.DetCohomology.Lattice.baseChange_ker h L
  have hβ : ∀ z, β.baseChange L z = 0 ↔
      u.baseChange L (s.baseChange L z) = 0 ∧ i.baseChange L (s.baseChange L z) = z := fun z ↦ by
    have h3 : (fst R _ _).baseChange L (β.baseChange L z) = u.baseChange L (s.baseChange L z) := by
      rw [← comp_apply, ← comp_apply, ← baseChange_comp, ← baseChange_comp]
      rfl
    have h4 : (snd R _ _).baseChange L (β.baseChange L z) =
        z - i.baseChange L (s.baseChange L z) := by
      rw [← comp_apply, ← comp_apply (i.baseChange L), ← baseChange_comp, ← baseChange_comp,
        show snd R _ _ ∘ₗ β = LinearMap.id - i ∘ₗ s from rfl, baseChange_sub, baseChange_id]
      rfl
    refine ⟨fun hz ↦ ?_, fun ⟨hz, hz'⟩ ↦ eq_zero_of_baseChange_fst_snd (h3.trans hz)
      (h4.trans (sub_eq_zero.2 hz'.symm))⟩
    rw [hz, map_zero] at h3 h4
    exact ⟨h3.symm, (sub_eq_zero.1 h4.symm).symm⟩
  refine ⟨LinearEquiv.ofBijective (((α ∘ₗ s).baseChange L).restrict fun z hz ↦ ?_)
    ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun y ↦ ?_⟩⟩
  · rw [mem_ker, ← comp_apply, ← baseChange_comp, ← comp_assoc, hα, neg_comp, baseChange_neg,
      neg_apply, comp_assoc, baseChange_comp, baseChange_comp, comp_apply, comp_apply,
      ((hβ z).1 hz).1, map_zero, neg_zero]
  · obtain ⟨h3, h4⟩ := (hβ z).1 z.2
    have h5 : κ.baseChange L (s.baseChange L z) = 0 := by
      refine eq_zero_of_baseChange_fst_snd ?_ ?_
      · rw [← comp_apply, ← baseChange_comp, ← comp_apply, ← baseChange_comp]
        exact congrArg Subtype.val hz
      · rw [← comp_apply, ← baseChange_comp]
        exact h3
    rw [(injective_iff_map_eq_zero _).1 h1 _ h5, map_zero] at h4
    exact Subtype.ext h4.symm
  · obtain ⟨k', hk'⟩ := h2.ge (show (inl R A (Fin a → R)).baseChange L y ∈ _ by
      rw [mem_ker, ← comp_apply, ← baseChange_comp, coprod_inl]
      exact y.2)
    have h3 : s.baseChange L (i.baseChange L k') = k' := by
      rw [← comp_apply, ← baseChange_comp, hi, baseChange_id]
      rfl
    refine ⟨⟨i.baseChange L k', (hβ _).2 ⟨?_, by rw [h3]⟩⟩, Subtype.ext ?_⟩
    · rw [h3, baseChange_comp, comp_apply, hk', ← comp_apply, ← baseChange_comp, snd_comp_inl,
        baseChange_zero]
      rfl
    · change (α ∘ₗ s).baseChange L (i.baseChange L k') = y
      rw [baseChange_comp, comp_apply, h3, baseChange_comp, comp_apply, hk', ← comp_apply,
        ← baseChange_comp, fst_comp_inl, baseChange_id]
      rfl

end LinearMap

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [Field F] [Algebra k F] {C : TwoChartCurve k} {T : TwoChartTorsor H C R}
  {Q : TwoChartTorsor H C F} {n : ℕ}

/-- The Čech map scaled by one is the Čech map of the trivial twist. -/
theorem scaledCech_one (T : TwoChartTorsor H C R) (c : Fin n → Fin n → H) :
    T.scaledCech c 1 = T.cechBase c 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [scaledCech_apply, cechBase_apply]
  simp [cech, ← Algebra.TensorProduct.one_def]

/-- The sections of a bundle at a point of a family. -/
theorem Hom.finrank_sections_eq {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    {L : Type u} [Field L] [Algebra k L] [Algebra R L] [IsScalarTower k R L]
    {T' : TwoChartTorsor H C L} (h : Hom (IsScalarTower.toAlgHom k R L) T T') :
    finrank L (LinearMap.ker (T'.cechBase c 0)) =
      finrank L (LinearMap.ker ((T.cechBase c 0).baseChange L)) := by
  obtain ⟨e, e', -, he⟩ := h.exists_cechEquiv (m := 0) hc
  refine (e.ofSubmodules _ _ ?_).finrank_eq.symm
  ext y
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker, ← e'.map_eq_zero_iff, ← he,
    e.apply_symm_apply]

/-- **Bundles in a family do not have more sections near a given point**, so they have fewest at
the generic point. -/
theorem exists_forall_finrank_sections_le {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {φ : R →ₐ[k] F} (h : Hom φ T Q) : ∃ g : R, φ g ≠ 0 ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (x : R →ₐ[k] L) (T'' : TwoChartTorsor H C L)
        (_ : Hom x T T''), x g ≠ 0 →
          finrank L (LinearMap.ker (T''.cechBase c 0)) ≤
            finrank F (LinearMap.ker (Q.cechBase c 0)) := by
  let _ : Algebra R F := φ.toAlgebra
  have : IsScalarTower k R F := .of_algHom φ
  have := T.projective_overlap hc
  obtain ⟨a, ψ, hψ, hf, hp⟩ := T.exists_scaledCech_model 1 hc
  rw [scaledCech_one] at hψ hf hp
  obtain ⟨m, β, hβ⟩ := LinearMap.exists_finrank_ker_baseChange_eq hψ
  obtain ⟨g, hg, hle⟩ := β.exists_forall_finrank_ker_baseChange_le (F := F) (Pi.basisFun R (Fin m))
    ((Pi.basisFun R (Fin a)).prod (Pi.basisFun R (Fin m)))
  refine ⟨g, hg, fun L _ _ x T'' h'' hx ↦ ?_⟩
  let _ : Algebra R L := x.toAlgebra
  have : IsScalarTower k R L := .of_algHom x
  rw [Hom.finrank_sections_eq hc (h'' : Hom (IsScalarTower.toAlgHom k R L) T T''),
    Hom.finrank_sections_eq hc (h : Hom (IsScalarTower.toAlgHom k R F) T Q),
    ← (hβ L).some.finrank_eq, ← (hβ F).some.finrank_eq]
  exact hle L hx

end ClassicalLanglands.BunG.TwoChartTorsor

end
