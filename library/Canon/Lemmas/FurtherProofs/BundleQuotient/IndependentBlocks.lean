/-
Blocks with linearly independent coefficients.
-/
import Canon.Lemmas.LowDimensionalTopology.Complexification.Derivations
import Canon.Lemmas.LowDimensionalTopology.Complexification.Functions
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.FurtherProofs.BundleQuotient.CoefficientDifferential
import Canon.Lemmas.FurtherProofs.BundleQuotient.IrreducibleBlocks

/-!
# Blocks with linearly independent coefficients

A representation of the complexification of a simply connected compact group is irreducible in
blocks if the coefficients of each block are linearly independent: a subspace that is stable under
the Lie algebra is stable under the group, which gives a relation between the coefficients.

## Main results

* `BundleQuotient.injective_of_isComplexification`: a compact group consists of points of its
  complexification.
* `BundleQuotient.BlockRepresentation.isIrreducible`
-/

noncomputable section

open LowDimensionalTopology.Complexification HopfAlgebra Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace BundleQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [TopologicalSpace G]
  [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type} [CommRing A] [HopfAlgebra ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}

variable (E) in
include E in
/-- A compact Lie group consists of points of its complexification. -/
theorem injective_of_isComplexification (hι : IsComplexification ι) : Function.Injective ι := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, φ, hφ, hinj, -⟩ := LieGroup.exists_injective_unitary_representation E G
  refine fun g h hgh ↦ hinj (Matrix.ext fun i j ↦ ?_)
  obtain ⟨a, ha⟩ := hι.range_eq.superset
    (isRepresentativeFunction_toPoints hφ (coord φ false i j))
  have ha' (x : G) : (ι x).ofConv a = φ x i j := by
    simpa [toPoints_coord] using congrFun ha x
  rw [← ha', ← ha', hgh]

variable [FiniteDimensional ℝ E] [SimplyConnectedSpace G]
  {δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] PointDerivation ℂ A}

/-- **Blocks with linearly independent coefficients are irreducible under the Lie algebra** and have
determinant one. -/
theorem BlockRepresentation.isIrreducible (hι : IsComplexification ι)
    (hδ : IsDifferential 𝓘(ℝ, E) ι δ) {V : BlockRepresentation ℂ A}
    {ρ : G →* Matrix.specialUnitaryGroup (Fin V.n) ℂ} (hρ : Continuous ρ)
    (hV : ∀ g i j, (ρ g).1 i j = (ι g).ofConv (V.c i j))
    (hind : ∀ b, LinearIndependent ℂ fun p : {i // V.block i = b} × {i // V.block i = b} ↦
      V.c p.1 p.2) : V.IsIrreducible := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let φ : G →* Matrix (Fin V.n) (Fin V.n) ℂ :=
    (Matrix.specialUnitaryGroup (Fin V.n) ℂ).subtype.comp ρ
  have hφ : Continuous φ := continuous_subtype_val.comp hρ
  have hφV (g i j) : φ g i j = (ι g).ofConv (V.c i j) := hV g i j
  have hblock (g) (i j) (h : V.block i ≠ V.block j) : φ g i j = 0 := by
    rw [hφV, V.eq_zero_of_block_ne i j h, map_zero]
  have hinj : Function.Injective φ := fun g h hgh ↦
    injective_of_isComplexification E hι <| WithConv.ofConv_injective <|
      AlgHom.ext_of_adjoin_eq_top V.adjoin_eq_top <| by
        rintro _ ⟨p, rfl⟩
        exact ((hV g _ _).symm.trans (congrFun (congrFun hgh _) _)).trans (hV h _ _)
  refine ⟨fun b U hU hstab ↦ ?_, fun b ↦ ?_⟩
  · by_contra! hne
    obtain ⟨h0, v, hv, hvU⟩ := hne
    obtain ⟨u, hu, hu0⟩ := U.ne_bot_iff.1 h0
    obtain ⟨l, hlv, hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvU inferInstance
    have hG : ∀ g, ∀ w ∈ U, Matrix.vecMul w (φ g) ∈ U := by
      refine WittenVolume.forall_of_forall_exp hφ (fun g ↦ ∀ w ∈ U, Matrix.vecMul w (φ g) ∈ U)
        (by simp) (fun g h hg hh w hw ↦ ?_) fun g X hX hg w hw ↦ ?_
      · rw [map_mul, ← Matrix.vecMul_vecMul]
        exact hh _ (hg w hw)
      · rw [← LieGroup.range_repDeriv (E := E) hφ hinj] at hX
        obtain ⟨Z, rfl⟩ := hX
        rw [hg, ← Matrix.mulVec_transpose, ← Matrix.exp_transpose]
        refine WittenVolume.exp_mulVec_mem (fun w hw ↦ ?_) hw
        rw [Matrix.mulVec_transpose]
        convert hstab (δ Z) w hw using 1
        ext j
        simp only [toForm_eq_repDeriv hδ hφ hV Z]
        rfl
    have hval (i j) (h : ¬(V.block i = b ∧ V.block j = b)) (g : G) : u i * φ g i j = 0 := by
      by_cases hi : V.block i = b
      · rw [hblock g i j fun hij ↦ h ⟨hi, hij ▸ hi⟩, mul_zero]
      · rw [hU u hu i hi, zero_mul]
    have ha : ∑ p : {i // V.block i = b} × {i // V.block i = b},
        (u p.1 * l (Pi.single p.2.1 1)) • V.c p.1 p.2 = 0 := by
      refine hι.injective (funext fun g ↦ ?_)
      have h : l (u ᵥ* φ g) = 0 := LinearMap.le_ker_iff_map.2 hl (hG g u hu)
      simp only [map_sum, map_smul, map_zero, smul_eq_mul, ← hφV]
      refine Eq.trans ?_ h
      have hj (j) : l (Pi.single j ((u ᵥ* φ g) j)) = ∑ i, u i * φ g i j * l (Pi.single j 1) := by
        rw [← mul_one ((u ᵥ* φ g) j), ← smul_eq_mul, Pi.single_smul, map_smul, smul_eq_mul,
          ← Finset.sum_mul]
        rfl
      rw [← Finset.univ_sum_single (u ᵥ* φ g), map_sum, Finset.sum_congr rfl fun j _ ↦ hj j,
        ← Fintype.sum_prod_type_right' fun i j ↦ u i * φ g i j * l (Pi.single j 1)]
      refine Fintype.sum_of_injective (Prod.map Subtype.val Subtype.val)
        (Subtype.val_injective.prodMap Subtype.val_injective) _ _ (fun q hq ↦ ?_) fun p ↦
          mul_right_comm _ _ _
      rw [hval _ _ (fun h ↦ hq ⟨(⟨q.1, h.1⟩, ⟨q.2, h.2⟩), rfl⟩), zero_mul]
    have hul (i j) (hi : V.block i = b) (hj : V.block j = b) : u i * l (Pi.single j 1) = 0 :=
      Fintype.linearIndependent_iff.1 (hind b) (fun p ↦ u p.1 * l (Pi.single p.2.1 1)) ha
        (⟨i, hi⟩, ⟨j, hj⟩)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
    have hib : V.block i = b := by_contra fun h ↦ hi (hU u hu i h)
    refine hlv ?_
    rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : V.block j = b
    · rw [← mul_one (v j), ← smul_eq_mul, Pi.single_smul, map_smul,
        (mul_eq_zero.1 (hul i j hib hj)).resolve_left hi, smul_zero]
    · rw [hv j hj, Pi.single_zero, map_zero]
  · classical
    refine hι.injective (funext fun g ↦ ?_)
    let Q : Matrix (Fin V.n) (Fin V.n) ℂ := diagonal fun i ↦ if V.block i = b then 1 else 0
    have h := det_mul_idempotent_eq_one hφ hinj (Q := Q) (by simp [Q]) (fun g ↦ by
      ext i j
      by_cases h : V.block i = V.block j
      · simp [Q, h]
      · simp [Q, hblock g i j h]) g
    rw [Matrix.twoBlockTriangular_det _ (fun i ↦ V.block i = b) fun i hi j hj ↦ by
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [Q, hblock g i j (fun h ↦ hi (h.trans hj)), hij]] at h
    have h₁ : (φ g * Q + (1 - Q)).toSquareBlockProp (fun i ↦ V.block i = b) =
        (ι g).ofConv.mapMatrix (Matrix.of fun i j : {i // V.block i = b} ↦ V.c i j) := by
      ext i j
      simp [Q, toSquareBlockProp, i.2, j.2, diagonal_apply, one_apply, hφV]
    have h₂ : (φ g * Q + (1 - Q)).toSquareBlockProp (fun i ↦ ¬V.block i = b) = 1 := by
      ext i j
      simp [Q, toSquareBlockProp, i.2, j.2, diagonal_apply, one_apply, Subtype.ext_iff]
    rw [h₁, h₂, det_one, mul_one] at h
    exact (AlgHom.map_det _ _).trans (h.trans (map_one (ι g).ofConv).symm)

end BundleQuotient

end
