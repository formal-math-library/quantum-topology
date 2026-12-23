/-
A compact simply connected Lie group as a compact form of its complexified Lie algebra.
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.LowDimensionalTopology.LieDecomposition.ComplexifiedLieAlgebra
import Canon.Lie.CompactForm

/-!
# The complexified Lie algebra as matrices

A compact simply connected Lie group is isomorphic to a group of unitary matrices, and the
differential of the isomorphism identifies `ℂ ⊗ 𝔤` with the complex span of the Lie algebra of that
group.

## Main results

* `FurtherProofs.VerlindeVolume.exists_complexifiedModel`
-/

open LieGroup Matrix KTheory
open scoped Manifold ContDiff TensorProduct Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace FurtherProofs.VerlindeVolume

/-- **The complexified Lie algebra as matrices**: a compact simply connected Lie group is a simply
connected compact form of its complexified Lie algebra, through the complex linear extension of the
differential. -/
theorem exists_complexifiedModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Type*) [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [SimplyConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] :
    ∃ (n : ℕ) (K : Subgroup (unitaryGroup (Fin n) ℂ)) (_ : CompactSpace K) (e : G ≃ₜ* K)
      (ι : G →* Matrix (Fin n) (Fin n) ℂ)
      (Φ : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      (∀ g, ι g = toMatrix K (e g)) ∧
      LieAlgebra.IsKilling.IsSimplyConnectedCompactForm (matrixSubmonoid K) Φ ∧
      ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, Φ (1 ⊗ₜ X) = repDeriv (E := E) ι (@id E X) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ι, hι, hinj, hu⟩ := LieGroup.exists_injective_unitary_representation E G
  let f : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (repDeriv (E := E) ι).toLinearMap
  have hf : ∀ X Y : GroupLieAlgebra 𝓘(ℝ, E) G, f ⁅X, Y⁆ = f X * f Y - f Y * f X := by
    intro X Y
    have h1 : repDeriv (E := E) ι (lieBracketCLM 𝓘(ℝ, E) G (@id E X) (@id E Y)) =
        repDeriv (E := E) ι (@id E X) * repDeriv ι (@id E Y) -
          repDeriv ι (@id E Y) * repDeriv ι (@id E X) := by
      rw [lieBracketCLM_eq_neg_structureForm, map_neg, repDeriv_structureForm hι, neg_sub]
    exact (congrArg (fun Z : E => repDeriv (E := E) ι Z) (lieBracketCLM_apply X Y)).symm.trans h1
  have hskew : ∀ X, (f X)ᴴ = -f X := fun X =>
    WittenVolume.conjTranspose_eq_neg hu ((range_repDeriv (E := E) hι hinj).le ⟨X, rfl⟩)
  let Φ : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ := f.liftBaseChange ℂ
  have hΦt : ∀ (c : ℂ) X, Φ (c ⊗ₜ X) = c • f X := fun c X => LinearMap.liftBaseChange_tmul _ _ _ _
  have hΦlie : ∀ v w, Φ ⁅v, w⁆ = Φ v * Φ w - Φ w * Φ v := by
    intro v w
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      refine (congrArg Φ (add_lie a b w)).trans ((map_add Φ _ _).trans ?_)
      rw [ha, hb, map_add]; noncomm_ring
    | tmul c X =>
      induction w using TensorProduct.induction_on with
      | zero =>
        refine (congrArg Φ (lie_zero (c ⊗ₜ[ℝ] X))).trans ?_
        simp
      | add a b ha hb =>
        refine (congrArg Φ (lie_add (c ⊗ₜ[ℝ] X) a b)).trans ((map_add Φ _ _).trans ?_)
        rw [ha, hb, map_add]; noncomm_ring
      | tmul d Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, hΦt, hΦt, hΦt, hf, smul_mul_smul_comm,
          smul_mul_smul_comm, mul_comm d c, smul_sub]
  have hΦinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨X, Y, rfl⟩ : ∃ X Y, w = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y := by
      clear hw
      induction w using TensorProduct.induction_on with
      | zero => exact ⟨0, 0, by simp⟩
      | tmul c X =>
        refine ⟨c.re • X, c.im • X, ?_⟩
        rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', ← TensorProduct.add_tmul, Complex.real_smul, mul_one,
          Complex.real_smul, Complex.re_add_im]
      | add a b ha hb =>
        obtain ⟨X, Y, rfl⟩ := ha
        obtain ⟨X', Y', rfl⟩ := hb
        exact ⟨X + X', Y + Y', by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩
    rw [map_add, hΦt, hΦt, one_smul] at hw
    have hw' : -f X + Complex.I • f Y = 0 := by
      have h := congrArg conjTranspose hw
      rw [conjTranspose_add, conjTranspose_smul, hskew, hskew, Complex.star_def, Complex.conj_I,
        conjTranspose_zero, neg_smul_neg] at h
      exact h
    have hY : f Y = 0 := by
      have h2 : ((2 : ℂ) * Complex.I) • f Y = 0 := by
        calc ((2 : ℂ) * Complex.I) • f Y
            = (f X + Complex.I • f Y) + (-f X + Complex.I • f Y) := by rw [mul_smul, two_smul]; abel
          _ = 0 := by rw [hw, hw', add_zero]
      exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have hX : f X = 0 := by simpa [hY] using hw
    have h0 : ∀ Z, f Z = 0 → Z = 0 := fun Z hZ =>
      repDeriv_injective (E := E) hι hinj (a₁ := @id E Z) (a₂ := 0)
        (hZ.trans (map_zero (repDeriv (E := E) ι)).symm)
    rw [h0 X hX, h0 Y hY, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  have hrange : LinearMap.range Φ = Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)) := by
    refine le_antisymm ?_ (Submodule.span_le.2 fun A hA => ?_)
    · rintro _ ⟨v, rfl⟩
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul c X =>
        rw [hΦt]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ((range_repDeriv (E := E) hι hinj).le ⟨X, rfl⟩))
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
    · obtain ⟨X, rfl⟩ := (range_repDeriv (E := E) hι hinj).ge hA
      exact ⟨(1 : ℂ) ⊗ₜ X, (hΦt _ _).trans (one_smul _ _)⟩
  -- the group of matrices
  let F : G →* unitaryGroup (Fin n) ℂ := ι.codRestrict _ hu
  have hFi : Function.Injective F := fun a b h => hinj (congrArg Subtype.val h)
  let e₀ : G ≃* F.range := MonoidHom.ofInjective hFi
  have he₀ : Continuous e₀ := (hι.subtype_mk _).subtype_mk _
  let h₀ : G ≃ₜ F.range := he₀.homeoOfEquivCompactToT2 (f := e₀.toEquiv)
  let e : G ≃ₜ* F.range :=
    { e₀ with
      continuous_toFun := he₀
      continuous_invFun := h₀.symm.continuous }
  have hM : matrixSubmonoid F.range = MonoidHom.mrange ι := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨F a, ⟨a, rfl⟩, rfl⟩
  have hr : Function.Bijective ι.mrangeRestrict :=
    ⟨fun a b h => hinj (congrArg Subtype.val h), ι.mrangeRestrict_surjective⟩
  have hrc : Continuous ι.mrangeRestrict := hι.subtype_mk _
  let h₁ : G ≃ₜ MonoidHom.mrange ι :=
    hrc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hr)
  refine ⟨n, F.range, h₀.compactSpace, e, ι, Φ, fun g => rfl, ?_, fun X =>
    (hΦt 1 X).trans (one_smul _ _)⟩
  rw [hM]
  exact
    { isUnit := by
        rintro _ ⟨a, rfl⟩
        exact (Group.isUnit a).map ι
      isCompact := by
        rw [MonoidHom.coe_mrange]
        exact isCompact_range hι
      simplyConnectedSpace := (h₁.symm.toHomotopyEquiv).simplyConnectedSpace
      map_lie := hΦlie
      injective := hΦinj
      range_eq := hrange }

end FurtherProofs.VerlindeVolume

end
