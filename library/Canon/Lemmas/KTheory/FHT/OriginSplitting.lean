/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FixedVector
import Canon.Lemmas.KTheory.FHT.LineSection
import Canon.Lemmas.KTheory.FHT.OriginClass
import Canon.Lemmas.KTheory.FHT.TorusPart

/-!
# The splitting at a point given by a representation of the group

A unitary representation of the group that moves a frame as the group does gives, along a torus,
a splitting at the point of the frame, and over a part with one point a splitting with a frame
over it.  Over the identity its class is the origin of the field over the Cartan algebra.  So
the weights of a class of the point for that origin give its character at the lifts of the
torus.

## Main definitions

* `KTheory.CompactOperatorBundle.TorusSplitting.ofRep`: the splitting of a representation.

## Main results

* `KTheory.CompactOperatorBundle.TorusSplitting.exists_eigenvector`: it has an eigenvector.
* `KTheory.CompactOperatorBundle.IsPointMap.exists_torusSplitting`: the splitting over one point.
* `KTheory.CompactOperatorBundle.HasPointWeights.character_lift`: characters from weights.
* `LieStrata.IsCompactFrame.ofRep_toClass_eq`: the class of the origin.
-/

open LieStrata Function
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}

namespace TorusSplitting

/-- **The splitting of a representation** that moves a frame as the group does. -/
def ofRep (ha : Continuous a) (ha_add : ∀ y y', a (y + y') = a y * a y')
    (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1) (p : P)
    (π : G →* unitary (H →L[ℂ] H)) (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (hπ : ∀ g, g • p = τ.act p (π g)) : τ.TorusSplitting a where
  frame := p
  rep y := π (a y)
  continuous_rep v := (hπc v).comp ha
  rep_add y y' := by rw [ha_add, map_mul]
  rep_int m := by rw [ha_int, map_one]
  smul_frame y := hπ (a y)

/-- **A splitting has an eigenvector.** -/
theorem exists_eigenvector (S : τ.TorusSplitting a) :
    ∃ (ν : ι → ℤ) (v : H), ‖v‖ = 1 ∧
      ∀ y, (S.rep y : H →L[ℂ] H) v = (weightExp ν y : ℂ) • v := by
  obtain ⟨ν, e, he, hfix⟩ := S.exists_shift_fix
  refine ⟨ν, e, he, fun y => ?_⟩
  have h := hfix y
  rw [shift_rep, Submonoid.coe_mul, mul_apply_eq_comp, coe_weightUnitary,
    FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self] at h
  conv_rhs => rw [← h]
  rw [smul_smul, ← Circle.coe_mul, ← weightExp_add_weight, add_neg_cancel, weightExp_zero,
    Circle.coe_one, one_smul]

end TorusSplitting

variable {Γ X₀ P₀ : Type*} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace X₀] [MulAction Γ X₀]
  [ContinuousSMul Γ X₀] [TopologicalSpace P₀] [MulAction Γ P₀]
  {τ₀ : CompactOperatorBundle Γ X₀ H P₀} {inc : Γ →* G} {F : P₀ → P} {c : X}
  {a₀ : (ι → ℝ) → Γ}

omit [Fintype ι] in
/-- **The splitting over one point of a splitting at its image.** -/
theorem IsPointMap.exists_torusSplitting [Subsingleton X₀] (hF : IsPointMap τ₀ τ inc F c)
    (x₀ : X₀) (ha₀ : ∀ y, inc (a₀ y) = a y) (S : τ.TorusSplitting a) (hS : S.point = c) :
    ∃ T : τ₀.TorusSplitting a₀, F T.frame = S.frame ∧ T.rep = S.rep := by
  obtain ⟨q, -⟩ := τ₀.surjective_proj x₀
  obtain ⟨u, hu⟩ := τ.exists_act_eq (F q) S.frame ((hF.proj_map q).trans hS.symm)
  have hframe : F (τ₀.act q u) = S.frame := (hF.map_act q u).trans hu
  refine ⟨⟨τ₀.act q u, S.rep, S.continuous_rep, S.rep_add, S.rep_int, fun y => hF.injective ?_⟩,
    hframe, rfl⟩
  rw [hF.map_smul, hF.map_act (τ₀.act q u), hframe, ha₀]
  exact S.smul_frame y

/-- **The weights give the character at the lifts of the torus.** -/
theorem HasPointWeights.character_lift {C : τ.SplittingClass a} {T : τ₀.TorusSplitting a₀}
    {y : equivariantK0 (1 : τ₀.FrameExtension T.frame →* (ℂ →ₐ[ℂ] ℂ))} {g : (ι → ℤ) →₀ ℤ}
    (h : HasPointWeights a C inc F T.frame y g) (ha₀ : ∀ z, inc (a₀ z) = a z)
    {S : τ.TorusSplitting a} (hC : S.toClass = C) (hf : F T.frame = S.frame)
    (hr : T.rep = S.rep) (z : ι → ℝ) :
    equivariantK0.character (T.lift z) y = g.sum fun μ k => (k : ℂ) * weightExp μ z :=
  h S hC hf.symm (T.lift z) z (ha₀ z) (by rw [T.frameRep_lift, hr])

end KTheory.CompactOperatorBundle

namespace LieStrata.IsCompactFrame

open KTheory CompactOperatorBundle

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ) {K P : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

include hF in
/-- **The splitting of a representation at the identity is the origin of a field over the Cartan
algebra** whose origin the normalising elements fix. -/
theorem ofRep_toClass_eq {Λ : (ι → ℝ) → τ.SplittingClass hF.torusElement}
    (hΛ : IsSplittingField (fun z => Conjugation.mk (hF.torusElement z)) Set.univ Λ)
    (hΛ₀ : ∀ (g : G) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
      (hg : ∀ y, hF.torusElement (A y) = g * hF.torusElement y * g⁻¹)
      (hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
      (∀ x, toMatrix G g * torusDir b φ x * (toMatrix G g).adjugate = torusDir b φ (A x)) →
        (Λ 0).map g A hg hA = Λ 0)
    {p : P} {π : G →* unitary (K →L[ℂ] K)}
    (hπc : ∀ v : K, Continuous fun g => (π g : K →L[ℂ] K) v) (hπ : ∀ g, g • p = τ.act p (π g))
    (hp : τ.proj p = Conjugation.mk 1) :
    (TorusSplitting.ofRep hF.continuous_torusElement hF.torusElement_add hF.torusElement_intCast
      p π hπc hπ).toClass = Λ 0 := by
  refine hF.eq_of_forall_map_eq ?_ (fun g A hg hA h => hΛ₀ g A hg hA h)
    fun g A hg hA _ => TorusSplitting.map_toClass_eq_of_rep hπ rfl (fun _ => rfl) g A hg hA
  rw [SplittingClass.point_toClass, hΛ.point_eq 0 trivial, hF.torusElement_zero]
  exact hp

end LieStrata.IsCompactFrame
