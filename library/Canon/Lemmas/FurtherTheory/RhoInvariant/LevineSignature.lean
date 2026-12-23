/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.FurtherTheory.RhoInvariant.BoundaryOrientation
import Canon.Lemmas.FurtherTheory.RhoInvariant.Homeomorph
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.Family
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.Filling
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.SurfaceBand
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.Solvable.ZeroSurgeryUnique
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Lemmas.TopManifold.ProjectivePlaneCyclicSignature

/-!
# The rho invariant of a zero surgery over the integers

The zero surgery on a knot has a rho invariant over the infinite cyclic group: the mean over the
circle of the Levine–Tristram signatures of the knot.

## Main results

* `FurtherTheory.Rho.exists_isRhoInvariant_iff_levine`: the value, and no other.
-/

open Set Function Metric Topology CategoryTheory AlgebraicTopology
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open Knot FarTopology FarTopology.Rank
open FurtherTheory.RhoInvariant (levineMatrix exists_levineFamily)
open scoped Manifold ContDiff Matrix Real

noncomputable section

namespace FurtherTheory.Rho

/-- **A filling with its signatures.**  The zero surgery on a knot with a Seifert surface bounds a
four-manifold on which the abelianisation extends, with the mean of the Levine–Tristram signatures
as its `L²`-signature and with ordinary signature zero. -/
theorem exists_signatureFilling {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hor : IsSeifertMatrix.IsOrientedSurface k F ν) {r : ℕ} {S₀ : Matrix (Fin r) (Fin r) ℤ}
    (hS₀ : IsSeifertMatrix.OnSurface F ν S₀) :
    ∃ (T : Tube k.toSphere) (W : Type) (_ : TopologicalSpace W) (i : C(T.ZeroSurgerySpace, W))
      (z : singularChain W 4) (a : singularCochain W (Multiplicative ℤ) 1) (ha : IsGroupCocycle a),
      T.IsZeroFramed ∧ CompactSpace W ∧ ConnectedSpace W ∧ IsTopologicalManifold 4 W ∧
      IsEmbedding i ∧ range i = boundary 4 W ∧ IsRelativeFundamentalCycle z ∧
      (∀ x, Surjective (Linking.cocycleHom (Rho.isGroupCocycle_pullCochain ha i) x)) ∧
      IsEquivariantL2Signature a z ((∫ θ in -π..π,
        ((S₀.levineTristramForm (Complex.exp (θ * Complex.I))).hermitianSignature : ℝ)) /
          (2 * π)) ∧
      IsEquivariantL2Signature (fun _ => (1 : Unit)) z 0 := by
  obtain ⟨g, T, β, ρ, α, γ, S, P, rfl, hT, hβ, hrim, htor, hα, hγ, hsm, hlt, hgt, hdet, hP, hSP⟩ :=
    exists_seifertBand hor hS₀
  obtain ⟨W, _, j, j₂, i, z₀, a, ha, h, hWc, hWconn, hW, hi, hrange, hz₀, hH1, ⟨e₁⟩, ⟨e₂⟩, haj, ha₂,
    hsur⟩ := exists_bandFilling hT β hβ ρ hrim htor
  have hS : (S - Sᵀ).det ≠ 0 := by rw [hdet]; exact one_ne_zero
  have hD : Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) ≤ (2 * g : ℕ) := by
    rw [e₂.rank_eq, rank_fin_fun]
  have := hW.t2Space
  have := hW.1
  let _ := TopologicalSpace.metrizableSpaceMetric W
  have hZ := Kirby.ProjectivePlane.isPolyTorsionFreeAbelian_cyclic
  obtain ⟨u, κ, φ, hu, hκ, hφ, hG⟩ := exists_levineFamily h ha haj ha₂ hz₀
    ⟨stereoInv, isOpenEmbedding_stereoInv.continuous⟩ isOpenEmbedding_stereoInv hα hγ hsm hlt hgt hS
    (Rho.not_rowsIndependent_of_rank_le hW hZ ha hz₀.1 hD)
  have hz := isRelativeFundamentalCycle_zsmul hz₀ hu
  refine ⟨T, W, inferInstance, i, u • z₀, a, ha, hT, hWc, hWconn, hW, hi, hrange, hz, hsur, ?_, ?_⟩
  · have e : ∀ w : ℂ, (S₀.levineTristramForm w).hermitianSignature =
        (S.levineTristramForm w).hermitianSignature := fun w => by
      rw [hSP, hermitianSignature_levineTristramForm_congr S₀ hP]
    simp only [e]
    refine isEquivariantL2Signature_of_gram hW hZ ha hz.1 hD hφ (G := (κ : ℂ) • levineMatrix S)
      (Matrix.ext hG) (fun d hd => ?_) (isL2Signature_smul_levineMatrix S hκ)
    rw [Matrix.vecMul_smul, smul_eq_zero_iff_right (by exact_mod_cast hκ.ne')] at hd
    exact eq_zero_of_vecMul_levineMatrix hS hd
  · have : Module.Free ℤ ((singularChainComplexB ℤ W).homology 1) := .of_equiv e₁.symm
    refine isEquivariantL2Signature_unit_zero ha hz.1 hi hrange hH1 e₂ hφ
      (H := (κ : ℂ) • levineQuotient S) (fun k l => ?_) ?_
    · rw [Matrix.smul_apply, mul_smul_comm, ← levineMatrix_apply_eq, hG]
    · have e : ((κ : ℂ) • levineQuotient S).map (MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ) 1) =
          (κ : ℂ) • (levineQuotient S).map (MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ) 1) :=
        Matrix.ext fun k l => map_smul (MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ) 1) (κ : ℂ)
          (levineQuotient S k l)
      rw [e, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hκ.ne'))
        (det_levineQuotient_map_ne_zero hS)

/-- If the abelianisation of a group is infinite cyclic, all homomorphisms onto the integers have
the same kernel. -/
theorem ker_eq_of_surjective {G : Type*} [Group G] (e : Abelianization G ≃* Multiplicative ℤ)
    {φ ψ : G →* Multiplicative ℤ} (hφ : Surjective φ) (hψ : Surjective ψ) : φ.ker = ψ.ker := by
  have key : ∀ χ : G →* Multiplicative ℤ, Surjective χ → χ.ker = Abelianization.of.ker :=
    fun χ hχ => by
      let f := (Abelianization.lift χ).comp e.symm.toMonoidHom
      have hf : Surjective f := fun n => by
        obtain ⟨x, rfl⟩ := hχ n
        exact ⟨e (Abelianization.of x), by simp [f]⟩
      have hinj : Injective f := OrzechProperty.injective_of_surjective_endomorphism
        (MonoidHom.toAdditive f).toIntLinearMap hf
      ext x
      have hx : f (e (Abelianization.of x)) = χ x := by simp [f]
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← hx, ← map_one f, hinj.eq_iff]
      simp
  rw [key φ hφ, key ψ hψ]

/-- **The rho invariant of a zero surgery over the integers.**  For one of its orientations, the
zero surgery on a knot with Seifert matrix `A` has over every homomorphism onto the infinite cyclic
group the mean over the circle of the signatures of `(1 - ω) A + (1 - conj ω) Aᵀ` as its rho
invariant, and no other value. -/
theorem exists_isRhoInvariant_iff_levine
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    (hT : T.IsZeroFramed) {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSphereSeifertMatrix K A) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M) :
    ∃ o : Manifold.Orientation (𝓡 3) M, ∀ (x : M) (φ : FundamentalGroup M x →* Multiplicative ℤ),
      Surjective φ → ∀ ρ : ℝ, IsRhoInvariant o φ ρ ↔ ρ = (∫ θ in -π..π,
        ((A.levineTristramForm (Complex.exp (θ * Complex.I))).hermitianSignature : ℝ)) /
          (2 * π) := by
  obtain ⟨k, F, ν, hKk, ⟨hF, hν, hν1, ho⟩, c, S₀, P, hsm, hb, hS₀, hP, rfl⟩ := hA
  obtain ⟨G, μ, hor, hon⟩ := isSeifertMatrix_of_curves hF hν hν1 ho hsm hb hS₀
  obtain ⟨T₀, W, _, i, z, a, ha, hT₀, _, _, hW, hi, hrange, hz, hsur, hs, hs₀⟩ :=
    exists_signatureFilling hor hon
  obtain ⟨Φ, rfl⟩ := hKk.symm.exists_mapDiffeo_sphere
  have hMp := hM.pathConnectedSpace_of_sphere
  obtain ⟨h⟩ := Tube.nonempty_homeomorph_of_isZeroFramed hT
    ((T₀.isZeroFramed_mapDiffeo_iff Φ).2 hT₀) hM
    ((Manifold3.isDehnSurgery_iff_of_homeomorph Φ.toHomeomorph (fun _ _ => rfl) _ _ _).2
      T₀.isDehnSurgery_zeroSurgerySpace)
  let hC : C(M, T₀.ZeroSurgerySpace) := h
  have hiM : IsEmbedding (i.comp hC) := hi.comp h.isEmbedding
  have hrangeM : range (i.comp hC) = boundary 4 W := by
    rw [← hrange]
    exact h.surjective.range_comp i
  have : T2Space M := h.symm.t2Space
  obtain ⟨o₀⟩ : Nonempty (Manifold.Orientation (𝓡 3) M) := by
    obtain ⟨-, N, _, _, _, oN, -, ⟨g⟩⟩ :=
      hM.exists_isOrientedDehnSurgery_knot (Manifold.sphereOrientation 3)
    have : T2Space N := g.t2Space
    obtain ⟨μN⟩ := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 3)).1 ⟨oN⟩
    rw [finrank_euclideanSpace_fin] at μN
    refine (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 3)).2 ?_
    rw [finrank_euclideanSpace_fin]
    exact ROrientation.nonempty_of_homeomorph g.symm μN
  obtain ⟨o, zM, b, hzM, hbb, hd⟩ := exists_boundary_eq_isFundamentalCycle o₀ hW hiM hrangeM hz
  refine ⟨o, fun x φ hφ => ?_⟩
  obtain ⟨e⟩ := hM.nonempty_abelianization_mulEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0) x
  have hφ₀ : Surjective (Linking.cocycleHom (Rho.isGroupCocycle_pullCochain ha (i.comp hC)) x) :=
    fun n => by
      obtain ⟨y, rfl⟩ := hsur (h x) n
      obtain ⟨y', rfl⟩ := (FundamentalGroup.map_homeomorph_bijective h x).2 y
      exact ⟨y', loopValue_pullCochain (Rho.isGroupCocycle_pullCochain ha i) hC x y'⟩
  have hρ : IsRhoInvariant o φ ((∫ θ in -π..π,
      ((S₀.levineTristramForm (Complex.exp (θ * Complex.I))).hermitianSignature : ℝ)) /
        (2 * π)) :=
    isRhoInvariant_of_ker_eq Kirby.ProjectivePlane.isPolyTorsionFreeAbelian_cyclic hφ₀
      (ker_eq_of_surjective e hφ₀ hφ)
      ⟨hMp.connectedSpace, W, inferInstance, i.comp hC, zM, z, b, a, hW, inferInstance, hiM,
        hrangeM, hzM, hz, hbb, hd, ha, Linking.inducesHom_cocycleHom _ x, _, 0, hs, hs₀,
        (sub_zero _).symm⟩
  simp only [hermitianSignature_levineTristramForm_congr S₀ hP]
  exact fun ρ => ⟨fun h => isRhoInvariant_unique h hρ, fun h => h ▸ hρ⟩

end FurtherTheory.Rho
