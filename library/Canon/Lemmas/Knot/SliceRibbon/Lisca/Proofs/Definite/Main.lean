/-
The lattice of a definite spanning surface of a slice knot.
-/
import Canon.Knot.GordonLitherland.Proofs.BranchedCover
import Canon.Knot.SliceKnot
import Canon.Knot.Sphere
import Canon.Lemmas.CassonGordon.BranchedCover.RootCoverSmooth
import Canon.Lemmas.CassonGordon.BranchedCover.RootDoubleCover
import Canon.Lemmas.CassonGordon.RationalSphere.Basic
import Canon.Lemmas.CassonGordon.SliceExterior.ConicalTube
import Canon.Lemmas.CassonGordon.SliceExterior.CutFunctionExists
import Canon.Lemmas.CassonGordon.SliceExterior.RootBallHomology
import Canon.Lemmas.CassonGordon.SliceExterior.RootEmbedding
import Canon.Lemmas.CassonGordon.SliceExterior.RootManifold
import Canon.Lemmas.Knot.BranchedCoverUnique
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Definite.BoundaryCover
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Proofs.Definite.Glue

/-!
# Definite spanning surfaces of slice knots

Let a smoothly slice knot have a connected spanning surface whose Gordon–Litherland form has,
in some basis, matrix `ε • A` with `A` positive definite.  The double cover of the ball branched
along the pushed surface has that intersection form, the one branched along the slice disc is a
rational ball, and both have the double branched cover of the knot as boundary.  So, if negative
definite forms of closed four-manifolds are diagonal, `A = M * Mᵀ` for a square integral `M`.

## Main results

* `Knot.SliceRibbon.Lisca.Definite.exists_mul_transpose_eq_of_isSlice`.
-/

open scoped Manifold ContDiff
open Set Function Metric AlgebraicTopology Module Matrix

noncomputable section

namespace Knot.SliceRibbon.Lisca.Definite

/-- Euclidean three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The part of a push-in over the sphere is the knot. -/
theorem preimage_val_eq_carrier_toSphere {n : ℕ} {L : Link (𝓡 3) E₃ n} {F : Set E₃}
    (hF : L.IsSpanningSurface F) {F' : Set E₄} (hF' : L.IsPushedIn F F') :
    (Subtype.val ⁻¹' F' : Set (sphere (0 : E₄) 1)) = L.toSphere.carrier := by
  obtain ⟨f, -, hf0, hf1, -, rfl⟩ := hF'
  ext y
  simp only [Link.carrier, mem_iUnion, mem_range, mem_preimage, mem_image]
  constructor
  · rintro ⟨x, hx, hxy⟩
    by_cases hxL : x ∈ L.carrier
    · obtain ⟨i, t, rfl⟩ : ∃ i t, L i t = x := by
        simpa only [Link.carrier, mem_iUnion, mem_range] using hxL
      refine ⟨i, t, Subtype.ext ?_⟩
      rw [Link.toSphere_apply, ← hxy, hf0 _ hxL, sub_zero, one_smul]
    · obtain ⟨h0, h1⟩ := hf1 x ⟨hx, hxL⟩
      have hn := congrArg (‖·‖) hxy
      simp only [norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 h1.le)] at hn
      linarith
  · rintro ⟨i, t, rfl⟩
    refine ⟨L i t, hF.apply_mem i t, ?_⟩
    rw [hf0 _ (by simp only [Link.carrier, mem_iUnion, mem_range]; exact ⟨i, t, rfl⟩), sub_zero,
      one_smul, Link.toSphere_apply]

/-- In a space with finite first homology a multiple of each one-cycle bounds. -/
theorem exists_zsmul_eq_boundary_of_finite {X : Type} [TopologicalSpace X]
    (h : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))) (c : singularChain X 1)
    (hc : singularChainBoundary X 1 c = 0) :
    ∃ (k : ℤ) (d : singularChain X 2), k ≠ 0 ∧ singularChainBoundary X 2 d = k • c := by
  have : Finite ((singularChainComplexB ℤ X).homology 1) := h
  set x := cycleClass ℤ (singularChainComplexB ℤ X) 1
    ((singularChainLinearEquivFinsupp ℤ X 1).symm c) with hx
  refine ⟨addOrderOf x, ?_⟩
  have h0 : cycleClass ℤ (singularChainComplexB ℤ X) 1
      ((singularChainLinearEquivFinsupp ℤ X 1).symm ((addOrderOf x : ℤ) • c)) =
      cycleClass ℤ (singularChainComplexB ℤ X) 1
        ((singularChainLinearEquivFinsupp ℤ X 1).symm 0) := by
    rw [map_zero, map_zsmul, cycleClass_zero,
      (cycleClass_zsmul _ 1 _ _ (isCycle_singularChainLinearEquivFinsupp_symm c hc)).2, ← hx,
      natCast_zsmul, addOrderOf_nsmul_eq_zero]
  obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff _ _ (by rw [map_zsmul, hc, smul_zero])
    (map_zero _)).1 h0
  exact ⟨a, Int.natCast_ne_zero.2 (addOrderOf_pos x).ne', by rw [ha, sub_zero]⟩

/-- **A definite spanning surface of a slice knot has a lattice in the standard one.**  If the
Gordon–Litherland form of a connected spanning surface of a smoothly slice knot has matrix
`ε • A`, `A` positive definite, and negative definite intersection forms of closed oriented
four-manifolds are diagonal, then `A = M * Mᵀ` for a square integral matrix `M`. -/
theorem exists_mul_transpose_eq_of_isSlice (hDiag : DiagonalForms)
    {K : Link (𝓡 3) (sphere (0 : E₄) 1) 1} (hK : IsSlice K) {K₀ : Link (𝓡 3) E₃ 1}
    (hiso : K.IsotopicB K₀.toSphere) {F : Set E₃} (hF : K₀.IsSpanningSurface F)
    (hconn : IsConnected F)
    {G : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))}
    (hG : IsGordonLitherlandForm F G) {r : ℕ}
    (v : Basis (Fin r) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)))
    {A : Matrix (Fin r) (Fin r) ℤ} (hAs : A.IsSymm) (hA : ∀ u, u ≠ 0 → 0 < u ⬝ᵥ A *ᵥ u)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hmat : LinearMap.BilinForm.toMatrix v G = ε • A) :
    ∃ M : Matrix (Fin r) (Fin r) ℤ, M * Mᵀ = A := by
  -- the double cover of the ball along the pushed surface
  obtain ⟨-, -, G₀, -, -, huniq, ⟨F', hF'⟩, hcover⟩ :=
    exists_addEquiv_intersectionForm_eq_gordonLitherlandForm_proved Nat.one_pos K₀ F hF hconn
  obtain ⟨⟨X, _, _, _, oX, π, hπ⟩, hform⟩ := hcover F' hF'
  obtain ⟨Q, hQ, -, ψ, hψ⟩ := hform X oX π hπ
  obtain rfl := huniq G hG
  have : T2Space X := hπ.1
  have : CompactSpace X := hπ.2.1
  have hcar := preimage_val_eq_carrier_toSphere hF hF'
  have hp : K₀.toSphere 0 0 ∈ (Subtype.val ⁻¹' F' : Set (sphere (0 : E₄) 1)) := by
    rw [hcar]
    simp only [Link.carrier, mem_iUnion, mem_range]
    exact ⟨0, 0, rfl⟩
  have : PreconnectedSpace X :=
    hπ.preconnectedSpace hp (sphere_subset_closedBall (K₀.toSphere 0 0).2)
  have hdX : Manifold3.IsDoubleBranchedCover ((sphere (0 : E₄) 1).restrictPreimage π)
      K₀.toSphere.carrier := hcar ▸ hπ.isDoubleBranchedCover_sphere
  -- the double cover of the ball along the slice disc
  obtain ⟨E⟩ := hK.nonempty_conicalTube
  obtain ⟨f⟩ := E.nonempty_cutFunction
  obtain ⟨C, hCg⟩ := f.exists_cutOut
  obtain ⟨oC, hoC⟩ := C.exists_isSmoothCyclicBranchedCover_proj 2
  obtain ⟨_, _, _, _, _, oN, oV, j, hjv, -, -, -, -, hjr, -⟩ := f.exists_boundedManifold_rootBall 2
  -- their common boundary
  let N := {q : E₄ × ℂ | ‖q.1‖ = 1 ∧ q.2 ^ 2 = f.toFun q.1}
  have hN : N = C.rootCover 2 := Set.ext fun q => by
    rw [C.mem_rootCover, hCg, mem_sphere_zero_iff_norm]
    rfl
  let e₁ : N ≃ₜ C.rootCover 2 := Homeomorph.setCongr hN
  obtain ⟨e₂⟩ := Link.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic hiso
    C.isDoubleBranchedCover_proj hdX
  have : CompactSpace (π ⁻¹' sphere (0 : E₄) 1) := isCompact_iff_compactSpace.1
    ((isClosed_sphere.preimage hπ.2.2.1.continuous).isCompact)
  have : CompactSpace N := (e₁.trans e₂).symm.compactSpace
  have : T2Space N := (e₁.trans e₂).isEmbedding.t2Space
  have := hoC.connectedSpace
  have : ConnectedSpace N := e₁.symm.surjective.connectedSpace e₁.symm.continuous
  have := (hoC.isRationalHomologySphere Nat.prime_two.isPrimePow).2.2.2.2.2
  refine exists_mul_transpose_eq_of_glue hDiag hQ oV oN
    ⟨fun q => (e₁.trans e₂ q).1, continuous_subtype_val.comp (e₁.trans e₂).continuous⟩
    (Subtype.val_injective.comp (e₁.trans e₂).injective) ?_ j
    (fun a b hab => Subtype.ext (by rw [← hjv a, ← hjv b, hab])) hjr
    (exists_zsmul_eq_boundary_of_finite (Finite.of_equiv _
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of (C.rootCover 2))
          e₁)).symm.toLinearEquiv.toEquiv))
    (fun c hc => ?_) hAs hA (x := fun a => ψ (v a)) ?_ hε fun a b => ?_
  · show range (Subtype.val ∘ (e₁.trans e₂)) = _
    rw [(e₁.trans e₂).surjective.range_comp, Subtype.range_coe, hπ.2.2.2.2.1]
  · obtain ⟨k, B, hk, hB⟩ :=
      f.exists_zsmul_eq_boundary_rootBall (p := 2) (e := 1) Nat.prime_two (by norm_num) hc
    exact ⟨k, B, hk, hB⟩
  · have h := v.span_eq
    rw [show range (fun a => ψ (v a)) = ψ.toIntLinearEquiv.toLinearMap '' range v by
      rw [← range_comp]; rfl, Submodule.span_image, h, Submodule.map_top,
      LinearEquiv.range]
  · rw [hψ]
    simpa using congrFun (congrFun hmat a) b

end Knot.SliceRibbon.Lisca.Definite
