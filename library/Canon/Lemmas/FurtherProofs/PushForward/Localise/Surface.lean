/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.SurfaceTube
import Canon.Lemmas.FurtherProofs.PushForward.BaseChart
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Product
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Push
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Thom
import Canon.Lemmas.FurtherProofs.PushForward.TubeActions

/-!
# Surfaces and classes that are zero at an element of a torus

The values of a surface at a class that is zero at an element of a torus are zero at this element.

## Main results

* `KTheory.CompactOperatorBundle.isZeroAlong_of_pullbackK0_id`: the pull-back along the identity.
* `KTheory.ConjugationTwisting.IsTubePush.isZeroAlong`: the values of a surface.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

variable {K G Z H P : Type*} [Group K] [IsMulCommutative K] [TopologicalSpace K] [Group G]
  [TopologicalSpace G] [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P} {φ : K →ₜ* G} {t : K}
  {f : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))} {z : equivariantK0 τ.action}

/-- A class is zero at `t` if its pull-back along the identity is. -/
theorem isZeroAlong_of_pullbackK0_id {a : EquivariantMap G Z Z} (ha : ∀ x, a.1 x = x)
    (hp : IsProperMap a.1)
    (h : (τ.pullback a).IsZeroAlong φ t f (τ.pullbackK0 a hp z)) : τ.IsZeroAlong φ t f z := by
  have hb : IsBundleMapAlong (MonoidHom.id G) τ (τ.pullback a) id
      fun p => ⟨(τ.proj p, p), ha _⟩ :=
    ⟨(τ.continuous_proj.prodMk continuous_id).subtype_mk _, fun _ => rfl,
      fun p u => Subtype.ext (Prod.ext (τ.proj_act p u) rfl),
      fun g p => Subtype.ext (Prod.ext (τ.proj_smul g p) rfl)⟩
  have hi : IsBundleMapAlong (MonoidHom.id G) τ τ id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h1 : hi.pullClass isProperMap_id continuous_id z = z := by
    refine DFunLike.congr_fun (AlgAction.k0_hom_ext
      (φ := hi.pullClass isProperMap_id continuous_id) (ψ := AddMonoidHom.id _) fun e => ?_) z
    simp only [IsBundleMapAlong.pullClass, restrictMap_of, AddMonoidHom.id_apply]
    refine congrArg equivariantK0.of ?_
    cases e
    simp only [mapIdempotent]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply]
    ext
    · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
    · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
      rfl
  have h2 := h.pullClass hb isProperMap_id continuous_id (φ' := φ) fun _ => rfl
  rw [← τ.pullClass_pullback hp, (τ.isBundleMapAlong_pullback_id a).pullClass_pullClass hp
    continuous_id hb isProperMap_id continuous_id hi isProperMap_id continuous_id (fun _ => rfl)
    (fun _ => rfl), h1] at h2
  exact h2

omit [T2Space Z] in
/-- Pull-backs of twisted classes along a homomorphism and a proper map are twisted classes. -/
theorem pullbackK0_alongK0_mem_twistedK [IsTopologicalGroup G] [CompactSpace G]
    {G' Y : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
    [TopologicalSpace Y] [MulAction G' Y] [ContinuousSMul G' Y] {ψ : G' →ₜ* G}
    {a : EquivariantMap G' Y (Along ψ Z)} (ha : IsProperMap a.1) (hz : z ∈ τ.twistedK) :
    (τ.along ψ).pullbackK0 a ha (τ.alongK0 ψ z) ∈ ((τ.along ψ).pullback a).twistedK :=
  (congrArg (· ∈ ((τ.along ψ).pullback a).twistedK) (τ.pullClass_eq_pullbackK0 ψ a ha z)).mp
    ((τ.isBundleMapAlong_pullback ψ a).augmentation_pullClass ha (map_continuous ψ) hz)

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle FurtherProofs.PushForward

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction

/-- **The values of a surface at classes that are zero at `t`** are zero at `t`. -/
theorem IsTubePush.isZeroAlong {K n : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [ConnectedSpace K] [IsMulCommutative K] [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {φ : K →ₜ* G} {t : K}
    {f : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))} {g p m d : ℕ} {H P : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) H P} {T : PowerSystem τ d}
    {O : NormalSpinors G g p m d} {x : T.CirclesK p} {y : T.CirclesK (m + 1)}
    (hxy : IsTubePush T O x y)
    (hx : (T.twisting p).IsZeroAlong ((diagonalHom G p).comp φ) t f x.val) :
    (T.twisting (m + 1)).IsZeroAlong ((diagonalHom G (m + 1)).comp φ) t f y.val := by
  unfold IsTubePush at hxy
  obtain ⟨Q₀, _, _, σ₀, c₀, hxy⟩ := hxy
  obtain ⟨Q', _, _, τ', ν', y', hxy⟩ := hxy
  obtain ⟨Q, _, _, σ, ν, c, hxy⟩ := hxy
  obtain ⟨π, j, hj, z, hc₀, hy', hc, -, hpush, hthom⟩ := hxy
  have := t2Space_connection G g p m
  have h1 : ((T.twisting p).along (powerHom G fun _ : Fin p => (0 : Fin (m + 1)))).IsZeroAlong
      ((diagonalHom G (m + 1)).comp φ) t f ((T.twisting p).alongK0 _ x.val) :=
    isZeroAlong_comp_iff.1 hx
  have h2 : (inSystem (g := g) T).IsZeroAlong ((diagonalHom G (m + 1)).comp φ) t f
      (inPull T x.val) := h1.pullbackK0 isProperMap_tubeInMap
  have h3 := ((isZeroAlong_iff_of_isProduct hc₀ ν
    (pullbackK0_alongK0_mem_twistedK isProperMap_tubeInMap x.2) hc).2
      h2).of_isTubularPushforward hpush
  exact (isZeroAlong_iff_of_isProduct hc₀ ν' y.2 hy').1
    (isZeroAlong_of_pullbackK0_id (fun _ => rfl) isProperMap_id (h3.of_isThomImage hthom))

end ConjugationTwisting

end KTheory
