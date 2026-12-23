/-
Manifolds with a surface of cone angle `π` as orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeCharts
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Double
import Canon.Lemmas.FurtherProofs.Orbifold.Singular

/-!
# Manifolds with a surface of cone angle `π`

A manifold with local equations of a submanifold of codimension two is an orbifold, of which the
projection is the branched double cover near each point.

## Main definition

* `FurtherProofs.Orbifold.ConeManifold D`: the manifold as an orbifold.

## Main results

* `FurtherProofs.Orbifold.ConeManifold.isCoverAt`: the projection.
* `FurtherProofs.Orbifold.ConeManifold.singularSet_eq`: the singular points.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold MeasureTheory FieldTheoryResults.RTDefect

noncomputable section

namespace FurtherProofs.Orbifold

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] (D : ConeStructure J M)

/-- The quotient by an involution. -/
private theorem isFiniteQuotient {τ : F ≃ₗ[ℝ] F} {p : F → M} (hτ : τ * τ = 1) (hp : Continuous p)
    (ho : IsOpenMap p) (h : ∀ u v, p u = p v ↔ v = u ∨ v = τ u) :
    IsFiniteQuotient 𝓘(ℝ, F) (Subgroup.zpowers τ) (rangeFactorization p) where
  contMDiff_smul g := g.1.toContinuousLinearEquiv.contDiff.contMDiff
  continuous := hp.subtype_mk _
  isOpenMap := ho.subtype_mk _
  surjective := rangeFactorization_surjective
  eq_iff {u v} := by
    refine Subtype.ext_iff.trans ((h u v).trans ⟨?_, ?_⟩)
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ v⟩
      · exact ⟨⟨τ, Subgroup.mem_zpowers τ⟩, rfl⟩
    · rintro ⟨⟨_, k, rfl⟩, rfl⟩
      have h1 : τ ^ (2 : ℤ) = 1 := (zpow_two τ).trans hτ
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · exact .inl (congrArg (· u) (by simp [zpow_mul, h1] : τ ^ (2 * m) = 1))
      · exact .inr (congrArg (· u) (by simp [zpow_add, zpow_mul, h1] : τ ^ (2 * m + 1) = τ))
  null_fixed {_ _ g} _ hg := by
    refine measure_mono_null (fun z hz => ?_) (Measure.addHaar_submodule _
      (LinearMap.ker (g.1.toLinearMap - LinearMap.id)) fun h1 => hg (Subtype.ext ?_))
    · exact sub_eq_zero.2 hz.2
    · exact LinearEquiv.toLinearMap_injective (sub_eq_zero.1 (LinearMap.ker_eq_top.1 h1))

variable [T2Space M] [SigmaCompactSpace M]

private theorem exists_orbifoldSpace : ∃ S : OrbifoldSpace 𝓘(ℝ, F) M,
    (∀ y, D.IsCoverAt 𝓘(ℝ, F) S.proj y) ∧ S.regular = {y | IsRegularPoint S.proj y} ∧
      IsLocallyDouble 𝓘(ℝ, F) M := by
  choose τ p hτ ho hx hp hD using D.exists_chart
  have hc (x : M) : Continuous (p x) := continuous_iff_continuousAt.2 fun v => by
    obtain ⟨k, w, hk, hw⟩ := hD x v
    exact hw.eventually_contMDiffAt_proj.self_of_nhds.continuousAt
  obtain ⟨s, hs, hsu⟩ := countable_cover_nhds_of_sigmaCompact fun x =>
    (ho x).isOpen_range.mem_nhds (hx x)
  have : Countable s := hs.to_subtype
  have (x : s) : Finite (Subgroup.zpowers (τ x)) := finite_zpowers.2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (pow_two _).trans (hτ x)⟩)
  have h : IsOrbifoldAtlas 𝓘(ℝ, F) (fun x : s => Subgroup.zpowers (τ x)) fun x : s => p x :=
    { isFiniteQuotient x := isFiniteQuotient (hτ x) (hc x) (ho x) (hp x)
      isOpen_range x := (ho x).isOpen_range
      exists_eq x := by
        obtain ⟨y, hy, v, hv⟩ := mem_iUnion₂.1 (hsu ▸ mem_univ x)
        exact ⟨⟨y, hy⟩, v, hv⟩
      exists_lift {x y v w} _ e := by
        obtain ⟨φ, h1, -, h2, h3, h4⟩ := (hD x v).exists_openPartialHomeomorph (hD y w) e.symm rfl
          rfl
        exact ⟨φ, h2, h3, h4, v, h1, rfl⟩ }
  refine ⟨h.orbifoldSpace, fun ⟨x, v⟩ => ?_, rfl, fun (⟨x, v⟩ : Σ _ : s, F) =>
    ⟨_, (isOpenMap_sigmaMk univ isOpen_univ).mem_nhds ⟨v, mem_univ v, rfl⟩, ?_⟩⟩
  swap
  · rintro (_ : Σ _ : s, F) ⟨u, -, rfl⟩
    refine le_trans (encard_le_encard (t := Sigma.mk x '' ({u, τ x u} : Set F)) ?_) ?_
    · rintro (_ : Σ _ : s, F) ⟨⟨v, -, rfl⟩, hv⟩
      exact ⟨v, (hp x u v).1 (mem_singleton_iff.1 hv).symm, rfl⟩
    · refine (encard_image_le _ _).trans ((encard_insert_le _ _).trans ?_)
      rw [encard_singleton, one_add_one_eq_two]
  let _ := sigmaChartedSpace (H := F) fun _ : s => F
  have h1 := isLocalDiffeomorph_sigmaMk (fun _ : s => F) 𝓘(ℝ, F) (n := ∞) x v
  refine ((hD x _).comp h1.localInverse_isLocalDiffeomorphAt).congr ?_
  filter_upwards [h1.localInverse.open_source.mem_nhds h1.localInverse_mem_source] with q hq
  exact (congrArg (fun q : Σ _ : s, F => p q.1 q.2) (h1.localInverse_right_inv hq)).symm

/-- The manifold as an orbifold with the cone angle `π` along the zeros of the equations. -/
def ConeManifold (_D : ConeStructure J M) : Type := M

instance : TopologicalSpace (ConeManifold D) := inferInstanceAs (TopologicalSpace M)

instance : T2Space (ConeManifold D) := inferInstanceAs (T2Space M)

omit [J.Boundaryless] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- The dimension is finite.  In the instance below this is a term on `D`, so that it is found by
unification. -/
theorem ConeStructure.finiteDimensional (_D : ConeStructure J M) : FiniteDimensional ℝ F := ‹_›

instance : @OrbifoldSpace F _ _ D.finiteDimensional F _ 𝓘(ℝ, F) (ConeManifold D) _ :=
  (exists_orbifoldSpace D).choose

namespace ConeManifold

variable {D}

/-- The projection is the branched double cover. -/
theorem isCoverAt (y : OrbifoldSpace.Cover 𝓘(ℝ, F) (ConeManifold D)) :
    D.IsCoverAt 𝓘(ℝ, F) (OrbifoldSpace.proj : _ → ConeManifold D) y :=
  (exists_orbifoldSpace D).choose_spec.1 y

theorem isSharp : OrbifoldSpace.IsSharp 𝓘(ℝ, F) (ConeManifold D) := fun y =>
  (Set.ext_iff.1 (exists_orbifoldSpace D).choose_spec.2.1 y).2

open OrbifoldSpace in
/-- **The singular points** are the zeros of the equations. -/
theorem singularSet_eq : singularSet 𝓘(ℝ, F) (ConeManifold D) = D.zeros := by
  ext x
  have h1 := (isCoverAt (lift x : Cover 𝓘(ℝ, F) (ConeManifold D))).exists_injOn_iff rfl
  have h2 : x ∉ singularSet 𝓘(ℝ, F) (ConeManifold D) ↔ ∃ V ∈ 𝓝 (lift x :
      Cover 𝓘(ℝ, F) (ConeManifold D)), InjOn (proj : _ → ConeManifold D) V := by simp [singularSet]
  rw [proj_lift] at h1
  exact not_iff_not.1 (h2.trans h1)

theorem isLocallyDouble : IsLocallyDouble 𝓘(ℝ, F) (ConeManifold D) :=
  (exists_orbifoldSpace D).choose_spec.2.2

end ConeManifold

end FurtherProofs.Orbifold
