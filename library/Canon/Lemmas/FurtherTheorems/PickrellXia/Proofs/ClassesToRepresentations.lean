/-
From the ergodicity on classes of representations to the ergodicity on representations.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CentralFamily
import Canon.Lemmas.FurtherTheorems.PickrellXia.ConjugateAverage
import Canon.Lemmas.FurtherTheorems.PickrellXia.Proofs.ConjugateNull
import Canon.Lemmas.FurtherTheorems.PickrellXia.Proofs.DenseImage
import Canon.Lemmas.FurtherTheorems.PickrellXia.SmoothPoint

/-!
# From classes of representations to representations

Let `A` be a measurable set of representations of a surface group in a compact connected Lie group,
inside a conjugation invariant set `C` and invariant under inner automorphisms.  If the classes of
the representations with almost all conjugates in `A` are null or conull among the classes of `C`,
then `A` is null or conull in `C`, in all local parametrisations at smooth points.

## Main results

* `FurtherTheorems.PickrellXia.null_or_conull_of_classes`
-/

open Set Filter MeasureTheory Function LieGroup.ChartCalculus TopologicalSpace Goldman
open Goldman.CompactErgodicity
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheorems.PickrellXia

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g)
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ a b, Bc a b = B a b) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) (hg : 2 ≤ g)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus π G) ν)
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

include hBc hB hsym hpos hg hcyc hν hr hval in
/-- **From classes to representations.** -/
theorem null_or_conull_of_classes {A C : Set (π →* G)}
    (hA : MeasurableSet[@borel _ (homTopology π G)] A)
    (hC : MeasurableSet[@borel _ (homTopology π G)] C)
    (hconj : ∀ (k : G), ∀ φ ∈ C, conjHom k φ ∈ C)
    (hinn : ∀ (γ : π), ∀ ρ ∈ A, ρ.comp (MulAut.conj γ).toMonoidHom ∈ A)
    (h : ν (HomConj.mk '' {φ | ∀ᵐ k ∂μ, conjHom k φ ∈ A}) = 0 ∨
      ν (HomConj.mk '' C \ HomConj.mk '' {φ | ∀ᵐ k ∂μ, conjHom k φ ∈ A}) = 0) :
    (∀ (n : ℕ) (V : Opens (EuclideanSpace ℝ (Fin n))) (ψ : V → (π →* G)),
      IsLocalParametrization 𝓘(ℝ, E) ψ → (∀ y, IsSmoothPoint 𝓘(ℝ, E) (ψ y)) →
        volume ((V : Set (EuclideanSpace ℝ (Fin n))) ∩ extendParam ψ ⁻¹' A) = 0) ∨
    ∀ (n : ℕ) (V : Opens (EuclideanSpace ℝ (Fin n))) (ψ : V → (π →* G)),
      IsLocalParametrization 𝓘(ℝ, E) ψ → (∀ y, IsSmoothPoint 𝓘(ℝ, E) (ψ y)) →
        volume ((V : Set (EuclideanSpace ℝ (Fin n))) ∩ extendParam ψ ⁻¹' (C \ A)) = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have := secondCountableTopology_of_compact E G
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  have hsm : ∀ {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))} {ψ : V → (π →* G)},
      IsLocalParametrization 𝓘(ℝ, E) ψ → ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin n))), ∀ γ,
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => extendParam ψ w γ) y :=
    fun hψ y hy γ => hψ.contMDiffAt_extendParam γ ⟨y, hy⟩
  have hspan : ∀ {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))} {ψ : V → (π →* G)},
      IsLocalParametrization 𝓘(ℝ, E) ψ → (∀ y, IsSmoothPoint 𝓘(ℝ, E) (ψ y)) →
      ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin n))), ∀ u : π → E,
        (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (extendParam ψ y a) (u b)) →
        ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun w => extendParam ψ w γ) y v +
          (z - chartAd 𝓘(ℝ, E) (extendParam ψ y γ) z) := by
    intro n V ψ hψ hs y hy u hu
    obtain ⟨v, hv⟩ := exists_paramVariation_eq_of_isSmoothPoint e hψ ⟨y, hy⟩ (hs _) (u := u)
      fun a b => by rw [hu, extendParam_coe ψ ⟨y, hy⟩]
    exact ⟨v, 0, fun γ => by rw [map_zero, sub_zero, add_zero]; exact (hv γ).symm⟩
  rcases h with h | h
  · refine .inl fun n V ψ hψ hs => measure_preimage_eq_zero_of_ae_conj μ e hψ hA ?_
    have h1 := Orbit.measure_preimage_classes_eq_zero e B hBc hB hsym hpos hg hcyc hν hr hval volume
      V.isOpen (hsm hψ) (hspan hψ hs) h
    have h2 := measure_setOf_not_dense_eq_zero e hB hsym hpos hg volume V.isOpen (hsm hψ)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2]
      with y hy1 hy2 hyV
    exact (ae_conj_mem_or_notMem μ (fun H hH hZ hH' => by_contra fun hne =>
      hy2 ⟨hyV, hspan hψ hs y hyV, H, hH, hZ, hH', hne⟩) hA hinn).resolve_left fun hk =>
        hy1 ⟨hyV, _, hk, rfl⟩
  · refine .inr fun n V ψ hψ hs => measure_preimage_eq_zero_of_ae_conj μ e hψ (hC.diff hA) ?_
    have h1 := Orbit.measure_preimage_classes_eq_zero e B hBc hB hsym hpos hg hcyc hν hr hval volume
      V.isOpen (hsm hψ) (hspan hψ hs) h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y hy hyV
    by_cases hyC : extendParam ψ y ∈ C
    · obtain ⟨φ, hφ, hφy⟩ : HomConj.mk (extendParam ψ y) ∈
          HomConj.mk '' {φ | ∀ᵐ k ∂μ, conjHom k φ ∈ A} :=
        by_contra fun hn => hy ⟨hyV, ⟨_, hyC, rfl⟩, hn⟩
      obtain ⟨a, ha⟩ := homConj_mk_eq_iff.1 hφy
      filter_upwards [(quasiMeasurePreserving_mul_right μ a).ae hφ] with k hk hkC
      rw [conjHom_mul, ha] at hk
      exact hkC.2 hk
    · refine .of_forall fun k hk => hyC ?_
      have := hconj k⁻¹ _ hk.1
      rwa [← conjHom_mul, inv_mul_cancel, conjHom_one] at this

end FurtherTheorems.PickrellXia
