/-
Copies of families of equations over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.PathEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LivesOn
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification

/-!
# Copies of families of equations over orbifolds

Let two four-orbifolds with bundles be equivalent, by a homeomorphism which is an isometry off a
compact set.  Families of equations on both are copies of each other if their terms only depend on
the connections off this compact set, and agree there.

## Main definition

* `FurtherProofs.Orbifold.Family.IsCopyAt`: copies of families.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.isImage_of_isCopyAt`: copies are images.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.coincidesAt_of_isCopyAt`: there is only
  one copy.
-/

open scoped Manifold Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame I' N 4}
  {F' : QuaternionBundle T'} {C : Set M} {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ'']

/-- For the parameter `l'` the family `P'` is **a copy** of the family `P` for the parameter `l`
along the map `j`.  The terms live on the set `C`, and the metric is multiplied by `G`. -/
structure Family.IsCopyAt (P' : Family F' Λ') (l' : Λ') (P : Family F Λ) (l : Λ) (j : N → M)
    (C : Set M) (G : N → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  metric_eq (x : N) : (P'.metric l').toFun x = (P.metric l).toFun (j x) * G x
  eq_zero {A : M → FormSpace} {y : M} : F.IsConnection A → y ∉ C → P.term l A y = 0
  term_eq {A' : N → FormSpace} {A : M → FormSpace} (x : N) : F'.IsConnection A' →
    F.IsConnection A → (∀ x, j x ∈ C → A' x = A (j x)) → P'.term l' A' x = P.term l A (j x)

/-- Copies of data which live on `C`. -/
theorem Family.IsCopyAt.congr {P' : Family F' Λ'} {l' : Λ'} {P : Family F Λ} {l : Λ} {j : N → M}
    {G : N → Matrix (Fin 4) (Fin 4) ℝ} (h : P'.IsCopyAt l' P l j C G) {Q : Family F' Λ''} {m : Λ''}
    (hQ : Q.CoincidesAt m P' l') : Q.IsCopyAt m P l j C G where
  metric_eq x := hQ.1 ▸ h.metric_eq x
  eq_zero := h.eq_zero
  term_eq x hA' hA hAA' := (congrFun (hQ.2 _ hA') x).trans (h.term_eq x hA' hA hAA')

namespace QuaternionBundle.IsEquivalence

variable [I.Boundaryless] [I'.Boundaryless] [T2Space N] {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} (h : F'.IsEquivalence F j U K) {P : Family F Λ}
  {P' : Family F' Λ}
include h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
/-- The connection on `F` which corresponds to a connection on `F'`. -/
theorem exists_eq_comp (hK : ∀ x ∈ K, j x ∉ C) {A' : N → FormSpace} (hA' : F'.IsConnection A') :
    ∃ A, F.IsConnection A ∧ ∀ x, j x ∈ C → A' x = A (j x) := by
  obtain ⟨A, rfl⟩ := h.carry.surjective A'
  exact ⟨A, h.isConnection_carry.1 hA', fun x hx => h.carry_eq fun h' => hK x h' hx⟩

/-- **There is only one copy**, at connections. -/
theorem coincidesAt_of_isCopyAt (hK : ∀ x ∈ K, j x ∉ C) {P' : Family F' Λ'} {l' : Λ'} {l : Λ}
    {Q : Family F' Λ''} {m : Λ''} {G : N → Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P'.IsCopyAt l' P l j C G) (hQ : Q.IsCopyAt m P l j C G) : P'.CoincidesAt l' Q m :=
  ⟨MetricFrame.Stretch.ext (funext fun x => (hP.metric_eq x).trans (hQ.metric_eq x).symm),
    fun A' hA' => funext fun x => by
      obtain ⟨A, hA, hAA'⟩ := h.exists_eq_comp hK hA'
      exact (hP.term_eq x hA' hA hAA').trans (hQ.term_eq x hA' hA hAA').symm⟩

variable {G : T'.Stretch} (hG : (T'.stretch G).IsIsometry T j) (hGK : ∀ x ∉ K, G.toFun x = 1)
  (hG₁ : ∀ x ∈ K, ∀ᶠ y in 𝓝 (j x), ∀ l, (P.metric l).toFun y = 1)
  (hP : ∀ l, P'.IsCopyAt l P l j C G.toFun)
include hG hGK hG₁ hP

/-- The map is an isometry of the metrics. -/
private theorem isIsometry_of_isCopyAt (l : Λ) :
    (T'.stretch (P'.metric l)).IsIsometry (T.stretch (P.metric l)) j := fun x hx => by
  by_cases hxK : x ∈ K
  · obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hG₁ x hxK)
    obtain ⟨e, he, h1⟩ := hG x hx
    have hs : IsOpen ((proj : Cover I' N → N) ⁻¹' (j ⁻¹' O)) :=
      (hOo.preimage h.continuous).preimage continuous_proj
    refine ⟨_, he.restr hs (by rwa [mem_preimage, proj_lift]), h1.contMDiffOn.mono
      inter_subset_left, h1.contMDiffOn_symm.mono inter_subset_left, fun y hy => ?_⟩
    have h2 : (P.metric l).toFun (j (proj y)) = 1 := hO _ hy.2 l
    have h3 : (P'.metric l).toFun (proj y) = G.toFun (proj y) := by
      rw [(hP l).metric_eq, h2, one_mul]
    obtain ⟨R, hR, h4⟩ := h1.exists_turn y hy.1
    refine ⟨R, hR, fun i => ?_⟩
    show mfderiv I' I e y (∑ m, (P'.metric l).toFun (proj y) i m • T'.cover.frame m y) =
      ∑ m, R i m • ∑ k, (P.metric l).toFun (proj (e y)) m k • T.cover.frame k (e y)
    rw [h3, he.proj_apply hy.1, h2]
    refine (h4 i).trans (Finset.sum_congr rfl fun m _ => ?_)
    simp [Matrix.one_apply]
  · have h1 : IsOpen Kᶜ := h.isCompact.isClosed.isOpen_compl
    have h2 : (T'.stretch (P'.metric l)).IsIdentification (T.stretch (P.metric l)) (j.restr Kᶜ) :=
      h.isIdentification.toIsIdentification.stretch fun y hy => by
        rw [(hP l).metric_eq, hGK y (interior_subset hy.2), mul_one]
        rfl
    obtain ⟨e, he, h3⟩ := h2.isIsometry x ⟨hx, h1.interior_eq.symm ▸ hxK⟩
    exact ⟨e, he.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl⟩, h3⟩

/-- **Copies are images.** -/
theorem isImage_of_isCopyAt [T2Space M] (hK : ∀ x ∈ K, j x ∉ C) :
    h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()) where
  isIsometry := h.isIsometry_of_isCopyAt hG hGK hG₁ hP
  term_eq l A x hA := by
    have h1 : P'.term l (h.carry A) x = P.term l A (j x) :=
      (hP l).term_eq x (h.isConnection_carry.2 hA) hA fun x hx => h.carry_eq fun h' => hK x h' hx
    refine h1.trans ?_
    by_cases hx : x ∈ K
    · have h2 : P.term l A (j x) = 0 := (hP l).eq_zero hA (hK x hx)
      refine h2.trans (Eq.trans ?_ (congrArg _ h2).symm)
      exact (map_zero _).symm
    · refine (congrArg (fun L : _ →L[ℝ] _ => L (P.term l A (j x)))
        (h.formMap_turn_eq_id hx ?_)).symm
      exact ((hP l).metric_eq x).trans (by rw [hGK x hx, mul_one]; rfl)
  condition_eq _ _ := rfl

end QuaternionBundle.IsEquivalence

end FurtherProofs.Orbifold
