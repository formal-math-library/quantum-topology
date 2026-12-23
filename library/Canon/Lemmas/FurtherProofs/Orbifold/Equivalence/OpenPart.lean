/-
Isomorphisms of bundles over orbifolds which are the identity on an open part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Basic

/-!
# Isomorphisms which are the identity on an open part

An isomorphism of bundles over a homeomorphism of orbifolds is an equivalence if it is the identity
off a compact set.  It is enough to know this at the regular points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_of_regular`: isomorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isEquivalence_of_regular`: equivalences.
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {O : Set X'}

/-- An isomorphism which is the identity at the regular points of an open part may be taken to be
the identity on this part. -/
theorem exists_isCovered_of_regular (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j U)
    (hm : ∀ x p q, U x (p * q) = U x p * U x q) (hO : IsOpen O)
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen O hO))
    (hr : ∀ x ∈ O, lift x ∈ (regular : Set (Cover I' X')) → U x = .refl ℝ ℍ[ℝ]) :
    ∃ V, F'.toMetricBundle.IsCovered F.toMetricBundle j V ∧
      (∀ x p q, V x (p * q) = V x p * V x q) ∧ ∀ x ∈ O, V x = .refl ℝ ℍ[ℝ] := by
  classical
  refine ⟨fun x => if x ∈ O then .refl ℝ ℍ[ℝ] else U x, fun x hx => ?_, fun x p q => ?_,
    fun _ hx => if_pos hx⟩
  · by_cases hxO : x ∈ O
    · obtain ⟨e, V, he⟩ := h.isCovered x ⟨hx, hxO⟩
      exact ⟨e, V, he.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl,
        if_pos (he.proj_mem_source hy).2⟩⟩
    · obtain ⟨e, V, he⟩ := hU x hx
      refine ⟨e, V, he.toIsLift, he.isCovered, fun {y} hy hy' => (he.apply_eq hy hy').trans ?_⟩
      by_cases hyO : proj y ∈ O
      · rw [if_pos hyO]
        exact hr _ hyO (lift_mem_regular_iff.2 (hy'.resolve_left fun h1 => hxO (by
          rwa [h1, proj_lift] at hyO)))
      · rw [if_neg hyO]
  · beta_reduce
    split_ifs
    exacts [rfl, hm x p q]

/-- **Isomorphisms which are the identity on an open part** are equivalences, if the rest is
compact. -/
theorem exists_isEquivalence_of_regular (hs : j.source = univ) (ht : j.target = univ)
    (hj : T'.IsPositive T j) (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j U)
    (hm : ∀ x p q, U x (p * q) = U x p * U x q) (hO : IsOpen O) (hK : IsCompact Oᶜ)
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen O hO))
    (hr : ∀ x ∈ O, lift x ∈ (regular : Set (Cover I' X')) → U x = .refl ℝ ℍ[ℝ]) :
    ∃ V, F'.IsEquivalence F j V Oᶜ := by
  obtain ⟨V, h1, h2, h3⟩ := exists_isCovered_of_regular hU hm hO h hr
  refine ⟨V, hs, ht, hj, h1, h2, hK, h.of_eqOnSource ⟨?_, fun _ _ => rfl⟩,
    fun {x} hx => h3 x (not_not.1 hx)⟩
  rw [OpenPartialHomeomorph.restr_source, compl_compl, hO.interior_eq]
  rfl

end FurtherProofs.Orbifold.QuaternionBundle
