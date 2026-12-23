/-
Data of a multi-diagram with another metric where all structures are standard.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ChangedData
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Naturality
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TripleSetup

/-!
# Data with another metric near the diagonal

The metric of the data of a multi-diagram matters only at the points of the tuples off their open
set, where the structures tame the area form.  When it is changed elsewhere, the regular paths and
families are the same, and so are the triangle maps and the data of long necks.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSameOff`: data with the same marked points and open set, and
  the same metric at the points of the tuples off this set.
* `FurtherProofs.FloerNaturality.IsSameOff.tripleSetup`: the data of long necks.

## Main results

* `FurtherProofs.FloerNaturality.IsSameOff.isRegularPath_iff`: the regular paths.
* `FurtherProofs.FloerNaturality.IsSameOff.isUpperMap`,
  `FurtherProofs.FloerNaturality.IsSameOff.isLowerMap`: the triangle maps.
-/

open Set Function HeegaardFloer FloerAnalysis SymmetricProductSpace
open FurtherProofs.NeckTriangles
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N}

/-- The data `Δ'` have the marked points and the open set of `Δ`, and its metric at the points of
the tuples off this set. -/
structure IsSameOff (Δ Δ' : MultiAnalyticData D) : Prop where
  /-- The marked points are the same. -/
  marked_eq : Δ'.marked = Δ.marked
  /-- The open sets are the same. -/
  nearDiagonal_eq : Δ'.nearDiagonal = Δ.nearDiagonal
  /-- The metrics agree at the points of the tuples off the open set. -/
  inner_eq : ∀ x ∉ Δ.nearDiagonal, ∀ a ∈ points x, ∀ v w : ℂ,
    Δ'.metric.inner a v w = Δ.metric.inner a v w

namespace IsSameOff

variable {Δ Δ' : MultiAnalyticData D} (h : IsSameOff Δ Δ')
include h

/-- The relation is symmetric. -/
theorem symm : IsSameOff Δ' Δ :=
  ⟨h.marked_eq.symm, h.nearDiagonal_eq.symm, fun x hx a ha v w =>
    (h.inner_eq x (h.nearDiagonal_eq ▸ hx) a ha v w).symm⟩

/-- **The paths** of the data are the same. -/
theorem isPath_iff {P : D.PathOn} :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ'.nearDiagonal Δ'.metric P ↔
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P := by
  refine and_congr_right fun _ => ?_
  rw [h.nearDiagonal_eq]
  refine and_congr_right fun _ => forall₃_congr fun s _ p => forall_congr' fun hp =>
    forall₄_congr fun v w _ _ => ?_
  rw [Finset.sum_congr rfl fun k _ => h.inner_eq _ hp _ (mem_points_mk.2 ⟨k, rfl⟩) _ (w k)]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {i j l : Fin N}

/-- **The regular paths** are the same. -/
theorem isRegularPath_iff {hij : i ≠ j} {P : D.PathOn} :
    Δ'.IsRegularPath 3 i j hij P ↔ Δ.IsRegularPath 3 i j hij P :=
  ⟨fun hP => isRegularPath_of_isNearlySymmetricPathFor hP (h.isPath_iff.1 hP.path), fun hP =>
    isRegularPath_of_isNearlySymmetricPathFor hP (h.isPath_iff.2 hP.path)⟩

/-- The regular families are regular for the changed data. -/
theorem isRegularFamily {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily 3 J i j l K) : Δ'.IsRegularFamily 3 J i j l K := by
  obtain ⟨hr, T, hT, hs, hn, he⟩ := hK
  obtain ⟨J', hJ'⟩ := Δ'.exists_isNearlySymmetric
  refine ⟨hr, T, hT, hs, fun z hz => ?_, he⟩
  have hp := h.isPath_iff.2 (hn z hz).1.2
  exact ⟨⟨(hJ' i j).1, hp⟩, (hJ' j l).1, hp⟩

/-- **The maps with a top generator at the second vertex** are the same. -/
theorem isUpperMap {m : Fin D.k} {f : Flavour} {hjl : j ≠ l} {S₁ : Set (D.Generator i j)}
    {S₃ : Set (D.Generator i l)} {P R : D.PathOn}
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) : IsUpperMap Δ' m f hjl P R φ := by
  obtain ⟨Q, θ, c, hQ, hθ, hc, rfl⟩ := hφ
  exact ⟨Q, θ, c, h.isRegularPath_iff.2 hQ, hθ, fun b =>
    (hc b).imp fun _ hK => ⟨h.isRegularFamily hK.1, hK.2⟩, rfl⟩

/-- **The maps with a top generator at the first vertex** are the same. -/
theorem isLowerMap {m : Fin D.k} {f : Flavour} {hij : i ≠ j} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)} {Q R : D.PathOn}
    {φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij Q R φ) : IsLowerMap Δ' m f hij Q R φ := by
  obtain ⟨P, θ, c, hP, hθ, hc, rfl⟩ := hφ
  exact ⟨P, θ, c, h.isRegularPath_iff.2 hP, hθ, fun b =>
    (hc b).imp fun _ hK => ⟨h.isRegularFamily hK.1, hK.2⟩, rfl⟩

end IsSameOff

/-- **The data of long necks** are data of necks for the changed metric. -/
def IsSameOff.tripleSetup {D : MultiDiagram 3} {Δ Δ' : MultiAnalyticData D} (h : IsSameOff Δ Δ')
    {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)}
    {T : MarkedCircles} (S : TripleSetup Δ J K V T) : TripleSetup Δ' J K V T :=
  { S with
    regular_path := haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
      fun i j hij => h.isRegularPath_iff.2 (S.regular_path i j hij)
    regular_family := haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
      h.isRegularFamily S.regular_family
    mem_nearDiagonal := h.nearDiagonal_eq ▸ S.mem_nearDiagonal
    guard_nearDiagonal := h.nearDiagonal_eq ▸ S.guard_nearDiagonal
    base_mem := h.marked_eq ▸ S.base_mem
    notMem_marked := h.marked_eq ▸ S.notMem_marked }

end FurtherProofs.FloerNaturality

end
