/-
The action of parities on the complexes of all paths.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.PeriodicJumps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.TriangleLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.LoopPoints
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.PathLoopLaws

/-!
# Parities act on Floer complexes

A parity of the windings of closed curves, such as the intersection with a loop, acts on the
complexes of all paths over all marked surfaces: finitely many points that weigh periodic domains by
it have one action.

## Main definitions

* `FurtherProofs.FloerNaturality.loopHom`: the action.

## Main results

* `FurtherProofs.FloerNaturality.loopHom_eq_pathLoop`: the action of points.
* `FurtherProofs.FloerNaturality.loopHom_add`,
  `FurtherProofs.FloerNaturality.loopHom_comp_self`,
  `FurtherProofs.FloerNaturality.loopHom_eq_zero`: its laws.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky
open FloerTheory.AbsoluteGrading (circleSum)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} (μ ν : (H1 D.Surface →ₗ[ℤ] ℤ) →+ ZMod 2)

/-- A diagram has points for every parity. -/
theorem exists_hasParity : ∃ (n : ℕ) (q : Fin n → D.Surface), Even n ∧
    (∀ x, q x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) ∧
      HasParity μ D.lower D.upper q := by
  have := D.isOfType.compactSpace
  obtain ⟨n, q, hn, hq, -, hμ⟩ := exists_points_hasParity (c := ![D.lower, D.upper]) (i := 0)
    (j₀ := 1) (Fin.forall_fin_two.2 ⟨D.isCurveFamily_lower, D.isCurveFamily_upper⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => D.crosses⟩,
      Fin.forall_fin_two.2 ⟨fun _ => MOV.crosses_symm D.crosses, fun h => absurd rfl h⟩⟩)
    (by decide) μ
  refine ⟨n, q, hn, fun x => ?_, (hμ 1 (by decide)).1⟩
  have h := hq x
  rw [mem_iUnion, not_exists] at h
  exact fun h' => h'.elim (h 0) (h 1)

/-- The boundary of a periodic domain is a common winding of both families. -/
theorem HasTurns.circleSum_mem {g : D.Surface → ℤ} {p p' : Fin D.d → ℤ}
    (ha : ∀ k, Continuous (D.lower k)) (hg : Manifold3.IsPeriodicDomain univ
      (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper) ∅ g)
    (hp : HasTurns D.lower D.upper g p) (hp' : HasTurns D.upper D.lower g p') :
    circleSum D.lower ha p ∈
      windingSpan (range (range ∘ D.lower)) ⊓ windingSpan (range (range ∘ D.upper)) := by
  have := D.isOfType.compactSpace
  have e := circleSum_add_eq_zero_of_isPeriodicDomain D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses hg hp hp'
  exact ⟨circleSum_mem_windingSpan (fun k => (D.lower_isSmoothEmbedding k).isEmbedding) p,
    eq_neg_of_add_eq_zero_left e ▸
      neg_mem (circleSum_mem_windingSpan (fun k => (D.upper_isSmoothEmbedding k).isEmbedding) p')⟩

variable {S : Set D.Generator} (m : Fin D.k) (f : Flavour) [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : D.k = 1)
  (hS : IsDiscSetting D f S) {X : MarkedSurface D.Surface} (r : PathDatum S X)

/-- **The action of a parity** on the complex of a path. -/
def loopHom : lowComplex m f S X r.2.1 ⟶ lowComplex m f S X r.2.1 :=
  pathLoop m f hk hS (exists_hasParity μ).choose_spec.choose_spec.2.1 r

variable {μ ν}

/-- **The action of points** is that of their parity. -/
theorem loopHom_eq_pathLoop {ι : Type*} [Fintype ι] {q : ι → D.Surface}
    (hq : ∀ c, q c ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (hcard : Even (Fintype.card ι))
    (h : HasParity μ D.lower D.upper q) : loopHom μ m f hk hS r = pathLoop m f hk hS hq r := by
  obtain ⟨hn, -, hμ⟩ := (exists_hasParity μ).choose_spec.choose_spec
  obtain hD | ⟨⟨x⟩⟩ := isEmpty_or_nonempty D.Generator
  · have e : levelMap (markedLoops m S (exists_hasParity μ).choose_spec.choose X r.2.1) f.levels =
        levelMap (markedLoops m S q X r.2.1) f.levels :=
      LinearMap.ext fun y => by rw [Subsingleton.elim y 0, map_zero, map_zero]
    simp only [loopHom, pathLoop, e]
  · refine pathLoop_congr m f hk hS _ hq r ((Fintype.card_fin _).symm ▸ hn.add hcard) fun g hg => ?_
    obtain ⟨p, p', hp, hp'⟩ := SpinPairing.exists_jumps D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses x.2 hg
    have hg := hg.mono (empty_subset _)
    rw [← ZMod.intCast_eq_zero_iff_even, Int.cast_add,
      hμ D.isCurveFamily_lower.continuous g p p' hg hp hp',
      h D.isCurveFamily_lower.continuous g p p' hg hp hp',
      CharTwo.add_self_eq_zero]

/-- **The square** of the action is zero. -/
theorem loopHom_comp_self : loopHom μ m f hk hS r ≫ loopHom μ m f hk hS r = 0 :=
  pathLoop_comp_self m f hk hS _ r

/-- **The action is additive** in the parity. -/
theorem loopHom_add :
    loopHom (μ + ν) m f hk hS r = loopHom μ m f hk hS r + loopHom ν m f hk hS r := by
  obtain ⟨hn, hq, hμ⟩ := (exists_hasParity μ).choose_spec.choose_spec
  obtain ⟨hn', hq', hν⟩ := (exists_hasParity ν).choose_spec.choose_spec
  refine (loopHom_eq_pathLoop m f hk hS r (Sum.rec hq hq') ?_ fun ha g p p' hg hp hp' => ?_).trans
    (pathLoop_sumElim m f hk hS hq hq' r)
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hn.add hn'
  · rw [Fintype.sum_sum_type, Int.cast_add]
    exact congrArg₂ (· + ·) (hμ ha g p p' hg hp hp') (hν ha g p p' hg hp hp')

/-- Only the common windings of both families matter. -/
theorem loopHom_congr (h : ∀ L ∈ windingSpan (range (range ∘ D.lower)) ⊓
    windingSpan (range (range ∘ D.upper)), μ L = ν L) :
    loopHom μ m f hk hS r = loopHom ν m f hk hS r := by
  obtain ⟨hn, hq, hν⟩ := (exists_hasParity ν).choose_spec.choose_spec
  refine loopHom_eq_pathLoop m f hk hS r hq ((Fintype.card_fin _).symm ▸ hn)
    fun ha g p p' hg hp hp' => ?_
  rw [hν ha g p p' hg hp hp', h _ (hp.circleSum_mem ha hg hp')]

/-- A parity that is zero on the common windings of both families acts by zero. -/
theorem loopHom_eq_zero (h : ∀ L ∈ windingSpan (range (range ∘ D.lower)) ⊓
    windingSpan (range (range ∘ D.upper)), μ L = 0) : loopHom μ m f hk hS r = 0 := by
  have e := loopHom_add (μ := 0) (ν := 0) m f hk hS r
  rw [add_zero, left_eq_add] at e
  exact (loopHom_congr m f hk hS r (ν := 0) h).trans e

end FurtherProofs.FloerNaturality
