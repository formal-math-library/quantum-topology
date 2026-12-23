/-
Limits of translates of the twisted curves of a birth at several moving heights.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Constancy
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Convergence
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.SimpleLimit
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Stage
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Subsequence

/-!
# Limits at the stages of a birth

Translates of tautological maps of the twisted curves of a birth have, along one subsequence, limits
at finitely many moving heights at once.  At the heights that drift away from the moving part of the
twist these are limits for the static twist below it or for none.  A limit with all tuples near
those of crossings is constant, and each map tends to the tuples of its generators at its two ends.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.IsBirth.exists_isLimitMap_stage`,
  `BorderedFloer.Isotopy.TwistedDiagram.IsBirth.exists_translate_limits`: limits at one and at
  several moving heights.
* `BorderedFloer.Isotopy.exists_stage_constancy_nhd`: limits near the crossings are constant.
* `BorderedFloer.Isotopy.IsCurveMap.exists_ends`: both ends of a tautological map.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {M N : ℕ} {V : Set H.Surface}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

namespace TwistedDiagram.IsBirth

/-- **Limits at a moving height.**  Translates of tautological maps by heights at which the twist
reaches a stage have a subsequence with a limit for this stage. -/
theorem exists_isLimitMap_stage (hH : H.IsBirth)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hw : ∀ n, ∃ x y ρs, IsCurveMap H J x y ρs M (w n)) (hB : ∀ n, HasFewCoincidences H.1 N (w n))
    {o : Ordering} {t : ℕ → ℝ} (ht : H.IsStage o fun n => -t n) :
    ∃ (φ : ℕ → ℕ) (W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (B : Set ℂ),
      StrictMono φ ∧
        IsLimitMap (H.stage o) J M (fun n => translate (t (φ n)) (w (φ n))) W B := by
  have htop := hH.top_stage o
  obtain ⟨H₀, D, rfl⟩ := hH
  obtain ⟨φ, W, B, hφ, -, h⟩ := BirthDisc.exists_isLimitMap (H := D.twisted.stage o) D hJ
    ht.tendsTo htop (w := fun n => translate (t n) (w n)) (fun n => by
      obtain ⟨x, y, ρs, h⟩ := hw n
      exact ⟨x, y, ρs, h.translate _⟩) fun n => (hB n).translate _
  exact ⟨φ, W, B, hφ, h⟩

/-- **Limits at several moving heights.**  Along one subsequence the translates by finitely many
sequences of heights all have limits for the stages that the twist reaches there. -/
theorem exists_translate_limits (hH : H.IsBirth)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hw : ∀ n, ∃ x y ρs, IsCurveMap H J x y ρs M (w n)) (hB : ∀ n, HasFewCoincidences H.1 N (w n))
    {m : ℕ} {o : Fin m → Ordering} {c : ℕ → Fin m → ℝ} (hc : ∀ i, H.IsStage (o i) fun n => -c n i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus)
      (B : Fin m → Set ℂ), ∀ i,
        IsLimitMap (H.stage (o i)) J M (fun n => translate (c (φ n) i) (w (φ n))) (W i) (B i) := by
  classical
  suffices ∀ s : Finset (Fin m), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, ∃ W B,
      IsLimitMap (H.stage (o i)) J M (fun n => translate (c (φ n) i) (w (φ n))) W B by
    obtain ⟨φ, hφ, h⟩ := this Finset.univ
    choose W B hWB using fun i => h i (Finset.mem_univ i)
    exact ⟨φ, hφ, W, B, hWB⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s _ ih =>
    obtain ⟨φ, hφ, hs⟩ := ih
    obtain ⟨ψ, W, B, hψ, hlim⟩ := hH.exists_isLimitMap_stage hJ (fun n => hw (φ n))
      (fun n => hB (φ n)) ((hc i).comp hφ)
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨W, B, hlim⟩
    · obtain ⟨W', B', h'⟩ := hs j hj
      exact ⟨W', B', h'.comp hψ⟩

end TwistedDiagram.IsBirth

variable (H) in
/-- **Constancy.**  The tuples of crossings have an open neighbourhood such that a limit at any
stage with all tuples in its closure is one tuple of crossings. -/
theorem exists_stage_constancy_nhd :
    ∃ O : Set (SymmetricProductSpace H.Surface H.genus), IsOpen O ∧ crossingTuples H.1 ⊆ O ∧
      ∀ (o : Ordering) (J : H.StructureFamily) (V : Set H.Surface) (M : ℕ)
        (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
        (W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (B : Set ℂ),
        (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V → IsOpen V →
        H.puncture ∈ V → IsLimitMap (H.stage o) J M w W B →
        (∀ p ∈ closedStrip, W p ∈ closure O) →
        ∃ Q ∈ crossingTuples H.1, ∀ p ∈ closedStrip, W p = Q := by
  choose O hO hFO hconst using fun o => exists_constancy_nhd (H.stage o)
  let O' : Ordering → Set (SymmetricProductSpace H.Surface H.genus) := O
  refine ⟨⋂ o, O' o, isOpen_iInter_of_finite hO, subset_iInter hFO,
    fun o J V M w W B hJ hV hpV h hW => ?_⟩
  obtain ⟨x, y, ρs, X, _, _, Pm, Pp, E, u, v, wW, hc, hT, hwW, -⟩ := h.exists_simpleCurve hJ hV hpV
  obtain ⟨Q, hQ, hQW⟩ := hconst o J V x y ρs X _ _ Pm Pp E u v wW hJ hc hT fun p hp =>
    (hwW p hp).symm ▸ closure_mono (iInter_subset O' o) (hW p hp)
  exact ⟨Q, hQ, fun p hp => (hwW p hp).symm.trans (hQW p hp)⟩

/-- At the lower end a tautological map of a curve tends along the edge at zero to the tuple of
the lower generator, and at the upper end to that of the upper one. -/
theorem IsCurveMap.exists_ends {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsCurveMap H J x y ρs M w) :
    ∃ Qx Qy : SymmetricProductSpace H.Surface H.genus,
      (((SymmetricProductSpace.points Qx).Nodup ∧
          ∀ a, a ∈ SymmetricProductSpace.points Qx ↔ a ∈ x.1) ∧
        (SymmetricProductSpace.points Qy).Nodup ∧
          ∀ a, a ∈ SymmetricProductSpace.points Qy ↔ a ∈ y.1) ∧
      Tendsto (fun t : ℝ => stripForm w (0, t)) atBot (𝓝 Qx) ∧
      Tendsto (fun t : ℝ => stripForm w (0, t)) atTop (𝓝 Qy) := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, hT⟩ := hw
  obtain ⟨w', hw', -, -, hx, hy⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
  rw [← hT.unique hw'] at hx hy
  have hends := tendsto_stripForm_ends (H := H.1) w
  exact ⟨_, _, ⟨hx, hy⟩, hends.1, hends.2⟩

end BorderedFloer.Isotopy
