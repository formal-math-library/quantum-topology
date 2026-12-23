/-
Manifolds with bundles which are parts of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Basic
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Manifolds as parts of orbifolds

Bundles over manifolds which have the same smooth sections have them as bundles over orbifolds, too.
A manifold with a bundle which is identified with a part of an orbifold is a window of it.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.agreesAlong`
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.isWindow`
-/

open scoped Manifold ContDiff
open Set

namespace FurtherProofs.Orbifold.MetricBundle.IsPlain

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {n : ℕ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {T' : MetricFrame I' M' n}
  {S' : InstantonKnot.MetricFrame I' M' n} {F' : MetricBundle T' V}
  {G' : InstantonKnot.MetricBundle S' V}

/-- **Bundles with the same sections** over manifolds have them over orbifolds, too. -/
theorem agreesAlong {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M n} {S : InstantonKnot.MetricFrame I M n}
    {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V} (h : F.IsPlain G)
    (h' : F'.IsPlain G') {j : OpenPartialHomeomorph M' M} (hj : G'.AgreesAlong G j) :
    F'.AgreesAlong F j := by
  have key (x) (hx : x ∈ j.source) : ∃ e, OrbifoldSpace.IsLift j x e ∧
      F'.cover.AgreesAlong F.cover e := by
    by_contra hG
    obtain ⟨a, b, ha, hb, hl⟩ := h.exists_isLift h' hj.isPositive.contMDiffOn
      hj.isPositive.contMDiffOn_symm hx
    have ha' : G'.AgreesAlong F'.cover a := ⟨ha.isPositive, ha.isCovered⟩
    exact hG ⟨_, hl, (ha'.symm.trans hj).trans ⟨hb.isPositive, hb.isCovered⟩⟩
  exact ⟨fun x hx => (key x hx).imp fun _ he => ⟨he.1, he.2.isPositive⟩, fun x hx =>
    (key x hx).imp fun _ he => ⟨_, ⟨he.1, he.2.isCovered, fun _ _ => rfl⟩⟩⟩

/-- **A manifold which is identified with a part of an orbifold** is a window of it. -/
theorem isWindow (h : F'.IsPlain G') {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {T : MetricFrame I X n} {F : MetricBundle T V} {j : OpenPartialHomeomorph M' X}
    (hj : F'.IsIdentification F j) (hs : j.source = univ) : F.IsWindow G' j where
  isOpenEmbedding := j.isOpenEmbedding hs
  exists_sheet {x y} hy := by
    by_contra hG
    obtain ⟨a, hxa, hax, hap, hai⟩ := h.exists_symm_eq_proj x
    obtain ⟨e, he⟩ := hj x (hs ▸ mem_univ x)
    have h1 (z : Cover I' M') : z ∈ regular := h.regular_eq ▸ mem_univ z
    have h2 : a x ∈ e.source := hax ▸ he.lift_mem_source
    have h3 : e (a x) = lift (proj y) := by rw [hax, he.apply_lift, hy]
    refine hG ⟨_, ?_, ?_, fun z hz => ?_,
      (hai.trans he.isIdentification).trans (F.isIdentification_move (base y))⟩
    · exact ⟨⟨hxa, h2, h1 _⟩, (congrArg (· ∈ (move (base y)).source) h3).mpr (lift_mem_source y),
        (he.mem_regular_iff h2).2 (h1 _)⟩
    · exact (congrArg (move (base y)) h3).trans (move_base y)
    · have h4 := hap _ (a.map_source hz.1.1)
      rw [a.left_inv hz.1.1] at h4
      exact (proj_move _ hz.2.1).trans ((he.proj_apply hz.1.2.1).trans (congrArg j h4.symm))

end FurtherProofs.Orbifold.MetricBundle.IsPlain
