/-
The flat three-torus with the circle dual to its twisted bundle, as a twisted link.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.GaugeAnalysis.TwistedTorusMarking
import Canon.Lemmas.Manifold.Integral.Frame

/-!
# The twisted three-torus as a twisted link

The circle over the points with two integral first coordinates is a closed one-manifold: in a chart
round each of its points it is the axis of one coordinate.  So the flat three-torus with no link and
this circle is a twisted link, and its flat charts carry the standard frame to a positive one.

## Main results

* `GaugeAnalysis.TwistedTorus.twistedTorusLink`: the twisted link.
* `GaugeAnalysis.TwistedTorus.frameSign_chart`: its flat charts are positive.
-/

open scoped Manifold ContDiff Topology
open Set
open InstantonWeb InstantonWeb.FlatModel
open InstantonFloer.Admissible.TorusModel (Torus atlas)
open FarTopology.Excision (TwistedLink)
open Manifold.FlatTorus (proj proj_lift proj_eq_proj_iff)

noncomputable section

namespace GaugeAnalysis.TwistedTorus

/-- The coordinates in the order two, zero, one. -/
def axisLast : Coord 3 ≃L[ℝ] Coord 3 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)).toContinuousLinearEquiv

/-- Its last two coordinates are the first two. -/
theorem axisLast_apply (x : Coord 3) : axisLast x 1 = x 0 ∧ axisLast x 2 = x 1 := by
  constructor <;> simp [axisLast, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- A point is over the circle when its first two coordinates are integers. -/
theorem mem_dualCircle_proj (x : Coord 3) :
    proj x ∈ dualCircle ↔ (∃ n : ℤ, x 0 = n) ∧ ∃ n : ℤ, x 1 = n := by
  constructor
  · intro h
    obtain ⟨y, ⟨h0, h1⟩, e⟩ := h
    simp only [offInteger, mem_ofPred_eq, not_forall, not_not] at h0 h1
    obtain ⟨a, ha⟩ := h0; obtain ⟨b, hb⟩ := h1
    obtain ⟨m, hm⟩ := proj_eq_proj_iff.1 e 0
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 e 1
    exact ⟨⟨m + a, by push_cast; linarith⟩, ⟨n + b, by push_cast; linarith⟩⟩
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨x, ⟨fun h => h a ha, fun h => h b hb⟩, rfl⟩

/-- The circle is closed. -/
theorem isClosed_dualCircle : IsClosed dualCircle := by
  have : dualCircle = {q : Torus | q 0 = 0 ∧ q 1 = 0} := by
    ext q
    conv_lhs => rw [← proj_lift q, mem_dualCircle_proj]
    conv_rhs => rw [← proj_lift q]
    simp only [mem_ofPred_eq, Manifold.FlatTorus.proj]
    have key : ∀ r : ℝ, ((r : ℝ) : AddCircle (1 : ℝ)) = 0 ↔ ∃ n : ℤ, r = n := fun r => by
      rw [AddCircle.coe_eq_zero_iff]
      simp [eq_comm]
    exact (key _).symm.and (key _).symm
  rw [this]
  exact (isClosed_eq (continuous_apply (A := fun _ : Fin 3 => UnitAddCircle) 0)
    continuous_const).inter
    (isClosed_eq (continuous_apply (A := fun _ : Fin 3 => UnitAddCircle) 1) continuous_const)

/-- The projection has inverse charts into small balls. -/
theorem exists_inverse_proj (x : Coord 3) : ∃ e : OpenPartialHomeomorph Torus (Coord 3),
    proj x ∈ e.source ∧ e.target ⊆ Metric.ball x (1/2) ∧
      e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Torus ∧
      ∀ y ∈ e.source, proj (e y) = y := by
  obtain ⟨Φ, hΦ, hΦe⟩ := Manifold.FlatTorus.isLocalDiffeomorph_proj (d := 3) ∞ x
  let f := (Φ.toOpenPartialHomeomorph.restrOpen (Metric.ball x (1/2)) Metric.isOpen_ball)
  refine ⟨f.symm, ?_, ?_, ?_, ?_⟩
  · rw [hΦe hΦ]
    exact f.map_source (show x ∈ f.source from ⟨hΦ, Metric.mem_ball_self (by norm_num)⟩)
  · exact fun z hz => hz.2
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact Φ.symm.contMDiffOn_toFun.mono fun y hy => hy.1
    · exact Φ.contMDiffOn_toFun.mono fun y hy => hy.1
  · intro y hy
    have h1 : f.symm y ∈ f.source := f.map_target hy
    rw [hΦe h1.1]
    exact f.right_inv hy

/-- The circle is a one-manifold without ends. -/
theorem isLinkLocus_dualCircle : InstantonFloer.IsLinkLocus (∅ : Set Torus) dualCircle := by
  refine ⟨isClosed_dualCircle, ?_, fun _ hy => absurd hy.2 (notMem_empty _)⟩
  rintro q ⟨⟨x, ⟨h0, h1⟩, rfl⟩, -⟩
  simp only [offInteger, mem_ofPred_eq, not_forall, not_not] at h0 h1
  obtain ⟨a, ha⟩ := h0; obtain ⟨b, hb⟩ := h1
  obtain ⟨e, hx, ht, he, hp⟩ := exists_inverse_proj x
  let S : OpenPartialHomeomorph (Coord 3) (Coord 3) :=
    ((Homeomorph.addRight (-x)).trans axisLast.toHomeomorph).toOpenPartialHomeomorph
  refine ⟨e ≫ₕ S, ?_, ⟨hx, trivial⟩, fun y hy => ?_⟩
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (axisLast.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
    · exact ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
        ((contDiff_id.add contDiff_const).comp axisLast.symm.contDiff).contMDiff.contMDiffOn
        fun z hz => hz.2).mono subset_rfl
  · have hy' := hy.1
    have hball := ht (e.map_source hy')
    have hk : ∀ k : Fin 3, |e y k - x k| < 1/2 := fun k =>
      lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (e y - x) k)
        (by simpa [dist_eq_norm] using hball)
    conv_lhs => rw [← hp y hy', mem_dualCircle_proj]
    show _ ↔ axisLast (e y + -x) 1 = 0 ∧ axisLast (e y + -x) 2 = 0
    rw [(axisLast_apply _).1, (axisLast_apply _).2]
    have key : ∀ (k : Fin 3) (c : ℤ), x k = c → ((∃ n : ℤ, e y k = n) ↔ (e y + -x) k = 0) := by
      intro k c hc
      simp only [PiLp.add_apply, PiLp.neg_apply]
      refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨c, by linarith⟩⟩
      have h2 := hk k
      rw [hn, hc, ← Int.cast_sub] at h2
      have : n - c = 0 := by
        by_contra h
        have : (1 : ℝ) ≤ |((n - c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h
        linarith
      rw [hn, hc]
      have : n = c := by omega
      simp [this]
    rw [key 0 a ha, key 1 b hb]

/-- The three-torus with the dual circle. -/
abbrev twistedTorusLink : TwistedLink where
  Y := Torus
  orientation := Manifold.FlatTorus.orientation 3
  link := ∅
  curve := dualCircle
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  isLinkLocus := isLinkLocus_dualCircle

/-- The flat charts carry the standard frame to a positive one. -/
theorem frameSign_chart (i : atlas.Index) (x : Coord 3) :
    Manifold.frameSign ((Manifold.FlatTorus.orientation 3).toFun (atlas.chart i x))
      (fun k => mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (atlas.chart i) x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1 := by
  have e : (fun k => mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (atlas.chart i) x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) =
      fun k => EuclideanSpace.single
        (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) k) (1 : ℝ) := by
    funext k
    show mfderiv (𝓡 3) (𝓡 3) Manifold.FlatTorus.proj x _ = _
    rw [Manifold.FlatTorus.mfderiv_proj]
    rfl
  rw [e]
  rw [show (fun k => EuclideanSpace.single
      (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) k) (1 : ℝ)) =
      ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)) from
      funext fun k => by simp]
  refine Manifold.frameSign_basis_of_eq ?_
  exact Module.Basis.orientation_reindex _ _

end GaugeAnalysis.TwistedTorus

end
