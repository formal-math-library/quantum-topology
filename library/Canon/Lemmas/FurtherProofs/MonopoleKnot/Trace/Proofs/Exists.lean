/-
Traces of crosswise gluings exist.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Flip
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TimeZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TwoTubes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Tubes

/-!
# Existence of traces

## Main results

* `FurtherProofs.MonopoleKnot.nonempty_trace`: the trace of a crosswise gluing exists.
* `FurtherProofs.MonopoleKnot.nonempty_tubeCut`: the cylinder is cut along two tubes.
-/

open scoped Manifold ContDiff
open Set Manifold Function Real
open Manifold3 (realLine IsMappingTorusMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [Nonempty S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [CompactSpace Y] [T2Space Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [T2Space Y']
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}

/-- **The trace exists.** -/
theorem nonempty_trace (hΨ : IsCrossing oS o o' u v Ψ) : Nonempty (Trace o o' u Ψ) := by
  obtain ⟨Z, _, _, _, _, _, oZ, i, r, t, h⟩ := hΨ.exists_isCylinderJoin
  have : LocallyCompactSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) :=
    inferInstanceAs (LocallyCompactSpace (ℝ × EuclideanSpace ℝ (Fin 3)))
  have := ChartedSpace.locallyCompactSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z
  obtain ⟨T, hT⟩ := MetricFrame.exists_isOriented oZ (n := 4) (by simp) four_pos
  obtain ⟨c, hs, ht, hc, hc', h1, h2⟩ := h.exists_neck hΨ
  exact ⟨{
    Space := Z
    orientation := oZ
    left := i
    right := r
    time := t
    isCylinderJoin := h
    neck := c
    source_neck := hs
    target_neck := ht
    contMDiffOn_neck := hc
    contMDiffOn_symm_neck := hc'
    preservesAt_neck := fun q hq => (h1 q hq).1
    time_neck := fun q hq => (h1 q hq).2
    neck_apply := h2
    frame := T
    isOriented := hT }⟩

/-- The double covering, in polar coordinates on the other side of the circle. -/
theorem fold_exp_neg (x : ℝ) (z : Circle) : fold ((exp (2 * π * (-x + 2)) : ℝ) * (-z⁻¹ : Circle)) =
    fold ((exp (2 * π * (x - 2)) : ℝ) * z) := by
  rw [← fold_neg_inv, show 2 * π * (-x + 2) = -(2 * π * (x - 2)) by ring, exp_neg]
  simp [mul_comm]

omit [T2Space Y'] in
/-- **The cylinder is cut along two tubes.** -/
theorem nonempty_tubeCut (hΨ : IsCrossing oS o o' u v Ψ) {K : FramedSlice}
    {oK : Manifold.Orientation (𝓡 3) K.Slice} (hK : K.metric.IsOriented oK) {q : S × ℝ → K.Slice}
    (hq : IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) oK q) {e : K.Slice ≃ₜ S × Circle}
    (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * π * x)))) : Nonempty (TubeCut o u K e) := by
  obtain ⟨T, hT⟩ := MetricFrame.exists_isOriented (realLine.prod o) (n := 4) (by simp) four_pos
  obtain ⟨n, U, V, hc, -, hU, hn⟩ := hΨ.exists_isCut hq he (Z' := fun _ => Empty)
    fun k => k.elim
  obtain ⟨f, hf, -, hfe⟩ := exists_flip hq he
  -- the time and the slice are turned round
  let D : (ℝ × K.Slice) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × K.Slice) :=
    Diffeomorph.prodCongr ⟨Equiv.neg ℝ, contDiff_neg.contMDiff, contDiff_neg.contMDiff⟩ f
  have hD (p : ℝ × K.Slice) : D p = (-p.1, f p.2) := rfl
  have hDo (p : ℝ × K.Slice) : (realLine.prod oK).PreservesAt (realLine.prod oK) D p := by
    have h1 : (realLine.prod oK).PreservesAt ((-realLine).prod (-oK)) D p :=
      (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg p.1)
        (by norm_num) _).prodMap (hf p.2) (hasDerivAt_neg p.1).differentiableAt.mdifferentiableAt
          (f.mdifferentiable (by simp) p.2)
    rwa [Manifold.Orientation.neg_prod_neg] at h1
  have hpos (b : Bool) : K.metric.cylinder.IsPositive T (n b) :=
    hK.cylinder.isPositive hT (hn b).2.1 (hn b).2.2.1 fun p hp => ((hn b).2.2.2 p hp).1
  have hDpos : K.metric.cylinder.IsPositive K.metric.cylinder
      D.toHomeomorph.toOpenPartialHomeomorph :=
    hK.cylinder.isPositive hK.cylinder D.contMDiff.contMDiffOn D.symm.contMDiff.contMDiffOn
      fun p _ => hDo p
  set c := D.toHomeomorph.toOpenPartialHomeomorph.trans (n false)
  have hcn (t : ℝ) (y : K.Slice) : c (t, y) = n false (-t, f y) := rfl
  have hcs : c.source = Ioo (-1) 1 ×ˢ univ := by
    ext p
    have h1 : D p ∈ (n false).source ↔ p.1 ∈ Ioo (-1) 1 := by
      rw [hc.source_eq, hD]
      exact ⟨fun h => ⟨neg_lt.1 h.1.2, neg_lt_neg_iff.1 h.1.1⟩,
        fun h => ⟨⟨neg_lt_neg h.2, neg_lt.1 h.1⟩, trivial⟩⟩
    exact ⟨fun h => ⟨h1.1 h.2, trivial⟩, fun h => ⟨trivial, h1.2 h.1⟩⟩
  exact ⟨{
    frame := T
    isOriented := hT
    exit := n true
    entry := c
    inner := U
    outer := V
    isCut :=
      { isOpen_left := hc.isOpen_left
        isOpen_right := hc.isOpen_right
        disjoint := hc.disjoint
        compl_eq := by
          rw [hc.compl_eq]
          ext x
          simp only [mem_union, mem_iUnion, mem_range, Bool.exists_bool, IsEmpty.exists_iff,
            or_false, exists_const, hcn, neg_zero]
          exact or_comm.trans (or_congr .rfl f.surjective.exists)
        source_eq := fun _ => hc.source_eq true
        source_eq' := fun _ => hcs
        mem_left := fun _ => hc.mem_left true
        mem_right := fun _ => hc.mem_right true
        mem_right' := fun _ t y h1 h2 => hc.mem_right false _ _ (neg_pos.2 h2) (neg_lt.1 h1)
        mem_left' := fun _ t y h1 h2 => hc.mem_left false _ _ (neg_lt_neg h2) (neg_neg_of_pos h1) }
    isPositive_exit := hpos true
    isPositive_entry := hDpos.trans (hpos false)
    exit_apply := fun p hp => ((hn true).2.2.2 p hp).2
    entry_apply := fun p hp => by
      refine ((hn false).2.2.2 _ hp.2).2.trans ?_
      show collarTube u (.inr (e (f p.2)).1,
        fold ((exp (2 * π * (-p.1 + 2)) : ℝ) * (e (f p.2)).2)) = _
      rw [hfe, fold_exp_neg]
    mem_inner_iff := hU }⟩

end FurtherProofs.MonopoleKnot
