/-
Isomorphisms of manifolds with windows of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkAt
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PulledForms

/-!
# Isomorphisms with windows

A manifold with a bundle is mapped to a window of an orbifold by a diffeomorphism, and the bundles
are isomorphic.  If the points of the window are regular, then the manifold as an orbifold is mapped
to this orbifold with its bundle.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsWindow.isCoveredAt`
* `FurtherProofs.Orbifold.MetricBundle.IsWindow.isPulledBackAt`: pull-backs of two-forms.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

/-- The derivative of an identification is the identity in the frames. -/
private theorem derivMatrix_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {n : ℕ}
    {T : InstantonKnot.MetricFrame I M n} {T' : InstantonKnot.MetricFrame I' M' n}
    {j : OpenPartialHomeomorph M' M} (h : T'.IsIdentification T j) {x : M'} (hx : x ∈ j.source) :
    T'.derivMatrix T j x = 1 :=
  T.eq_of_sum_smul_frame_eq (x := j x) fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ j _ i).symm.trans
      ((h.mfderiv_frame i x hx).trans (by simp [Matrix.one_apply]))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H₀ N] [IsManifold I₀ ∞ N] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : N → X}
  {j : OpenPartialHomeomorph M' N} {x : M'}

section

variable {n : ℕ} {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame I₀ N n}
  {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V} {T' : MetricFrame I' M' n}
  {S' : InstantonKnot.MetricFrame I' M' n} {F' : MetricBundle T' V}
  {G' : InstantonKnot.MetricBundle S' V} {U : M' → V ≃ₗᵢ[ℝ] V}

/-- Isomorphisms with a window of regular points have lifts. -/
private theorem IsWindow.exists_isCoveredLift (h : F.IsWindow G e)
    (hr : ∀ y : Cover I X, proj y ∈ range e → y ∈ regular) (h' : F'.IsPlain G')
    (hp : S'.IsPositive S j) (hc : G'.IsCovered G j U) {i : OpenPartialHomeomorph M' X}
    (hs : i.source = j.source) (hi : ∀ x, i x = e (j x)) (hx : x ∈ i.source) :
    ∃ (c : OpenPartialHomeomorph (Cover I' M') (Cover I X)) (W : Cover I' M' → V ≃ₗᵢ[ℝ] V),
      T'.cover.IsPositive T.cover c ∧ F'.IsCoveredLift F i U x c W ∧
        T'.cover.derivMatrix T.cover c (lift x) = S'.derivMatrix S j x := by
  obtain ⟨a, ha, hax, hap, hai⟩ := h'.exists_symm_eq_proj x
  obtain ⟨b, hb, hbx, hbp, hbi⟩ := h.exists_sheet (x := j x) (proj_lift (e (j x)))
  have h1 : (lift x : Cover I' M') ∈ a.target := hax ▸ a.map_source ha
  have h2 : a.symm (lift x) = x := (hap _ h1).trans (proj_lift x)
  have h3 := (hai.symm.isPositive.trans hp).trans hbi.isPositive
  have h4 := (hai.symm.isCovered.trans hc hai.contMDiffOn_symm).trans hbi.isCovered
    (hai.symm.isPositive.trans hp).contMDiffOn
  have hxj : x ∈ j.source := hs ▸ hx
  have hj := hp.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hxj)
  have h5 := hai.contMDiffOn_symm.contMDiffAt (a.open_target.mem_nhds h1)
  have h6 := hbi.contMDiffOn.contMDiffAt (b.open_source.mem_nhds hb)
  refine ⟨(a.symm.trans j).trans b, _, h3,
    { contMDiffOn := h3.contMDiffOn
      contMDiffOn_symm := h3.contMDiffOn_symm
      lift_mem_source := ⟨⟨h1, (congrArg (· ∈ j.source) h2).mpr hxj⟩,
        (congrArg (fun z => j z ∈ b.source) h2).mpr hb⟩
      apply_lift := ((congrArg (fun z => b (j z)) h2).trans hbx).trans (congrArg lift (hi x).symm)
      proj_mem_source := fun {y} hy => hs ▸ hap y hy.1.1 ▸ hy.1.2
      proj_apply := fun {y} hy => ?_
      mem_regular_iff := fun {y} hy => iff_of_true (hr _ ?_) (h'.regular_eq ▸ mem_univ _)
      isCovered := h4
      apply_eq := fun {y} hy _ => ?_ }, ?_⟩
  · rw [← hap y hy.1.1, hi]
    exact hbp _ hy.2
  · exact ⟨_, (hbp _ hy.2).symm⟩
  · rw [← hap y hy.1.1]
    rfl
  · have h7 := InstantonKnot.MetricFrame.derivMatrix_comp (T := T.cover) (T' := S) (T'' := T'.cover)
      (f := j ∘ a.symm) (g := b) (x := lift x)
      (((congrArg (fun z => ContMDiffAt I₀ I ∞ b (j z)) h2).mpr h6).mdifferentiableAt (by simp))
      ((((congrArg (ContMDiffAt I' I₀ ∞ j) h2).mpr hj).comp _ h5).mdifferentiableAt (by simp))
    have h8 := InstantonKnot.MetricFrame.derivMatrix_comp (T := S) (T' := S') (T'' := T'.cover)
      (f := a.symm) (g := j) (x := lift x)
      (((congrArg (ContMDiffAt I' I₀ ∞ j) h2).mpr hj).mdifferentiableAt (by simp))
      (h5.mdifferentiableAt (by simp))
    refine h7.trans ?_
    rw [h8, derivMatrix_eq_one hai.symm.toIsIdentification h1, one_mul, Function.comp_apply, h2,
      derivMatrix_eq_one hbi.toIsIdentification hb, mul_one]

/-- **Isomorphisms with a window** of regular points are isomorphisms with the orbifold. -/
theorem IsWindow.isCoveredAt (h : F.IsWindow G e)
    (hr : ∀ y : Cover I X, proj y ∈ range e → y ∈ regular) (h' : F'.IsPlain G')
    (hp : S'.IsPositive S j) (hc : G'.IsCovered G j U) (hx : x ∈ j.source) :
    F'.IsCoveredAt F (e ∘ j) U x := by
  have : Nonempty N := ⟨j x⟩
  set i := h.isOpenEmbedding.toOpenPartialHomeomorph e
  have hs : (j.trans i).source = j.source := inter_eq_left.2 fun _ _ => mem_univ _
  refine ⟨j.trans i, hs ▸ hx, .rfl, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨c, W, h1, h2, -⟩ := h.exists_isCoveredLift hr h' hp hc hs (fun _ => rfl) hx
    exact ⟨c, h2.toIsLift, h1⟩
  · obtain ⟨c, W, h1, h2, -⟩ := h.exists_isCoveredLift hr h' hp hc hs (fun _ => rfl) hx
    exact ⟨c, W, h2⟩

end

variable {T : MetricFrame I X 4} {S : InstantonKnot.MetricFrame I₀ N 4} {F : MetricBundle T V}
  {G : InstantonKnot.MetricBundle S V} {T' : MetricFrame I' M' 4}
  {S' : InstantonKnot.MetricFrame I' M' 4} {F' : MetricBundle T' V}
  {G' : InstantonKnot.MetricBundle S' V} {U : M' → V ≃ₗᵢ[ℝ] V}

/-- **Pull-backs of two-forms** along isomorphisms with a window of regular points. -/
theorem IsWindow.isPulledBackAt (h : F.IsWindow G e)
    (hr : ∀ y : Cover I X, proj y ∈ range e → y ∈ regular) (h' : F'.IsPlain G')
    (hp : S'.IsPositive S j) (hc : G'.IsCovered G j U) (hx : x ∈ j.source)
    {i : OpenPartialHomeomorph M' X} (hxi : x ∈ i.source) (hi : i =ᶠ[𝓝 x] e ∘ j)
    (a : X → Matrix (Fin 4) (Fin 4) ℝ) : IsPulledBackAt T' T i a x
      (S'.derivMatrix S j x * a (i x) * (S'.derivMatrix S j x).transpose) := by
  have : Nonempty N := ⟨j x⟩
  have hs : (j.trans (h.isOpenEmbedding.toOpenPartialHomeomorph e)).source = j.source :=
    inter_eq_left.2 fun _ _ => mem_univ _
  obtain ⟨c, W, -, h2, h3⟩ := h.exists_isCoveredLift hr h' hp hc hs (fun _ => rfl) (hs ▸ hx)
  refine IsPulledBackAt.congr ⟨c, h2.toIsLift, 1, one_pos, ?_⟩ hxi hi
  rw [h3, one_smul, hi.self_of_nhds]
  rfl

end FurtherProofs.Orbifold.MetricBundle
