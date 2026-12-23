/-
Two parallel sections of a flat bundle differ by a locally constant element of the group.
-/
import Canon.Gauge.AdjointForm
import Canon.Lemmas.Gauge.CurvatureEquivariant
import Canon.Lemmas.Gauge.FormAlongMap
import Canon.Lemmas.Manifold.LieGroupTangentTrivialization
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# The change of parallel section

A translate of a parallel section by a fixed element of the group is parallel, and two parallel
sections differ near each common point by one element of the group: the derivative of the
element that carries one to the other is killed by the connection.  So a family over the total
space that changes by the adjoint action is determined near a point by its reading in any one
parallel section.

## Main results

* `Gauge.IsParallelSection.smul`: translates of parallel sections.
* `Gauge.IsParallelSection.eventually_eq_smul`: two parallel sections near a common point.
-/

open MulOpposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {U W : Set M} {s t : M → P.E}

/-- A parallel section stays parallel on a smaller open set. -/
theorem IsParallelSection.mono (hs : IsParallelSection Θ U s) (hW : IsOpen W) (hWU : W ⊆ U) :
    IsParallelSection Θ W s :=
  ⟨hW, hs.2.1.mono hWU, fun x hx => hs.2.2 x (hWU hx)⟩

/-- The translate of a parallel section by an element of the group is parallel. -/
theorem IsParallelSection.smul (hs : IsParallelSection Θ U s) (a : G) :
    IsParallelSection Θ U fun y => op a • s y := by
  refine ⟨hs.1, (hP.contMDiff_smul.comp_contMDiffOn (hs.2.1.prodMk contMDiffOn_const)),
    fun x hx => ⟨(P.proj_smul _ _).trans (hs.2.2 x hx).1, fun v => ?_⟩⟩
  have hsd : MDifferentiableAt (𝓡 3) I' s x :=
    (hs.2.1.contMDiffAt (hs.1.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := Θ.2.1.apply_mfderiv_smul (h := fun _ : M => a) hsd mdifferentiableAt_const v
  rw [mfderiv_const] at h
  exact h.trans ((congrArg₂ (fun c d : E => c + d)
    ((congrArg (LieGroup.adjoint I G a⁻¹) ((hs.2.2 x hx).2 v)).trans (map_zero _))
    (map_zero _)).trans (add_zero _))

/-- **Two parallel sections differ by one element of the group near each common point.** -/
theorem IsParallelSection.eventually_eq_smul (hs : IsParallelSection Θ U s)
    (ht : IsParallelSection Θ W t) {x : M} (hxU : x ∈ U) (hxW : x ∈ W) :
    ∃ a : G, ∀ᶠ y in 𝓝 x, y ∈ U ∧ y ∈ W ∧ t y = op a • s y := by
  obtain ⟨e, hxe, he, hes, -⟩ := hP.exists_trivialization x
  set g : M → G := fun y => (e (s y)).2⁻¹ * (e (t y)).2
  set N : Set M := U ∩ W ∩ e.baseSet
  have hN : IsOpen N := (hs.1.inter ht.1).inter e.open_baseSet
  have hsrc : ∀ y ∈ N, s y ∈ e.source ∧ t y ∈ e.source := fun y hy =>
    ⟨e.mem_source.2 (((hs.2.2 y hy.1.1).1).symm ▸ hy.2),
      e.mem_source.2 (((ht.2.2 y hy.1.2).1).symm ▸ hy.2)⟩
  have hgs : ContMDiffOn (𝓡 3) I ∞ g N :=
    (contMDiff_snd.comp_contMDiffOn (hes.comp (hs.2.1.mono fun y (hy : y ∈ N) => hy.1.1)
      fun y hy => (hsrc y hy).1)).inv.mul
      (contMDiff_snd.comp_contMDiffOn (hes.comp (ht.2.1.mono fun y (hy : y ∈ N) => hy.1.2)
        fun y hy => (hsrc y hy).2))
  have hg : ∀ y ∈ N, t y = op (g y) • s y := fun y hy => by
    obtain ⟨b, hb⟩ := P.exists_smul_eq (((hs.2.2 y hy.1.1).1).trans ((ht.2.2 y hy.1.2).1).symm)
    rw [← hb]
    congr 2
    show b = (e (s y)).2⁻¹ * (e (t y)).2
    rw [← hb, he _ (hsrc y hy).1 b, inv_mul_cancel_left]
  have hgd : ∀ y ∈ N, MDifferentiableAt (𝓡 3) I g y := fun y hy =>
    (hgs.contMDiffAt (hN.mem_nhds hy)).mdifferentiableAt (by simp)
  have hzero : ∀ y ∈ N, mfderiv (𝓡 3) I g y = 0 := fun y hy => by
    have hsd : MDifferentiableAt (𝓡 3) I' s y :=
      (hs.2.1.contMDiffAt (hs.1.mem_nhds hy.1.1)).mdifferentiableAt (by simp)
    refine ContinuousLinearMap.ext fun v => ?_
    have h := Θ.2.1.apply_mfderiv_smul hsd (hgd y hy) v
    have hev : (fun z => op (g z) • s z) =ᶠ[𝓝 y] t :=
      eventually_of_mem (hN.mem_nhds hy) fun z hz => (hg z hz).symm
    have hm : (mfderiv (𝓡 3) I' (fun z => op (g z) • s z) y v : E') =
        (mfderiv (𝓡 3) I' t y v : E') :=
      congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] E' => L v) hev.mfderiv_eq
    let Φ : E' →L[ℝ] E :=
      (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (op (g y) • s y)
    have h0 : @id E ((Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G)
        (op (g y) • s y) (mfderiv (𝓡 3) I' (fun z => op (g z) • s z) y v)) = 0 :=
      (congrArg Φ hm).trans ((LieGroup.form_apply_foot_congr _ (hg y hy).symm _).trans
        ((ht.2.2 y hy.1.2).2 v))
    have h1 : @id E (LieGroup.adjoint I G (g y)⁻¹
        ((Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (s y)
          (mfderiv (𝓡 3) I' s y v))) = 0 :=
      (congrArg (LieGroup.adjoint I G (g y)⁻¹) ((hs.2.2 y hy.1.1).2 v)).trans (map_zero _)
    rw [h0, h1, zero_add] at h
    have : LieGroup I 1 G := LieGroup.of_le (I := I) (n := ∞) (by simp)
    have h2 := LieGroup.mfderiv_mul_left_mfderiv_mul_left (I := I) (G := G)
      (a := (g y)⁻¹) (a' := g y) (b := (1 : G)) (c := g y) (mul_inv_cancel (g y))
      (inv_mul_cancel (g y)).symm (mfderiv (𝓡 3) I g y v)
    exact h2.symm.trans ((congrArg (fun c : E =>
      (mfderiv I I (fun z : G => g y * z) 1 c : E)) h.symm).trans (map_zero _))
  have hx : x ∈ N := ⟨⟨hxU, hxW⟩, hxe⟩
  set N' : Set M := N ∩ g ⁻¹' (extChartAt I (g x)).source
  have hN' : IsOpen N' :=
    hgs.continuousOn.isOpen_inter_preimage hN (isOpen_extChartAt_source (g x))
  have hc : ∀ y ∈ N', MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I (g x)) (g y) := fun y hy =>
    (contMDiffAt_extChartAt' ((extChartAt_source (I := I) (g x)).le hy.2)
      (n := ∞)).mdifferentiableAt (by simp)
  have hconst : ∀ᶠ y in 𝓝 x, extChartAt I (g x) (g y) = extChartAt I (g x) (g x) :=
    Manifold.eventually_eq_of_mfderiv_eq_zero hN'
      (s := fun y => extChartAt I (g x) (g y))
      (fun y hy => (hc y hy).comp y (hgd y hy.1))
      (fun y hy => (mfderiv_comp y (hc y hy) (hgd y hy.1)).trans
        ((congrArg _ (hzero y hy.1)).trans (ContinuousLinearMap.comp_zero _)))
      ⟨hx, mem_extChartAt_source _⟩
  refine ⟨g x, ?_⟩
  filter_upwards [hconst, hN'.mem_nhds ⟨hx, mem_extChartAt_source _⟩] with y hy hy'
  have hxy : g y = g x := (extChartAt I (g x)).injOn hy'.2 (mem_extChartAt_source _) hy
  exact ⟨hy'.1.1.1, hy'.1.1.2, by rw [← hxy]; exact hg y hy'.1⟩

end Gauge
