/-
Transverse straight segments of plane charts as transverse maps.
-/
import Canon.Manifold.Intersection
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Segments
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Transverse segments of a surface

A straight segment of a plane chart crosses another one transversally, in the sense of
`Canon.Skein.BandModel.Segment.IsTransverseTo`, exactly when the two segments are transverse maps
of intervals into the surface, `Manifold.Transverse`.

## Main results

* `Published2.Links.Surface.isTransverseTo_iff`.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Published2.Links.Surface

open Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Canon.ManifoldOrientation I F} {S T : Segment o}

/-- The velocity of a segment. -/
private noncomputable def velocity (S : Segment o) (s : ℝ) : E := mfderiv 𝓘(ℝ) I S.point s (1 : ℝ)

/-- The line through a segment is differentiable. -/
private theorem hasDerivAt_line (S : Segment o) (s : ℝ) : HasDerivAt S.line S.dir s := by
  have h := ((hasDerivAt_id s).smul_const S.dir).const_add S.start
  rwa [one_smul] at h

/-- A plane chart and its inverse are differentiable. -/
private theorem mdifferentiable_chart (S : Segment o) : S.chart.MDifferentiable (𝓡 2) I :=
  ⟨S.isPlaneChart.smooth.mdifferentiableOn (by simp),
    S.isPlaneChart.smooth_symm.mdifferentiableOn (by simp)⟩

/-- A segment is differentiable at its parameters. -/
private theorem mdifferentiableAt_point {s : ℝ} (hs : s ∈ Icc S.lo S.hi) :
    MDifferentiableAt 𝓘(ℝ) I S.point s :=
  ((mdifferentiable_chart S).mdifferentiableAt (S.line_mem s hs)).comp s
    (hasDerivAt_line S s).differentiableAt.mdifferentiableAt

/-- At a meeting the derivative of the difference of the coordinates is onto exactly when the
velocities of the two segments span the tangent plane. -/
private theorem surjective_fderiv_crossMap_iff {p : ℝ × ℝ} (hp : p ∈ S.meetings T) :
    Surjective (fderiv ℝ (S.crossMap T) p) ↔
      Surjective fun w : ℝ × ℝ => w.1 • velocity S p.1 + w.2 • velocity T p.2 := by
  obtain ⟨⟨hs, ht⟩, hm⟩ := hp
  have hmem : S.point p.1 ∈ S.chart.target := S.chart.map_source (S.line_mem _ hs)
  have he := (mdifferentiable_chart S).symm
  let A : F → E →L[ℝ] Plane := fun x => mfderiv I (𝓡 2) S.chart.symm x
  have hA : Bijective (A (S.point p.1)) := he.mfderiv_bijective hmem
  have hS : A (S.point p.1) (velocity S p.1) = S.dir := by
    have h1 := mfderiv_comp p.1 (he.mdifferentiableAt hmem) (mdifferentiableAt_point hs)
    have h2 : S.chart.symm ∘ S.point =ᶠ[𝓝 p.1] S.line := by
      filter_upwards [(hasDerivAt_line S p.1).continuousAt.preimage_mem_nhds
        (S.chart.open_source.mem_nhds (S.line_mem _ hs))] with s hs'
      exact S.chart.left_inv hs'
    rw [h2.mfderiv_eq, mfderiv_eq_fderiv] at h1
    have h3 : fderiv ℝ S.line p.1 1 = A (S.point p.1) (velocity S p.1) :=
      DFunLike.congr_fun h1 (1 : ℝ)
    rw [← h3, fderiv_apply_one_eq_deriv, (hasDerivAt_line S p.1).deriv]
  have hT : HasDerivAt (fun t => S.chart.symm (T.point t)) (A (S.point p.1) (velocity T p.2))
      p.2 := by
    have h1 := he.mdifferentiableAt (hm ▸ hmem)
    have h2 := mfderiv_comp p.2 h1 (mdifferentiableAt_point ht)
    have h3 : DifferentiableAt ℝ (S.chart.symm ∘ T.point) p.2 :=
      (h1.comp p.2 (mdifferentiableAt_point ht)).differentiableAt
    rw [mfderiv_eq_fderiv] at h2
    have h4 : fderiv ℝ (S.chart.symm ∘ T.point) p.2 1 = A (T.point p.2) (velocity T p.2) :=
      DFunLike.congr_fun h2 (1 : ℝ)
    rw [hm, ← h4, fderiv_apply_one_eq_deriv]
    exact h3.hasDerivAt
  have hd : ∀ w, fderiv ℝ (S.crossMap T) p w =
      A (S.point p.1) (w.2 • velocity T p.2 - w.1 • velocity S p.1) := by
    intro w
    have h1 : HasFDerivAt (S.crossMap T) _ p :=
      (hT.hasFDerivAt.comp p hasFDerivAt_snd).sub ((hasDerivAt_line S p.1).hasFDerivAt.comp p
        hasFDerivAt_fst)
    rw [h1.fderiv, map_sub, map_smul, map_smul, hS]
    simp
  have he' : fderiv ℝ (S.crossMap T) p ∘ (Equiv.neg ℝ).prodCongr (Equiv.refl ℝ) =
      A (S.point p.1) ∘ fun w => w.1 • velocity S p.1 + w.2 • velocity T p.2 := by
    funext w
    rw [comp_apply, hd, comp_apply]
    refine congrArg (A (S.point p.1)) ?_
    show w.2 • velocity T p.2 - (-w.1) • velocity S p.1 = _
    module
  rw [← ((Equiv.neg ℝ).prodCongr (Equiv.refl ℝ)).surjective_comp, he', Surjective.of_comp_iff' hA]

/-- **Transverse segments.**  Two straight segments of plane charts, neither of them a single point,
cross transversally exactly when they are transverse as maps of intervals into the surface. -/
theorem isTransverseTo_iff [Fact (S.lo < S.hi)] [Fact (T.lo < T.hi)] :
    S.IsTransverseTo T ↔ Manifold.Transverse (𝓡∂ 1) (𝓡∂ 1) I
      (fun s : Icc S.lo S.hi => S.point s) fun t : Icc T.lo T.hi => T.point t := by
  have key : ∀ (S : Segment o) [Fact (S.lo < S.hi)] (s : Icc S.lo S.hi),
      ∃ e : EuclideanSpace ℝ (Fin 1) ≃ ℝ, ∀ u,
        (mfderiv (𝓡∂ 1) I (fun s : Icc S.lo S.hi => S.point s) s u : E) = e u • velocity S s := by
    intro S _ s
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc _ _ → ℝ) s
    have hL : Surjective L := fun y => ⟨y • (1 : TangentSpace (𝓡∂ 1) s), (L.map_smul y _).trans
      ((congrArg (y • ·) (mfderiv_subtypeVal_Icc_one s)).trans (mul_one y))⟩
    have hL' : Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).2 hL
    refine ⟨Equiv.ofBijective L ⟨hL', hL⟩, fun u => ?_⟩
    have h := mfderiv_comp s (mdifferentiableAt_point s.2)
      (contMDiff_subtypeVal_Icc.mdifferentiableAt one_ne_zero)
    let V : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I S.point s
    have hV : V (L u) = L u • V 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    exact (DFunLike.congr_fun h u).trans hV
  have h : S.IsTransverseTo T ↔ ∀ (s : Icc S.lo S.hi) (t : Icc T.lo T.hi), S.point s = T.point t →
      Surjective fun w : ℝ × ℝ => w.1 • velocity S s + w.2 • velocity T t :=
    ⟨fun h s t hst => (surjective_fderiv_crossMap_iff ⟨⟨s.2, t.2⟩, hst⟩).1
      (h (s, t) ⟨⟨s.2, t.2⟩, hst⟩), fun h p hp => (surjective_fderiv_crossMap_iff hp).2
      (h ⟨p.1, hp.1.1⟩ ⟨p.2, hp.1.2⟩ hp.2)⟩
  rw [h]
  refine forall₃_congr fun s t _ => ?_
  obtain ⟨e, he⟩ := key S s
  obtain ⟨e', he'⟩ := key T t
  rw [← (e.prodCongr e').surjective_comp]
  refine iff_of_eq (congrArg Surjective (funext fun w => ?_))
  exact congrArg₂ (fun u v : E => u + v) (he w.1).symm (he' w.2).symm

end Published2.Links.Surface
