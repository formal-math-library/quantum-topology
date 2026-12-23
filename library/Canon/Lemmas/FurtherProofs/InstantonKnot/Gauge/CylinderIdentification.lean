/-
Identifications of cylinders, and identifications near every point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification

/-!
# Identifications of cylinders

An identification of two Riemannian manifolds, with bundles over them, gives one of the cylinders.
A partial diffeomorphism is an identification if it is one near every point.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.cylinder`: products with the line.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.of_forall_exists`: identifications
  near every point.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {g : OpenPartialHomeomorph N M}

/-- The product of the line with an identification. -/
theorem MetricFrame.IsIdentification.cylinder (h : T'.IsIdentification T g) :
    T'.cylinder.IsIdentification T.cylinder ((OpenPartialHomeomorph.refl ℝ).prod g) where
  contMDiffOn := contMDiffOn_id.prodMap h.contMDiffOn
  contMDiffOn_symm := contMDiffOn_id.prodMap h.contMDiffOn_symm
  mfderiv_frame i p hp := by
    have h1 := (h.contMDiffAt hp.2).mdifferentiableAt (n := ∞) (by simp)
    have h2 := ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.1).prodMap h1.hasMFDerivAt).mfderiv
    rw [mfderiv_id] at h2
    refine (congrArg (fun L : ℝ × E' →L[ℝ] ℝ × E => L (cylinderFrame T'.frame i p)) h2).trans ?_
    refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl ?_) i
    · exact map_zero (mfderiv I' I g p.2)
    · exact h.mfderiv_frame i p.2 hp.2

/-- **The product of the line with an identification of bundles.** -/
theorem MetricBundle.IsIdentification.cylinder (h : F'.IsIdentification F g) :
    F'.cylinder.IsIdentification F.cylinder ((OpenPartialHomeomorph.refl ℝ).prod g) where
  toIsIdentification := h.toIsIdentification.cylinder
  contMDiffAt_transition {k l p} hp hk hl :=
    (h.contMDiffAt_transition hp.2 hk hl).comp p contMDiffAt_snd
  transition_form {k l p} i v hp hk hl := by
    have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, V →L[ℝ] V)
        (fun q : ℝ × N => F'.transition F g k l q.2) p :=
      ((h.contMDiffAt_transition hp.2 hk hl).comp p contMDiffAt_snd).mdifferentiableAt (by simp)
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Eq.trans ?_ (congrArg (fun L : V →L[ℝ] V => L v + (0 : V))
        (frameDeriv_cylinderFrame_zero h1).symm)
      show F'.transition F g k l p.2 0 = _root_.deriv (fun _ => F'.transition F g k l p.2) p.1 v + 0
      simp
    · exact (h.transition_form i v hp.2 hk hl).trans (congrArg (fun L : V →L[ℝ] V =>
        L v + F.form k i (g p.2) (F'.transition F g k l p.2 v))
          (frameDeriv_cylinderFrame_succ h1 i).symm)

/-- A partial diffeomorphism which is an identification near every point is one. -/
theorem MetricBundle.IsIdentification.of_forall_exists (h : ∀ x ∈ g.source,
    ∃ j : OpenPartialHomeomorph N M, F'.IsIdentification F j ∧ x ∈ j.source ∧ g =ᶠ[𝓝 x] j) :
    F'.IsIdentification F g := by
  have ht {j : OpenPartialHomeomorph N M} {x : N} (hj : g =ᶠ[𝓝 x] j) (k : T.Index) (l : T'.Index) :
      F'.transition F g k l =ᶠ[𝓝 x] F'.transition F j k l := by
    filter_upwards [hj] with y hy
    rw [transition, transition, hy]
  have hs {j : OpenPartialHomeomorph N M} {x : N} (hx : x ∈ g.source) (hx' : x ∈ j.source)
      (hj : g =ᶠ[𝓝 x] j) : g.symm =ᶠ[𝓝 (g x)] j.symm := by
    have h1 : Filter.Tendsto g.symm (𝓝 (g x)) (𝓝 x) := by
      simpa [g.left_inv hx] using (g.continuousAt_symm (g.map_source hx)).tendsto
    filter_upwards [g.open_target.mem_nhds (g.map_source hx),
      h1.eventually (hj.and (j.open_source.mem_nhds hx'))] with z hz hz'
    rw [← j.left_inv hz'.2, ← hz'.1, g.right_inv hz]
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_, fun i x hx => ?_⟩, fun {k l x} hx hk hl => ?_,
    fun {k l x} a p hx hk hl => ?_⟩
  · obtain ⟨j, hj, hxj, he⟩ := h x hx
    exact ((hj.contMDiffAt hxj).congr_of_eventuallyEq he).contMDiffWithinAt
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ g.source, g x = y := ⟨g.symm y, g.map_target hy, g.right_inv hy⟩
    obtain ⟨j, hj, hxj, he⟩ := h x hx
    have h1 := hj.contMDiffAt_symm hxj
    rw [← he.eq_of_nhds] at h1
    exact (h1.congr_of_eventuallyEq (hs hx hxj he)).contMDiffWithinAt
  · obtain ⟨j, hj, hxj, he⟩ := h x hx
    have h1 := hj.mfderiv_frame i x hxj
    rw [← he.mfderiv_eq] at h1
    exact h1.trans (congrArg (fun y => (T.frame i y : E)) he.eq_of_nhds.symm)
  · obtain ⟨j, hj, hxj, he⟩ := h x hx
    exact (hj.contMDiffAt_transition hxj (he.eq_of_nhds ▸ hk) hl).congr_of_eventuallyEq (ht he k l)
  · obtain ⟨j, hj, hxj, he⟩ := h x hx
    have h1 := hj.transition_form a p hxj (he.eq_of_nhds ▸ hk) hl
    rw [← (ht he k l).eq_of_nhds, ← he.eq_of_nhds] at h1
    exact h1.trans (congrArg (fun L : TangentSpace I' x →L[ℝ] V →L[ℝ] V =>
      L (T'.frame a x) p + F.form k a (g x) (F'.transition F g k l x p))
        (ht he k l).mfderiv_eq.symm)

end FurtherProofs.InstantonKnot
