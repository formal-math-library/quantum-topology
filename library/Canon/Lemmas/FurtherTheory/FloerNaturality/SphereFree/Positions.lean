/-
Complex structures near a given one with moved points.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Precomposition
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.PushFamily

/-!
# Complex structures with moved points

Diffeomorphisms of a surface `S` that move finitely many points give new complex structures from a
given one.  The positions of the points near a given position are described by their coordinates
for the complex structure.

## Main definitions

* `FurtherTheory.FloerNaturality.IsPushFamily.push`: the structure with the points moved.

## Main results

* `FurtherTheory.FloerNaturality.IsPushFamily.exists_box`: the coordinates of the positions.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter FloerAnalysis Metric

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*} [Fintype ι]

namespace IsPushFamily

variable {m : ι → S} {ρ : ℝ} {Φ : (ι → ℂ) → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  (hΦ : IsPushFamily m ρ Φ)
include hΦ

/-- The complex structure with the points moved. -/
def push (X : MarkedSurface S) (v : ι → ℂ) : MarkedSurface S :=
  X.precomp (Φ v) (hΦ.isOrientationPreservingOn v)

theorem push_zero (X : MarkedSurface S) : hΦ.push X 0 = X := by
  have h : (Φ 0).trans X.map = X.map := Diffeomorph.ext fun x => congrArg X.map (hΦ.zero x)
  unfold push MarkedSurface.precomp
  obtain ⟨R, f, hf⟩ := X
  congr

variable [RiemannSurface S]

/-- The coordinates of a complex structure describe the positions near a given one. -/
theorem exists_box (X : MarkedSurface S) {v₀ : ι → ℂ} (hv₀ : v₀ ∈ ball 0 ρ) :
    ∃ (e : ι → atlas ℂ X.Carrier) (B : ι → Set ℂ) (Ξ : (ι → ℂ) → ι → ℂ),
      (∀ i, IsOpen (B i) ∧ Convex ℝ (B i)) ∧ (∀ i, (B i).Nonempty) ∧
      (∀ i, B i ⊆ (e i).1.target) ∧ ContDiffOn ℝ ∞ Ξ {w | ∀ i, w i ∈ B i} ∧
      (∀ w, (∀ i, w i ∈ B i) → Ξ w ∈ ball 0 ρ ∧
        ∀ i, X.map (Φ (Ξ w) (m i)) = (e i).1.symm (w i)) ∧
      ∀ᶠ v in 𝓝 v₀, ∃ w, (∀ i, w i ∈ B i) ∧ Ξ w = v := by
  set φ : ∀ i, OpenPartialHomeomorph S ℂ := fun i => chartAt ℂ (m i) with hφ
  set c : ι → ℂ := fun i => φ i (m i) with hc
  set x : (ι → ℂ) → ι → S := fun v i => (φ i).symm (c i + v i) with hx
  have hxt : ∀ v ∈ ball (0 : ι → ℂ) ρ, ∀ i, c i + v i ∈ (φ i).target := hΦ.mem_target
  set e : ι → atlas ℂ X.Carrier := fun i => ⟨chartAt ℂ (X.map (x v₀ i)), chart_mem_atlas ℂ _⟩
  set w₀ : ι → ℂ := fun i => (e i).1 (X.map (x v₀ i)) with hw₀
  have hsrc : ∀ i, X.map (x v₀ i) ∈ (e i).1.source := fun i => mem_chart_source ℂ _
  set ξ : ι → ℂ → ℂ := fun i z => φ i (X.map.symm ((e i).1.symm z)) - c i with hξ
  set O : ι → Set ℂ := fun i =>
    (e i).1.target ∩ (e i).1.symm ⁻¹' (X.map.symm ⁻¹' (φ i).source) with hO
  have hOo : ∀ i, IsOpen (O i) := fun i => (e i).1.isOpen_inter_preimage_symm
    ((φ i).open_source.preimage X.map.symm.continuous)
  have hx₀ : ∀ i, X.map.symm ((e i).1.symm (w₀ i)) = x v₀ i := fun i => by
    rw [hw₀, (e i).1.left_inv (hsrc i), X.map.symm_apply_apply]
  have hwO : ∀ i, w₀ i ∈ O i := fun i => ⟨(e i).1.map_source (hsrc i), by
    rw [mem_preimage, mem_preimage, hx₀]
    exact (φ i).map_target (hxt v₀ hv₀ i)⟩
  have hξs : ∀ i, ContDiffOn ℝ ∞ (ξ i) (O i) := fun i =>
    (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp
      (X.map.symm.contMDiff.comp_contMDiffOn ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))
        (n := ∞)).mono inter_subset_left)) fun z hz => hz.2)).sub contDiffOn_const
  have hξ₀ : ∀ i, ξ i (w₀ i) = v₀ i := fun i => by
    rw [hξ]
    simp only [hx₀, hx]
    rw [(φ i).right_inv (hxt v₀ hv₀ i), add_sub_cancel_left]
  set Ξ : (ι → ℂ) → ι → ℂ := fun w i => ξ i (w i) with hΞ
  have hΞs : ContDiffOn ℝ ∞ Ξ {w | ∀ i, w i ∈ O i} := contDiffOn_pi.2 fun i =>
    (hξs i).comp (contDiff_apply ℝ ℂ i).contDiffOn fun w hw => hw i
  have hOopen : IsOpen {w : ι → ℂ | ∀ i, w i ∈ O i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (hOo i).preimage (continuous_apply i)
  have hΞ₀ : Ξ w₀ = v₀ := funext hξ₀
  have hev : ∀ᶠ w in 𝓝 w₀, (∀ i, w i ∈ O i) ∧ Ξ w ∈ ball 0 ρ :=
    (hOopen.eventually_mem hwO).and ((hΞs.continuousOn.continuousAt
      (hOopen.mem_nhds hwO)).eventually_mem (isOpen_ball.mem_nhds (hΞ₀.symm ▸ hv₀)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hbox : ∀ w : ι → ℂ, (∀ i, w i ∈ ball (w₀ i) r) → w ∈ ball w₀ r := fun w hw => by
    rw [ball_pi _ hr]
    exact fun i _ => hw i
  refine ⟨e, fun i => ball (w₀ i) r, Ξ, fun i => ⟨isOpen_ball, convex_ball _ _⟩,
    fun i => nonempty_ball.2 hr, fun i z hz => ?_, hΞs.mono fun w hw => (hball w (hbox w hw)).1,
    fun w hw => ⟨(hball w (hbox w hw)).2, fun i => ?_⟩, ?_⟩
  · classical
    have h1 := (hball (update w₀ i z) (hbox _ fun j => ?_)).1 i
    · rw [update_self] at h1
      exact h1.1
    · rcases eq_or_ne j i with rfl | hj
      · rwa [update_self]
      · rw [update_of_ne hj]
        exact mem_ball_self hr
  · obtain ⟨h1, h2⟩ := hball w (hbox w hw)
    rw [hΦ.apply_eq _ h2]
    show X.map ((φ i).symm (c i + (φ i (X.map.symm ((e i).1.symm (w i))) - c i))) = _
    rw [add_sub_cancel, (φ i).left_inv (h1 i).2, X.map.apply_symm_apply]
  · have hxc : ∀ i, ContinuousAt (fun v => X.map (x v i)) v₀ := fun i =>
      X.map.continuous.continuousAt.comp (((φ i).continuousAt_symm (hxt v₀ hv₀ i)).comp
        (f := fun v : ι → ℂ => c i + v i)
          (continuous_const.add (continuous_apply i)).continuousAt)
    have h1 : ∀ᶠ v in 𝓝 v₀, ∀ i, X.map (x v i) ∈ (e i).1.source ∧
        (e i).1 (X.map (x v i)) ∈ ball (w₀ i) r := eventually_all.2 fun i =>
      ((hxc i).eventually_mem ((e i).1.open_source.mem_nhds (hsrc i))).and
        ((((e i).1.continuousAt (hsrc i)).comp (f := fun v => X.map (x v i))
          (hxc i)).eventually_mem (ball_mem_nhds _ hr))
    filter_upwards [h1, isOpen_ball.mem_nhds hv₀] with v hv hvρ
    refine ⟨fun i => (e i).1 (X.map (x v i)), fun i => (hv i).2, funext fun i => ?_⟩
    show φ i (X.map.symm ((e i).1.symm ((e i).1 (X.map (x v i))))) - c i = v i
    rw [(e i).1.left_inv (hv i).1, X.map.symm_apply_apply]
    show φ i ((φ i).symm (c i + v i)) - c i = v i
    rw [(φ i).right_inv (hxt v hvρ i), add_sub_cancel_left]

end IsPushFamily

end FurtherTheory.FloerNaturality
