/-
The sign of a crossing in an interval bundle does not depend on the product coordinates.
-/
import Canon.Lemmas.Links3.Knot.SpaceCharts
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Published3.Knot.IntervalBundle
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The sign of a crossing in an interval bundle

Two systems of product coordinates of an oriented interval bundle over a surface differ by a change
of coordinates of the plane together with a change of the height on every fibre.  Both together
preserve the orientation of space, so the height increases or decreases on a fibre according to the
sign of the determinant in the plane.  Hence the sign of a crossing is the same in both.

## Main results

* `Published3.IsBundleOfIntervals.contMDiff`, `Published3.IsBundleOfIntervals.isInteriorPoint_proj`:
  the projection of a bundle of intervals is smooth and takes interior points to interior points.
* `Published3.isPositiveCrossing_iff`: the sign of a crossing can be read in any coordinates.
* `Published3.isPositiveCrossing_comm`: it does not depend on the order of the two branches.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3

open Diagram SpaceCharts

/-! ### Changes of product coordinates -/

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {o : Manifold.Orientation I N} {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : N → F}
  {φ φ' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

namespace IsProductChart

/-- The point of the fibre over `y` with the height `z`. -/
def fibrePoint (φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)))
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (y : F) (z : ℝ) : N :=
  φ.symm !₂[e y 0, e y 1, z]

variable (h : IsProductChart o J p φ e) (h' : IsProductChart o J p φ' e')
include h

/-- The chart of the manifold is defined at the interior points over the chart of the surface. -/
theorem source_eq : φ.source = {x | I.IsInteriorPoint x ∧ p x ∈ e.source} := h.domain.1

/-- The image of the chart of the manifold is a product with the interval from `-1` to `1`. -/
theorem target_eq : φ.target = {q | vertProj q ∈ e.target ∧ q 2 ∈ Ioo (-1) 1} := h.domain.2

theorem proj_mem_source {x : N} (hx : x ∈ φ.source) : p x ∈ e.source := by
  rw [h.source_eq] at hx
  exact hx.2

theorem mem_target {y : F} (hy : y ∈ e.source) {z : ℝ} (hz : z ∈ Ioo (-1) 1) :
    !₂[e y 0, e y 1, z] ∈ φ.target := by
  rw [h.target_eq]
  refine ⟨?_, hz⟩
  have : vertProj !₂[e y 0, e y 1, z] = e y := by ext i; fin_cases i <;> rfl
  rw [this]
  exact e.map_source hy

theorem fibrePoint_mem_source {y : F} (hy : y ∈ e.source) {z : ℝ} (hz : z ∈ Ioo (-1) 1) :
    fibrePoint φ e y z ∈ φ.source :=
  φ.map_target (h.mem_target hy hz)

theorem proj_fibrePoint {y : F} (hy : y ∈ e.source) {z : ℝ} (hz : z ∈ Ioo (-1) 1) :
    p (fibrePoint φ e y z) = y := by
  have h1 := h.fibrePoint_mem_source hy hz
  refine e.injOn (h.proj_mem_source h1) hy ?_
  rw [← h.vertProj_eq _ h1, fibrePoint, φ.right_inv (h.mem_target hy hz)]
  ext i
  fin_cases i <;> rfl

/-- A point is the point of its fibre with its height. -/
theorem fibrePoint_eq {x : N} (hx : x ∈ φ.source) : fibrePoint φ e (p x) (φ x 2) = x := by
  have h1 : !₂[e (p x) 0, e (p x) 1, φ x 2] = φ x := by
    rw [← h.vertProj_eq x hx]
    ext i
    fin_cases i <;> rfl
  rw [fibrePoint, h1, φ.left_inv hx]

theorem height_mem {x : N} (hx : x ∈ φ.source) : φ x 2 ∈ Ioo (-1) 1 := by
  have h1 := φ.map_source hx
  rw [h.target_eq] at h1
  exact h1.2

/-- The inverse of the chart of the manifold is smooth. -/
theorem contMDiffAt_symm {x : N} (hx : x ∈ φ.source) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ.symm (φ x) := by
  have hint : I.IsInteriorPoint x := by
    rw [h.source_eq] at hx
    exact hx.1
  have hfin : FiniteDimensional ℝ E := by
    obtain ⟨A, -⟩ := h.preservesAt x hx
    let A' : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
    exact A'.symm.finiteDimensional
  obtain ⟨Ψ, hxΨ, hΨ⟩ := (h.preservesAt x hx).isLocalDiffeomorphAt hint
    ((φ.open_source.mem_nhds hx |> Filter.eventually_of_mem) fun y hy =>
      h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hy))
  have hx' : φ x = Ψ x := hΨ hxΨ
  have hΨs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ.symm (φ x) :=
    Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds (hx' ▸ Ψ.map_source hxΨ))
  refine hΨs.congr_of_eventuallyEq ?_
  have hsx : Ψ.symm (φ x) = x := by
    rw [hx']
    exact Ψ.left_inv hxΨ
  filter_upwards [Ψ.open_target.mem_nhds (hx' ▸ Ψ.map_source hxΨ),
    hΨs.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds (hsx.symm ▸ hx))] with q hq hq'
  have h1 : φ (Ψ.symm q) = q := (hΨ (Ψ.map_target hq)).trans (Ψ.right_inv hq)
  rw [← φ.left_inv hq', h1]

/-- In the coordinates, the projection of a curve is the projection of its coordinates. -/
theorem hasDerivAt_proj {c : ℝ → N} {s : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c s)
    (hs : c s ∈ φ.source) :
    HasDerivAt (e ∘ p ∘ c) (deriv (e ∘ p ∘ c) s) s := by
  have h1 : DifferentiableAt ℝ (φ ∘ c) s :=
    (((h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hs)).mdifferentiableAt
      (by simp)).comp s hc).differentiableAt
  have h2 : (fun u => vertProjL (φ (c u))) =ᶠ[𝓝 s] e ∘ p ∘ c := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hs)] with u hu
    exact h.vertProj_eq _ hu
  exact ((vertProjL.differentiableAt.comp s h1).congr_of_eventuallyEq h2.symm).hasDerivAt

include h'

/-- The change of coordinates of the surface is differentiable. -/
theorem differentiableAt_coordChange {y : F} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    DifferentiableAt ℝ (e' ∘ e.symm) (e y) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm (e y) :=
    (h.base.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e' (e.symm (e y)) := by
    rw [e.left_inv hy]
    exact (h'.base.1.contMDiffAt (e'.open_source.mem_nhds hy')).mdifferentiableAt (by simp)
  exact (h2.comp _ h1).differentiableAt

/-- The velocity of a projected branch in other coordinates. -/
theorem deriv_proj_eq {c : ℝ → N} {s : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c s)
    (hs : c s ∈ φ.source) (hs' : c s ∈ φ'.source) :
    deriv (e' ∘ p ∘ c) s = fderiv ℝ (e' ∘ e.symm) (e (p (c s))) (deriv (e ∘ p ∘ c) s) := by
  have h1 := (h.differentiableAt_coordChange h' (h.proj_mem_source hs)
    (h'.proj_mem_source hs')).hasFDerivAt.comp_hasDerivAt s (h.hasDerivAt_proj hc hs)
  rw [← h1.deriv]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hc.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hs)] with u hu
  simp only [Function.comp_apply, e.left_inv (h.proj_mem_source hu)]

/-- Along a fibre, the height in other coordinates increases if the change of coordinates of the
surface has positive determinant, and decreases if it has negative determinant. -/
theorem exists_hasDerivAt_height {y : F} (hy : y ∈ e.source) (hy' : y ∈ e'.source) {z : ℝ}
    (hz : z ∈ Ioo (-1) 1) :
    ∃ a, HasDerivAt (fun z => φ' (fibrePoint φ e y z) 2) a z ∧
      0 < planeDet (fderiv ℝ (e' ∘ e.symm) (e y) !₂[1, 0])
        (fderiv ℝ (e' ∘ e.symm) (e y) !₂[0, 1]) * a := by
  have hx := h.fibrePoint_mem_source hy hz
  have hpx := h.proj_fibrePoint hy hz
  have hφx : φ (fibrePoint φ e y z) = !₂[e y 0, e y 1, z] := φ.right_inv (h.mem_target hy hz)
  set x := fibrePoint φ e y z with hxdef
  have hx' : x ∈ φ'.source := by
    have h1 := hx
    rw [h.source_eq] at h1
    rw [h'.source_eq]
    exact ⟨h1.1, by rw [hpx]; exact hy'⟩
  have hd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ x :=
    (h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ' (φ.symm (φ x)) := by
    rw [φ.left_inv hx]
    exact (h'.contMDiffOn.contMDiffAt (φ'.open_source.mem_nhds hx')).mdifferentiableAt (by simp)
  have hT : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (φ' ∘ φ.symm) (φ x) :=
    hd'.comp _ ((h.contMDiffAt_symm hx).mdifferentiableAt (by simp))
  have hor : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (φ' ∘ φ.symm) (φ x) := by
    refine (h.preservesAt x hx).of_comp_right
      ((h'.preservesAt x hx').congr_of_eventuallyEq ?_) hT hd
    filter_upwards [φ.open_source.mem_nhds hx] with u hu
    simp only [Function.comp_apply, φ.left_inv hu]
  have hdet := Manifold.Orientation.det_pos_of_preservesAt_euclidean hor
  have hvert : ∀ v, vertProj (fderiv ℝ (φ' ∘ φ.symm) (φ x) v) =
      fderiv ℝ (e' ∘ e.symm) (e y) (vertProj v) := by
    have h1 := vertProjL.hasFDerivAt.comp (φ x) hT.differentiableAt.hasFDerivAt
    have h2 := (h.differentiableAt_coordChange h' hy hy').hasFDerivAt
    have h3 : vertProjL (φ x) = e y := by
      rw [← hpx]
      exact h.vertProj_eq x hx
    rw [← h3] at h2
    have h4 := h2.comp (φ x) vertProjL.hasFDerivAt
    have h5 : (e' ∘ e.symm) ∘ vertProjL =ᶠ[𝓝 (φ x)] vertProjL ∘ (φ' ∘ φ.symm) := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx),
        (φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds
          (φ'.open_source.mem_nhds ((φ.left_inv hx).symm ▸ hx'))] with q hq hq'
      have h6 := h.vertProj_eq _ (φ.map_target hq)
      rw [φ.right_inv hq] at h6
      change e' (e.symm (vertProj q)) = vertProj (φ' (φ.symm q))
      rw [h6, e.left_inv (h.proj_mem_source (φ.map_target hq)), h'.vertProj_eq _ hq']
    have h6 := h1.unique (h4.congr_of_eventuallyEq h5.symm)
    intro v
    rw [← h3]
    exact DFunLike.congr_fun h6 v
  rw [det_eq_of_vertProj_eq hvert] at hdet
  refine ⟨_, ?_, hdet⟩
  have h1 : HasDerivAt (fun u : ℝ => (!₂[e y 0, e y 1, u] : EuclideanSpace ℝ (Fin 3)))
      !₂[0, 0, 1] z := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id _]
  have h2 := hT.differentiableAt.hasFDerivAt
  rw [hφx] at h2
  have h3 := Knot.hasDerivAt_euclidean_iff.1 (h2.comp_hasDerivAt z h1) 2
  rw [hφx]
  exact h3

/-- The order of two points on a fibre in other coordinates. -/
theorem mul_height_sub_pos_iff {x x' : N} (hx : x ∈ φ.source) (hx' : x' ∈ φ.source)
    (hy : x ∈ φ'.source) (hxx' : p x = p x') (a : ℝ) :
    0 < planeDet (fderiv ℝ (e' ∘ e.symm) (e (p x)) !₂[1, 0])
        (fderiv ℝ (e' ∘ e.symm) (e (p x)) !₂[0, 1]) * a * (φ' x 2 - φ' x' 2) ↔
      0 < a * (φ x 2 - φ x' 2) := by
  have hder := fun z hz => h.exists_hasDerivAt_height h' (h.proj_mem_source hx)
    (h'.proj_mem_source hy) (z := z) hz
  set δ := planeDet (fderiv ℝ (e' ∘ e.symm) (e (p x)) !₂[1, 0])
    (fderiv ℝ (e' ∘ e.symm) (e (p x)) !₂[0, 1])
  have hmono : StrictMonoOn (fun z => δ * φ' (fibrePoint φ e (p x) z) 2) (Ioo (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨b, hb, -⟩ := hder z hz
      exact (hb.const_mul δ).continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hz
      obtain ⟨b, hb, hb'⟩ := hder z hz
      rwa [(hb.const_mul δ).deriv]
  have h1 : φ' (fibrePoint φ e (p x) (φ x 2)) 2 = φ' x 2 := by rw [h.fibrePoint_eq hx]
  have h2 : φ' (fibrePoint φ e (p x) (φ x' 2)) 2 = φ' x' 2 := by
    rw [hxx', h.fibrePoint_eq hx']
  have h3 := hmono.lt_iff_lt (h.height_mem hx) (h.height_mem hx')
  have h4 := hmono.lt_iff_lt (h.height_mem hx') (h.height_mem hx)
  simp only [h1, h2] at h3 h4
  have h5 : δ * a * (φ' x 2 - φ' x' 2) = a * (δ * φ' x 2 - δ * φ' x' 2) := by ring
  rw [h5, mul_pos_iff, mul_pos_iff, sub_pos, sub_pos, sub_neg, sub_neg, h3, h4]

end IsProductChart

/-! ### The projection -/

omit [IsManifold I ∞ N] in
/-- A map is smooth where it is the first coordinate of a diffeomorphism to a product, and there it
takes interior points to interior points. -/
theorem contMDiffAt_and_isInteriorPoint_of_fst {V K T : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace K] {L : ModelWithCorners ℝ V K} [TopologicalSpace T]
    [ChartedSpace K T] {Φ : OpenPartialHomeomorph N (F × T)}
    (h : ContMDiffOn I (J.prod L) ∞ Φ Φ.source) (h' : ContMDiffOn (J.prod L) I ∞ Φ.symm Φ.target)
    (hp : ∀ x ∈ Φ.source, (Φ x).1 = p x) {x : N} (hx : x ∈ Φ.source) :
    ContMDiffAt I J ∞ p x ∧ (I.IsInteriorPoint x → J.IsInteriorPoint (p x)) := by
  have hs := Φ.open_source.mem_nhds hx
  refine ⟨(contMDiffAt_fst.comp x (h.contMDiffAt hs)).congr_of_eventuallyEq
    (Filter.mem_of_superset hs fun y hy => (hp y hy).symm), fun hi => ?_⟩
  have h1 : IsLocalDiffeomorphAt I (J.prod L) ∞ Φ x := ⟨⟨Φ.toPartialEquiv, Φ.open_source,
    Φ.open_target, h, h'⟩, hx, fun _ _ => rfl⟩
  have h2 : Φ x ∈ (J.prod L).interior (F × T) := (h1.isInteriorPoint_iff (by simp)).1 hi
  rw [ModelWithCorners.interior_prod] at h2
  exact hp x hx ▸ h2.1

omit [IsManifold I ∞ N] in
theorem IsBundleOfIntervals.contMDiffAt_and_isInteriorPoint (h : IsBundleOfIntervals I J p)
    (x : N) : ContMDiffAt I J ∞ p x ∧ (I.IsInteriorPoint x → J.IsInteriorPoint (p x)) := by
  rcases h with h | ⟨s, h⟩
  · obtain ⟨U, hU, Φ, ⟨h1, h2, h3⟩, hs, -⟩ := h (p x)
    exact contMDiffAt_and_isInteriorPoint_of_fst h1 h2 h3 (hs.ge (mem_of_mem_nhds hU :))
  · obtain ⟨e, hb, h1, h2, -⟩ := h (p x)
    exact contMDiffAt_and_isInteriorPoint_of_fst (Φ := e.toOpenPartialHomeomorph) h1 h2
      (fun y hy => e.coe_fst hy) (e.mem_source.2 hb)

omit [IsManifold I ∞ N] in
/-- The projection of a bundle of intervals is smooth. -/
theorem IsBundleOfIntervals.contMDiff (h : IsBundleOfIntervals I J p) : ContMDiff I J ∞ p :=
  fun x => (h.contMDiffAt_and_isInteriorPoint x).1

omit [IsManifold I ∞ N] in
/-- The projection of a bundle of intervals takes interior points to interior points. -/
theorem IsBundleOfIntervals.isInteriorPoint_proj (h : IsBundleOfIntervals I J p) (x : N)
    (hx : I.IsInteriorPoint x) : J.IsInteriorPoint (p x) :=
  (h.contMDiffAt_and_isInteriorPoint x).2 hx

/-! ### Crossings -/

variable {c d : ℝ → N} {s t : ℝ}

/-- The sign of a crossing can be read in any product coordinates near the crossing. -/
theorem isPositiveCrossing_iff (h : IsProductChart o J p φ e)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c s) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I d t)
    (hcd : p (c s) = p (d t)) (hs : c s ∈ φ.source) (ht : d t ∈ φ.source) :
    IsPositiveCrossing o J p c d s t ↔
      0 < planeDet (deriv (e ∘ p ∘ c) s) (deriv (e ∘ p ∘ d) t) * (φ (c s) 2 - φ (d t) 2) := by
  refine ⟨?_, fun h0 => ⟨hcd, φ, e, h, hs, ht, h0⟩⟩
  rintro ⟨-, φ', e', h', hs', ht', h0⟩
  rw [h.deriv_proj_eq h' hc hs hs', h.deriv_proj_eq h' hd ht ht', ← hcd, planeDet_map] at h0
  exact (h.mul_height_sub_pos_iff h' hs ht hs' hcd _).1 h0

/-- The sign of a crossing does not depend on the order of the two branches. -/
theorem isPositiveCrossing_comm :
    IsPositiveCrossing o J p c d s t ↔ IsPositiveCrossing o J p d c t s := by
  have key : ∀ {c d : ℝ → N} {s t : ℝ}, IsPositiveCrossing o J p c d s t →
      IsPositiveCrossing o J p d c t s := by
    rintro c d s t ⟨hcd, φ, e, h, hs, ht, h0⟩
    refine ⟨hcd.symm, φ, e, h, ht, hs, ?_⟩
    convert h0 using 1
    simp only [planeDet]
    ring
  exact ⟨key, key⟩

end Published3
