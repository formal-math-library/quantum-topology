/-
Self-maps of the ring given in its coordinates.
-/
import Canon.Lemmas.Kirby.DualHandles.Ring
import Canon.Lemmas.Kirby.DualHandles.SolidTorusMap

/-!
# Self-maps of the ring in coordinates

The ring is in coordinates the product of the unit circle and the closed ball of `ℝ × ℂ`. A map
of coordinates that keeps this product gives a map of the ring by conjugation with `ringPoint`
and `ringCoord`; if it has a smooth inverse and keeps the orientation at one point it gives a
`Kirby.DualHandles.RingMap`.

## Main definitions

* `Kirby.DualHandles.coordRing`, `Kirby.DualHandles.ringConj`.

## Main results

* `Kirby.DualHandles.exists_ringMap_ringConj`, `Kirby.DualHandles.exists_ringMap_of_eventuallyEq`.
* `Kirby.SolidTorusFamily.exists_ringMap`.
-/

open Set Filter Function
open scoped Topology ContDiff

noncomputable section

namespace Kirby

namespace DualHandles

/-- The ring in coordinates. -/
def coordRing : Set (ℂ × ℝ × ℂ) := {c | ‖c.1‖ = 1 ∧ c.2.1 ^ 2 + ‖c.2.2‖ ^ 2 ≤ 1}

/-- The height on the ring lies between `-1` and `1`. -/
theorem height_mem_of_mem_coordRing {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing) :
    c.2.1 ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨-, h⟩ := hc
  constructor <;> nlinarith [sq_nonneg ‖c.2.2‖]

/-- The height on the ring lies in the domain of the coordinates. -/
theorem height_mem_Ioo_of_mem_coordRing {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing) :
    c.2.1 ∈ Ioo (-3 : ℝ) 3 :=
  Icc_subset_Ioo (by norm_num) (by norm_num) (height_mem_of_mem_coordRing hc)

/-- The coordinates of a point of the ring lie in the ring in coordinates. -/
theorem ringCoord_mem_coordRing {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ solidRing) :
    ringCoord x ∈ coordRing :=
  ⟨norm_ringCoord_fst (zPart_ne_zero hx), ringCoord_mem hx⟩

/-- The point with coordinates in the ring is in the ring. -/
theorem ringPoint_mem_ring {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing) : ringPoint c ∈ solidRing :=
  (ringPoint_mem_ring_iff hc.1 (height_mem_Ioo_of_mem_coordRing hc)).2 hc.2

/-- The point has the given coordinates. -/
theorem ringCoord_ringPoint_of_mem {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing) :
    ringCoord (ringPoint c) = c :=
  ringCoord_ringPoint hc.1 (height_mem_Ioo_of_mem_coordRing hc)

/-- A map of coordinates read in `ℝ⁴`. -/
def ringConj (f : ℂ × ℝ × ℂ → ℂ × ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  ringPoint ∘ f ∘ ringCoord

/-- The value at the point with given coordinates. -/
theorem ringConj_ringPoint (f : ℂ × ℝ × ℂ → ℂ × ℝ × ℂ) {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing) :
    ringConj f (ringPoint c) = ringPoint (f c) := by
  simp only [ringConj, comp_apply, ringCoord_ringPoint_of_mem hc]

/-- The coordinates of the image of a point. -/
theorem ringCoord_ringConj {f : ℂ × ℝ × ℂ → ℂ × ℝ × ℂ} (hf : MapsTo f coordRing coordRing)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ solidRing) :
    ringCoord (ringConj f x) = f (ringCoord x) :=
  ringCoord_ringPoint_of_mem (hf (ringCoord_mem_coordRing hx))

/-- A map of the ring in coordinates keeps the ring. -/
theorem mapsTo_ringConj {f : ℂ × ℝ × ℂ → ℂ × ℝ × ℂ} (hf : MapsTo f coordRing coordRing) :
    MapsTo (ringConj f) solidRing solidRing := fun _ hx =>
  ringPoint_mem_ring (hf (ringCoord_mem_coordRing hx))

/-- Inverse maps of coordinates give inverse maps. -/
theorem ringConj_ringConj {f g : ℂ × ℝ × ℂ → ℂ × ℝ × ℂ} (hf : MapsTo f coordRing coordRing)
    (hgf : ∀ c ∈ coordRing, g (f c) = c) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ solidRing) :
    ringConj g (ringConj f x) = x := by
  show ringPoint (g (ringCoord (ringConj f x))) = x
  rw [ringCoord_ringConj hf hx, hgf _ (ringCoord_mem_coordRing hx),
    ringPoint_ringCoord (zPart_ne_zero hx)]

/-- A map smooth at a point of coordinates gives a map smooth at the point. -/
theorem contDiffAt_ringConj {f : ℂ × ℝ × ℂ → ℂ × ℝ × ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : zPart x ≠ 0) (hf : ContDiffAt ℝ ∞ f (ringCoord x))
    (h : (f (ringCoord x)).2.1 ∈ Ioo (-3 : ℝ) 3) : ContDiffAt ℝ ∞ (ringConj f) x :=
  (contDiffAt_ringPoint h).comp x (hf.comp x (contDiffAt_ringCoord hx))

/-- A map of the ring in coordinates gives a map smooth on the ring. -/
theorem contDiffAt_ringConj_of_mem {f : ℂ × ℝ × ℂ → ℂ × ℝ × ℂ}
    (hfm : MapsTo f coordRing coordRing) (hf : ∀ c ∈ coordRing, ContDiffAt ℝ ∞ f c)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ solidRing) : ContDiffAt ℝ ∞ (ringConj f) x :=
  contDiffAt_ringConj (zPart_ne_zero hx) (hf _ (ringCoord_mem_coordRing hx))
    (height_mem_Ioo_of_mem_coordRing (hfm (ringCoord_mem_coordRing hx)))

/-- A map of coordinates that is the identity near a point gives one with that property. -/
theorem ringConj_eventuallyEq_id {f : ℂ × ℝ × ℂ → ℂ × ℝ × ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : zPart x ≠ 0) (hf : f =ᶠ[𝓝 (ringCoord x)] id) : ringConj f =ᶠ[𝓝 x] id := by
  filter_upwards [(contDiffAt_ringCoord hx).continuousAt.eventually hf,
    contDiff_zPart.continuous.continuousAt.eventually_ne hx] with y hy hy'
  show ringPoint (f (ringCoord y)) = y
  rw [hy, id, ringPoint_ringCoord hy']

/-- Inverse smooth maps of the ring in coordinates that keep the orientation at one point give
a self-map of the ring. -/
theorem exists_ringMap_ringConj {f g : ℂ × ℝ × ℂ → ℂ × ℝ × ℂ}
    (hfm : MapsTo f coordRing coordRing) (hgm : MapsTo g coordRing coordRing)
    (hgf : ∀ c ∈ coordRing, g (f c) = c) (hfg : ∀ c ∈ coordRing, f (g c) = c)
    (hf : ∀ c ∈ coordRing, ContDiffAt ℝ ∞ f c) (hg : ∀ c ∈ coordRing, ContDiffAt ℝ ∞ g c)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ solidRing)
    (h₀ : 0 < (fderiv ℝ (ringConj f) x₀).det) :
    ∃ Φ : RingMap, Φ.toFun = ringConj f ∧ Φ.invFun = ringConj g :=
  RingMap.exists_ringMap (mapsTo_ringConj hfm) (mapsTo_ringConj hgm)
    (fun _ => ringConj_ringConj hfm hgf) (fun _ => ringConj_ringConj hgm hfg)
    (fun _ => contDiffAt_ringConj_of_mem hfm hf) (fun _ => contDiffAt_ringConj_of_mem hgm hg)
    hx₀ h₀

/-- Inverse smooth maps of the ring in coordinates that are the identity near one point give a
self-map of the ring. -/
theorem exists_ringMap_of_eventuallyEq {f g : ℂ × ℝ × ℂ → ℂ × ℝ × ℂ}
    (hfm : MapsTo f coordRing coordRing) (hgm : MapsTo g coordRing coordRing)
    (hgf : ∀ c ∈ coordRing, g (f c) = c) (hfg : ∀ c ∈ coordRing, f (g c) = c)
    (hf : ∀ c ∈ coordRing, ContDiffAt ℝ ∞ f c) (hg : ∀ c ∈ coordRing, ContDiffAt ℝ ∞ g c)
    {c₀ : ℂ × ℝ × ℂ} (hc₀ : c₀ ∈ coordRing) (h₀ : f =ᶠ[𝓝 c₀] id) :
    ∃ Φ : RingMap, Φ.toFun = ringConj f ∧ Φ.invFun = ringConj g := by
  refine exists_ringMap_ringConj hfm hgm hgf hfg hf hg (ringPoint_mem_ring hc₀) ?_
  have h := ringConj_eventuallyEq_id (f := f) (zPart_ne_zero (ringPoint_mem_ring hc₀))
    (by rwa [ringCoord_ringPoint_of_mem hc₀])
  rw [h.fderiv_eq, fderiv_id]
  simp [ContinuousLinearMap.det]

end DualHandles

namespace SolidTorusFamily

open DualHandles

/-- The map of a family keeps the ring in coordinates. -/
theorem mapsTo_coordRing (Ψ : SolidTorusFamily) :
    MapsTo (solidTorusMap Ψ) coordRing coordRing := fun c hc => by
  have hne : c.1 ≠ 0 := norm_ne_zero_iff.1 (hc.1 ▸ one_ne_zero)
  exact ⟨(norm_solidTorusMap_fst Ψ hne).trans hc.1, solidTorusMap_sq_le_one Ψ hne hc.2⟩

/-- A family of maps of the solid torus gives a self-map of the ring. -/
theorem exists_ringMap (Ψ : SolidTorusFamily) : ∃ Φ : RingMap,
    Φ.toFun = ringConj (solidTorusMap Ψ) ∧ Φ.invFun = ringConj (solidTorusMap Ψ.symm) := by
  have hne : ∀ c ∈ coordRing, (c : ℂ × ℝ × ℂ).1 ≠ 0 := fun c hc =>
    norm_ne_zero_iff.1 (hc.1 ▸ one_ne_zero)
  have hO : IsOpen {x : ℂ × ℝ × ℂ | x.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  have hc₀ : ((1, 0, 1) : ℂ × ℝ × ℂ) ∈ coordRing := by simp [coordRing]
  refine exists_ringMap_of_eventuallyEq Ψ.mapsTo_coordRing Ψ.symm.mapsTo_coordRing
    (fun c hc => solidTorusMap_solidTorusMap Ψ (hne c hc))
    (fun c hc => solidTorusMap_solidTorusMap Ψ.symm (hne c hc))
    (fun c hc => (contDiffOn_solidTorusMap Ψ).contDiffAt (hO.mem_nhds (hne c hc)))
    (fun c hc => (contDiffOn_solidTorusMap Ψ.symm).contDiffAt (hO.mem_nhds (hne c hc))) hc₀ ?_
  filter_upwards [hO.mem_nhds (hne _ hc₀),
    (isOpen_lt continuous_const ((continuous_snd.comp continuous_snd).norm)).mem_nhds
      (show Ψ.radius < ‖((1, 0, 1) : ℂ × ℝ × ℂ).2.2‖ by simpa using Ψ.radius_lt_one)] with y h1 h2
  exact solidTorusMap_eq_self Ψ h1 h2.le

end SolidTorusFamily

end Kirby
