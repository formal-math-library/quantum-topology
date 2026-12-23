/-
The bifold atlas of space along a web.
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LocalCharts

/-!
# Space as a bifold along a web

One positive chart is chosen at each point of space.  Over a vertex only the chart chosen there
is defined, and over an edge two charts fold in the coordinates of one frame, so every change of
charts lifts to a smooth map.

## Main results

* `GaugeAnalysis.WebAtlas.exists_lift_charts`: the lifts.
* `GaugeAnalysis.WebAtlas.exists_spaceAtlas`: the atlas.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

variable {K : Web} {S : Scaffold K}

/-- A map that lies over the identity near a point is a lift on a neighbourhood. -/
theorem exists_lift_of_eventually {X : Type*} {U₁ U₂ : Set E3} (h₁ : IsOpen U₁) (h₂ : IsOpen U₂)
    {f g : E3 → X} {x y : E3} (hx : x ∈ U₁) (hy : y ∈ U₂) {ψ : E3 → E3} (hψ : SmoothNear ψ x)
    (hψx : ψ x = y) (he : ∀ᶠ r in 𝓝 x, g (ψ r) = f r) :
    ∃ (U : Set E3) (ψ : E3 → E3), IsOpen U ∧ x ∈ U ∧ U ⊆ U₁ ∧ ψ x = y ∧
      MapsTo ψ U U₂ ∧ ContDiffOn ℝ ∞ ψ U ∧ ∀ r ∈ U, g (ψ r) = f r := by
  have h : ∀ᶠ r in 𝓝 x, r ∈ U₁ ∧ ψ r ∈ U₂ ∧ ContDiffAt ℝ ∞ ψ r ∧ g (ψ r) = f r := by
    filter_upwards [h₁.mem_nhds hx,
      hψ.contDiffAt.continuousAt.preimage_mem_nhds (h₂.mem_nhds (hψx ▸ hy)), hψ, he]
      with r a b c d
    exact ⟨a, b, c, d⟩
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 h
  exact ⟨U, ψ, hUo, hxU, fun r hr => (hU r hr).1, hψx, fun r hr => (hU r hr).2.1,
    fun r hr => (hU r hr).2.2.1.contDiffWithinAt, fun r hr => (hU r hr).2.2.2⟩

/-- Changes of charts lift. -/
theorem exists_lift_charts {C D : LocalChart S} {x y : E3} (hx : x ∈ C.domain) (hy : y ∈ D.domain)
    (h : C.map x = D.map y) (hsame : C.map x ∈ K.vertices → C = D) :
    ∃ (U : Set E3) (ψ : E3 → E3), IsOpen U ∧ x ∈ U ∧ U ⊆ C.domain ∧ ψ x = y ∧
      MapsTo ψ U D.domain ∧ ContDiffOn ℝ ∞ ψ U ∧ ∀ r ∈ U, D.map (ψ r) = C.map r := by
  by_cases hv : C.map x ∈ K.vertices
  · -- over a vertex
    obtain rfl := hsame hv
    obtain ⟨s, hs, rfl⟩ := (C.eq_iff x hx y hy).1 h
    refine exists_lift_of_eventually C.isOpen_domain C.isOpen_domain hx hy
      (isDiffeoAt_signAct s x).smooth rfl ?_
    filter_upwards [C.isOpen_domain.mem_nhds hx] with r hr
    exact ((C.eq_iff r hr _ (C.stable s hs hr)).2 ⟨s, hs, rfl⟩).symm
  by_cases hK : C.map x ∈ K.carrier
  · -- over an edge
    obtain ⟨G, hG⟩ := exists_edgeFrame K ⟨hK, hv⟩
    obtain ⟨ψ₁, hψ₁, hψ₁x, h₁⟩ := (C.singular x hx hK hv).2 G hG
    obtain ⟨ψ₂, hψ₂, hψ₂y, h₂⟩ := (D.singular y hy (h ▸ hK) (h ▸ hv)).2 G (h ▸ hG)
    obtain ⟨e, he, hye, -, hes⟩ := hψ₂.exists_chart
    have hval : e y = ψ₁ x := by rw [he, hψ₂y, hψ₁x, h]
    have hψ : SmoothNear (fun r => e.symm (ψ₁ r)) x :=
      SmoothNear.comp (hval ▸ (hes _ (e.map_source hye)).smooth) hψ₁.smooth
    have hψx : e.symm (ψ₁ x) = y := by rw [← hval, e.left_inv hye]
    refine exists_lift_of_eventually C.isOpen_domain D.isOpen_domain hx hy hψ hψx ?_
    obtain ⟨V, hV, hinj⟩ := (Scaffold.isDiffeoAt_flatCoord (S := S) hG hK).1.injOn_nhds
    have hcC : ContinuousAt C.map x := C.continuousOn.continuousAt (C.isOpen_domain.mem_nhds hx)
    have hψt : Tendsto (fun r => e.symm (ψ₁ r)) (𝓝 x) (𝓝 y) := by
      simpa [hψx] using hψ.contDiffAt.continuousAt.tendsto
    have hcD : Tendsto (fun r => D.map (e.symm (ψ₁ r))) (𝓝 x) (𝓝 (C.map x)) :=
      h ▸ (D.continuousOn.continuousAt (D.isOpen_domain.mem_nhds hy)).tendsto.comp hψt
    filter_upwards [h₁, hψt.eventually h₂, hcC hV, hcD hV,
      hψ₁.smooth.contDiffAt.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds (hval ▸ e.map_source hye))] with r a b c d htgt
    refine hinj d c ?_
    rw [a, b, ← he, e.right_inv htgt]
  · -- over a point off the web
    have hf := C.isFree_of_notMem hx hK
    have hfy := D.isFree_of_notMem hy (h ▸ hK)
    obtain ⟨e, he, hye, -, hes⟩ := (D.diffeo y hy hfy).exists_chart
    have hval : e y = C.map x := by rw [he, h]
    refine exists_lift_of_eventually C.isOpen_domain D.isOpen_domain hx hy
      (ψ := fun r => e.symm (C.map r))
      (SmoothNear.comp (hval ▸ (hes _ (e.map_source hye)).smooth) (C.diffeo x hx hf).smooth)
      (by rw [← hval, e.left_inv hye]) ?_
    filter_upwards [(C.diffeo x hx hf).smooth.contDiffAt.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hval ▸ e.map_source hye))] with r hr
    rw [← he, e.right_inv hr]

/-- Space is a bifold along every web, with charts that have convex domains, preserve orientation
and are smooth off the vertices; the points of a given open set have charts inside it, in normal
coordinates at the points of the web. -/
theorem exists_spaceAtlas (K : Web) {O : Set E3} (hO : IsOpen O) :
    ∃ A : BifoldAtlas 3 𝓘(ℝ, E3) E3 K.carrier,
      (∀ i, ∀ x ∈ A.domain i, IsFree (A.axes i) x → 0 < (jacobian (A.chart i) x).det) ∧
      (∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ K.vertices → SmoothNear (A.chart i) x) ∧
      (∀ i, Convex ℝ (A.domain i)) ∧
      ∀ p ∈ O, ∃ i, p ∈ A.chart i '' A.domain i ∧ MapsTo (A.chart i) (A.domain i) O ∧
        (p ∈ K.carrier → IsConicalChart (A.axes i) (A.domain i) (A.chart i) p) := by
  classical
  obtain ⟨S⟩ := nonempty_scaffold K
  have hV : ∀ p, IsOpen (if p ∈ O then O else univ) ∧ p ∈ (if p ∈ O then O else univ) := fun p => by
    split_ifs with h
    · exact ⟨hO, h⟩
    · exact ⟨isOpen_univ, mem_univ p⟩
  choose C hpos hconv hmem hsub honly hcone using fun p => exists_localChart S (hV p).1 (hV p).2
  refine ⟨
    { Index := E3
      axes := fun p => (C p).axes
      card_axes := fun p => (Finset.card_le_univ _).trans (by simp)
      domain := fun p => (C p).domain
      isOpen_domain := fun p => (C p).isOpen_domain
      stable_domain := fun p => (C p).stable
      chart := fun p => (C p).map
      continuousOn_chart := fun p => (C p).continuousOn
      isOpen_image := fun p => (C p).isOpen_image
      chart_eq_iff := fun p => (C p).eq_iff
      chart_mem_iff := fun p => (C p).mem_iff
      exists_chart := fun p => ⟨p, hmem p⟩
      contMDiffAt_chart := fun p x hx hf =>
        contMDiffAt_iff_contDiffAt.2 ((C p).diffeo x hx hf).smooth.contDiffAt
      bijective_mfderiv := fun p x hx hf => by
        rw [mfderiv_eq_fderiv]
        exact ((C p).diffeo x hx hf).bij
      exists_lift := fun p q x hx y hy h => exists_lift_charts hx hy h fun hv => by
        have hpq : p = q := by
          rw [← honly p x hx hv, h]
          exact honly q y hy (h ▸ hv)
        rw [hpq] },
    fun p => hpos p, fun p x hx hv => (C p).smooth hx hv, hconv,
    fun p hp => ⟨p, hmem p, by simpa [hp] using hsub p, hcone p⟩⟩

end GaugeAnalysis.WebAtlas

end
