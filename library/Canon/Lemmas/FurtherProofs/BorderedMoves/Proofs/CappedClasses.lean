/-
The arcs of systems with the same lower body are homotopic in the capped surface.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.LoopConjugation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Capped
import Canon.Lemmas.Covering.CocyclePotential
import Canon.Lemmas.Sutured.Slides.CapReturn

/-!
# Arcs in the capped surface

Let two systems have the same circles and the same lower body.  Every local cocycle of the capped
surface comes from one of the surface that the circles kill, so it has the same value on the loops
along the arcs with the same ends; as some cocycle of the capped surface separates the homotopy
classes, these loops are homotopic there.

## Main results

* `FurtherProofs.holonomy_of_turns`: the value of a cocycle on a loop along an arc.
* `FurtherProofs.homotopic_capped`: the loops are homotopic.
-/

open scoped Manifold ContDiff Topology Real unitInterval
open Set Filter Function BorderedFloer FloerAnalysis FloerTheory.BorderedMoves
  FloerTheory.BorderedUniqueness IsLocalCocycle Sutured.Slides

noncomputable section

namespace FurtherProofs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Along the line every local cocycle has a potential. -/
theorem exists_follows_real {X G : Type*} [TopologicalSpace X] [Group G] {φ : X → X → G}
    (hφ : IsLocalCocycle φ) {γ : ℝ → X} (hγ : Continuous γ) : ∃ ν : ℝ → G, Follows φ γ ν := by
  obtain ⟨g, hg⟩ := (isLocalCocycle_comap hφ hγ).exists_potential 0 (by
    ext a
    rw [Subsingleton.elim a 1, map_one, map_one])
  exact ⟨fun t => (g t)⁻¹, fun t => (hg t).mono fun s hs => by simp [hs]⟩

/-- The value of a local cocycle on a loop that runs once along an arc. -/
theorem holonomy_of_turns {A : AlphaSystem H} {q : Fin (4 * k)} {s : ℝ} (hs : |s| = 1)
    {u : ℝ → ℝ} (hu : Continuous u) (hu0 : u 0 = 0) (hu1 : u 1 = s) {x : H.Surface} {c : Path x x}
    (hc : ∀ t : I, A.2.arc (Z.matching q) (Circle.exp (2 * π * u t)) = c t) {G : Type*} [Group G]
    {φ : H.Surface → H.Surface → G} (hφ : IsLocalCocycle φ) {ν : ℝ → G}
    (hν : Follows φ (arcRun A q s) ν) :
    hφ.holonomy x (Path.Homotopic.Quotient.mk c) = ν 1 * (ν 0)⁻¹ := by
  have hss : s * s = 1 := by rw [← abs_mul_abs_self s, hs, one_mul]
  have h : Follows φ c fun t : I => ν (s * u t) := by
    have h1 := hν.comp (f := fun t : I => s * u t) (by fun_prop)
    have h2 : arcRun A q s ∘ (fun t : I => s * u t) = c := funext fun t => by
      rw [← hc t]
      show A.2.arc _ (Circle.exp (2 * π * (s * (s * u t)))) = _
      rw [← mul_assoc s, hss, one_mul]
    rwa [h2] at h1
  rw [hφ.holonomy_eq_of_follows h]
  simp [hu0, hu1, hss]

/-- **Arcs with the same ends are homotopic in the capped surface.** -/
theorem homotopic_capped {A A' : AlphaSystem H} {e : Fin H.alphaCount → Fin H.alphaCount}
    (he : ∀ i, range (A'.2.alpha i) = range (A.2.alpha (e i))) (hL : HaveSameLower A A')
    (C : Capping A.2.alpha) [PreconnectedSpace C.Surface] {q : Fin (4 * k)} {s s' : ℝ}
    (hs : StartsBy A q s) (hs' : StartsBy A' q s') {u u' : ℝ → ℝ} (hu : Continuous u)
    (hu0 : u 0 = 0) (hu1 : u 1 = s) (hu' : Continuous u') (hu0' : u' 0 = 0) (hu1' : u' 1 = s')
    {x : H.Surface} {c c' : Path x x}
    (hc : ∀ t : I, A.2.arc (Z.matching q) (Circle.exp (2 * π * u t)) = c t)
    (hc' : ∀ t : I, A'.2.arc (Z.matching q) (Circle.exp (2 * π * u' t)) = c' t)
    (hcC : ∀ t, c t ∉ ⋃ i, range (A.2.alpha i)) (hcC' : ∀ t, c' t ∉ ⋃ i, range (A.2.alpha i))
    (hm : ContinuousOn C.incl (range c)) (hm' : ContinuousOn C.incl (range c')) :
    (c.map' hm).Homotopic (c'.map' hm') := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have : Nonempty C.Surface := ⟨C.incl x⟩
  have : ConnectedSpace C.Surface := { toNonempty := inferInstance }
  have : LocallyPathConnectedSpace C.Surface := ChartedSpace.locallyPathConnectedSpace ℂ C.Surface
  have : PathConnectedSpace C.Surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨Γ, _, χ, hχ, hbij⟩ := IsLocalCocycle.exists_bijective_holonomy
    (ChartedSpace.semilocallySimplyConnected ℂ C.Surface) (C.incl x)
  -- the lift to the surface
  obtain ⟨w, hw⟩ := C.exists_capPotentials hχ
  let Φ : H.Surface → H.Surface → Γ := fun x y => SemidirectProduct.rightHom (C.lift χ w x y)
  have hΦ : IsLocalCocycle Φ := isLocalCocycle_map (C.isLocalCocycle_lift hχ hw) _
  have hk : ∀ i, Killed Φ (range (A.2.alpha i)) := fun i =>
    (C.killed_lift hχ hw (isKilledBy_self _ i)).map_hom _
  have hlift : ∀ x ∉ ⋃ i, range (A.2.alpha i), ∀ᶠ y in 𝓝 x,
      χ (C.incl x) (C.incl y) = (1 : Γ)⁻¹ * Φ x y * 1 := fun x hx =>
    (C.eventually_lift_eq hw hx).mono fun y hy => by
      simp [Φ, hy]
  have hsame : ∀ {c : Path x x} (_ : ∀ t, c t ∉ ⋃ i, range (A.2.alpha i))
      (hm : ContinuousOn C.incl (range c)),
      hχ.holonomy (C.incl x) (Path.Homotopic.Quotient.mk (c.map' hm)) =
        hΦ.holonomy x (Path.Homotopic.Quotient.mk c) := fun {c} hc hm => by
    simpa using hχ.holonomy_map'_of_gauge hΦ hm (u := fun _ => 1) fun t => hlift _ (hc t)
  have hrun : ∀ (B : AlphaSystem H) (r : ℝ), Continuous (arcRun B q r) := fun B r =>
    (B.2.arc_spec.1 _).1.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  obtain ⟨ν, hν⟩ := exists_follows_real hΦ (hrun A s)
  obtain ⟨ν', hν'⟩ := exists_follows_real hΦ (hrun A' s')
  refine Path.Homotopic.Quotient.eq.1 (hbij.1 ?_)
  rw [hsame hcC hm, hsame hcC' hm', holonomy_of_turns hs.1 hu hu0 hu1 hc hΦ hν,
    holonomy_of_turns hs'.1 hu' hu0' hu1' hc' hΦ hν']
  exact hL.2.2 Γ Φ hΦ hk (fun j => he j ▸ hk _) q s s' hs hs' ν ν' hν hν'

end FurtherProofs

end
