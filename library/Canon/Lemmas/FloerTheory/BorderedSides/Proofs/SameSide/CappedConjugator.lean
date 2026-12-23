/-
Loops of a capped surface whose values differ by one conjugation.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.LoopConjugation
import Canon.Lemmas.Sutured.Slides.CapReturn

/-!
# A common conjugator

Let two families of loops at one point off the circles of a capping take, in every local cocycle
that the circles kill, values that differ by one conjugation.  The capped surface has a cocycle
with bijective holonomy, which the circles kill on the surface after a lift, so the conjugating
element is the value of a loop off the circles, and then it is so in every such cocycle.

## Main results

* `FloerTheory.BorderedSides.exists_conjugating_loop`.
-/

open Set Filter Topology Function FloerAnalysis Canon IsLocalCocycle
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerTheory.BorderedSides

open Sutured.Slides

/-- **The conjugating element is a loop.** -/
theorem exists_conjugating_loop {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
    [RegularSpace X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] {n : ℕ} {γ : Fin n → Circle → X} (C : Capping γ)
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) [PreconnectedSpace C.Surface]
    {J : Type*} {p : X} (hp : p ∉ ⋃ i, range (γ i)) {a b : J → Path p p}
    (ha : ∀ j t, a j t ∉ ⋃ i, range (γ i)) (hb : ∀ j t, b j t ∉ ⋃ i, range (γ i))
    (h : ∀ (G : Type) [Group G] (φ : X → X → G) (hφ : IsLocalCocycle φ),
      (∀ i, Killed φ (range (γ i))) → ∃ d : G, ∀ j,
        hφ.holonomy p (Path.Homotopic.Quotient.mk (a j)) =
          d * hφ.holonomy p (Path.Homotopic.Quotient.mk (b j)) * d⁻¹) :
    ∃ u : Path p p, (∀ t, u t ∉ ⋃ i, range (γ i)) ∧
      ∀ (G : Type) [Group G] (φ : X → X → G) (hφ : IsLocalCocycle φ),
        (∀ i, Killed φ (range (γ i))) → ∀ j,
          hφ.holonomy p (Path.Homotopic.Quotient.mk u) *
              hφ.holonomy p (Path.Homotopic.Quotient.mk (a j)) *
              (hφ.holonomy p (Path.Homotopic.Quotient.mk u))⁻¹ =
            hφ.holonomy p (Path.Homotopic.Quotient.mk (b j)) := by
  have : Nonempty X := ⟨p⟩
  have : ConnectedSpace C.Surface := { toNonempty := ⟨C.incl p⟩ }
  have : LocallyPathConnectedSpace C.Surface := ChartedSpace.locallyPathConnectedSpace ℂ C.Surface
  have : PathConnectedSpace C.Surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨Γ, _, χ, hχ, hbij⟩ := IsLocalCocycle.exists_bijective_holonomy
    (ChartedSpace.semilocallySimplyConnected ℂ C.Surface) (C.incl p)
  have hcont : ∀ {c : Path p p}, (∀ t, c t ∉ ⋃ i, range (γ i)) → ContinuousOn C.incl (range c) :=
    fun {c} hc => C.contMDiffOn_incl.continuousOn.mono (range_subset_iff.2 hc)
  -- the lift to the surface
  obtain ⟨w, hw⟩ := C.exists_capPotentials hχ
  let Φ : X → X → Γ := fun x y => SemidirectProduct.rightHom (C.lift χ w x y)
  have hΦ : IsLocalCocycle Φ := isLocalCocycle_map (C.isLocalCocycle_lift hχ hw) _
  obtain ⟨d, hd'⟩ := h Γ Φ hΦ fun i =>
    (C.killed_lift hχ hw (isKilledBy_self _ i)).map_hom _
  have hlift : ∀ x ∉ ⋃ i, range (γ i), ∀ᶠ y in 𝓝 x,
      χ (C.incl x) (C.incl y) = (1 : Γ)⁻¹ * Φ x y * 1 := fun x hx =>
    (C.eventually_lift_eq hw hx).mono fun y hy => by
      simp [Φ, hy]
  have hsame : ∀ {c : Path p p} (hc : ∀ t, c t ∉ ⋃ i, range (γ i)),
      hχ.holonomy (C.incl p) (Path.Homotopic.Quotient.mk (c.map' (hcont hc))) =
        hΦ.holonomy p (Path.Homotopic.Quotient.mk c) := fun {c} hc => by
    simpa using hχ.holonomy_map'_of_gauge hΦ (hcont hc) (u := fun _ => 1) fun t => hlift _ (hc t)
  -- the element as a loop off the circles
  obtain ⟨A, hA⟩ := hbij.2 d⁻¹
  obtain ⟨l, rfl⟩ := Quotient.exists_rep A
  obtain ⟨J', hJU, hJi, hiJ, hJs, -⟩ := C.exists_inverse
  have hp' : C.incl p ∉ range C.centre := fun h => (C.image_incl.subset ⟨p, hp, rfl⟩) h
  obtain ⟨q, hlq, hq⟩ := exists_homotopic_off_finite C.hasPlaneCharts
    (finite_range C.centre) hp' hp' l
  have hJq : ContinuousOn J' (range q) := hJs.continuousOn.mono (range_subset_iff.2 hq)
  set u : Path p p := (q.map' hJq).cast (hJi p hp).symm (hJi p hp).symm
  have hu : ∀ t, u t ∉ ⋃ i, range (γ i) := fun t => hJU (hq t)
  have huq : u.map' (hcont hu) = q := Path.ext (funext fun t => hiJ _ (hq t))
  refine ⟨u, hu, fun G _ φ hφ hk j => ?_⟩
  -- the equation in the capped surface
  set U : FundamentalGroup C.Surface (C.incl p) := Path.Homotopic.Quotient.mk (u.map' (hcont hu))
  set Aj : FundamentalGroup C.Surface (C.incl p) :=
    Path.Homotopic.Quotient.mk ((a j).map' (hcont (ha j)))
  set Bj : FundamentalGroup C.Surface (C.incl p) :=
    Path.Homotopic.Quotient.mk ((b j).map' (hcont (hb j)))
  have key : U * Aj * U⁻¹ = Bj := hbij.1 <| by
    rw [map_mul, map_mul, map_inv, hsame (ha j), hsame (hb j), hd' j]
    have hU : hχ.holonomy (C.incl p) U = d⁻¹ := by
      simp only [U, huq]
      rw [← hA]
      exact congrArg _ (Quotient.sound hlq.symm)
    rw [hU]
    group
  obtain ⟨φ', v, hφ', hv⟩ := C.exists_descended hd hφ hk
  have hcap : ∀ {c : Path p p} (hc : ∀ t, c t ∉ ⋃ i, range (γ i)),
      hφ'.holonomy (C.incl p) (Path.Homotopic.Quotient.mk (c.map' (hcont hc))) =
        (v p)⁻¹ * hφ.holonomy p (Path.Homotopic.Quotient.mk c) * v p := fun {c} hc =>
    hφ'.holonomy_map'_of_gauge hφ (hcont hc) fun t => hv _ (hc t)
  have h' := congrArg (hφ'.holonomy (C.incl p)) key
  rw [map_mul, map_mul, map_inv, hcap hu, hcap (ha j), hcap (hb j)] at h'
  refine mul_left_cancel (a := (v p)⁻¹) (mul_right_cancel (b := v p) ?_)
  rw [← h']
  group

end FloerTheory.BorderedSides

end
