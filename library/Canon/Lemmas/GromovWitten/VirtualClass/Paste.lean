/-
Biholomorphisms given on the parts of a surface.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.RiemannSurface.InjectiveMaps

/-!
# Pasting biholomorphisms

A relation between the points of two Riemann surfaces that is a bijection, and locally the graph of
a holomorphic map in both directions, is a biholomorphism.  The graph may be given in pieces: by
parametrisations of parts of both surfaces, or by maps of both to a third surface.

## Main results

* `GromovWitten.VirtualClass.exists_biholomorph_of_graph`
-/

open Filter Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten.VirtualClass

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- Near `x` the relation `r` contains the graph of a holomorphic map. -/
def IsGraphAt (r : X → Y → Prop) (x : X) : Prop :=
  ∃ g : X → Y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x ∧ ∀ᶠ y in 𝓝 x, r y (g y)

theorem IsGraphAt.mono {r s : X → Y → Prop} {x : X} (h : IsGraphAt r x)
    (hrs : ∀ x y, r x y → s x y) : IsGraphAt s x :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun _ => hrs _ _⟩

/-- The graph given by maps of an open set to both surfaces. -/
theorem isGraphAt_of_parametrisation {p : Z → X} {q : Z → Y} {W : Set Z} (hW : IsOpen W) {z : Z}
    (hz : z ∈ W) (hp : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω p z)
    (hq : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q z) :
    IsGraphAt (fun x y => ∃ w ∈ W, p w = x ∧ q w = y) (p z) := by
  have h1 : hp.localInverse (p z) = z := hp.localInverse_left_inv hp.localInverse_mem_target
  have hd := hp.localInverse_mdifferentiableAt (by simp)
  refine ⟨fun x => q (hp.localInverse x), MDifferentiableAt.comp (p z) (h1.symm ▸ hq) hd, ?_⟩
  filter_upwards [hd.continuousAt.eventually (h1.symm ▸ hW.eventually_mem hz),
    hp.localInverse_eventuallyEq_right] with x hx hx'
  exact ⟨_, hx, hx', rfl⟩

/-- The graph given by maps of open sets of both surfaces to a third one. -/
theorem isGraphAt_of_apply_eq {j : X → Z} {k : Y → Z} {U : Set X} {V : Set Y} (hU : IsOpen U)
    (hV : IsOpen V) {x : X} {y : Y} (hx : x ∈ U) (hy : y ∈ V)
    (hj : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) j x) (hk : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω k y)
    (h : j x = k y) : IsGraphAt (fun x y => x ∈ U ∧ y ∈ V ∧ j x = k y) x := by
  have h1 : hk.localInverse (j x) = y := h ▸ hk.localInverse_left_inv hk.localInverse_mem_target
  have hd := h ▸ hk.localInverse_mdifferentiableAt (by simp)
  refine ⟨fun x => hk.localInverse (j x), hd.comp x hj, ?_⟩
  filter_upwards [hU.eventually_mem hx,
    hj.continuousAt.eventually (hd.continuousAt.eventually (h1.symm ▸ hV.eventually_mem hy)),
    hj.continuousAt.eventually (h ▸ hk.localInverse_eventuallyEq_right)] with x hx hx' hx''
  exact ⟨hx, hx', hx''.symm⟩

/-- **Pasting.**  A bijective relation that is locally the graph of a holomorphic map in both
directions is a biholomorphism. -/
theorem exists_biholomorph_of_graph [RiemannSurface X] [RiemannSurface Y] {r : X → Y → Prop}
    (hX : ∀ x, IsGraphAt r x) (hY : ∀ y, IsGraphAt (fun y x => r x y) y)
    (h : ∀ x y x' y', r x y → r x' y' → (x = x' ↔ y = y')) :
    ∃ e : RiemannSurface.Biholomorph X Y, ∀ x y, r x y → e.toEquiv x = y := by
  choose g hg hgr using hX
  choose k hk hkr using hY
  have hr : ∀ x, r x (g x x) := fun x => (hgr x).self_of_nhds
  have hr' : ∀ y, r (k y y) y := fun y => (hkr y).self_of_nhds
  refine ⟨⟨⟨fun x => g x x, fun y => k y y, fun x => (h _ _ _ _ (hr' _) (hr x)).2 rfl, fun y =>
    (h _ _ _ _ (hr _) (hr' y)).1 rfl⟩, fun x => (hg x).congr_of_eventuallyEq ?_, fun y =>
      (hk y).congr_of_eventuallyEq ?_⟩, fun x y hxy => (h _ _ _ _ (hr x) hxy).1 rfl⟩
  · filter_upwards [hgr x] with y hy using (h _ _ _ _ (hr y) hy).1 rfl
  · filter_upwards [hkr y] with x hx using (h _ _ _ _ (hr' x) hx).2 rfl

end GromovWitten.VirtualClass
