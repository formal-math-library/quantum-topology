import Canon.Lemmas.HigherFusion.Ribbon.Bun.Isomorphisms

/-!
# Transport of smooth structures

The smooth structure of a space over the simplex goes over to other places along a bijection of the
points.

## Main definitions

* `HigherFusion.SmoothSpace.transport`: the smooth structure on the points of another space.

## Main results

* `HigherFusion.SmoothSpace.isSmoothMap_transport`: the bijection is an isomorphism.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion.SmoothSpace

variable {P : ParameterSpace} {n : ℕ} {X Y : SmoothSpace P n} {f g : P.Places n → Place}

/-- A map that goes to another space and back is smooth if it was. -/
theorem map_map_mem_smooth_iff {j : Fin (n + 1)} {k : ℕ} {c : Plot P j k}
    (h : ∀ v ∈ c.domain, f ((c.point v).1, g (c.point v)) = (c.point v).2) :
    (c.map g).map f ∈ X.smooth j k ↔ c ∈ X.smooth j k :=
  ⟨fun hc => X.mem_smooth j k _ fun _ _ => ⟨_, hc, eventually_mem_nhdsWithin.mono fun w hw =>
      ⟨hw, rfl, h w hw⟩⟩,
    fun hc => X.mem_smooth j k _ fun _ _ => ⟨_, hc, eventually_mem_nhdsWithin.mono fun w hw =>
      ⟨hw, rfl, (h w hw).symm⟩⟩⟩

variable (X Y) in
/-- The smooth structure of `X` on the points of `Y`, along a map `g` of the points of `Y` to those
of `X`. -/
def transport (g : P.Places n → Place) : SmoothSpace P n where
  space := Y.space
  wall := Y.wall
  smooth j k := {c | (∀ v ∈ c.domain, c.point v ∈ Y.space) ∧ c.map g ∈ X.smooth j k}
  wall_subset := Y.wall_subset
  mem_space _ _ _ hc := hc.1
  mem_smooth j k c h := by
    refine ⟨fun v hv => ?_, X.mem_smooth j k _ fun v hv => ?_⟩
    · obtain ⟨d, hd, H⟩ := h v hv
      obtain ⟨hv', hb, hp⟩ := H.self_of_nhdsWithin hv
      have := hd.1 v hv'
      rwa [Plot.point, hb, hp] at this
    · obtain ⟨d, hd, H⟩ := h v hv
      refine ⟨_, hd.2, H.mono fun w hw => ⟨hw.1, hw.2.1, ?_⟩⟩
      change g (overSimplex j (d.base w), d.place w) = g (overSimplex j (c.base w), c.place w)
      rw [hw.2.1, hw.2.2]

/-- The space is isomorphic to the one with its structure on other places. -/
theorem isSmoothMap_transport (h₀ : ∀ x ∉ X.space, f x = default)
    (h₁ : ∀ y ∉ Y.space, g y = default) (hf : ∀ x ∈ X.space, (x.1, f x) ∈ Y.space)
    (hg : ∀ y ∈ Y.space, (y.1, g y) ∈ X.space) (hf' : ∀ x ∈ X.wall, (x.1, f x) ∈ Y.wall)
    (hg' : ∀ y ∈ Y.wall, (y.1, g y) ∈ X.wall) (hgf : ∀ x ∈ X.space, g (x.1, f x) = x.2) :
    X.IsSmoothMap (X.transport Y g) f ∧ (X.transport Y g).IsSmoothMap X g :=
  ⟨⟨h₀, hf, hf', fun j k c hc => ⟨fun v hv => hf _ (X.mem_space j k c hc v hv),
    (map_map_mem_smooth_iff fun v hv => hgf _ (X.mem_space j k c hc v hv)).2 hc⟩⟩,
    ⟨h₁, hg, hg', fun _ _ _ hc => hc.2⟩⟩

/-- Spaces with the same points and walls are equal if the smooth maps to them are the same. -/
theorem ext_of_mem (hs : X.space = Y.space) (hw : X.wall = Y.wall)
    (h : ∀ j k, ∀ c ∈ X.smooth j k, c ∈ Y.smooth j k)
    (h' : ∀ j k, ∀ c ∈ Y.smooth j k, c ∈ X.smooth j k) : X = Y :=
  SmoothSpace.ext hs hw (funext₂ fun j k => Set.ext fun c => ⟨h j k c, h' j k c⟩)

end HigherFusion.SmoothSpace

end
