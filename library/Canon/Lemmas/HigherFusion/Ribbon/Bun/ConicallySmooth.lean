import Canon.Lemmas.HigherFusion.Ribbon.Bun.Operators

/-!
# Conically smooth families of manifolds with walls

A stratified space whose strata are walls and their complement is called conically smooth here if it
has charts by the basics `ℝ³` and `ℝ² × C(s)`, for sets `s` of sides, and if the changes of charts
lift to smooth maps of the blow-ups `ℝ² × [0, ∞) × s`.  So its isomorphisms may be bent along the
walls. This is more than Ayala, Francis and Tanaka ask, for whom one derivative across the wall is
enough.  A constructible bundle over the `0`-simplex is smooth across its walls.  It is a conically
smooth family if one forgets this: only those smooth maps to it are kept which stay, near every
point, on one side of the walls.

## Main definitions

* `HigherFusion.SmoothSpace.basic P m`: the basics.
* `HigherFusion.SmoothSpace.IsConicallySmooth`: the conically smooth families.
* `HigherFusion.SmoothSpace.bend`: the conically smooth structure.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

open ParameterSpace (IsSmooth)

variable {P Q : ParameterSpace} {k n : ℕ} {j : Fin 1}

/-- The basic with the heights `m`, over the parameters `P`: the part of `ℝ³` at these heights, with
its wall.  The smooth maps to it are those which lift to the blow-up of the wall: near every point
they stay on one side. -/
def basic (P : ParameterSpace) (m : Set ℝ × Set ℝ) : SmoothSpace P 0 where
  space := {x | ∃ y : Fin 3 → ℝ, x.2 = ⟨3, y⟩ ∧ y 2 ∈ m.1}
  wall := {x | ∃ y : Fin 3 → ℝ, x.2 = ⟨3, y⟩ ∧ y 2 ∈ m.1 ∩ m.2}
  smooth _ k := {c | ∀ v ∈ c.domain, ∃ F : (Fin k → ℝ) → Fin 3 → ℝ, ∃ U ∈ 𝓝[c.domain] v,
    ContDiffOn ℝ ∞ F U ∧ (∀ w ∈ U, c.place w = ⟨3, F w⟩ ∧ F w 2 ∈ m.1) ∧
      (m.2.Nonempty → ∃ s : ℤˣ, ∀ w ∈ U, 0 ≤ (s : ℤ) * F w 2)}
  wall_subset := fun _ ⟨y, h, h'⟩ => ⟨y, h, h'.1⟩
  mem_space _ k c hc v hv := by
    obtain ⟨F, U, hU, -, h, -⟩ := hc v hv
    exact ⟨F v, h v (mem_of_mem_nhdsWithin hv hU)⟩
  mem_smooth _ k c h v hv := by
    obtain ⟨d, hd, H⟩ := h v hv
    obtain ⟨F, U, hU, hF, h₁, h₂⟩ := hd v (H.self_of_nhdsWithin hv).1
    obtain ⟨V, hV, hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
    obtain ⟨V', hV', H⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 H
    have hd : c.domain ∩ (V ∩ V') ⊆ U := fun w hw => hU ⟨hw.2.1, (H ⟨hw.2.2, hw.1⟩).1⟩
    exact ⟨F, c.domain ∩ (V ∩ V'), inter_mem_nhdsWithin _ (inter_mem hV hV'), hF.mono hd,
      fun w hw => (H ⟨hw.2.2, hw.1⟩).2.2 ▸ h₁ w (hd hw),
      fun hm => (h₂ hm).imp fun s hs w hw => hs w (hd hw)⟩

/-- A family over the parameters is conically smooth if
* it is separated;
* countably many charts by open parts of basics cover it;
* it is a fibre bundle over the parameters. -/
structure IsConicallySmooth (X : SmoothSpace P 0) : Prop where
  separated : X.IsSeparated
  exists_charts : ∃ O : ℕ → Set (P.Places 0), X.space ⊆ ⋃ i, O i ∧ ∀ i, X.IsOpen (O i) ∧
    ∃ m ∈ wallModels, ∃ O', (basic P m).IsOpen O' ∧
      (X.inter (O i)).IsIsomorphic ((basic P m).inter O')
  isFibreBundle : X.IsFibreBundle 0

/-- Near the point `v` the map `c` runs in the walls, or it can be pushed off them. -/
def IsOneSided (X : SmoothSpace P 0) (c : Plot P j k) (v : Fin k → ℝ) : Prop :=
  (∀ᶠ w in 𝓝[c.domain] v, c.point w ∈ X.wall) ∨ ∃ d ∈ X.smooth j (k + 1),
    ∀ᶠ z in 𝓝[c.domain] v ×ˢ 𝓝[≥] (0 : ℝ), Fin.snoc z.1 z.2 ∈ d.domain ∧
      d.base (Fin.snoc z.1 z.2) = c.base z.1 ∧
        (z.2 = 0 → d.place (Fin.snoc z.1 z.2) = c.place z.1) ∧
          (d.point (Fin.snoc z.1 z.2) ∈ X.wall → z.2 = 0)

/-- This depends only on the map near the point. -/
theorem IsOneSided.congr {X : SmoothSpace P 0} {c d : Plot P j k} {v : Fin k → ℝ}
    (h : X.IsOneSided d v)
    (H : ∀ᶠ w in 𝓝[c.domain] v, w ∈ d.domain ∧ d.base w = c.base w ∧ d.place w = c.place w) :
    X.IsOneSided c v := by
  have hle : 𝓝[c.domain] v ≤ 𝓝[d.domain] v := nhdsWithin_le_iff.2 (H.mono fun w hw => hw.1)
  refine h.imp (fun h => ?_) fun ⟨e, he, h⟩ => ⟨e, he, ?_⟩
  · filter_upwards [hle h, H] with w hw ⟨_, hb, hp⟩
    rwa [Plot.point, ← hb, ← hp]
  · filter_upwards [prod_mono_left _ hle h, H.prod_inl _] with z ⟨h₁, h₂, h₃, h₄⟩ ⟨_, hb, hp⟩
    exact ⟨h₁, h₂.trans hb, fun h => (h₃ h).trans hp, h₄⟩

/-- The conically smooth structure of a space that is smooth across its walls. -/
def bend (X : SmoothSpace P 0) : SmoothSpace P 0 where
  space := X.space
  wall := X.wall
  smooth j k := {c ∈ X.smooth j k | ∀ v ∈ c.domain, X.IsOneSided c v}
  wall_subset := X.wall_subset
  mem_space j k c hc := X.mem_space j k c hc.1
  mem_smooth j k c h := ⟨X.mem_smooth j k c fun v hv => (h v hv).imp fun d hd => ⟨hd.1.1, hd.2⟩,
    fun v hv => by
      obtain ⟨d, hd, H⟩ := h v hv
      exact (hd.2 v (H.self_of_nhdsWithin hv).1).congr H⟩

end HigherFusion.SmoothSpace

end
