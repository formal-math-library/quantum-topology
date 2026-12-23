import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Total
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.UnframedNerve

/-!
# Constructible bundles over the simplices

A constructible bundle over the simplex is a stratified space over it that is a fibre bundle over
every stratum.  Here the fibres are manifolds with walls.  Stratified spaces have functorial
blow-ups along the closed unions of their strata (Ayala and Francis, page 6), and we use them to say
what is smooth: a map to such a space is smooth if it lifts to a smooth map to the blow-ups along
the closed unions of strata over the faces of the simplex, which are manifolds with corners.  So
near every point the space is an open part of the total space of a resolved bundle
(`HigherFusion.WalledBundle`), an iterated reversed cylinder.

The smooth structure of the space is recorded by the smooth maps to it, from subsets of the spaces
`ℝ^k`.  Over the closure of the stratum `j` of the simplex such a map comes with a smooth lift of
its base to the cube over this stratum.  The points over a given base are taken from a fixed set, so
that restriction to another base is strictly associative.

## Main definitions

* `HigherFusion.SmoothSpace P n`: the spaces over the parameters `P` and the `n`-simplex with a
  smooth structure.
* `HigherFusion.WalledBundle.smoothSpace`: the total space of a resolved bundle.
* `HigherFusion.SmoothSpace.IsConstructibleBundle`: the constructible bundles.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)

variable {P Q : ParameterSpace} {j k m n q : ℕ}

/-- The places for the points of a space over a given base: the points of the spaces `ℝ^N`. -/
abbrev Place : Type := Σ N : ℕ, Fin N → ℝ

/-- The places over the points of the parameters and the simplex. -/
abbrev ParameterSpace.Places (P : ParameterSpace) (n : ℕ) : Type :=
  (P.Point × stdSimplex ℝ (Fin (n + 1))) × Place

/-- The point of the simplex, with a parameter, under a point of the cube over the stratum `j`. -/
def overSimplex (j : Fin (n + 1)) (b : overCube P j) : P.Point × stdSimplex ℝ (Fin (n + 1)) :=
  (b.1.1, Region.simplexPoint j ⟨b.1.2, b.2⟩)

/-- A map from a subset of the space `ℝ^k` to some places, over a smooth map to the parameters and
the cube over the stratum `j`. -/
structure Plot (P : ParameterSpace) (j k : ℕ) where
  /-- The subset on which the map is considered. -/
  domain : Set (Fin k → ℝ)
  /-- The map to the parameters and the cube. -/
  base : (Fin k → ℝ) → overCube P j
  /-- The places. -/
  place : (Fin k → ℝ) → Place
  contDiffOn : ContDiffOn ℝ ∞ (fun v => (P.prod (cube j)).vec (base v)) domain

/-- The place over the simplex to which a map takes a point. -/
def Plot.point {j : Fin (n + 1)} (c : Plot P j k) (v : Fin k → ℝ) : P.Places n :=
  (overSimplex j (c.base v), c.place v)

/-- A map to other places over the same base. -/
def Plot.map {j : Fin (n + 1)} (c : Plot P j k) (f : P.Places n → Place) : Plot P j k where
  domain := c.domain
  base := c.base
  place v := f (c.point v)
  contDiffOn := c.contDiffOn

/-- A space over the parameters `P` and the `n`-simplex, with walls and a smooth structure.  The
smooth structure says which maps from subsets of the spaces `ℝ^k` are smooth, for maps over the
closures of the strata of the simplex whose bases are lifted to the cubes.  Smoothness is a local
condition. -/
@[ext]
structure SmoothSpace (P : ParameterSpace) (n : ℕ) where
  /-- The points of the space. -/
  space : Set (P.Places n)
  /-- The points of the walls. -/
  wall : Set (P.Places n)
  /-- The smooth maps to the space. -/
  smooth : ∀ (j : Fin (n + 1)) (k : ℕ), Set (Plot P j k)
  wall_subset : wall ⊆ space
  mem_space : ∀ (j : Fin (n + 1)) (k : ℕ), ∀ c ∈ smooth j k, ∀ v ∈ c.domain, c.point v ∈ space
  mem_smooth : ∀ (j : Fin (n + 1)) (k : ℕ) (c : Plot P j k), (∀ v ∈ c.domain, ∃ d ∈ smooth j k,
    ∀ᶠ w in 𝓝[c.domain] v, w ∈ d.domain ∧ d.base w = c.base w ∧ d.place w = c.place w) →
      c ∈ smooth j k

namespace SmoothSpace

/-- A set is open in the space if its inverse images under all smooth maps are open. -/
def IsOpen (X : SmoothSpace P n) (O : Set (P.Places n)) : Prop :=
  ∀ j k, ∀ c ∈ X.smooth j k, ∀ v ∈ c.domain, c.point v ∈ O → ∀ᶠ w in 𝓝[c.domain] v, c.point w ∈ O

/-- The part of a space in the set `O`. -/
def inter (X : SmoothSpace P n) (O : Set (P.Places n)) : SmoothSpace P n where
  space := X.space ∩ O
  wall := X.wall ∩ O
  smooth j k := {c ∈ X.smooth j k | ∀ v ∈ c.domain, c.point v ∈ O}
  wall_subset := inter_subset_inter_left _ X.wall_subset
  mem_space j k c hc v hv := ⟨X.mem_space j k c hc.1 v hv, hc.2 v hv⟩
  mem_smooth j k c h := by
    refine ⟨X.mem_smooth j k c fun v hv => (h v hv).imp fun d hd => ⟨hd.1.1, hd.2⟩, fun v hv => ?_⟩
    obtain ⟨d, hd, H⟩ := h v hv
    obtain ⟨hv', hb, hp⟩ := H.self_of_nhdsWithin hv
    have := hd.2 v hv'
    rwa [Plot.point, hb, hp] at this

/-- A smooth map of spaces over the same base that takes walls to walls. -/
structure IsSmoothMap (X Y : SmoothSpace P n) (f : P.Places n → Place) : Prop where
  eq_default : ∀ x ∉ X.space, f x = default
  mapsTo : ∀ x ∈ X.space, (x.1, f x) ∈ Y.space
  mapsTo_wall : ∀ x ∈ X.wall, (x.1, f x) ∈ Y.wall
  map_mem : ∀ j k, ∀ c ∈ X.smooth j k, c.map f ∈ Y.smooth j k

/-- Two spaces over the same base are isomorphic. -/
def IsIsomorphic (X Y : SmoothSpace P n) : Prop :=
  ∃ f g, X.IsSmoothMap Y f ∧ Y.IsSmoothMap X g ∧ (∀ x ∈ X.space, g (x.1, f x) = x.2) ∧
    ∀ y ∈ Y.space, f (y.1, g y) = y.2

end SmoothSpace

namespace WalledBundle

/-- The place of a point of the total space of a resolved bundle: its place in the unzip over its
stratum. -/
def toPlaces {B : WalledBundle P n} (z : B.TotalSpace) : P.Places n :=
  (base z, ⟨(B.unzip z.1).dim, z.2.1.1⟩)

/-- The total space of a resolved bundle.  A map to it is smooth if it lifts, near every point, to a
smooth map to the resolution. -/
def smoothSpace (B : WalledBundle P n) : SmoothSpace P n where
  space := range (toPlaces (B := B))
  wall := toPlaces '' {z : B.TotalSpace | z.2.1 ∈ (B.unzip z.1).wall}
  smooth j k := {c | ∀ v ∈ c.domain, ∃ F : (Fin k → ℝ) → Fin (B.unzip j).dim → ℝ,
    ∃ U ∈ 𝓝[c.domain] v, ContDiffOn ℝ ∞ F U ∧ ∀ w ∈ U, ∃ h : (F w, (c.base w).1) ∈
      (B.unzip j).space, toPlaces (toTotal ⟨_, h⟩) = c.point w}
  wall_subset := image_subset_range _ _
  mem_space j k c hc v hv := by
    obtain ⟨F, U, hU, -, h⟩ := hc v hv
    obtain ⟨_, h⟩ := h v (mem_of_mem_nhdsWithin hv hU)
    exact ⟨_, h⟩
  mem_smooth j k c h v hv := by
    obtain ⟨d, hd, H⟩ := h v hv
    obtain ⟨F, U, hU, hF, hF'⟩ := hd v (H.self_of_nhdsWithin hv).1
    obtain ⟨V, hV, hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
    obtain ⟨V', hV', H⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 H
    have hd : c.domain ∩ (V ∩ V') ⊆ U := fun w hw => hU ⟨hw.2.1, (H ⟨hw.2.2, hw.1⟩).1⟩
    refine ⟨F, c.domain ∩ (V ∩ V'), inter_mem_nhdsWithin _ (inter_mem hV hV'), hF.mono hd,
      fun w hw => ?_⟩
    obtain ⟨-, hb, hp⟩ := H ⟨hw.2.2, hw.1⟩
    have := hF' w (hd hw)
    rwa [Plot.point, hb, hp] at this

end WalledBundle

namespace SmoothSpace

/-- Different points of the space have disjoint neighbourhoods. -/
def IsSeparated (X : SmoothSpace P n) : Prop :=
  ∀ x ∈ X.space, ∀ y ∈ X.space, x ≠ y →
    ∃ O O', X.IsOpen O ∧ X.IsOpen O' ∧ x ∈ O ∧ y ∈ O' ∧ Disjoint O O'

/-- Over the stratum `j` of the simplex the space is a fibre bundle: near the point `b` of the
stratum it is the product with the fibre over `b`. -/
def IsFibreBundle (X : SmoothSpace P n) (j : Fin (n + 1)) : Prop :=
  ∀ b : overCube P j, b.1 ∈ overStratum P j → ∃ V ∈ 𝓝 b, ∃ τ : P.Places n → Place,
    (∀ b' ∈ V, b'.1 ∈ overStratum P j →
      BijOn (fun y => τ (overSimplex j b', y)) {y | (overSimplex j b', y) ∈ X.space}
          {y | (overSimplex j b, y) ∈ X.space} ∧
        ∀ y, (overSimplex j b', y) ∈ X.space →
          ((overSimplex j b, τ (overSimplex j b', y)) ∈ X.wall ↔
            (overSimplex j b', y) ∈ X.wall)) ∧
    ∀ k (c : Plot P j k),
      (∀ v ∈ c.domain, c.base v ∈ V ∧ (c.base v).1 ∈ overStratum P j ∧ c.point v ∈ X.space) →
        (c ∈ X.smooth j k ↔
          ⟨c.domain, fun _ => b, fun v => τ (c.point v), contDiffOn_const⟩ ∈ X.smooth j k)

/-- Countably many open parts of the space, which cover it, are open parts of total spaces of
resolved bundles. -/
def IsLocallyResolved (X : SmoothSpace P n) : Prop :=
  ∃ O : ℕ → Set (P.Places n), X.space ⊆ ⋃ i, O i ∧ ∀ i, X.IsOpen (O i) ∧
    ∃ B : WalledBundle P n, B.HasConstructibleLinks ∧ ∃ O', B.smoothSpace.IsOpen O' ∧
      (X.inter (O i)).IsIsomorphic (B.smoothSpace.inter O')

/-- A space over the parameters and the simplex is a constructible bundle if it is separated, if it
is locally the total space of a resolved bundle, and if it is a fibre bundle over every stratum of
the simplex. Then the whole space is the total space of a resolved bundle
(`HigherFusion.SmoothSpace.IsConstructibleBundle.exists_resolution`). The source proves that a
bundle has a resolution; here it is asked for, near every point. For `n ≥ 1` the smooth structure at
points where a wall meets a face of the simplex is that of the blow-ups, and not the source's
conically smooth one. -/
structure IsConstructibleBundle (X : SmoothSpace P n) : Prop where
  separated : X.IsSeparated
  exists_models : X.IsLocallyResolved
  isFibreBundle : ∀ j, X.IsFibreBundle j

end SmoothSpace

end HigherFusion

end
