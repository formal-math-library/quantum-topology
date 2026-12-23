import Canon.Lemmas.HigherFusion.Ribbon.Regions.Restriction

/-!
# Solidly framed constructible bundles over the simplex

A constructible bundle over the `n`-simplex has a fibre `D j` over each vertex `j`, and over the
stratum `j`, the points of the simplex whose last coordinate that is not zero is the `j`-th, it is
the product with `D j`.  It is described by its resolutions.  Over the stratum `j` the unzipped
simplex is the cube with the coordinates `u 0, …, u (j - 1)`: the part `u i` of the mass that has
come beyond the vertices before `i` goes beyond `i`.  So `u i = 0` is the face towards the
stratum `i`, the other coordinates after `i` being the directions from which one comes to it, and
the vertex `j` is the point `u = 1`.

The resolution `U j` consists of the points of `D j` over the cube that lie in the closure of the
bundle: all of them where no `u i` is zero, and on the face `u i = 0` an open part, which the link
map `link i j` takes to the resolution `U i`.  The link maps are framed maps.  The total space of
the bundle is the union of the resolutions, every point being identified with its images.

## Main definitions

* `HigherFusion.Region.SimplexBundle P n`: the families of bundles over the `n`-simplex.
* `HigherFusion.Region.BundleChain P q n`: the chains of `q` isomorphisms of such families.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion

namespace ParameterSpace

/-- The space `ℝ^j`. -/
abbrev cube (j : ℕ) : ParameterSpace where
  Point := Fin j → ℝ
  Vec := Fin j → ℝ
  vec := id
  retract := id
  continuous_vec := continuous_id
  continuous_retract := continuous_id
  retract_vec _ := rfl
  contDiff_vec_retract := contDiff_id

end ParameterSpace

namespace Region

open ParameterSpace (cube)

variable {P Q : ParameterSpace} {n : ℕ}

/-- The face towards the stratum `i` of the unit cube over the stratum `j`, for `i < j`, and the
whole cube for `i = j`. -/
def face (i j : ℕ) : Set (Fin j → ℝ) :=
  {u | (∀ k, u k ∈ Icc 0 1) ∧ ∀ h : i < j, u ⟨i, h⟩ = 0}

/-- The coordinates of the cube over a lower stratum. -/
def lower {i j : ℕ} (h : i ≤ j) (u : Fin j → ℝ) : Fin i → ℝ :=
  fun k => u (k.castLE h)

/-- The point over the cube of a lower stratum with the position `y`. -/
def toLower {i j : ℕ} (h : i ≤ j) (x : (P.prod (cube j)).Space) (y : Fin 3 → ℝ) :
    (P.prod (cube i)).Space :=
  (y, x.2.1, lower h x.2.2)

/-- The part in a set `U` of the product of a family of regions with a cube. -/
def resolved (D : Region P) {j : ℕ} (U : Set (P.prod (cube j)).Space) : Region (P.prod (cube j)) :=
  (D.pull Prod.fst).inter U

/-- A family of solidly framed constructible bundles over the `n`-simplex, described by its
resolutions and its link maps with their homotopies of frames.  The total space determines the
resolutions and the link maps (`HigherFusion.Region.SimplexBundle.eq_of_homeomorph`). -/
@[ext]
structure SimplexBundle (P : ParameterSpace) (n : ℕ) where
  /-- The fibres over the vertices. -/
  fibre : Fin (n + 1) → Region P
  /-- The resolutions. -/
  U : ∀ j : Fin (n + 1), Set (P.prod (cube j)).Space
  /-- The link maps, for `i ≤ j`. -/
  link : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Space → Fin 3 → ℝ
  /-- Their homotopies of frames. -/
  frame : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Space → unitInterval →
    Matrix (Fin 3) (Fin 3) ℝ
  subset : ∀ j, ∀ x ∈ U j, (x.1, x.2.1) ∈ (fibre j).space ∧ ∀ k, x.2.2 k ∈ Icc 0 1
  generic : ∀ (j : Fin (n + 1)) (x : (P.prod (cube j)).Space), (x.1, x.2.1) ∈ (fibre j).space →
    (∀ k, x.2.2 k ∈ Ioc 0 1) → x ∈ U j
  isFramedMap : ∀ (i j : Fin (n + 1)) (h : i ≤ j), IsFramedMap
    (resolved (fibre j) {x | x.2.2 ∈ face i j})
    ((resolved (fibre i) (U i)).pull (Prod.map id (lower h)))
    (U j ∩ {x | x.2.2 ∈ face i j}) (link i j h) (frame i j h)
  refl : ∀ j, ∀ x ∈ U j, link j j le_rfl x = x.1 ∧ ∀ t, frame j j le_rfl x t = 1
  trans : ∀ (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k), ∀ x ∈ U k, x.2.2 ∈ face i k →
    x.2.2 ∈ face j k → link i j h (toLower h' x (link j k h' x)) = link i k (h.trans h') x ∧
      ∀ t, frame i j h (toLower h' x (link j k h' x)) t * frame j k h' x t =
        frame i k (h.trans h') x t

/-- A chain of `q` isomorphisms of families of bundles over the `n`-simplex: the maps of the
resolutions, between any two bundles of the chain, with their homotopies of frames. -/
@[ext]
structure BundleChain (P : ParameterSpace) (q n : ℕ) where
  /-- The bundles. -/
  bundle : Fin (q + 1) → SimplexBundle P n
  /-- The isomorphisms of the resolutions. -/
  iso : Fin (q + 1) → Fin (q + 1) → ∀ j : Fin (n + 1), (P.prod (cube j)).Space → Fin 3 → ℝ
  /-- Their homotopies of frames. -/
  isoFrame : Fin (q + 1) → Fin (q + 1) → ∀ j : Fin (n + 1), (P.prod (cube j)).Space →
    unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  isFramedMap : ∀ a b j, IsFramedMap (resolved ((bundle a).fibre j) ((bundle a).U j))
    (resolved ((bundle b).fibre j) ((bundle b).U j)) ((bundle a).U j) (iso a b j) (isoFrame a b j)
  refl : ∀ a j, ∀ x ∈ (bundle a).U j, iso a a j x = x.1 ∧ ∀ t, isoFrame a a j x t = 1
  trans : ∀ a b c j, ∀ x ∈ (bundle a).U j, iso b c j (iso a b j x, x.2) = iso a c j x ∧
    ∀ t, isoFrame b c j (iso a b j x, x.2) t * isoFrame a b j x t = isoFrame a c j x t
  link : ∀ a b (i j : Fin (n + 1)) (h : i ≤ j), ∀ x ∈ (bundle a).U j, x.2.2 ∈ face i j →
    (bundle b).link i j h (iso a b j x, x.2) =
        iso a b i (toLower h x ((bundle a).link i j h x)) ∧
      ∀ t, (bundle b).frame i j h (iso a b j x, x.2) t * isoFrame a b j x t =
        isoFrame a b i (toLower h x ((bundle a).link i j h x)) t * (bundle a).frame i j h x t

namespace BundleChain

/-- The isomorphisms of the chain are the identity over the vertices: the bundles have the same
fibres there. -/
structure IsRigid {q : ℕ} (c : BundleChain P q n) : Prop where
  fibre : ∀ a b, (c.bundle a).fibre = (c.bundle b).fibre
  iso : ∀ a b j, ∀ x ∈ ((c.bundle a).fibre j).space, c.iso a b j (x.1, x.2, 1) = x.1 ∧
    ∀ t, c.isoFrame a b j (x.1, x.2, 1) t = 1

end BundleChain

end Region

end HigherFusion

end
