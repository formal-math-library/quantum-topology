/-
Maps between leaf planes that follow the leaves closely.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlane

/-!
# Shadows

A part of a leaf plane casts a shadow on a leaf plane nearby.  This is a map between the two planes
that moves the images in the foliated space only a little, and jumps only a little.  It need not be
continuous.

## Main definitions

* `IsShadow p q η D φ`: the map `φ` is a shadow of the part `D` of `p` on `q`, up to `η`.

## Main results

* `IsShadow.isNear_path`: the shadow of a short path is short.
-/

open Filter Topology
open scoped unitInterval

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [PseudoMetricSpace Y] {p q : ℂ → Y} {η θ : ℝ} {D E : Set ℂ} {φ : ℂ → ℂ}

/-- The map `φ` from the part `D` of the plane over `p` to the plane over `q` is a *shadow* up to
`η`: it moves images by less than `η`, and it jumps by less than `η`. -/
structure IsShadow (p q : ℂ → Y) (η : ℝ) (D : Set ℂ) (φ : ℂ → ℂ) : Prop where
  dist_lt : ∀ a ∈ D, dist (p a) (q (φ a)) < η
  eventually_isNear : ∀ a ∈ D, ∀ᶠ b in 𝓝 a, b ∈ D → IsNear q η (φ a) (φ b)

theorem IsShadow.mono (h : IsShadow p q η D φ) (hη : η ≤ θ) (hE : E ⊆ D) : IsShadow p q θ E φ where
  dist_lt a ha := (h.dist_lt a (hE ha)).trans_le hη
  eventually_isNear a ha := (h.eventually_isNear a (hE ha)).mono fun _ hb hbE =>
    (hb (hE hbE)).mono hη

/-- **The shadow of a short path is short**, if points of the plane over `q` that are near up to
`s + η`, and have images closer than `ω`, are near up to `s`. -/
theorem IsShadow.isNear_path (h : IsShadow p q η D φ) {s r ω : ℝ} (hs : 0 < s)
    (hω : ∀ a b, IsNear q (s + η) a b → dist (q a) (q b) < ω → IsNear q s a b)
    (hr : r + 2 * η ≤ ω) {a b : ℂ} {δ : Path a b} (hδD : ∀ t, δ t ∈ D)
    (hδ : ∀ t, dist (p a) (p (δ t)) < r) (t : I) : IsNear q s (φ a) (φ (δ t)) := by
  have hd : ∀ t, dist (q (φ a)) (q (φ (δ t))) < ω := fun t => by
    have h0 := h.dist_lt a (by simpa using hδD 0)
    linarith [dist_triangle4 (q (φ a)) (p a) (p (δ t)) (q (φ (δ t))), hδ t, h.dist_lt _ (hδD t),
      dist_comm (q (φ a)) (p a)]
  have key : ∀ t, ∀ᶠ u in 𝓝 t, IsNear q η (φ (δ t)) (φ (δ u)) := fun t =>
    (δ.continuous.continuousAt.eventually (h.eventually_isNear _ (hδD t))).mono
      fun u hu => hu (hδD u)
  have hc : IsClopen {t | IsNear q s (φ a) (φ (δ t))} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun t ht => ?_⟩, isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    · filter_upwards [key t] with u hu hua
      exact ht (hω _ _ (hua.trans hu.symm) (hd t))
    · filter_upwards [key t] with u hu
      exact hω _ _ (ht.trans hu) (hd u)
  exact hc.eq_univ ⟨0, by simpa using IsNear.refl q hs (φ a)⟩ |>.ge (Set.mem_univ t)

end FurtherProofs.GraphManifold
