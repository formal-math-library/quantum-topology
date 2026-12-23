/-
The distance function of a complete hyperbolic manifold: distances to orbits, nearest lifts, and
the cardinality of balls.
-/
import Canon.Hyperbolic.GeometricLimit
import Canon.Lemmas.Hyperbolic.BallGeometry
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.OrbitDistance
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Real.Cardinality

/-!
# The distance function of a complete hyperbolic manifold

Let `S` be a complete hyperbolic structure on `X`, with group `Γ` and projection `H³ → X`.

* `Hyperbolic.CompleteStructure.exists_mem_manifoldDist_eq`,
  `Hyperbolic.CompleteStructure.manifoldDist_proj_proj`: the distance of the images of `p` and
  `q` is the least distance from `p` to a point of the orbit of `q`.
* `Hyperbolic.CompleteStructure.manifoldDist_eq_zero`: distinct points have positive distance.
* `Hyperbolic.CompleteStructure.exists_proj_eq_dist_eq`: every point of `X` has a point of `H³`
  over it whose distance from a given point `p` is the distance in `X` from the image of `p`.
* `Hyperbolic.CompleteStructure.manifoldDist_proj_proj_of_forall_lt`: the projection preserves
  the distances of the points of a ball that is small compared with the displacements of its
  centre under the group.
* `Hyperbolic.CompleteStructure.mk_le_continuum`,
  `Hyperbolic.CompleteStructure.continuum_le_mk_setOf`: `X` has at most continuum many points,
  and every ball of positive radius inside a closed ball of positive radius of `X` has continuum
  many.
-/

universe u

namespace Hyperbolic

namespace CompleteStructure

open Cardinal

variable {X : Type u} [TopologicalSpace X] (S : CompleteStructure X)

/-- The distance of the images of `p` and `q` in the manifold is at most the distance from `p` to
any point of the orbit of `q`. -/
theorem manifoldDist_proj_proj_le_of_mem {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (p q : UpperHalfSpace) : S.manifoldDist (S.proj p) (S.proj q) ≤ dist p (γ q) := by
  have h := S.manifoldDist_proj_le p (γ q)
  rwa [S.proj_apply_of_mem hγ] at h

/-- The distance of the images of `p` and `q` in the manifold is attained: it is the distance
from `p` to a point of the orbit of `q`. -/
theorem exists_mem_manifoldDist_eq (p q : UpperHalfSpace) :
    ∃ γ ∈ S.Γ, S.manifoldDist (S.proj p) (S.proj q) = dist p (γ q) := by
  obtain ⟨γ, hγ, hmin⟩ := S.exists_mem_forall_dist_le p q
  refine ⟨γ, hγ, le_antisymm (S.manifoldDist_proj_proj_le_of_mem hγ p q) ?_⟩
  have : Nonempty {p' : UpperHalfSpace × UpperHalfSpace //
      S.proj p'.1 = S.proj p ∧ S.proj p'.2 = S.proj q} := ⟨⟨(p, q), rfl, rfl⟩⟩
  refine le_ciInf fun a => ?_
  obtain ⟨α, hα, hαp⟩ := S.proj_eq_iff_exists_mem.1 a.2.1.symm
  obtain ⟨β, hβ, hβq⟩ := S.proj_eq_iff_exists_mem.1 a.2.2.symm
  rw [← hαp, ← hβq]
  calc dist p (γ q) ≤ dist p ((α⁻¹ * β) q) := hmin _ (S.Γ.mul_mem (S.Γ.inv_mem hα) hβ)
    _ = dist (α p) (α ((α⁻¹ * β) q)) := (α.dist_eq _ _).symm
    _ = dist (α p) (β q) := by
        congr 1
        exact IsometryEquiv.apply_inv_self α (β q)

/-- The distance of the images of `p` and `q` in the manifold is the infimum of the distances
from `p` to the points of the orbit of `q`. -/
theorem manifoldDist_proj_proj (p q : UpperHalfSpace) :
    S.manifoldDist (S.proj p) (S.proj q) =
      ⨅ γ : S.Γ, dist p ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) := by
  refine le_antisymm (le_ciInf fun γ => S.manifoldDist_proj_proj_le_of_mem γ.2 p q) ?_
  obtain ⟨γ, hγ, h⟩ := S.exists_mem_manifoldDist_eq p q
  rw [h]
  exact ciInf_le ⟨0, by rintro _ ⟨a, rfl⟩; exact dist_nonneg⟩ (⟨γ, hγ⟩ : S.Γ)

/-- Two points of a complete hyperbolic manifold have distance zero exactly when they are
equal. -/
theorem manifoldDist_eq_zero {x y : X} : S.manifoldDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨q, rfl⟩ := S.proj_surj y
    obtain ⟨γ, hγ, hd⟩ := S.exists_mem_manifoldDist_eq p q
    rw [h] at hd
    rw [eq_of_dist_eq_zero hd.symm, S.proj_apply_of_mem hγ]
  · rintro rfl
    exact S.pseudoMetricSpace.dist_self x

/-- Nearest points over a point of the manifold: for every point `p` of `H³` and every point `x`
of the manifold there is a point `q` over `x` whose distance from `p` is the distance from the
image of `p` to `x`. -/
theorem exists_proj_eq_dist_eq (p : UpperHalfSpace) (x : X) :
    ∃ q, S.proj q = x ∧ dist p q = S.manifoldDist (S.proj p) x := by
  obtain ⟨q, rfl⟩ := S.proj_surj x
  obtain ⟨γ, hγ, hd⟩ := S.exists_mem_manifoldDist_eq p q
  exact ⟨γ q, S.proj_apply_of_mem hγ q, hd.symm⟩

/-- The projection preserves distances on small balls: if every nontrivial element of the group
moves the point `q` by more than `4 R`, then the images of two points within `R` of `q` have the
same distance in the manifold as the points in `H³`. -/
theorem manifoldDist_proj_proj_of_forall_lt {q : UpperHalfSpace} {R : ℝ}
    (h : ∀ γ ∈ S.Γ, γ ≠ 1 → 4 * R < dist q (γ q)) {u v : UpperHalfSpace} (hu : dist q u ≤ R)
    (hv : dist q v ≤ R) : S.manifoldDist (S.proj u) (S.proj v) = dist u v := by
  obtain ⟨γ, hγ, hd⟩ := S.exists_mem_manifoldDist_eq u v
  by_cases h1 : γ = 1
  · rw [hd, h1]
    rfl
  · exfalso
    have h2 : dist u (γ v) ≤ dist u v := hd ▸ S.manifoldDist_proj_le u v
    have h3 : dist u v ≤ dist u q + dist q v := dist_triangle _ _ _
    have h4 : dist q (γ q) ≤ dist q u + dist u (γ v) + dist (γ v) (γ q) := dist_triangle4 _ _ _ _
    rw [γ.dist_eq] at h4
    have h5 := h γ hγ h1
    rw [dist_comm u q] at h3
    rw [dist_comm v q] at h4
    linarith

/-- For a trivial group the projection preserves distances. -/
theorem manifoldDist_proj_proj_of_eq_bot (h : S.Γ = ⊥) (p q : UpperHalfSpace) :
    S.manifoldDist (S.proj p) (S.proj q) = dist p q := by
  obtain ⟨γ, hγ, hd⟩ := S.exists_mem_manifoldDist_eq p q
  rw [h, Subgroup.mem_bot] at hγ
  rw [hd, hγ]
  rfl

/-- Hyperbolic 3-space has at most continuum many points. -/
theorem _root_.Hyperbolic.UpperHalfSpace.mk_le_continuum : Cardinal.mk UpperHalfSpace ≤ 𝔠 := by
  have h := Cardinal.mk_le_of_injective UpperHalfSpace.coords_injective
  rwa [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_complex,
    Cardinal.mk_real, Cardinal.continuum_mul_self] at h

/-- A complete hyperbolic manifold has at most continuum many points. -/
theorem mk_le_continuum (S : CompleteStructure X) : Cardinal.mk X ≤ 𝔠 := by
  have h := Cardinal.lift_mk_le_lift_mk_of_surjective S.proj_surj
  rw [Cardinal.lift_id'] at h
  refine h.trans ?_
  rw [← Cardinal.lift_continuum.{u, 0}]
  exact Cardinal.lift_le.2 UpperHalfSpace.mk_le_continuum

/-- Balls inside closed balls have continuum many points: let `a` be a point of the closed ball
of radius `r > 0` about `x` in a complete hyperbolic manifold, and let `δ > 0`. Then the closed
ball contains at least continuum many points at distance less than `δ` from `a`. -/
theorem continuum_le_mk_setOf {x a : X} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (ha : S.manifoldDist a x ≤ r) :
    𝔠 ≤ Cardinal.mk {b : X | S.manifoldDist b x ≤ r ∧ S.manifoldDist b a < δ} := by
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨q, rfl, hq⟩ := S.exists_proj_eq_dist_eq p a
  have hqp : dist q p ≤ r := by
    rw [dist_comm, hq]
    exact (S.pseudoMetricSpace.dist_comm _ _).trans_le ha
  obtain ⟨c, hc, hc0, hc1⟩ := UpperHalfSpace.exists_isometry_geodesic q p
  obtain ⟨ρ, hρ, hfree⟩ := S.exists_pos_forall_mem_dist_lt q
  set t₀ : ℝ := min (min δ r) (ρ / 2) with ht₀
  have ht₀pos : 0 < t₀ := lt_min (lt_min hδ hr) (by positivity)
  have hcq : ∀ t : ℝ, 0 < t → dist (c t) q = t := by
    intro t ht
    rw [← hc0, hc.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht]
  have hmem : ∀ t : Set.Ioo (0 : ℝ) t₀, S.proj (c t) ∈
      {b : X | S.manifoldDist b (S.proj p) ≤ r ∧ S.manifoldDist b (S.proj q) < δ} := by
    intro t
    have ht1 : (t : ℝ) < δ := t.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have ht2 : (t : ℝ) < r := t.2.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨(S.manifoldDist_proj_le _ _).trans ?_, (S.manifoldDist_proj_le _ _).trans_lt ?_⟩
    · rw [← hc1, hc.dist_eq, Real.dist_eq, abs_le]
      have := dist_nonneg (x := q) (y := p)
      constructor <;> linarith [t.2.1]
    · rw [hcq t t.2.1]
      exact ht1
  have hinj : Function.Injective fun t : Set.Ioo (0 : ℝ) t₀ =>
      (⟨S.proj (c t), hmem t⟩ :
        {b : X | S.manifoldDist b (S.proj p) ≤ r ∧ S.manifoldDist b (S.proj q) < δ}) := by
    intro t s hts
    have hproj : S.proj (c t) = S.proj (c s) := congrArg Subtype.val hts
    obtain ⟨γ, hγ, hγt⟩ := S.proj_eq_iff_exists_mem.1 hproj
    have hts2 : ∀ w : Set.Ioo (0 : ℝ) t₀, (w : ℝ) < ρ / 2 := fun w =>
      w.2.2.trans_le (min_le_right _ _)
    have hd : dist q (γ q) < ρ := by
      calc dist q (γ q) ≤ dist q (c s) + dist (c s) (γ q) := dist_triangle _ _ _
        _ = dist (c s) q + dist (c t) q := by rw [← hγt, γ.dist_eq, dist_comm q]
        _ = s + t := by rw [hcq s s.2.1, hcq t t.2.1]
        _ < ρ := by linarith [hts2 s, hts2 t]
    have h1 := hfree γ hγ hd
    rw [h1] at hγt
    exact Subtype.ext (hc.injective hγt)
  have hcard := Cardinal.lift_mk_le_lift_mk_of_injective hinj
  rwa [Cardinal.mk_Ioo_real ht₀pos, Cardinal.lift_continuum, Cardinal.lift_id'] at hcard

end CompleteStructure

end Hyperbolic
