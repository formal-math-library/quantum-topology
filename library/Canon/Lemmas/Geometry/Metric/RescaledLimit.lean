/-
Rescaled limits of a metric space along an ultrafilter.
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith

/-!
# Rescaled limits along an ultrafilter

For base points `o n` of a pseudometric space `X` and scales `lam n > 0`, the rescaled limit along
an ultrafilter `U` consists of the sequences `x n` with `dist (o n) (x n) / lam n` bounded, at the
distance the limit along `U` of `dist (x n) (y n) / lam n`, with points at distance zero
identified.  If `X` satisfies the four-point inequality up to an additive constant and the scales
tend to infinity, the limit satisfies it exactly; isometries of `X` that move the base points by
at most a multiple of the scales act on it.

## Main results

* `RescaledLimit.exists_tree_action`: a sequence of actions of a group on such a space gives an
  action on a metric space with the four-point condition and midpoints.
-/

open Filter Topology

namespace RescaledLimit

universe u

variable {X : Type u} [PseudoMetricSpace X]

/-- The sequences at bounded rescaled distance from the base points. -/
def Pre (_U : Ultrafilter ℕ) (o : ℕ → X) (lam : ℕ → ℝ) (_h : ∀ n, 0 < lam n) : Type u :=
  {x : ℕ → X // ∃ C, ∀ n, dist (o n) (x n) ≤ C * lam n}

variable {U : Ultrafilter ℕ} {o : ℕ → X} {lam : ℕ → ℝ} {hlam : ∀ n, 0 < lam n}

/-- The limit along the ultrafilter of the rescaled distances. -/
noncomputable def rescaledDist (x y : Pre U o lam hlam) : ℝ :=
  limUnder (U : Filter ℕ) fun n => dist (x.1 n) (y.1 n) / lam n

/-- The rescaled distances converge along the ultrafilter. -/
theorem tendsto_rescaledDist (x y : Pre U o lam hlam) :
    Tendsto (fun n => dist (x.1 n) (y.1 n) / lam n) U (𝓝 (rescaledDist x y)) := by
  obtain ⟨C, hC⟩ := x.2
  obtain ⟨D, hD⟩ := y.2
  have hmem : ∀ n, dist (x.1 n) (y.1 n) / lam n ∈ Set.Icc 0 (C + D) := fun n =>
    ⟨div_nonneg dist_nonneg (hlam n).le, by
      rw [div_le_iff₀ (hlam n), add_mul]
      linarith [dist_triangle_left (x.1 n) (y.1 n) (o n), hC n, hD n]⟩
  obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds
    (U.map fun n => dist (x.1 n) (y.1 n) / lam n)
    (le_principal_iff.2 (mem_map.2 (univ_mem' hmem)))
  exact tendsto_nhds_limUnder ⟨l, hl⟩

noncomputable instance : PseudoMetricSpace (Pre U o lam hlam) where
  dist := rescaledDist
  dist_self x := tendsto_nhds_unique (tendsto_rescaledDist x x) (by simp)
  dist_comm x y := tendsto_nhds_unique (tendsto_rescaledDist x y)
    (by simpa [dist_comm] using tendsto_rescaledDist y x)
  dist_triangle x y z := le_of_tendsto_of_tendsto' (tendsto_rescaledDist x z)
    ((tendsto_rescaledDist x y).add (tendsto_rescaledDist y z)) fun n => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (hlam n).le

/-- The rescaled distances of two sequences converge to their distance. -/
theorem tendsto_dist_pre (x y : Pre U o lam hlam) :
    Tendsto (fun n => dist (x.1 n) (y.1 n) / lam n) U (𝓝 (dist x y)) :=
  tendsto_rescaledDist x y

/-- The distance of two sequences is the limit of their rescaled distances. -/
theorem dist_pre_eq {x y : Pre U o lam hlam} {l : ℝ}
    (h : Tendsto (fun n => dist (x.1 n) (y.1 n) / lam n) U (𝓝 l)) : dist x y = l :=
  tendsto_nhds_unique (tendsto_dist_pre x y) h

variable (U o lam hlam)

/-- The rescaled limit: the metric space of the pseudometric space of bounded sequences. -/
abbrev Space : Type u := SeparationQuotient (Pre U o lam hlam)

variable {U o lam hlam}

/-- Isometries that move the base points by at most a multiple of the scales act on the sequences
at bounded rescaled distance. -/
def preMap (f : ℕ → X ≃ᵢ X) (hf : ∃ C, ∀ n, dist (o n) (f n (o n)) ≤ C * lam n)
    (x : Pre U o lam hlam) : Pre U o lam hlam :=
  ⟨fun n => f n (x.1 n), by
    obtain ⟨C, hC⟩ := hf
    obtain ⟨D, hD⟩ := x.2
    refine ⟨C + D, fun n => ?_⟩
    rw [add_mul]
    linarith [dist_triangle (o n) (f n (o n)) (f n (x.1 n)), (f n).dist_eq (o n) (x.1 n),
      hC n, hD n]⟩

/-- The map on sequences preserves distances. -/
theorem dist_preMap (f : ℕ → X ≃ᵢ X) (hf : ∃ C, ∀ n, dist (o n) (f n (o n)) ≤ C * lam n)
    (x y : Pre U o lam hlam) : dist (preMap f hf x) (preMap f hf y) = dist x y :=
  dist_pre_eq ((tendsto_dist_pre x y).congr fun n => by simp [preMap, (f n).dist_eq])

/-- A group that acts by isometries moving the base points by at most multiples of the scales acts
on the rescaled limit. -/
noncomputable def action {G : Type*} [Group G] (ρ : ℕ → G →* (X ≃ᵢ X))
    (hρ : ∀ g, ∃ C, ∀ n, dist (o n) (ρ n g (o n)) ≤ C * lam n) :
    G →* (Space U o lam hlam ≃ᵢ Space U o lam hlam) :=
  let F : G → Space U o lam hlam → Space U o lam hlam := fun g =>
    SeparationQuotient.lift (fun x => SeparationQuotient.mk (preMap (fun n => ρ n g) (hρ g) x))
      fun x y hxy => SeparationQuotient.mk_eq_mk.2 <| Metric.inseparable_iff.2 <| by
        rw [dist_preMap]
        exact Metric.inseparable_iff.1 hxy
  have hone : ∀ q, F 1 q = q := fun q => by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    exact congrArg SeparationQuotient.mk (Subtype.ext (funext fun n => by simp [preMap]))
  have hmul : ∀ g h q, F (g * h) q = F g (F h q) := fun g h q => by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    exact congrArg SeparationQuotient.mk (Subtype.ext (funext fun n => by simp [preMap]))
  { toFun := fun g =>
      { toFun := F g
        invFun := F g⁻¹
        left_inv := fun q => by rw [← hmul, inv_mul_cancel, hone]
        right_inv := fun q => by rw [← hmul, mul_inv_cancel, hone]
        isometry_toFun := Isometry.of_dist_eq fun q r => by
          obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
          obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk r
          simp only [F, SeparationQuotient.lift_mk, SeparationQuotient.dist_mk, dist_preMap] }
    map_one' := IsometryEquiv.ext hone
    map_mul' := fun g h => IsometryEquiv.ext (hmul g h) }

/-- The action on a class is computed on a representing sequence. -/
theorem action_mk {G : Type*} [Group G] (ρ : ℕ → G →* (X ≃ᵢ X))
    (hρ : ∀ g, ∃ C, ∀ n, dist (o n) (ρ n g (o n)) ≤ C * lam n) (g : G)
    (x : Pre U o lam hlam) :
    action ρ hρ g (SeparationQuotient.mk x) =
      SeparationQuotient.mk (preMap (fun n => ρ n g) (hρ g) x) := rfl

/-- The four-point inequality up to a constant becomes exact in the limit when the scales tend to
infinity. -/
theorem fourPoint (hU : Tendsto lam U atTop) {δ : ℝ}
    (hδ : ∀ a b c e : X,
      dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c) + δ)
    (a b c e : Space U o lam hlam) :
    dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c) := by
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk c
  obtain ⟨e, rfl⟩ := SeparationQuotient.surjective_mk e
  simp only [SeparationQuotient.dist_mk]
  have hd := fun x y : Pre U o lam hlam => tendsto_dist_pre x y
  refine le_of_tendsto_of_tendsto' ((hd a b).add (hd c e))
    (g := fun n => max (dist (a.1 n) (c.1 n) / lam n + dist (b.1 n) (e.1 n) / lam n)
      (dist (a.1 n) (e.1 n) / lam n + dist (b.1 n) (c.1 n) / lam n) + δ / lam n) ?_ fun n => ?_
  · have := ((((hd a c).add (hd b e)).max ((hd a e).add (hd b c))).add
      (tendsto_const_nhds.div_atTop hU (a := δ)))
    simpa using this
  · simp only [← add_div, max_div_div_right (hlam n).le]
    exact div_le_div_of_nonneg_right (hδ _ _ _ _) (hlam n).le

/-- Midpoints pass to the rescaled limit. -/
theorem exists_midpoint
    (hmid : ∀ x y : X, ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2)
    (a b : Space U o lam hlam) :
    ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2 := by
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk b
  choose m hm₁ hm₂ using fun n => hmid (x.1 n) (y.1 n)
  obtain ⟨C, hC⟩ := x.2
  obtain ⟨D, hD⟩ := y.2
  let z : Pre U o lam hlam := ⟨m, C + (C + D) / 2, fun n => by
    rw [add_mul, div_mul_eq_mul_div, add_mul]
    linarith [dist_triangle (o n) (x.1 n) (m n), dist_triangle_left (x.1 n) (y.1 n) (o n),
      hm₁ n, hC n, hD n]⟩
  have h := (tendsto_dist_pre x y).div_const 2
  refine ⟨SeparationQuotient.mk z, ?_, ?_⟩ <;> simp only [SeparationQuotient.dist_mk]
  · exact dist_pre_eq (h.congr fun n => by simp only [z, hm₁ n]; ring)
  · exact dist_pre_eq (h.congr fun n => by simp only [z, hm₂ n]; ring)

/-- If every point of `X` is moved by at least the scale by one of finitely many elements, then
every point of the limit is moved by at least `1` by one of them. -/
theorem exists_one_le_dist {G : Type*} [Group G] (ρ : ℕ → G →* (X ≃ᵢ X))
    (hρ : ∀ g, ∃ C, ∀ n, dist (o n) (ρ n g (o n)) ≤ C * lam n) (S : Finset G)
    (hS : ∀ n p, ∃ s ∈ S, lam n ≤ dist p (ρ n s p)) (a : Space U o lam hlam) :
    ∃ s ∈ S, 1 ≤ dist a (action ρ hρ s a) := by
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk a
  have h : ∀ᶠ n in (U : Filter ℕ), ∃ s ∈ (S : Set G), lam n ≤ dist (x.1 n) (ρ n s (x.1 n)) :=
    Eventually.of_forall fun n => hS n (x.1 n)
  obtain ⟨s, hs, hev⟩ := (Ultrafilter.eventually_exists_mem_iff S.finite_toSet).1 h
  refine ⟨s, hs, ?_⟩
  rw [action_mk, SeparationQuotient.dist_mk]
  exact ge_of_tendsto (tendsto_dist_pre x (preMap (fun n => ρ n s) (hρ s) x))
    (hev.mono fun n hn => (one_le_div (hlam n)).2 hn)

/-- An element that moves some points by a bounded distance is elliptic in the limit: it moves
every point at least as far as its square does. -/
theorem dist_sq_le {G : Type*} [Group G] (ρ : ℕ → G →* (X ≃ᵢ X))
    (hρ : ∀ g, ∃ C, ∀ n, dist (o n) (ρ n g (o n)) ≤ C * lam n) (hU : Tendsto lam U atTop)
    {δ : ℝ}
    (hδ : ∀ a b c e : X,
      dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c) + δ)
    {g : G} {C : ℝ} (hg : ∀ n, ∃ p, dist p (ρ n g p) ≤ C) (a : Space U o lam hlam) :
    dist a (action ρ hρ g (action ρ hρ g a)) ≤ dist a (action ρ hρ g a) := by
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk a
  simp only [action_mk, SeparationQuotient.dist_mk]
  refine le_of_tendsto_of_tendsto' (tendsto_dist_pre _ _)
    (g := fun n => dist (x.1 n) (ρ n g (x.1 n)) / lam n + (3 * C + δ) / lam n) ?_ fun n => ?_
  · have := (tendsto_dist_pre x (preMap (fun n => ρ n g) (hρ g) x)).add
      (tendsto_const_nhds.div_atTop hU (a := 3 * C + δ))
    simpa [preMap] using this
  · rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (hlam n).le
    simp only [preMap]
    obtain ⟨p, hp⟩ := hg n
    set f := ρ n g
    set y := x.1 n
    have h₁ : dist y p ≤ dist (f y) p + C := by
      linarith [dist_triangle (f y) p (f p), f.dist_eq y p]
    have h₂ : dist (f (f y)) p ≤ dist y p + 2 * C := by
      linarith [dist_triangle (f (f y)) (f (f p)) p, dist_triangle (f (f p)) (f p) p,
        f.dist_eq (f p) p, f.dist_eq (f y) (f p), f.dist_eq y p, dist_comm (f p) p]
    have h := hδ y (f (f y)) (f y) p
    rw [dist_comm (f (f y)) (f y), f.dist_eq] at h
    rcases max_choice (dist y (f y) + dist (f (f y)) p) (dist y p + dist y (f y)) with e | e <;>
      rw [e] at h <;> linarith [dist_nonneg.trans hp]

/-- **Limit actions on trees**: a sequence of isometric actions of a group on a space with the
four-point inequality up to a constant and with midpoints, with scales tending to infinity along an
ultrafilter and base points moved by at most multiples of the scales, gives an action on a metric
space with the exact four-point condition and midpoints, in which elements moving points a bounded
distance become elliptic and finite sets moving every point by at least the scale move every point
by at least `1`. -/
theorem exists_tree_action {G : Type*} [Group G] (U : Ultrafilter ℕ) (o : ℕ → X) (lam : ℕ → ℝ)
    (hlam : ∀ n, 0 < lam n) (hU : Tendsto lam U atTop) {δ : ℝ}
    (hδ : ∀ a b c e : X,
      dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c) + δ)
    (hmid : ∀ x y : X, ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2)
    (ρ : ℕ → G →* (X ≃ᵢ X))
    (hρ : ∀ g, ∃ C, ∀ n, dist (o n) (ρ n g (o n)) ≤ C * lam n) :
    ∃ (T : Type u) (_ : MetricSpace T) (σ : G →* (T ≃ᵢ T)),
      Nonempty T ∧
      (∀ a b c e : T,
        dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c)) ∧
      (∀ x y : T, ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2) ∧
      (∀ S : Finset G, (∀ n p, ∃ s ∈ S, lam n ≤ dist p (ρ n s p)) →
        ∀ x, ∃ s ∈ S, 1 ≤ dist x (σ s x)) ∧
      ∀ g, (∃ C, ∀ n, ∃ p, dist p (ρ n g p) ≤ C) →
        ∀ x, dist x (σ g (σ g x)) ≤ dist x (σ g x) :=
  ⟨Space U o lam hlam, inferInstance, action ρ hρ,
    ⟨SeparationQuotient.mk ⟨o, 0, fun n => by simp⟩⟩, fourPoint hU hδ, exists_midpoint hmid,
    exists_one_le_dist ρ hρ, fun _ ⟨_, hC⟩ => dist_sq_le ρ hρ hU hδ hC⟩

end RescaledLimit
