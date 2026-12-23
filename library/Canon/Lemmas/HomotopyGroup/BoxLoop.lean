import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Loops given by a closed subset of the cube and a map of Euclidean space

Let `ℓ : I^k → T` be a generalized loop.  A closed subset `A` of the unit cube of `ℝ^k` and a
continuous map `g : ℝ^k → ℝ^k` whose values on the frontier of `A` have sup norm at least one
give a new generalized loop `BoxLoop.loop ℓ h`: on `A` it is `ℓ ∘ squash ∘ g`, where `squash`
sends `v` to the point of the cube with coordinates `(v i + 1) / 2`, cut off at `0` and `1`, and
off `A` it is the base point.  The vectors of norm at least one are squashed into the boundary of
the cube, which `ℓ` sends to the base point, so the two pieces fit together.

When `ℓ` collapses exactly the boundary of the cube, so that `T` is a `k`-sphere, these are the
maps of the cube to the sphere that are given near the preimage of a small cube by a map to
Euclidean space: the form in which maps between spheres are compared with their degree.

## Main definitions and results

* `GenLoop.homotopyClass f`: the class of a generalized loop in the homotopy group.
* `BoxLoop.squash`: the squashing map `ℝ^k → I^k`.
* `BoxLoop.IsAdmissible A g`: the conditions on the pair `(A, g)`.
* `BoxLoop.loop ℓ h`: the generalized loop of an admissible pair.
* `BoxLoop.homotopic_loop`: a path of admissible pairs on a fixed set `A` gives homotopic loops.
* `BoxLoop.homotopic_loop_lerp`, `BoxLoop.homotopic_loop_smul`: the cases of a segment and of a
  rescaling.
* `BoxLoop.IsAdmissible.mono`, `BoxLoop.loop_mono`: the set `A` may be shrunk to a closed subset
  off which `g` has norm at least one.
* `BoxLoop.loop_eq_const`: if `g` has norm at least one on `A`, the loop is constant.
-/

open Set
open scoped unitInterval Topology Topology.Homotopy

namespace GenLoop

variable {N : Type*} {X : Type*} [TopologicalSpace X] {x : X}

/-- The class of a generalized loop in the homotopy group. -/
def homotopyClass (f : Ω^ N X x) : HomotopyGroup N X x :=
  Quotient.mk _ f

/-- Two generalized loops have the same class in the homotopy group if and only if they are
homotopic. -/
theorem homotopyClass_eq_iff {f g : Ω^ N X x} :
    homotopyClass f = homotopyClass g ↔ Homotopic f g :=
  Quotient.eq

/-- Homotopic generalized loops have the same class in the homotopy group. -/
theorem Homotopic.homotopyClass_eq {f g : Ω^ N X x} (h : Homotopic f g) :
    homotopyClass f = homotopyClass g :=
  homotopyClass_eq_iff.2 h

/-- A homotopy between two loops is one between any two loops with the same values. -/
theorem Homotopic.congr {f f' g g' : Ω^ N X x} (h : Homotopic f g) (hf : ∀ v, f v = f' v)
    (hg : ∀ v, g v = g' v) : Homotopic f' g' := by
  obtain rfl : f = f' := GenLoop.ext _ _ hf
  obtain rfl : g = g' := GenLoop.ext _ _ hg
  exact h

/-- The class of the constant loop is the unit of the homotopy group. -/
theorem homotopyClass_const [DecidableEq N] [Nonempty N] :
    homotopyClass (const : Ω^ N X x) = 1 :=
  rfl

/-- The class of a concatenation along a coordinate is the product of the classes, in the
opposite order. -/
theorem homotopyClass_transAt [DecidableEq N] [Nonempty N] (i : N) (f g : Ω^ N X x) :
    homotopyClass (transAt i f g) = homotopyClass g * homotopyClass f :=
  (HomotopyGroup.mul_spec (i := i) (p := g) (q := f)).symm

/-- The class of the reversal along a coordinate is the inverse of the class. -/
theorem homotopyClass_symmAt [DecidableEq N] [Nonempty N] (i : N) (f : Ω^ N X x) :
    homotopyClass (symmAt i f) = (homotopyClass f)⁻¹ :=
  (HomotopyGroup.inv_spec (i := i) (p := f)).symm

end GenLoop

namespace BoxLoop

variable {k : ℕ}

/-- The squashing map `ℝ^k → I^k`: the point with coordinates `(v i + 1) / 2`, cut off at `0`
and `1`.  It maps the cube `[-1, 1]^k` affinely onto the unit cube and everything else into the
boundary. -/
noncomputable def squash (v : Fin k → ℝ) : Fin k → I :=
  fun i => projIcc 0 1 zero_le_one ((v i + 1) / 2)

/-- The squashing map `ℝ^k → I^k` is continuous. -/
theorem continuous_squash : Continuous (squash : (Fin k → ℝ) → Fin k → I) :=
  continuous_pi fun i => continuous_projIcc.comp
    (((continuous_apply i).add continuous_const).div_const 2)

/-- A vector of sup norm at least one is squashed into the boundary of the cube. -/
theorem squash_mem_boundary {v : Fin k → ℝ} (hv : 1 ≤ ‖v‖) : squash v ∈ Cube.boundary (Fin k) := by
  by_contra hb
  refine absurd hv (not_le.2 ((pi_norm_lt_iff one_pos).2 fun i => ?_))
  rw [Real.norm_eq_abs, abs_lt]
  by_contra hi
  refine hb ⟨i, ?_⟩
  by_cases h1 : -1 < v i
  · right
    have h2 : 1 ≤ v i := not_lt.1 fun h => hi ⟨h1, h⟩
    exact projIcc_of_right_le zero_le_one (by linarith)
  · left
    exact projIcc_of_le_left zero_le_one (by linarith)

/-- Squashing undoes the centred coordinates `x ↦ 2 x - 1` of the cube. -/
theorem squash_centre (x : Fin k → I) : squash (fun i => 2 * (x i : ℝ) - 1) = x := by
  funext i
  have h : (2 * (x i : ℝ) - 1 + 1) / 2 = x i := by ring
  rw [squash, h, projIcc_of_mem zero_le_one (x i).2]

/-- The conditions on a subset `A` of `ℝ^k` and a map `g : ℝ^k → ℝ^k` under which they define a
generalized loop: `A` is a closed subset of the unit cube, `g` is continuous, and the values of
`g` on the frontier of `A` have sup norm at least one. -/
structure IsAdmissible (A : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → Fin k → ℝ) : Prop where
  /-- The set is closed. -/
  isClosed : IsClosed A
  /-- The set lies in the unit cube. -/
  subset : A ⊆ Icc 0 1
  /-- The map is continuous. -/
  continuous : Continuous g
  /-- The map has norm at least one on the frontier of the set. -/
  one_le_norm : ∀ z ∈ frontier A, 1 ≤ ‖g z‖

variable {A A' : Set (Fin k → ℝ)} {g g₀ g₁ : (Fin k → ℝ) → Fin k → ℝ}

/-- A point of a subset of the unit cube with a coordinate equal to `0` or `1` lies on the
frontier of the subset. -/
theorem mem_frontier_of_apply_eq (hA : A ⊆ Icc 0 1) {z : Fin k → ℝ} (hz : z ∈ A) {i : Fin k}
    (hi : z i = 0 ∨ z i = 1) : z ∈ frontier A := by
  refine ⟨subset_closure hz, fun hint => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hint
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, |s| = ε / 2 ∧ (z i + s < 0 ∨ 1 < z i + s) := by
    rcases hi with h | h
    · exact ⟨-(ε / 2), by rw [abs_neg, abs_of_pos (half_pos hε)], Or.inl (by linarith)⟩
    · exact ⟨ε / 2, abs_of_pos (half_pos hε), Or.inr (by linarith)⟩
  have hw : Function.update z i (z i + s) ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Real.dist_eq, add_sub_cancel_left, hs]
      linarith
    · rw [Function.update_of_ne hj, dist_self]
      exact hε
  have hmem := hA (interior_subset (hball hw))
  have h0 := hmem.1 i
  have h1 := hmem.2 i
  rw [Function.update_self] at h0 h1
  rcases hs' with h | h
  · exact absurd h0 (not_le.2 h)
  · exact absurd h1 (not_le.2 h)

section Map

variable {T : Type*} [TopologicalSpace T] {y : T}

open Classical in
/-- The map `ℝ^k → T` of a loop `ℓ`, a set `A` and a map `g`: `ℓ ∘ squash ∘ g` on `A` and the
base point off `A`. -/
noncomputable def map (ℓ : Ω^ (Fin k) T y) (A : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → Fin k → ℝ)
    (z : Fin k → ℝ) : T :=
  if z ∈ A then ℓ (squash (g z)) else y

/-- At a point `z` of the set `A`, the map of a loop `ℓ`, the set `A` and a map `g` takes the value
`ℓ (squash (g z))`. -/
theorem map_of_mem (ℓ : Ω^ (Fin k) T y) {z : Fin k → ℝ} (hz : z ∈ A) :
    map ℓ A g z = ℓ (squash (g z)) :=
  if_pos hz

/-- At a point outside the set `A`, the map of a loop `ℓ`, the set `A` and a map `g` takes the base
point as its value. -/
theorem map_of_notMem (ℓ : Ω^ (Fin k) T y) {z : Fin k → ℝ} (hz : z ∉ A) : map ℓ A g z = y :=
  if_neg hz

/-- Where `g` has norm at least one, the map takes the base point as its value. -/
theorem map_of_one_le_norm (ℓ : Ω^ (Fin k) T y) (A : Set (Fin k → ℝ)) {z : Fin k → ℝ}
    (hz : 1 ≤ ‖g z‖) : map ℓ A g z = y := by
  by_cases h : z ∈ A
  · rw [map_of_mem ℓ h]
    exact ℓ.2 _ (squash_mem_boundary hz)
  · exact map_of_notMem ℓ h

open Classical in
/-- Continuity of the two-piece formula for parameters: if `G` and `Z` are continuous and `G x`
has norm at least one whenever `Z x` lies on the frontier of `A`, then the map that sends `x` to
`ℓ (squash (G x))` if `Z x` lies in `A`, and to the base point otherwise, is continuous. -/
theorem continuous_map_comp {X : Type*} [TopologicalSpace X] (ℓ : Ω^ (Fin k) T y)
    {G : X → Fin k → ℝ} {Z : X → Fin k → ℝ} (hG : Continuous G) (hZ : Continuous Z)
    (hfar : ∀ x, Z x ∈ frontier A → 1 ≤ ‖G x‖) :
    Continuous fun x => if Z x ∈ A then ℓ (squash (G x)) else y := by
  refine continuous_if (fun x hx => ?_) ?_ continuous_const.continuousOn
  · exact ℓ.2 _ (squash_mem_boundary (hfar x (hZ.frontier_preimage_subset A hx)))
  · exact (ℓ.1.continuous.comp (continuous_squash.comp hG)).continuousOn

/-- For an admissible pair `(A, g)` and a loop `ℓ`, the map `ℝ^k → T` that is `ℓ ∘ squash ∘ g` on
`A` and the base point off `A` is continuous. -/
theorem IsAdmissible.continuous_map (h : IsAdmissible A g) (ℓ : Ω^ (Fin k) T y) :
    Continuous (map ℓ A g) :=
  continuous_map_comp ℓ h.continuous continuous_id fun z hz => h.one_le_norm z hz

/-- The map of an admissible pair sends the boundary of the cube to the base point. -/
theorem IsAdmissible.map_of_mem_boundary (h : IsAdmissible A g) (ℓ : Ω^ (Fin k) T y)
    {x : Fin k → I} (hx : x ∈ Cube.boundary (Fin k)) : map ℓ A g (fun i => x i) = y := by
  by_cases hz : (fun i => (x i : ℝ)) ∈ A
  · obtain ⟨i, hi⟩ := hx
    refine map_of_one_le_norm ℓ A (h.one_le_norm _ (mem_frontier_of_apply_eq h.subset hz (i := i) ?_))
    rcases hi with hi | hi
    · exact Or.inl (by rw [hi]; rfl)
    · exact Or.inr (by rw [hi]; rfl)
  · exact map_of_notMem ℓ hz

/-- The generalized loop of an admissible pair `(A, g)` and a loop `ℓ`: the point `x` of the cube
goes to `ℓ (squash (g x))` if `x` lies in `A`, and to the base point otherwise. -/
noncomputable def loop (ℓ : Ω^ (Fin k) T y) (h : IsAdmissible A g) : Ω^ (Fin k) T y :=
  ⟨⟨fun x => map ℓ A g fun i => x i,
      (h.continuous_map ℓ).comp (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i))⟩,
    fun _ hx => h.map_of_mem_boundary ℓ hx⟩

/-- The generalized loop of an admissible pair `(A, g)` and a loop `ℓ` takes a point `x` of the cube
to the value of `map ℓ A g` at the coordinates of `x`. -/
@[simp]
theorem loop_apply (ℓ : Ω^ (Fin k) T y) (h : IsAdmissible A g) (x : Fin k → I) :
    loop ℓ h x = map ℓ A g fun i => x i :=
  rfl

/-- **Homotopy invariance.** A jointly continuous family of maps `G t`, `0 ≤ t ≤ 1`, with norm at
least one on the frontier of `A`, gives a homotopy between the loops of `(A, G 0)` and
`(A, G 1)`. -/
theorem homotopic_loop (ℓ : Ω^ (Fin k) T y) (h₀ : IsAdmissible A g₀) (h₁ : IsAdmissible A g₁)
    (G : ℝ → (Fin k → ℝ) → Fin k → ℝ) (hG : Continuous fun p : ℝ × (Fin k → ℝ) => G p.1 p.2)
    (hG₀ : G 0 = g₀) (hG₁ : G 1 = g₁)
    (hfar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ frontier A, 1 ≤ ‖G t z‖) :
    GenLoop.Homotopic (loop ℓ h₀) (loop ℓ h₁) := by
  have hc : Continuous fun p : I × (Fin k → I) => (fun i => (p.2 i : ℝ)) :=
    continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  refine ⟨{
    toFun := fun p => map ℓ A (G p.1) fun i => p.2 i
    continuous_toFun := continuous_map_comp ℓ
      (hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk hc)) hc
      fun p hp => hfar p.1 p.1.2 _ hp
    map_zero_left := fun x => by
      change map ℓ A (G (0 : ℝ)) _ = _
      rw [hG₀]
      rfl
    map_one_left := fun x => by
      change map ℓ A (G (1 : ℝ)) _ = _
      rw [hG₁]
      rfl
    prop' := fun t x hx => ?_ }⟩
  have hx' : loop ℓ h₀ x = y := (loop ℓ h₀).2 x hx
  refine Eq.trans ?_ hx'.symm
  change map ℓ A (G t) (fun i => x i) = y
  by_cases hz : (fun i => (x i : ℝ)) ∈ A
  · obtain ⟨i, hi⟩ := hx
    refine map_of_one_le_norm ℓ A (hfar t t.2 _ (mem_frontier_of_apply_eq h₀.subset hz (i := i) ?_))
    rcases hi with hi | hi
    · exact Or.inl (by rw [hi]; rfl)
    · exact Or.inr (by rw [hi]; rfl)
  · exact map_of_notMem ℓ hz

/-- The loops of two admissible pairs on the same set are homotopic when the segment between
the two maps has norm at least one on the frontier of the set. -/
theorem homotopic_loop_lerp (ℓ : Ω^ (Fin k) T y) (h₀ : IsAdmissible A g₀) (h₁ : IsAdmissible A g₁)
    (hfar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ frontier A, 1 ≤ ‖(1 - t) • g₀ z + t • g₁ z‖) :
    GenLoop.Homotopic (loop ℓ h₀) (loop ℓ h₁) := by
  refine homotopic_loop ℓ h₀ h₁ (fun t z => (1 - t) • g₀ z + t • g₁ z) ?_ ?_ ?_ hfar
  · exact ((continuous_const.sub continuous_fst).smul (h₀.continuous.comp continuous_snd)).add
      (continuous_fst.smul (h₁.continuous.comp continuous_snd))
  · funext z
    simp
  · funext z
    simp

/-- An admissible pair stays admissible when the map is multiplied by a factor at least one. -/
theorem IsAdmissible.smul (h : IsAdmissible A g) {c : ℝ} (hc : 1 ≤ c) :
    IsAdmissible A fun z => c • g z where
  isClosed := h.isClosed
  subset := h.subset
  continuous := h.continuous.const_smul c
  one_le_norm z hz := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hc)]
    exact one_le_mul_of_one_le_of_one_le hc (h.one_le_norm z hz)

/-- Multiplying the map by a factor at least one does not change the homotopy class of the
loop. -/
theorem homotopic_loop_smul (ℓ : Ω^ (Fin k) T y) (h : IsAdmissible A g) {c : ℝ} (hc : 1 ≤ c) :
    GenLoop.Homotopic (loop ℓ h) (loop ℓ (h.smul hc)) := by
  refine homotopic_loop_lerp ℓ h (h.smul hc) fun t ht z hz => ?_
  have e : (1 - t) • g z + t • c • g z = (1 + t * (c - 1)) • g z := by
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  have hpos : 1 ≤ 1 + t * (c - 1) := by nlinarith [ht.1, ht.2]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hpos)]
  exact one_le_mul_of_one_le_of_one_le hpos (h.one_le_norm z hz)

/-- **Excision.** An admissible pair `(A, g)` stays admissible when `A` is shrunk to a closed
subset `A'` such that `g` has norm at least one on `A \ A'`. -/
theorem IsAdmissible.mono (h : IsAdmissible A g) (hA' : IsClosed A') (hsub : A' ⊆ A)
    (hfar : ∀ z ∈ A \ A', 1 ≤ ‖g z‖) : IsAdmissible A' g where
  isClosed := hA'
  subset := hsub.trans h.subset
  continuous := h.continuous
  one_le_norm z hz := by
    have hzA' : z ∈ A' := hA'.frontier_subset hz
    have hc : z ∈ closure A'ᶜ := (frontier_subset_closure (s := A'ᶜ)) (by rwa [frontier_compl])
    have hsplit : A'ᶜ ⊆ Aᶜ ∪ A \ A' := fun w hw => by
      by_cases hwA : w ∈ A
      · exact Or.inr ⟨hwA, hw⟩
      · exact Or.inl hwA
    rcases (closure_union (s := Aᶜ) (t := A \ A')) ▸ closure_mono hsplit hc with h1 | h2
    · refine h.one_le_norm z ⟨subset_closure (hsub hzA'), fun hint => ?_⟩
      rw [closure_compl] at h1
      exact h1 hint
    · have hcl : IsClosed {w : Fin k → ℝ | 1 ≤ ‖g w‖} :=
        isClosed_le continuous_const h.continuous.norm
      exact closure_minimal (fun w hw => hfar w hw) hcl h2

/-- Shrinking the set as in `BoxLoop.IsAdmissible.mono` does not change the loop. -/
theorem loop_mono (ℓ : Ω^ (Fin k) T y) (h : IsAdmissible A g) (hA' : IsClosed A') (hsub : A' ⊆ A)
    (hfar : ∀ z ∈ A \ A', 1 ≤ ‖g z‖) : loop ℓ (h.mono hA' hsub hfar) = loop ℓ h := by
  refine GenLoop.ext _ _ fun x => ?_
  rw [loop_apply, loop_apply]
  by_cases hz' : (fun i => (x i : ℝ)) ∈ A'
  · rw [map_of_mem ℓ hz', map_of_mem ℓ (hsub hz')]
  · rw [map_of_notMem ℓ hz']
    by_cases hz : (fun i => (x i : ℝ)) ∈ A
    · exact (map_of_one_le_norm ℓ A (hfar _ ⟨hz, hz'⟩)).symm
    · exact (map_of_notMem ℓ hz).symm

/-- If the map has norm at least one on the whole set, the loop is the constant loop. -/
theorem loop_eq_const (ℓ : Ω^ (Fin k) T y) (h : IsAdmissible A g) (hfar : ∀ z ∈ A, 1 ≤ ‖g z‖) :
    loop ℓ h = GenLoop.const := by
  refine GenLoop.ext _ _ fun x => ?_
  rw [loop_apply, GenLoop.const_apply]
  by_cases hz : (fun i => (x i : ℝ)) ∈ A
  · exact map_of_one_le_norm ℓ A (hfar _ hz)
  · exact map_of_notMem ℓ hz

end Map

end BoxLoop
