/-
Faces of Scharlemann cycles with product neighbourhoods.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.HandleCycle
import Canon.Published2.ScharlemannCycle
import Mathlib.Topology.TietzeExtension

/-!
# Faces of Scharlemann cycles

The official face of a Scharlemann cycle is an embedded disc whose boundary runs several times over
a handle. The proofs take instead a face with a product neighbourhood, which runs on to the core of
the handle, together with a product neighbourhood of the surface. They exclude cycles with one edge.
An official face with more edges gives these data as soon as it has such neighbourhoods. Conversely,
the data of the proofs come from an official face exactly when a closed disc completes their open
face: the proofs do not ask for the boundary of this disc, and let its inside meet the surface.

## Main definitions and results

* `Published2.Links.ScharlemannCycle.IsThick`: the product neighbourhoods of a face and its surface.
* `Published2.Links.ScharlemannCycle.IsCompletion`: a closed disc completes a face of the proofs.
* `Published2.Links.ScharlemannCycle.isThick_and_isFace_iff`: the official faces with product
  neighbourhoods are the faces of the proofs that a closed disc completes.
* `Published2.Links.ScharlemannCycle.exists_straight`: the corners of the proofs may also turn about
  the core, which amounts to another choice of the meridian discs.
* `Published2.Links.ScharlemannCycle.nonempty_scharlemannFace`: an official face gives a Scharlemann
  face in the sense of the proofs.
* `Published2.Links.ScharlemannCycle.length_ne_one`: the proofs exclude cycles with one edge.
-/

open Set Metric Topology Filter Canon Canon.PropertyR

namespace Published2.Links.ScharlemannCycle

open Published2.ScharlemannCycle

/-- The part of a solid torus between two of its meridian discs, as a handle. -/
noncomputable def handle {X : Type*} (σ : Circle × ℂ → X) (lo hi : ℝ)
    (q : closedBall (0 : ℂ) 1 × unitInterval) : X :=
  σ (Circle.exp (lo + q.2 * (hi - lo)), q.1)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A Scharlemann cycle of the proofs has more than one edge. -/
theorem length_ne_one {p : ℕ} (F : ScharlemannFace p Y X) : p ≠ 1 := by
  rintro rfl
  exact F.next_ne 0 (Subsingleton.elim _ _)

/-- The disc `D` and the surface `W (·, 0)` have product neighbourhoods. Here `σ` is an open solid
torus, whose part between the angles `lo` and `hi` is the handle over which the boundary of `D`
runs, and `D` lies outside the solid torus of radius one. The inside of `D` and the rectangles from
its corners to the core of the solid torus make up an open disc, which has the product neighbourhood
`f`. -/
structure IsThick (σ : Circle × ℂ → X) (lo hi : ℝ) (W : Y × ℝ → X) {p : ℕ} (z : Fin p → Circle)
    (D : closedBall (0 : ℂ) 1 → X) (f : ℂ × ℝ → X) : Prop where
  /-- The solid torus. -/
  isOpenEmbedding_tube : IsOpenEmbedding σ
  /-- The handle begins before it ends. -/
  lo_lt_hi : lo < hi
  /-- The handle is not the whole solid torus. -/
  hi_lt : hi < lo + 2 * Real.pi
  /-- The product neighbourhood of the surface. -/
  isOpenEmbedding_wall : IsOpenEmbedding W
  /-- The surface is closed. -/
  isClosed_wall : IsClosed (W '' (univ ×ˢ {0}))
  /-- The disc lies outside the solid torus of radius one. -/
  notMem_tube (w : closedBall (0 : ℂ) 1) : ‖(w : ℂ)‖ < 1 → D w ∉ σ '' (univ ×ˢ ball 0 1)
  /-- The product neighbourhood of the face. -/
  isOpenEmbedding_face : IsOpenEmbedding f
  /-- It belongs to the disc with the rectangles from its corners to the core. -/
  level : f '' (univ ×ˢ {0}) = D '' {w | ‖(w : ℂ)‖ < 1} ∪
    {x | ∃ k, ∃ θ ∈ Ioo lo hi, ∃ r ∈ Ioc (0 : ℝ) 1, σ (Circle.exp θ, r * z k) = x}
  /-- It misses the core. -/
  disjoint_core : Disjoint (range f) (coreCircle σ)
  /-- At the corners its upper side lies in the direction in which one turns about the core. -/
  side (k : Fin p) (θ r : ℝ) : θ ∈ Ioo lo hi → r ∈ Ioo (0 : ℝ) 1 →
    ∀ᶠ v : ℝ × ℂ in 𝓝 (θ, r * z k), ∀ q, f q = σ (Circle.exp v.1, v.2) →
      (0 ≤ q.2 ↔ 0 ≤ (v.2 / z k).arg)

/-- The closed disc `D` completes the face of a cycle of the proofs, whose product neighbourhood is
`f`: it is embedded, it meets the handle in the corners `z` alone, its inside misses the surface,
and its inside and the rectangles from its corners to the core make up the face. -/
structure IsCompletion (σ : Circle × ℂ → X) (lo hi : ℝ) (W : Y × ℝ → X) {p : ℕ}
    (z : Fin p → Circle) (D : closedBall (0 : ℂ) 1 → X) (f : ℂ × ℝ → X) : Prop where
  /-- The disc is embedded. -/
  isEmbedding_disc : IsEmbedding D
  /-- The corners. -/
  corner (k : Fin p) (t : unitInterval) :
    D (rim (Circle.exp (Real.pi * (2 * k + t) / p))) = handle σ lo hi (rim (z k), t)
  /-- The disc meets the handle only in the corners. -/
  exists_corner (w : closedBall (0 : ℂ) 1) : D w ∈ range (handle σ lo hi) →
    ∃ (k : Fin p) (t : unitInterval), rim (Circle.exp (Real.pi * (2 * k + t) / p)) = w
  /-- The inside of the disc misses the surface. -/
  notMem_wall (w : closedBall (0 : ℂ) 1) : ‖(w : ℂ)‖ < 1 → D w ∉ W '' (univ ×ˢ {0})
  /-- The face is the inside of the disc with the rectangles from its corners to the core. -/
  level : f '' (univ ×ˢ {0}) = D '' {w | ‖(w : ℂ)‖ < 1} ∪
    {x | ∃ k, ∃ θ ∈ Ioo lo hi, ∃ r ∈ Ioc (0 : ℝ) 1, σ (Circle.exp θ, r * z k) = x}

/-- The next corner of a cycle begins where the edge after a corner ends. -/
theorem exp_finRotate {p : ℕ} (k : Fin p) (u : ℝ) :
    Circle.exp (Real.pi * (2 * (finRotate p k : Fin p) + u) / p) =
      Circle.exp (Real.pi * (2 * k + 1 + 1 + u) / p) := by
  obtain _ | n := p
  · exact k.elim0
  by_cases hk : k = Fin.last n
  · have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hk, finRotate_last, Fin.val_zero, ← Circle.periodic_exp (_ / _)]
    congr 1
    rw [div_add' _ _ _ hn]
    push_cast
    ring
  · rw [coe_finRotate_of_ne_last hk]
    push_cast
    ring_nf

section

variable {σ : Circle × ℂ → X} {lo hi : ℝ} {W : Y × ℝ → X} {p : ℕ} {z : Fin p → Circle}
  {D : closedBall (0 : ℂ) 1 → X} {f : ℂ × ℝ → X}

omit [TopologicalSpace X] in
/-- The points of the handle at an angle between its ends. -/
theorem exists_handle_eq (h : lo < hi) {θ : ℝ} (hθ : θ ∈ Icc lo hi) :
    ∃ t : unitInterval, (∀ w : closedBall (0 : ℂ) 1, handle σ lo hi (w, t) = σ (Circle.exp θ, w)) ∧
      (t = 0 ↔ θ = lo) ∧ (t = 1 ↔ θ = hi) := by
  have h0 : 0 < hi - lo := sub_pos.2 h
  refine ⟨⟨(θ - lo) / (hi - lo), div_nonneg (sub_nonneg.2 hθ.1) h0.le,
    (div_le_one h0).2 (by linarith [hθ.2])⟩, fun w => ?_, ?_, ?_⟩
  · rw [handle]
    simp only
    rw [div_mul_cancel₀ _ h0.ne', add_sub_cancel]
  · rw [← Subtype.coe_inj]
    simp [div_eq_zero_iff, h0.ne', sub_eq_zero]
  · rw [← Subtype.coe_inj, Icc.coe_one]
    exact (div_eq_one_iff_eq h0.ne').trans sub_left_inj

/-- Different corners are at different places of the handle. -/
theorem injective_corners {S : Set X} {H : closedBall (0 : ℂ) 1 × unitInterval → X}
    (hD : IsFace S H z D) : Function.Injective z := fun k l hkl => by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD.pos.ne'
  have h := (hD.corner k 0).trans ((congrArg (fun c => H (rim c, 0)) hkl).trans
    (hD.corner l 0).symm)
  have h' : Circle.exp (Real.pi * (2 * k + (0 : unitInterval)) / p) =
      Circle.exp (Real.pi * (2 * l + (0 : unitInterval)) / p) :=
    Subtype.ext (congrArg (fun w : closedBall (0 : ℂ) 1 => (w : ℂ))
      (hD.isEmbedding_disc.injective h))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
  rw [Icc.coe_zero, add_zero, add_zero, div_add' _ _ _ hp, div_left_inj' hp] at hm
  have hm' : (k : ℝ) = l + m * p := by
    have hpi := Real.pi_ne_zero
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) ?_
    linarith
  have hm'' : (k : ℤ) = l + m * p := by exact_mod_cast hm'
  have hk := k.2
  have hl := l.2
  have h1 : m < 1 := by
    by_contra hc
    nlinarith [(by omega : 1 ≤ m), (by omega : (k : ℤ) < p)]
  have h2 : -1 < m := by
    by_contra hc
    nlinarith [(by omega : m ≤ -1), (by omega : (l : ℤ) < p)]
  obtain rfl : m = 0 := by omega
  exact Fin.ext (by simpa using hm'')

/-- An edge with its ends lies in the surface. -/
theorem edge_mem {S : Set X} {H : closedBall (0 : ℂ) 1 × unitInterval → X}
    (hD : IsFace S H z D) (k : Fin p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    D (rim (Circle.exp (Real.pi * (2 * k + 1 + t) / p))) ∈ S := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [add_zero]
    have := hD.corner k 1
    rw [Icc.coe_one] at this
    rw [this]
    exact (hD.handle_mem_iff _ _).2 (Or.inr rfl)
  rcases ht.2.eq_or_lt with rfl | h1
  · have := hD.corner (finRotate p k) 0
    rw [Icc.coe_zero, exp_finRotate, add_zero] at this
    rw [this]
    exact (hD.handle_mem_iff _ _).2 (Or.inl rfl)
  · exact (hD.edge k t ⟨h0, h1⟩).1

/-- The boundary of the disc consists of the corners and the edges. -/
theorem exists_corner_or_edge (hp : 0 < p) (c : Circle) :
    (∃ (k : Fin p) (t : unitInterval), Circle.exp (Real.pi * (2 * k + t) / p) = c) ∨
      ∃ (k : Fin p), ∃ t ∈ Ioo (0 : ℝ) 1, Circle.exp (Real.pi * (2 * k + 1 + t) / p) = c := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  obtain ⟨φ, ⟨h0, h1⟩, rfl⟩ : ∃ φ ∈ Ico (0 : ℝ) (0 + 2 * Real.pi), Circle.exp φ = c :=
    ⟨toIcoMod Real.two_pi_pos 0 (c : ℂ).arg, toIcoMod_mem_Ico _ _ _, by
      rw [toIcoMod, zsmul_eq_mul, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one,
        Circle.exp_arg]⟩
  set x := φ * p / Real.pi
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < (2 * p : ℕ) := by
    rw [div_lt_iff₀ Real.pi_pos]
    push_cast
    nlinarith
  have key : ∀ y, y = x → Circle.exp (Real.pi * y / p) = Circle.exp φ := by
    rintro _ rfl
    congr 1
    simp only [x]
    field_simp
  have hn := (Nat.floor_lt hx0).2 hx1
  have hf0 := Nat.floor_le hx0
  have hf1 := Nat.lt_floor_add_one x
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' ⌊x⌋₊
  · rw [hk] at hn hf0 hf1
    push_cast at hf0 hf1
    exact Or.inl ⟨⟨k, by omega⟩, ⟨x - 2 * k, by linarith, by linarith⟩, key _ (by ring)⟩
  · rw [hk] at hn hf0 hf1
    push_cast at hf0 hf1
    rcases hf0.eq_or_lt with h | h
    · exact Or.inl ⟨⟨k, by omega⟩, 1, key _ (by rw [Icc.coe_one, h])⟩
    · exact Or.inr ⟨⟨k, by omega⟩, x - (2 * k + 1), ⟨by linarith, by linarith⟩, key _ (by ring)⟩

/-- The inside of an edge is off the corners. -/
theorem edge_ne_corner {k l : Fin p} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (s : unitInterval) :
    Circle.exp (Real.pi * (2 * k + 1 + t) / p) ≠ Circle.exp (Real.pi * (2 * l + s) / p) := by
  intro h
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rw [div_add' _ _ _ hp, div_left_inj' hp] at hm
  have hm' : 1 + t - s = 2 * ((l - k + m * p : ℤ) : ℝ) := by
    push_cast
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    linarith
  have h0 : (0 : ℝ) < (l - k + m * p : ℤ) := by linarith [s.2.2, ht.1]
  have h1 : ((l - k + m * p : ℤ) : ℝ) < 1 := by linarith [s.2.1, ht.2]
  have h0' : (0 : ℤ) < l - k + m * p := by exact_mod_cast h0
  have h1' : (l - k + m * p : ℤ) < 1 := by exact_mod_cast h1
  omega

variable (h : IsThick σ lo hi W z D f) (hD : IsFace (W '' (univ ×ˢ {0})) (handle σ lo hi) z D)
include h hD

/-- The solid torus meets the wall in the end discs of the handle. -/
private theorem tube_mem_wall_iff {θ : ℝ} (hθ : θ ∈ Icc lo hi) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    σ (Circle.exp θ, w) ∈ W '' (univ ×ˢ {0}) ↔ θ = lo ∨ θ = hi := by
  obtain ⟨t, ht, h0, h1⟩ := exists_handle_eq (σ := σ) h.lo_lt_hi hθ
  rw [← h0, ← h1, ← hD.handle_mem_iff ⟨w, mem_closedBall_zero_iff.2 hw⟩, ht]

omit hD in
/-- The thick face meets the inside of the handle in the rays through the corners. -/
private theorem tube_mem_level_iff {u : Circle} {g : ℂ} (hg : ‖g‖ < 1) :
    σ (u, g) ∈ f '' (univ ×ˢ {0}) ↔
      ∃ θ ∈ Ioo lo hi, Circle.exp θ = u ∧ ∃ k, ∃ r ∈ Ioc (0 : ℝ) 1, (r : ℂ) * z k = g := by
  rw [h.level]
  constructor
  · rintro (⟨w, hw, hwg⟩ | ⟨k, θ, hθ, r, hr, e⟩)
    · exact (h.notMem_tube w hw ⟨(u, g), ⟨mem_univ _, mem_ball_zero_iff.2 hg⟩, hwg.symm⟩).elim
    · have := h.isOpenEmbedding_tube.injective e
      exact ⟨θ, hθ, congrArg Prod.fst this, k, r, hr, congrArg Prod.snd this⟩
  · rintro ⟨θ, hθ, rfl, k, r, hr, rfl⟩
    exact Or.inr ⟨k, θ, hθ, r, hr, rfl⟩

/-- The closure of the thick face adds the core and points of the wall. -/
private theorem closure_level [T2Space X] :
    closure (f '' (univ ×ˢ {0})) ⊆
      f '' (univ ×ˢ {0}) ∪ coreCircle σ ∪ W '' (univ ×ˢ {0}) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let R : Fin p → Set X := fun k =>
    (fun q : ℝ × ℝ => σ (Circle.exp q.1, (q.2 : ℂ) * z k)) '' (Icc lo hi ×ˢ Icc 0 1)
  have hR : ∀ k, IsCompact (R k) := fun k => (isCompact_Icc.prod isCompact_Icc).image
    (h.isOpenEmbedding_tube.continuous.comp (by fun_prop))
  have hK : IsClosed (range D ∪ ⋃ k, R k) :=
    (isCompact_range hD.isEmbedding_disc.continuous).isClosed.union (isCompact_iUnion hR).isClosed
  have hrect : ∀ (k : Fin p), ∀ θ ∈ Icc lo hi, ∀ r ∈ Icc (0 : ℝ) 1,
      σ (Circle.exp θ, (r : ℂ) * z k) ∈
        f '' (univ ×ˢ {0}) ∪ coreCircle σ ∪ W '' (univ ×ˢ {0}) := fun k θ hθ r hr => by
    rcases hr.1.eq_or_lt with rfl | h0
    · exact Or.inl (Or.inr ⟨Circle.exp θ, by simp⟩)
    by_cases hθ' : θ = lo ∨ θ = hi
    · refine Or.inr ((tube_mem_wall_iff h hD hθ ?_).2 hθ')
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact hr.2
    · push Not at hθ'
      exact Or.inl (Or.inl (h.level.ge (Or.inr ⟨k, θ, ⟨lt_of_le_of_ne' hθ.1 hθ'.1,
        lt_of_le_of_ne hθ.2 hθ'.2⟩, r, ⟨h0, hr.2⟩, rfl⟩)))
  refine (closure_minimal (fun x hx => ?_) hK).trans ?_
  · rw [h.level] at hx
    rcases hx with ⟨w, -, rfl⟩ | ⟨k, θ, hθ, r, hr, rfl⟩
    · exact Or.inl ⟨w, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨k, (θ, r), ⟨Ioo_subset_Icc_self hθ, Ioc_subset_Icc_self hr⟩, rfl⟩)
  · rintro x (⟨w, rfl⟩ | hx)
    · rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with hw | hw
      · exact Or.inl (Or.inl (h.level.ge (Or.inl ⟨w, hw, rfl⟩)))
      obtain ⟨c, rfl⟩ : ∃ c, rim c = w := ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩
      rcases exists_corner_or_edge hD.pos c with ⟨k, t, rfl⟩ | ⟨k, t, ht, rfl⟩
      · rw [hD.corner, handle]
        have h0 := sub_pos.2 h.lo_lt_hi
        have := hrect k (lo + t * (hi - lo)) ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩ 1
          (by simp)
        rwa [Complex.ofReal_one, one_mul] at this
      · exact Or.inr (hD.edge k t ht).1
    · obtain ⟨k, ⟨θ, r⟩, ⟨hθ, hr⟩, rfl⟩ := mem_iUnion.1 hx
      exact hrect k θ hθ r hr

omit [TopologicalSpace X] [TopologicalSpace Y] h hD in
/-- A point of the neighbourhood of the wall that is off the wall. -/
private theorem mem_image_compl {x : X} (hx : x ∈ range W) (hn : x ∉ W '' (univ ×ˢ {0})) :
    x ∈ W '' (univ ×ˢ {0}ᶜ) := by
  obtain ⟨q, rfl⟩ := hx
  exact ⟨q, ⟨mem_univ _, fun ht => hn ⟨q, ⟨mem_univ _, ht⟩, rfl⟩⟩, rfl⟩

/-- The points of the rays through the corners. -/
private theorem ray_mem (k : Fin p) {θ r : ℝ} (hθ : θ ∈ Ioo lo hi) (hr : r ∈ Ioc (0 : ℝ) 1)
    (hW : σ (Circle.exp θ, (r : ℂ) * z k) ∈ range W) :
    σ (Circle.exp θ, (r : ℂ) * z k) ∈ f '' (univ ×ˢ {0}) ∩ W '' (univ ×ˢ {0}ᶜ) := by
  refine ⟨h.level.ge (Or.inr ⟨k, θ, hθ, r, hr, rfl⟩), mem_image_compl hW fun hn => ?_⟩
  rcases (tube_mem_wall_iff h hD (Ioo_subset_Icc_self hθ) (by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2)).1 hn with e | e
  exacts [hθ.1.ne' e, hθ.2.ne e]

/-- A corner near the wall is joined to the inside of the handle. -/
private theorem exists_joinedIn_ray (k : Fin p) {θ : ℝ} (hθ : θ ∈ Ioo lo hi)
    (hW : σ (Circle.exp θ, z k) ∈ range W) :
    ∃ r ∈ Ioo (0 : ℝ) 1, JoinedIn (f '' (univ ×ˢ {0}) ∩ W '' (univ ×ˢ {0}ᶜ))
      (σ (Circle.exp θ, (r : ℂ) * z k)) (σ (Circle.exp θ, z k)) := by
  let g : ℝ → X := fun r => σ (Circle.exp θ, (r : ℂ) * z k)
  have hg : Continuous g := h.isOpenEmbedding_tube.continuous.comp (by fun_prop)
  have hg1 : g 1 = σ (Circle.exp θ, z k) := by simp [g]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (h.isOpenEmbedding_wall.isOpen_range.preimage hg) 1
    (show g 1 ∈ range W from hg1 ▸ hW)
  refine ⟨max (1 - δ / 2) (1 / 2), ⟨by positivity, max_lt (by linarith) (by norm_num)⟩, ?_⟩
  set r := max (1 - δ / 2) (1 / 2)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := max_lt (by linarith) (by norm_num)
  refine JoinedIn.ofLine (f := fun s => g (r + s * (1 - r))) (hg.comp (by fun_prop)).continuousOn
    (by simp [g]) (by simp [hg1]) ?_
  rintro _ ⟨s, hs, rfl⟩
  have h1 : r ≤ r + s * (1 - r) := le_add_of_nonneg_right (mul_nonneg hs.1 (by linarith))
  have h2 : r + s * (1 - r) ≤ 1 := by nlinarith [hs.2]
  refine ray_mem h hD k hθ ⟨hr0.trans_le h1, h2⟩ (hball ?_)
  rw [mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_left (1 - δ / 2) (1 / 2 : ℝ)], by linarith⟩

/-- Beside the wall the thick face runs from each corner to the next one. -/
private theorem exists_joinedIn (k : Fin p) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ ∈ Ioo (hi - ε) hi, ∃ θ' ∈ Ioo lo (lo + ε), ∃ r ∈ Ioo (0 : ℝ) 1, ∃ r' ∈ Ioo (0 : ℝ) 1,
      JoinedIn (f '' (univ ×ˢ {0}) ∩ W '' (univ ×ˢ {0}ᶜ)) (σ (Circle.exp θ, r * z k))
        (σ (Circle.exp θ', r' * z (finRotate p k))) := by
  have hlh := sub_pos.2 h.lo_lt_hi
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hD.pos
  -- polar coordinates on the disc
  let pt : ℝ × ℝ → closedBall (0 : ℂ) 1 := fun q =>
    ⟨((projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ) : ℂ) * Circle.exp q.2, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (projIcc _ _ _ _).2.1]
      exact (projIcc _ _ _ _).2.2⟩
  have hpt : Continuous pt := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst))).mul
        (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd))
  have hG : Continuous fun q => D (pt q) := hD.isEmbedding_disc.continuous.comp hpt
  have hG1 : ∀ s, pt (1, s) = rim (Circle.exp s) := fun s => Subtype.ext (by simp [pt, rim])
  set a := Real.pi * (2 * k + 1) / p
  set b := Real.pi * (2 * k + 1 + 1) / p
  have hpi := Real.pi_pos
  have hGS : ∀ s ∈ Icc a b, D (pt (1, s)) ∈ W '' (univ ×ˢ {0}) := fun s hs => by
    have h1 := (div_le_iff₀ hp).1 hs.1
    have h2 := (le_div_iff₀ hp).1 hs.2
    have ht : s * p / Real.pi - (2 * k + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by rw [sub_nonneg, le_div_iff₀ hpi]; linarith,
        by rw [sub_le_iff_le_add, div_le_iff₀ hpi]; linarith⟩
    have := edge_mem hD k ht
    rwa [add_sub_cancel, mul_div_cancel₀ _ hpi.ne', mul_div_cancel_right₀ _ hp.ne', ← hG1] at this
  obtain ⟨u, v, hu, hv, h1u, hIv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : ℝ))) (isCompact_Icc (a := a) (b := b))
    (h.isOpenEmbedding_wall.isOpen_range.preimage hG) (by
      rintro ⟨r, s⟩ ⟨rfl : r = 1, hs⟩
      exact image_subset_range _ _ (hGS s hs))
  obtain ⟨ρ, hρ, hρu⟩ : ∃ ρ ∈ Ioo (0 : ℝ) 1, Icc ρ 1 ⊆ u := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu 1 (h1u rfl)
    refine ⟨max (1 - δ / 2) (1 / 2), ⟨by positivity, max_lt (by linarith) (by norm_num)⟩,
      fun r hr => hball ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1, le_max_left (1 - δ / 2) (1 / 2 : ℝ)], by linarith [hr.2]⟩
  have hab : a ≤ b := by
    simp only [a, b]
    gcongr
    linarith
  obtain ⟨e, he, heε, hev⟩ : ∃ e ∈ Ioo (0 : ℝ) 1, e * (hi - lo) < ε ∧
      Icc (a - Real.pi * e / p) (b + Real.pi * e / p) ⊆ v := by
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.isOpen_iff.1 hv a (hIv (left_mem_Icc.2 hab))
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.isOpen_iff.1 hv b (hIv (right_mem_Icc.2 hab))
    have hlim : Tendsto (fun e : ℝ => (e * (hi - lo), Real.pi * e / p)) (𝓝[>] 0) (𝓝 (0, 0)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨e, ⟨he1, he2⟩, he⟩ := ((hlim.eventually ((gt_mem_nhds hε).prod_nhds
      (gt_mem_nhds (lt_min hδ₁ hδ₂)))).and (Ioo_mem_nhdsGT one_pos)).exists
    refine ⟨e, he, he1, fun s hs => ?_⟩
    rcases lt_or_ge s a with hsa | hsa
    · refine h₁ ?_
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, (lt_min_iff.1 he2).1], by linarith⟩
    rcases le_or_gt s b with hsb | hsb
    · exact hIv ⟨hsa, hsb⟩
    · refine h₂ ?_
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [hs.2, (lt_min_iff.1 he2).2]⟩
  set α := a - Real.pi * e / p
  set β := b + Real.pi * e / p
  have hαβ : α ≤ β := by
    have : 0 ≤ Real.pi * e / p := by have := he.1; positivity
    linarith
  have hehl : 0 < e * (hi - lo) := mul_pos he.1 hlh
  have hehl' : e * (hi - lo) < hi - lo := mul_lt_of_lt_one_left hlh he.2
  have hα : D (pt (1, α)) = σ (Circle.exp (hi - e * (hi - lo)), z k) := by
    have := hD.corner k ⟨1 - e, by linarith [he.2], by linarith [he.1]⟩
    rw [hG1, show α = Real.pi * (2 * k + (1 - e)) / p by simp only [α, a]; ring]
    refine this.trans ?_
    rw [handle]
    simp only
    rw [show lo + (1 - e) * (hi - lo) = hi - e * (hi - lo) by ring]
    rfl
  have hβ : D (pt (1, β)) = σ (Circle.exp (lo + e * (hi - lo)), z (finRotate p k)) := by
    have := hD.corner (finRotate p k) ⟨e, he.1.le, he.2.le⟩
    rw [exp_finRotate] at this
    rw [hG1, show β = Real.pi * (2 * k + 1 + 1 + e) / p by simp only [β, b]; ring]
    exact this
  have hrange : ∀ r ∈ Icc ρ 1, ∀ s ∈ Icc α β, D (pt (r, s)) ∈ range W := fun r hr s hs =>
    huv (mk_mem_prod (hρu hr) (hev hs))
  have hin : ∀ r ∈ Ico ρ 1, ∀ s ∈ Icc α β,
      D (pt (r, s)) ∈ f '' (univ ×ˢ {0}) ∩ W '' (univ ×ˢ {0}ᶜ) := fun r hr s hs => by
    have hn : ‖(pt (r, s) : ℂ)‖ < 1 := by
      simp only [pt]
      rw [projIcc_of_mem zero_le_one ⟨hρ.1.le.trans hr.1, hr.2.le⟩, norm_mul, Circle.norm_coe,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (hρ.1.le.trans hr.1)]
      exact hr.2
    exact ⟨h.level.ge (Or.inl ⟨_, hn, rfl⟩), mem_image_compl
      (hrange r (Ico_subset_Icc_self hr) s hs) fun hS => hD.notMem_of_norm_lt _ hn (Or.inl hS)⟩
  obtain ⟨r, hr, hjr⟩ := exists_joinedIn_ray h hD k (θ := hi - e * (hi - lo))
    ⟨by linarith, by linarith⟩ (hα ▸ hrange 1 (right_mem_Icc.2 hρ.2.le) α (left_mem_Icc.2 hαβ))
  obtain ⟨r', hr', hjr'⟩ := exists_joinedIn_ray h hD (finRotate p k) (θ := lo + e * (hi - lo))
    ⟨by linarith, by linarith⟩ (hβ ▸ hrange 1 (right_mem_Icc.2 hρ.2.le) β (right_mem_Icc.2 hαβ))
  refine ⟨_, ⟨by linarith, by linarith⟩, _, ⟨by linarith, by linarith⟩, r, hr, r', hr',
    hjr.trans (JoinedIn.trans ?_ hjr'.symm)⟩
  rw [← hα] at hjr ⊢
  rw [← hβ] at hjr' ⊢
  refine JoinedIn.trans (y := D (pt (ρ, β))) ?_ ?_
  · refine JoinedIn.ofLine (f := fun s => D (pt (1 - s * (1 - ρ), α + s * (β - α))))
      (hG.comp (by fun_prop)).continuousOn (by simp) (by simp) ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa using hjr.target_mem
    · exact hin _ ⟨by nlinarith [hs.2, hρ.2], by nlinarith [hρ.2]⟩ _
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  · refine JoinedIn.ofLine (f := fun s => D (pt (ρ + s * (1 - ρ), β)))
      (hG.comp (by fun_prop)).continuousOn (by simp) (by simp) ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.eq_or_lt with rfl | h1
    · simpa using hjr'.target_mem
    · exact hin _ ⟨by nlinarith [hs.1, hρ.2], by nlinarith [hρ.2]⟩ _ (right_mem_Icc.2 hαβ)

end

open Classical in
/-- **Official faces are faces of the proofs.** Let `D` be the official face of a Scharlemann cycle
with `p > 1` edges for a surface and the part of a solid torus between two of its meridian discs,
and let `f` and `W` be product neighbourhoods of the face and of the surface. The proofs make their
Scharlemann faces from cycles along a solid torus, and `f` and `W` are the face and the surface of
such a cycle, along the same part of the same solid torus and with the same corners `z` in the same
order. -/
theorem exists_handleCycle [T2Space X] {σ : Circle × ℂ → X} {lo hi : ℝ} {W : Y × ℝ → X}
    {p : ℕ} (hp : 1 < p) {z : Fin p → Circle} {D : closedBall (0 : ℂ) 1 → X} {f : ℂ × ℝ → X}
    (h : IsThick σ lo hi W z D f) (hD : IsFace (W '' (univ ×ˢ {0})) (handle σ lo hi) z D) :
    ∃ H : HandleCycle σ 0 lo hi (Finset.univ.image z) Y, H.wall = W ∧ H.face = f ∧
      ∀ k, H.next (z k) = z (finRotate p k) := by
  have hz := injective_corners hD
  have hcard : (Finset.univ.image z).card = p := by
    rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]
  have hchart : ∀ v : ℝ × ℂ, twistedChart σ 0 v = σ (Circle.exp v.1, v.2) := fun v => by
    simp [twistedChart]
  have hmem : ∀ k, z k ∈ Finset.univ.image z := fun k =>
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have harg : ∀ (k : Fin p) (r : ℝ), 0 < r → Circle.exp ((r : ℂ) * z k).arg = z k :=
    fun k r hr => by rw [Complex.arg_real_mul _ hr, Circle.exp_arg]
  have hnorm : ∀ (k : Fin p) (r : ℝ), 0 < r → ‖(r : ℂ) * z k‖ = r := fun k r hr => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hlevel : ∀ x, f (x, 0) ∈ f '' (univ ×ˢ {0}) := fun x =>
    mem_image_of_mem f ⟨mem_univ x, rfl⟩
  exact ⟨{
      isOpenEmbedding_tube := h.isOpenEmbedding_tube
      lo_lt_hi := h.lo_lt_hi
      hi_lt := h.hi_lt
      one_lt_card := hcard.symm ▸ hp
      wall := W
      isOpenEmbedding_wall := h.isOpenEmbedding_wall
      isClosed_wall := h.isClosed_wall
      lo_mem := fun w hw =>
        (tube_mem_wall_iff h hD (left_mem_Icc.2 h.lo_lt_hi.le) hw).2 (Or.inl rfl)
      hi_mem := fun w hw =>
        (tube_mem_wall_iff h hD (right_mem_Icc.2 h.lo_lt_hi.le) hw).2 (Or.inr rfl)
      gap := fun θ hθ w hw hm => by
        rcases (tube_mem_wall_iff h hD (Ioo_subset_Icc_self hθ) hw).1 hm with e | e
        exacts [hθ.1.ne' e, hθ.2.ne e]
      face := f
      isOpenEmbedding_face := h.isOpenEmbedding_face
      disjoint_core := h.disjoint_core
      face_gap := fun x u w hw e => by
        obtain ⟨θ, hθ, hu, -⟩ := (tube_mem_level_iff h hw).1 (e ▸ hlevel x)
        exact ⟨θ, hθ, hu⟩
      face_ray := fun x θ g hθ hg e => by
        rw [hchart] at e
        obtain ⟨-, -, -, k, r, hr, rfl⟩ := (tube_mem_level_iff h hg).1 (e ▸ hlevel x)
        rw [harg k r hr.1]
        exact hmem k
      ray_face := by
        rintro c hc θ hθ r hr
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
        rw [hchart]
        exact (tube_mem_level_iff h ((hnorm k r hr.1).trans_lt hr.2)).2
          ⟨θ, hθ, rfl, k, r, ⟨hr.1, hr.2.le⟩, rfl⟩
      face_side := fun x θ g hθ hg e => by
        rw [hchart] at e
        obtain ⟨-, -, -, k, r, hr, rfl⟩ := (tube_mem_level_iff h hg).1 (e ▸ hlevel x)
        filter_upwards [h.side k θ r hθ ⟨hr.1, hnorm k r hr.1 ▸ hg⟩] with v hv q hq
        rw [hchart] at hq
        rw [hv q hq, mul_comm, ← div_div, div_eq_inv_mul _ (r : ℂ), ← Complex.ofReal_inv,
          Complex.arg_real_mul _ (inv_pos.2 hr.1)]
      closure_face := closure_level h hD
      next := Function.extend z (z ∘ finRotate p) id
      next_mem := by
        intro c hc
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
        rw [hz.extend_apply]
        exact hmem _
      next_ne := by
        intro c hc
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
        rw [hz.extend_apply]
        exact hz.ne (Equiv.Perm.mem_support.1
          ((support_finRotate_of_le hp).ge (Finset.mem_univ k)))
      edge := by
        intro c hc ε hε
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
        simp only [hz.extend_apply, hchart, Function.comp_apply]
        exact exists_joinedIn h hD k hε }, rfl, rfl, hz.extend_apply _ _⟩

section

variable {σ : Circle × ℂ → X} {lo hi : ℝ} {W : Y × ℝ → X} {p : ℕ} {z : Fin p → Circle}
  {D : closedBall (0 : ℂ) 1 → X} {f : ℂ × ℝ → X}

open Classical in
/-- **Faces of the proofs that are official.** Let `f` and `W` be neighbourhoods of a face and of a
surface. The disc `D` is the official face of a Scharlemann cycle with more than one edge, and has
these product neighbourhoods, if and only if they are the face and the surface of a cycle of the
proofs, with the same corners in the same order, and `D` completes this face to a closed disc. -/
theorem isThick_and_isFace_iff [T2Space X] :
    1 < p ∧ IsThick σ lo hi W z D f ∧ IsFace (W '' (univ ×ˢ {0})) (handle σ lo hi) z D ↔
      (∃ H : HandleCycle σ 0 lo hi (Finset.univ.image z) Y, H.wall = W ∧ H.face = f ∧
        ∀ k, H.next (z k) = z (finRotate p k)) ∧ IsCompletion σ lo hi W z D f := by
  constructor
  · rintro ⟨hp, h, hD⟩
    refine ⟨exists_handleCycle hp h hD, hD.isEmbedding_disc, hD.corner, fun w hw => ?_,
      fun w hw hm => hD.notMem_of_norm_lt w hw (Or.inl hm), h.level⟩
    rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with hw1 | hw1
    · exact (hD.notMem_of_norm_lt w hw1 (Or.inr hw)).elim
    obtain ⟨c, rfl⟩ : ∃ c, rim c = w := ⟨⟨w, mem_sphere_zero_iff_norm.2 hw1⟩, rfl⟩
    rcases exists_corner_or_edge hD.pos c with ⟨k, t, rfl⟩ | ⟨k, t, ht, rfl⟩
    · exact ⟨k, t, rfl⟩
    · exact ((hD.edge k t ht).2 hw).elim
  · rintro ⟨⟨H, rfl, rfl, -⟩, hC⟩
    have hp : 1 < p := H.one_lt_card.trans_le (Finset.card_image_le.trans (by simp))
    have hchart (v : ℝ × ℂ) : twistedChart σ 0 v = σ (Circle.exp v.1, v.2) := by
      simp [twistedChart]
    have hnorm (w : closedBall (0 : ℂ) 1) (hw : ‖(w : ℂ)‖ < 1) : D w ∉ range (handle σ lo hi) := by
      intro hm
      obtain ⟨k, t, rfl⟩ := hC.exists_corner w hm
      exact hw.ne (Circle.norm_coe _)
    have htube (w : closedBall (0 : ℂ) 1) (hw : ‖(w : ℂ)‖ < 1) :
        D w ∉ σ '' (univ ×ˢ ball 0 1) := by
      rintro ⟨⟨u, g⟩, ⟨-, hg⟩, e⟩
      obtain ⟨⟨x, s⟩, ⟨-, rfl : s = 0⟩, hx⟩ := hC.level.ge (Or.inl ⟨w, hw, rfl⟩)
      obtain ⟨θ, hθ, rfl⟩ := H.face_gap x u g (mem_ball_zero_iff.1 hg) (hx.trans e.symm)
      obtain ⟨t, ht, -⟩ := exists_handle_eq (σ := σ) H.lo_lt_hi (Ioo_subset_Icc_self hθ)
      exact hnorm w hw ⟨(⟨g, ball_subset_closedBall hg⟩, t), (ht _).trans e⟩
    refine ⟨hp, ⟨H.isOpenEmbedding_tube, H.lo_lt_hi, H.hi_lt, H.isOpenEmbedding_wall,
      H.isClosed_wall, htube, H.isOpenEmbedding_face, hC.level, H.disjoint_core, ?_⟩, ?_⟩
    · intro k θ r hθ hr
      have hg : ‖((r : ℂ) * z k : ℂ)‖ < 1 := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact hr.2
      obtain ⟨⟨x, s⟩, ⟨-, rfl : s = 0⟩, hx⟩ :=
        hC.level.ge (Or.inr ⟨k, θ, hθ, r, ⟨hr.1, hr.2.le⟩, rfl⟩)
      filter_upwards [H.face_side x θ _ hθ hg (hx.trans (hchart (θ, _)).symm)] with v hv q hq
      rw [hv q (hq.trans (hchart v).symm), mul_comm, ← div_div, div_eq_inv_mul _ (r : ℂ),
        ← Complex.ofReal_inv, Complex.arg_real_mul _ (inv_pos.2 hr.1)]
    refine ⟨zero_lt_one.trans hp, ?_, fun w t => ?_, hC.isEmbedding_disc, fun w hw hm =>
      hm.elim (hC.notMem_wall w hw) (hnorm w hw), hC.corner, fun k t ht => ?_⟩
    · have hc : IsEmbedding fun q : closedBall (0 : ℂ) 1 × unitInterval =>
          ((Circle.exp (lo + q.2 * (hi - lo)), q.1) : Circle × ℂ) := by
        have : CompactSpace (closedBall (0 : ℂ) 1) :=
          isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
        refine (Continuous.isClosedEmbedding (by fun_prop) fun q q' e => ?_).isEmbedding
        have h0 := sub_pos.2 H.lo_lt_hi
        have hmem (t : unitInterval) : lo + t * (hi - lo) ∈ Icc lo hi :=
          ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
        have := Circle.exp_injOn_Icc (by linarith [H.hi_lt]) (hmem _) (hmem _)
          (congrArg Prod.fst e)
        exact Prod.ext (Subtype.ext (congrArg Prod.snd e))
          (Subtype.ext (mul_right_cancel₀ h0.ne' (add_left_cancel this)))
      exact H.isOpenEmbedding_tube.isEmbedding.comp hc
    · have hw := mem_closedBall_zero_iff.1 w.2
      constructor
      · intro hm
        by_contra! ht
        have h0 := sub_pos.2 H.lo_lt_hi
        have ht0 := unitInterval.pos_iff_ne_zero.2 ht.1
        have ht1 := unitInterval.lt_one_iff_ne_one.2 ht.2
        exact H.gap _ ⟨lt_add_of_pos_right _ (mul_pos ht0 h0), by
          nlinarith [show (t : ℝ) < 1 from ht1]⟩ w hw hm
      · rintro (rfl | rfl)
        · simpa [handle] using H.lo_mem w hw
        · simpa [handle] using H.hi_mem w hw
    · have hb : D (rim (Circle.exp (Real.pi * (2 * k + 1 + t) / p))) ∉ range (handle σ lo hi) := by
        intro hm
        obtain ⟨l, s, e⟩ := hC.exists_corner _ hm
        exact edge_ne_corner ht s (Subtype.ext (congrArg Subtype.val e).symm)
      refine ⟨?_, hb⟩
      set c := rim (Circle.exp (Real.pi * (2 * k + 1 + t) / p)) with hcdef
      have hdense : Dense {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} := by
        refine Subtype.dense_iff.2 ((closure_ball (0 : ℂ) one_ne_zero).ge.trans ?_)
        exact closure_mono fun x hx =>
          ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx, rfl⟩
      have hcl : D c ∈ closure (D '' {w | ‖(w : ℂ)‖ < 1}) :=
        image_closure_subset_closure_image hC.isEmbedding_disc.continuous ⟨c, hdense c, rfl⟩
      rcases H.closure_face (closure_mono (subset_union_left.trans hC.level.ge) hcl)
        with (hm | ⟨u, hu⟩) | hm
      · rw [hC.level] at hm
        rcases hm with ⟨w, hw, e⟩ | ⟨l, θ, hθ, r, hr, e⟩
        · rw [hC.isEmbedding_disc.injective e] at hw
          exact (hw.ne (Circle.norm_coe _)).elim
        · obtain ⟨s, hs, -⟩ := exists_handle_eq (σ := σ) H.lo_lt_hi (Ioo_subset_Icc_self hθ)
          refine (hb ⟨(⟨r * z l, ?_⟩, s), (hs _).trans e⟩).elim
          rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le]
          exact hr.2
      · have hO := H.isOpenEmbedding_tube.isOpenMap _
          (isOpen_univ.prod (isOpen_ball (x := (0 : ℂ)) (ε := 1)))
        obtain ⟨_, hx, w, hw, rfl⟩ := mem_closure_iff.1 hcl _ hO
          (hu ▸ mem_image_of_mem σ ⟨mem_univ _, mem_ball_self one_pos⟩)
        exact (htube w hw hx).elim
      · exact hm

/-- A cycle of the proofs for a solid torus is one for the same solid torus with other meridian
discs, if the two charts agree over the handle. -/
private theorem exists_transfer {τ : Circle × ℂ → X} {k l : ℝ} {corners : Finset Circle}
    (hτ : IsOpenEmbedding τ)
    (hturn : ∀ u w, ∃ w' : ℂ, ‖w'‖ = ‖w‖ ∧ τ (u, w) = σ (u, w'))
    (hchart : ∀ θ ∈ Icc lo hi, ∀ g, twistedChart τ l (θ, g) = twistedChart σ k (θ, g))
    (H : HandleCycle σ k lo hi corners Y) : ∃ H' : HandleCycle τ l lo hi corners Y,
      H'.wall = H.wall ∧ H'.face = H.face ∧ H'.next = H.next := by
  have hcore : coreCircle τ = coreCircle σ := congrArg range (funext fun u => by
    obtain ⟨w, hw, e⟩ := hturn u 0
    rw [e, norm_eq_zero.1 (hw.trans norm_zero)])
  exact ⟨{
      isOpenEmbedding_tube := hτ
      lo_lt_hi := H.lo_lt_hi
      hi_lt := H.hi_lt
      one_lt_card := H.one_lt_card
      wall := H.wall
      isOpenEmbedding_wall := H.isOpenEmbedding_wall
      isClosed_wall := H.isClosed_wall
      lo_mem := fun w hw => by
        obtain ⟨w', hw', e⟩ := hturn (Circle.exp lo) w
        exact e ▸ H.lo_mem w' (hw'.trans_le hw)
      hi_mem := fun w hw => by
        obtain ⟨w', hw', e⟩ := hturn (Circle.exp hi) w
        exact e ▸ H.hi_mem w' (hw'.trans_le hw)
      gap := fun θ hθ w hw => by
        obtain ⟨w', hw', e⟩ := hturn (Circle.exp θ) w
        exact e ▸ H.gap θ hθ w' (hw'.trans_le hw)
      face := H.face
      isOpenEmbedding_face := H.isOpenEmbedding_face
      disjoint_core := hcore ▸ H.disjoint_core
      face_gap := fun x u w hw h => by
        obtain ⟨w', hw', e⟩ := hturn u w
        exact H.face_gap x u w' (hw'.trans_lt hw) (h.trans e)
      face_ray := fun x θ g hθ hg e =>
        H.face_ray x θ g hθ hg (e.trans (hchart θ (Ioo_subset_Icc_self hθ) g))
      ray_face := fun c hc θ hθ r hr =>
        hchart θ (Ioo_subset_Icc_self hθ) _ ▸ H.ray_face c hc θ hθ r hr
      face_side := fun x θ g hθ hg e => by
        filter_upwards [H.face_side x θ g hθ hg (e.trans (hchart θ (Ioo_subset_Icc_self hθ) g)),
          continuousAt_fst.eventually (Icc_mem_nhds hθ.1 hθ.2)] with v hv hv' q hq
        exact hv q (hq.trans (hchart v.1 hv' v.2))
      closure_face := hcore ▸ H.closure_face
      next := H.next
      next_mem := H.next_mem
      next_ne := H.next_ne
      edge := fun c hc ε hε => by
        obtain ⟨θ, hθ, θ', hθ', r, hr, r', hr', h⟩ :=
          H.edge c hc (min ε (hi - lo)) (lt_min hε (sub_pos.2 H.lo_lt_hi))
        have h1 := min_le_left ε (hi - lo)
        have h2 := min_le_right ε (hi - lo)
        refine ⟨θ, ⟨by linarith [hθ.1], hθ.2⟩, θ', ⟨hθ'.1, by linarith [hθ'.2]⟩, r, hr, r', hr', ?_⟩
        rwa [hchart θ ⟨by linarith [hθ.1], hθ.2.le⟩,
          hchart θ' ⟨hθ'.1.le, by linarith [hθ'.2]⟩] }, rfl, rfl, rfl⟩

/-- **Corners that turn about the core.** In the proofs the corners may turn about the core at a
constant rate `k`. The cycles with turning corners are those with straight corners for the same
solid torus with other meridian discs, which turn by the angle `φ`. -/
theorem exists_straight (hσ : IsOpenEmbedding σ) (k : ℝ) (h : hi < lo + 2 * Real.pi) :
    ∃ φ : C(Circle, ℝ), (∀ θ ∈ Icc lo hi, φ (Circle.exp θ) = k * θ) ∧
      ∀ (corners : Finset Circle) (W : Y × ℝ → X) (f : ℂ × ℝ → X) (next : Circle → Circle),
        (∃ H : HandleCycle σ k lo hi corners Y, H.wall = W ∧ H.face = f ∧ H.next = next) ↔
          ∃ H : HandleCycle (fun v => σ (v.1, v.2 * Circle.exp (φ v.1))) 0 lo hi corners Y,
            H.wall = W ∧ H.face = f ∧ H.next = next := by
  have he : IsClosedEmbedding fun θ : Icc lo hi => Circle.exp θ :=
    Continuous.isClosedEmbedding (by fun_prop) fun θ θ' e =>
      Subtype.ext (Circle.exp_injOn_Icc (by linarith) θ.2 θ'.2 e)
  obtain ⟨φ, hφ⟩ := ContinuousMap.exists_extension' he ⟨fun θ => k * θ, by fun_prop⟩
  replace hφ : ∀ θ ∈ Icc lo hi, φ (Circle.exp θ) = k * θ := fun θ hθ => congrFun hφ ⟨θ, hθ⟩
  have hturn : IsOpenEmbedding fun v : Circle × ℂ => (v.1, v.2 * (Circle.exp (φ v.1) : ℂ)) :=
    Homeomorph.isOpenEmbedding
      { toFun := fun v => (v.1, v.2 * (Circle.exp (φ v.1) : ℂ))
        invFun := fun v => (v.1, v.2 * (Circle.exp (-φ v.1) : ℂ))
        left_inv := fun v => by simp
        right_inv := fun v => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  have hchart (θ : ℝ) (hθ : θ ∈ Icc lo hi) (g : ℂ) :
      twistedChart (fun v => σ (v.1, v.2 * Circle.exp (φ v.1))) 0 (θ, g) =
        twistedChart σ k (θ, g) := by
    simp [twistedChart, hφ _ hθ]
  refine ⟨φ, hφ, fun corners W f next => ⟨?_, ?_⟩⟩
  · rintro ⟨H, rfl, rfl, rfl⟩
    exact exists_transfer (σ := σ) (hσ.comp hturn)
      (fun u w => ⟨w * Circle.exp (φ u), by simp, rfl⟩) hchart H
  · rintro ⟨H, rfl, rfl, rfl⟩
    exact exists_transfer hσ (fun u w => ⟨w * Circle.exp (-φ u), by simp, by simp⟩)
      (fun θ hθ g => (hchart θ hθ g).symm) H

end

/-- An official face with more than one edge that has a product neighbourhood, as its surface has,
gives a Scharlemann face in the sense of the proofs, of the same length `p` and with a surface of
the same kind `Y`. -/
theorem nonempty_scharlemannFace [T2Space X] {σ : Circle × ℂ → X} {lo hi : ℝ} {W : Y × ℝ → X}
    {p : ℕ} (hp : 1 < p) {z : Fin p → Circle} {D : closedBall (0 : ℂ) 1 → X} {f : ℂ × ℝ → X}
    (h : IsThick σ lo hi W z D f) (hD : IsFace (W '' (univ ×ˢ {0})) (handle σ lo hi) z D) :
    Nonempty (ScharlemannFace p Y X) := by
  classical
  obtain ⟨H, -⟩ := exists_handleCycle hp h hD
  have := H.nonempty_scharlemannFace
  rwa [Finset.card_image_of_injective _ (injective_corners hD), Finset.card_univ,
    Fintype.card_fin] at this

end Published2.Links.ScharlemannCycle
