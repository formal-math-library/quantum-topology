/-
The sides of a polygon.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# The sides of a polygon

The polygon with `n` sides is the closed unit disc.  Its sides cover the boundary circle, and two
of them meet at most in a common end point.

## Main definitions

* `Published2.PolygonPresentation.sidePoint`: the points on the sides of a family of polygons.
* `Published2.PolygonPresentation.Glued`: corresponding points of sides that are glued in pairs.
-/

open Set unitInterval

namespace Published2.PolygonPresentation

/-- The point in proportion `t` along the side `s` of a family of polygons, where the polygon `f`
has `n f` sides: the arcs of equal length of the unit circle, numbered counterclockwise from the
point `1`. -/
noncomputable def sidePoint {F : Type} {n : F → ℕ} (s : Σ f, Fin (n f)) (t : I) :
    Σ _ : F, Metric.closedBall (0 : ℂ) 1 :=
  ⟨s.1, Circle.exp (2 * Real.pi * ((s.2 : ℕ) + t) / n s.1),
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

/-- Two points of a family of polygons **correspond to each other** on two glued sides: one lies on
a side `s`, and the other in the same proportion on the side `pair s`, measured from the beginning
of this side if `b s` is true, so that the two sides run in the same direction, and from its end if
not. -/
def Glued {F : Type} {n : F → ℕ} (pair : (Σ f, Fin (n f)) → Σ f, Fin (n f))
    (b : (Σ f, Fin (n f)) → Bool) (x y : Σ _ : F, Metric.closedBall (0 : ℂ) 1) : Prop :=
  ∃ s t, x = sidePoint s t ∧ y = sidePoint (pair s) (cond (b s) t (σ t))

variable {F : Type} {n : F → ℕ}

/-- The points of the sides lie on the unit circle. -/
theorem norm_sidePoint (s : Σ f, Fin (n f)) (t : I) : ‖((sidePoint s t).2 : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- A number of sides is positive if there is a side. -/
theorem cast_pos (s : Σ f, Fin (n f)) : (0 : ℝ) < n s.1 := Nat.cast_pos.2 s.2.pos

/-- Every boundary point of a polygon with at least one side lies on a side. -/
theorem exists_sidePoint_eq {a : Σ _ : F, Metric.closedBall (0 : ℂ) 1} (hn : n a.1 ≠ 0)
    (ha : ‖(a.2 : ℂ)‖ = 1) : ∃ (s : Σ f, Fin (n f)) (t : I), a = sidePoint s t := by
  obtain ⟨f, z, hz⟩ := a
  have hn' : (0 : ℝ) < n f := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  obtain ⟨x, hx⟩ := Circle.exp_surjective ⟨z, mem_sphere_zero_iff_norm.2 ha⟩
  set u : ℝ := n f * Int.fract (x / (2 * Real.pi)) with hu
  have hu0 : 0 ≤ u := mul_nonneg hn'.le (Int.fract_nonneg _)
  have hun : u < n f := by
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (x / (2 * Real.pi))) hn'
  refine ⟨⟨f, ⌊u⌋₊, (Nat.floor_lt hu0).2 hun⟩, ⟨u - ⌊u⌋₊, sub_nonneg.2 (Nat.floor_le hu0),
    by linarith [Nat.lt_floor_add_one u]⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
  have h : 2 * Real.pi * ((⌊u⌋₊ : ℕ) + (u - ⌊u⌋₊)) / n f =
      x - ⌊x / (2 * Real.pi)⌋ * (2 * Real.pi) := by
    have h1 := Int.fract_add_floor (x / (2 * Real.pi))
    have h2 : x / (2 * Real.pi) * (2 * Real.pi) = x := by field_simp
    rw [add_sub_cancel, hu, mul_div_assoc, mul_div_cancel_left₀ _ hn'.ne']
    linear_combination (2 * Real.pi) * h1 + h2
  show z = Circle.exp (2 * Real.pi * ((⌊u⌋₊ : ℕ) + (u - ⌊u⌋₊)) / n f)
  rw [h, Circle.periodic_exp.sub_int_mul_eq, hx]

/-- The end of a side is the beginning of the next side. -/
theorem exists_sidePoint_one_eq (s : Σ f, Fin (n f)) :
    ∃ s' : Σ f, Fin (n f), (sidePoint s 1 : Σ _ : F, Metric.closedBall (0 : ℂ) 1) =
      sidePoint s' 0 := by
  obtain ⟨f, k⟩ := s
  have hn : (0 : ℝ) < n f := Nat.cast_pos.2 k.pos
  rcases (Nat.succ_le_of_lt k.2).lt_or_eq with h | h
  · refine ⟨⟨f, k + 1, h⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg (fun x : ℝ =>
      (Circle.exp (2 * Real.pi * x / n f) : ℂ)) ?_)))⟩
    simp
  · refine ⟨⟨f, 0, k.pos⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext
      (congrArg (fun z : Circle => (z : ℂ)) ?_)))⟩
    have h1 : ((k : ℕ) : ℝ) + 1 = n f := by exact_mod_cast h
    show Circle.exp (2 * Real.pi * (((k : ℕ) : ℝ) + 1) / n f) =
      Circle.exp (2 * Real.pi * (((0 : ℕ) : ℝ) + 0) / n f)
    rw [h1, mul_div_assoc, div_self hn.ne']
    simp

/-- Two sides do not meet in an interior point of one of them. -/
theorem eq_of_sidePoint_eq {s s' : Σ f, Fin (n f)} {t t' : I} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (h : (sidePoint s t : Σ _ : F, Metric.closedBall (0 : ℂ) 1) = sidePoint s' t') :
    s = s' ∧ t = t' := by
  obtain ⟨f, k⟩ := s
  obtain ⟨f', k'⟩ := s'
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  have hn : (0 : ℝ) < n f := Nat.cast_pos.2 k.pos
  have h0' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
  have h1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
  have h' : (Circle.exp (2 * Real.pi * (((k : ℕ) : ℝ) + t) / n f) : ℂ) =
      Circle.exp (2 * Real.pi * (((k' : ℕ) : ℝ) + t') / n f) :=
    congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) (eq_of_heq h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext h')
  have hk : ((k : ℕ) : ℝ) + 1 ≤ n f := by exact_mod_cast k.2
  have hk' : ((k' : ℕ) : ℝ) + 1 ≤ n f := by exact_mod_cast k'.2
  have key : ((k : ℕ) : ℝ) + t = (k' : ℕ) + t' + m * n f := by
    have h2 : 2 * Real.pi * (((k : ℕ) : ℝ) + t) / n f * (n f / (2 * Real.pi)) =
        (2 * Real.pi * (((k' : ℕ) : ℝ) + t') / n f + m * (2 * Real.pi)) * (n f / (2 * Real.pi)) :=
      congrArg (· * (n f / (2 * Real.pi))) hm
    field_simp at h2
    linarith
  have hm0 : m = 0 := by
    have hlt : (m : ℝ) < 1 := by
      by_contra hc
      nlinarith [t'.2.1, (Nat.cast_nonneg (k' : ℕ) : (0 : ℝ) ≤ _), not_lt.1 hc]
    have hgt : (-1 : ℝ) < m := by
      by_contra hc
      nlinarith [t'.2.2, (Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ _), not_lt.1 hc]
    have h2 : m < 1 := by exact_mod_cast hlt
    have h3 : -1 < m := by exact_mod_cast hgt
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at key
  have hkk : (k : ℕ) = k' := by
    have h2 : ((k : ℕ) : ℝ) < (k' : ℕ) + 1 := by linarith [t'.2.2]
    have h3 : ((k' : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith [t'.2.1]
    have h4 : (k : ℕ) < k' + 1 := by exact_mod_cast h2
    have h5 : (k' : ℕ) < k + 1 := by exact_mod_cast h3
    omega
  obtain rfl : k = k' := Fin.ext hkk
  exact ⟨rfl, Subtype.ext (add_left_cancel key)⟩

/-- Reversing the direction of a side does not move its end points. -/
theorem cond_symm_eq_iff (b : Bool) (t : I) :
    (cond b t (σ t) = 0 ∨ cond b t (σ t) = 1) ↔ t = 0 ∨ t = 1 := by
  cases b
  · exact (or_congr unitInterval.symm_eq_zero unitInterval.symm_eq_one).trans or_comm
  · exact Iff.rfl

/-- The end points of the sides are the corners. -/
theorem exists_eq_corner (s : Σ f, Fin (n f)) {t : I} (ht : t = 0 ∨ t = 1) :
    ∃ s' : Σ f, Fin (n f), (sidePoint s t : Σ _ : F, Metric.closedBall (0 : ℂ) 1) =
      sidePoint s' 0 := by
  rcases ht with rfl | rfl
  · exact ⟨s, rfl⟩
  · exact exists_sidePoint_one_eq s

/-- A corner is an end point of every side that contains it. -/
theorem eq_zero_or_one_of_eq_corner {s s' : Σ f, Fin (n f)} {t : I}
    (h : (sidePoint s t : Σ _ : F, Metric.closedBall (0 : ℂ) 1) = sidePoint s' 0) :
    t = 0 ∨ t = 1 := by
  by_contra ht
  exact ht (Or.inl (eq_of_sidePoint_eq (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) h).2)

/-- If corresponding points of glued sides have the same image, then so have all points that the
gluing makes one point. -/
theorem map_eq_of_eqvGen {pair : (Σ f, Fin (n f)) → Σ f, Fin (n f)} {b : (Σ f, Fin (n f)) → Bool}
    {X : Type*} {f : (Σ _ : F, Metric.closedBall (0 : ℂ) 1) → X}
    (h : ∀ s t, f (sidePoint (pair s) (cond (b s) t (σ t))) = f (sidePoint s t))
    {x y : Σ _ : F, Metric.closedBall (0 : ℂ) 1} (hxy : Relation.EqvGen (Glued pair b) x y) :
    f x = f y := by
  refine (Setoid.ker f).iseqv.eqvGen_iff.1 (hxy.mono ?_)
  rintro _ _ ⟨s, t, rfl, rfl⟩
  exact (h s t).symm

/-- For sides glued in pairs, it is an equivalence relation on the points of the polygons to be
equal, to correspond to each other on glued sides, or to be both corners. -/
theorem equivalence_glued {pair : (Σ f, Fin (n f)) → Σ f, Fin (n f)} {b : (Σ f, Fin (n f)) → Bool}
    (hpair : ∀ s, pair (pair s) = s) (hb : ∀ s, b (pair s) = b s) :
    Equivalence fun x y : Σ _ : F, Metric.closedBall (0 : ℂ) 1 => x = y ∨ Glued pair b x y ∨
      ∃ s s' : Σ f, Fin (n f), x = sidePoint s 0 ∧ y = sidePoint s' 0 where
  refl x := Or.inl rfl
  symm := by
    rintro x y (rfl | ⟨s, t, rfl, rfl⟩ | ⟨s, s', rfl, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨pair s, cond (b s) t (σ t), rfl, ?_⟩)
      rw [hpair, hb]
      cases b s <;> simp
    · exact Or.inr (Or.inr ⟨s', s, rfl, rfl⟩)
  trans := by
    rintro x y z (rfl | ⟨s, t, rfl, rfl⟩ | ⟨s, s', rfl, rfl⟩)
      (h | ⟨q, r, h, rfl⟩ | ⟨q, q', h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨q, r, h, rfl⟩)
    · exact Or.inr (Or.inr ⟨q, q', h, rfl⟩)
    · exact h ▸ Or.inr (Or.inl ⟨s, t, rfl, rfl⟩)
    · by_cases ht : t = 0 ∨ t = 1
      · obtain ⟨s₁, h₁⟩ := exists_eq_corner (pair s) ((cond_symm_eq_iff (b s) t).2 ht)
        obtain ⟨s₂, h₂⟩ := exists_eq_corner (pair q)
          ((cond_symm_eq_iff (b q) r).2 (eq_zero_or_one_of_eq_corner (h.symm.trans h₁)))
        obtain ⟨s₃, h₃⟩ := exists_eq_corner s ht
        exact Or.inr (Or.inr ⟨s₃, s₂, h₃, h₂⟩)
      · have hu := (cond_symm_eq_iff (b s) t).not.2 ht
        obtain ⟨rfl, rfl⟩ := eq_of_sidePoint_eq (fun h => hu (Or.inl h)) (fun h => hu (Or.inr h)) h
        left
        rw [hpair, hb]
        cases b s <;> simp
    · obtain ⟨s₃, h₃⟩ := exists_eq_corner s
        ((cond_symm_eq_iff (b s) t).1 (eq_zero_or_one_of_eq_corner h))
      exact Or.inr (Or.inr ⟨s₃, q', h₃, rfl⟩)
    · exact h ▸ Or.inr (Or.inr ⟨s, s', rfl, rfl⟩)
    · obtain ⟨s₂, h₂⟩ := exists_eq_corner (pair q)
        ((cond_symm_eq_iff (b q) r).2 (eq_zero_or_one_of_eq_corner h.symm))
      exact Or.inr (Or.inr ⟨s, s₂, rfl, h₂⟩)
    · exact Or.inr (Or.inr ⟨s, q', rfl, rfl⟩)

/-- The point in proportion `t` along the side `k` of one polygon with `m` sides. -/
noncomputable def edge {m : ℕ} (k : Fin m) (t : I) : Metric.closedBall (0 : ℂ) 1 :=
  (sidePoint (F := Unit) (n := fun _ => m) ⟨(), k⟩ t).2

/-- The end of a side is the beginning of the next side. -/
theorem edge_one {m : ℕ} {k k' : Fin m} (h : (k' : ℕ) = k + 1) : edge k 1 = edge k' 0 := by
  refine Subtype.ext (congrArg (fun x : ℝ => (Circle.exp (2 * Real.pi * x / m) : ℂ)) ?_)
  show ((k : ℕ) : ℝ) + 1 = (k' : ℕ) + 0
  rw [h]
  simp

/-- The end points of the sides of one polygon are its corners. -/
theorem exists_edge_eq_corner {m : ℕ} (k : Fin m) {t : I} (ht : t = 0 ∨ t = 1) :
    ∃ k' : Fin m, edge k t = edge k' 0 := by
  obtain ⟨⟨_, k'⟩, h⟩ := exists_eq_corner (F := Unit) (n := fun _ => m) ⟨(), k⟩ ht
  exact ⟨k', eq_of_heq (Sigma.mk.inj h).2⟩

/-- The sides of one polygon cover the boundary circle. -/
theorem exists_edge_eq {m : ℕ} (hm : m ≠ 0) {z : Metric.closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    ∃ (k : Fin m) (t : I), z = edge k t := by
  obtain ⟨⟨_, k⟩, t, h⟩ := exists_sidePoint_eq (F := Unit) (n := fun _ => m) (a := ⟨(), z⟩) hm hz
  exact ⟨k, t, eq_of_heq (Sigma.mk.inj h).2⟩

end Published2.PolygonPresentation
