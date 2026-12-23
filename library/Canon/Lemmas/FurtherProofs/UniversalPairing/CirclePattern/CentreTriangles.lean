/-
The triangles of the centres of a circle pattern are disjoint.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Wall
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.PlaneTriangles
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card

/-!
# The triangles of a circle pattern

Let planes of hyperbolic space stand at the vertices of a graph with plain and shaded vertices, so
that neighbours are orthogonal and any other two planes are apart.  Every shaded vertex has three
neighbours, and the centres of their circles make a triangle.  The power of a point with respect to
the circle of a shaded vertex is least on its own triangle.  So if infinity lies beyond the circle
of one shaded vertex, the triangles of the other ones are disjoint and lie in its triangle.

## Main definitions

* `Canon.CirclePattern.power`: the power of a point with respect to the circle of a plane, without
  its square.
* `Canon.CirclePattern.IsPattern`: the planes at the vertices of the graph.

## Main results

* `Canon.CirclePattern.IsPattern.sum_abs_area_le`: the sum of the areas.
-/

noncomputable section

open Hyperbolic UniversalPairing

namespace Canon.CirclePattern

/-- The power of a point of the plane with respect to the circle of a plane of hyperbolic space is
the square of its norm and this affine function. -/
def power (u : Wall) : ℝ × ℝ × ℝ := (u.d / u.a, 2 * u.b.re / u.a, 2 * u.b.im / u.a)

/-- The power at the centre of a circle. -/
theorem affineValue_power {F : Type*} {f g : F → ℝ} {x : F} {u v : Wall} (hu : u.a ≠ 0)
    (hv : v.a ≠ 0) (hf : f x = -u.b.re / u.a) (hg : g x = -u.b.im / u.a) :
    affineValue f g (power v) x = -u.d / u.a - 2 * u.inner v / (u.a * v.a) := by
  simp only [affineValue, power, hf, hg, Wall.inner, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  field_simp
  ring

variable {F : Type*}

/-- Planes at the vertices of a graph with plain and shaded vertices: neighbours are orthogonal, any
other two are apart.  The shaded vertices have three neighbours, any two of which have a further
neighbour in common, and different ones have at most two neighbours in common. -/
structure IsPattern (D : SimpleGraph F) (κ : F → Bool) (wall : F → Wall) : Prop where
  /-- Neighbours have different colours. -/
  colour_ne : ∀ {u v}, D.Adj u v → κ u ≠ κ v
  /-- The planes of neighbours are orthogonal. -/
  inner_eq_zero : ∀ {u v}, D.Adj u v → (wall u).inner (wall v) = 0
  /-- Other planes are apart. -/
  inner_le : ∀ {u v}, u ≠ v → ¬ D.Adj u v → (wall u).inner (wall v) ≤ -1
  /-- A shaded vertex has three neighbours. -/
  ncard_neighbours : ∀ {v}, κ v = true → {a | D.Adj v a}.ncard = 3
  /-- Two shaded vertices have at most two neighbours in common. -/
  encard_common : ∀ {v w}, v ≠ w → κ v = true → κ w = true →
    {a | D.Adj v a ∧ D.Adj w a}.encard ≤ 2
  /-- Two neighbours of a shaded vertex have a further neighbour in common. -/
  exists_opposite : ∀ {v a b}, κ v = true → D.Adj v a → D.Adj v b → a ≠ b →
    ∃ w, w ≠ v ∧ D.Adj w a ∧ D.Adj w b

namespace IsPattern

variable {D : SimpleGraph F} {κ : F → Bool} {wall : F → Wall} (h : IsPattern D κ wall)
  {f g : F → ℝ} (hf : ∀ u, f u = -(wall u).b.re / (wall u).a)
  (hg : ∀ u, g u = -(wall u).b.im / (wall u).a)
  {nb : F → F × F × F}
  (hnb : ∀ {v}, κ v = true → {a | D.Adj v a} = {(nb v).1, (nb v).2.1, (nb v).2.2})
include h

/-- Not all neighbours of a shaded vertex are neighbours of another one. -/
theorem exists_not_adj {v w : F} (hv : κ v = true) (hw : κ w = true) (hvw : v ≠ w) :
    ∃ a, D.Adj v a ∧ ¬ D.Adj w a := by
  by_contra! hc
  have h1 := h.encard_common hvw hv hw
  rw [show {a | D.Adj v a ∧ D.Adj w a} = {a | D.Adj v a} from
    Set.ext fun a => ⟨fun ha => ha.1, fun ha => ⟨ha, hc a ha⟩⟩] at h1
  have h2 := h.ncard_neighbours hv
  rw [Set.ncard] at h2
  have h3 := ENat.toNat_le_toNat h1 (by decide)
  rw [h2] at h3
  exact absurd h3 (by decide)

include hf hg

/-- The power of the centre of a plain circle with respect to an orthogonal circle. -/
theorem affineValue_of_adj {u v : F} (huv : D.Adj v u) (hu : (wall u).a ≠ 0)
    (hv : (wall v).a ≠ 0) :
    affineValue f g (power (wall v)) u = -(wall u).d / (wall u).a := by
  rw [affineValue_power hu hv (hf u) (hg u), h.inner_eq_zero huv.symm]
  simp

/-- The power of the centre of a plain circle with respect to a circle that it misses is greater. -/
theorem lt_affineValue {u v : F} (hne : u ≠ v) (huv : ¬ D.Adj v u) (hu : 0 < (wall u).a)
    (hv : 0 < (wall v).a) :
    -(wall u).d / (wall u).a < affineValue f g (power (wall v)) u := by
  rw [affineValue_power hu.ne' hv.ne' (hf u) (hg u)]
  have := h.inner_le hne fun e => huv e.symm
  have : 2 * (wall u).inner (wall v) / ((wall u).a * (wall v).a) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos hu hv)
  linarith

/-- It is less if infinity lies beyond that circle. -/
theorem affineValue_lt {u v : F} (hne : u ≠ v) (huv : ¬ D.Adj v u) (hu : 0 < (wall u).a)
    (hv : (wall v).a < 0) :
    affineValue f g (power (wall v)) u < -(wall u).d / (wall u).a := by
  rw [affineValue_power hu.ne' hv.ne (hf u) (hg u)]
  have := h.inner_le hne fun e => huv e.symm
  have : 0 < 2 * (wall u).inner (wall v) / ((wall u).a * (wall v).a) :=
    div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hu hv)
  linarith

include hnb

omit hf hg in
/-- A function that is at most another one at the neighbours of a shaded vertex, and different where
they are not neighbours of another shaded vertex, is below it on the triangle. -/
theorem isBelow_of_forall {v w : F} (hv : κ v = true) (hw : κ w = true) (hvw : v ≠ w)
    {l l' : ℝ × ℝ × ℝ} (key : ∀ a, D.Adj v a → affineValue f g l a ≤ affineValue f g l' a ∧
      (¬ D.Adj w a → affineValue f g l a ≠ affineValue f g l' a)) : IsBelow f g l l' (nb v) := by
  have hmem : ∀ a, D.Adj v a ↔ a = (nb v).1 ∨ a = (nb v).2.1 ∨ a = (nb v).2.2 := fun a => by
    simpa using Set.ext_iff.1 (hnb hv) a
  obtain ⟨a, ha, hwa'⟩ := h.exists_not_adj hv hw hvw
  refine ⟨(key _ ((hmem _).2 (by simp))).1, (key _ ((hmem _).2 (by simp))).1,
    (key _ ((hmem _).2 (by simp))).1, ?_⟩
  have hne := (key a ha).2 hwa'
  rcases (hmem a).1 ha with rfl | rfl | rfl
  exacts [.inl hne, .inr (.inl hne), .inr (.inr hne)]

/-- The power with respect to the circle of a shaded vertex is least on its own triangle. -/
theorem isBelow {v w : F} (hv : κ v = true) (hw : κ w = true) (hvw : v ≠ w)
    (hpos : ∀ a, D.Adj v a → 0 < (wall a).a) (hva : (wall v).a ≠ 0) (hwa : 0 < (wall w).a) :
    IsBelow f g (power (wall v)) (power (wall w)) (nb v) := by
  refine h.isBelow_of_forall hnb hv hw hvw fun a ha => ?_
  rw [h.affineValue_of_adj hf hg ha (hpos a ha).ne' hva]
  by_cases hwa' : D.Adj w a
  · rw [h.affineValue_of_adj hf hg hwa' (hpos a ha).ne' hwa.ne']
    exact ⟨le_rfl, fun e => absurd hwa' e⟩
  · have := h.lt_affineValue hf hg (fun e => h.colour_ne ha (by rw [e, hv, hw])) hwa'
      (hpos a ha) hwa
    exact ⟨this.le, fun _ => this.ne⟩

/-- The power with respect to the circle round infinity is less on every other triangle. -/
theorem isBelow_infinity {v w : F} (hv : κ v = true) (hw : κ w = true) (hvw : v ≠ w)
    (hpos : ∀ a, D.Adj v a → 0 < (wall a).a) (hva : (wall v).a ≠ 0) (hwa : (wall w).a < 0) :
    IsBelow f g (power (wall w)) (power (wall v)) (nb v) := by
  refine h.isBelow_of_forall hnb hv hw hvw fun a ha => ?_
  rw [h.affineValue_of_adj hf hg ha (hpos a ha).ne' hva]
  by_cases hwa' : D.Adj w a
  · rw [h.affineValue_of_adj hf hg hwa' (hpos a ha).ne' hwa.ne]
    exact ⟨le_rfl, fun e => absurd hwa' e⟩
  · have := h.affineValue_lt hf hg (fun e => h.colour_ne ha (by rw [e, hv, hw])) hwa'
      (hpos a ha) hwa
    exact ⟨this.le, fun _ => this.ne⟩

/-- The triangles lie in the triangle of the vertex whose circle is round infinity. -/
theorem inside_subset {v₀ v : F} (hv₀ : κ v₀ = true) (hv : κ v = true) (hne : v ≠ v₀)
    (h₀ : (wall v₀).a < 0) (hpos : ∀ u, u ≠ v₀ → 0 < (wall u).a) :
    inside f g (nb v) ⊆ inside f g (nb v₀) := by
  have hadj : ∀ {v}, κ v = true → ∀ a, D.Adj v a → 0 < (wall a).a := fun {v} hv a ha =>
    hpos _ fun e => h.colour_ne ha (by rw [e, hv, hv₀])
  have hmem : ∀ a, D.Adj v₀ a ↔ a = (nb v₀).1 ∨ a = (nb v₀).2.1 ∨ a = (nb v₀).2.2 := fun a => by
    simpa using Set.ext_iff.1 (hnb hv₀) a
  have h3 := h.ncard_neighbours hv₀
  rw [hnb hv₀] at h3
  generalize nb v₀ = t at hmem h3 ⊢
  obtain ⟨a, b, c⟩ := t
  dsimp only at hmem h3
  have hpair : ∀ x y : F, ({x, y} : Set F).ncard ≤ 2 := fun x y =>
    (Set.ncard_insert_le x {y}).trans (by simp)
  have hab : a ≠ b := by
    rintro rfl
    have := hpair a c
    rw [Set.insert_idem] at h3
    omega
  have hac : a ≠ c := by
    rintro rfl
    have := hpair b a
    rw [Set.insert_comm, Set.pair_eq_singleton] at h3
    omega
  have hbc : b ≠ c := by
    rintro rfl
    have := hpair a b
    rw [Set.pair_eq_singleton] at h3
    omega
  -- the vertex opposite to one neighbour
  have hopp : ∀ x y z, D.Adj v₀ y → D.Adj v₀ z → y ≠ z → (∀ u, D.Adj v₀ u → u = x ∨ u = y ∨ u = z) →
      ∃ w, κ w = true ∧ w ≠ v₀ ∧ D.Adj w y ∧ D.Adj w z ∧ ¬ D.Adj w x := by
    intro x y z hy hz hyz hxyz
    obtain ⟨w, hw, hwy, hwz⟩ := h.exists_opposite hv₀ hy hz hyz
    have hκ : κ w = true := by
      have h1 := h.colour_ne hy
      have h2 := h.colour_ne hwy
      rw [hv₀] at h1
      cases hκy : κ y <;> cases hκw : κ w <;> simp_all
    obtain ⟨u, hu, hwu⟩ := h.exists_not_adj hv₀ hκ hw.symm
    rcases hxyz u hu with rfl | rfl | rfl
    exacts [⟨w, hκ, hw, hwy, hwz, hwu⟩, absurd hwy hwu, absurd hwz hwu]
  have ha := (hmem a).2 (by simp)
  have hb := (hmem b).2 (by simp)
  have hc := (hmem c).2 (by simp)
  obtain ⟨u, hu, hu₀, hub, huc, hua⟩ := hopp a b c hb hc hbc fun u hu => (hmem u).1 hu
  obtain ⟨w, hw, hw₀, hwa, hwc, hwb⟩ := hopp b a c ha hc hac fun u hu => by
    have := (hmem u).1 hu
    tauto
  obtain ⟨x, hx, hx₀, hxa, hxb, hxc⟩ := hopp c a b ha hb hab fun u hu => by
    have := (hmem u).1 hu
    tauto
  have heq : ∀ {w y}, w ≠ v₀ → D.Adj v₀ y → D.Adj w y →
      affineValue f g (power (wall v₀)) y = affineValue f g (power (wall w)) y :=
    fun {w y} hw hy hwy => by
      rw [h.affineValue_of_adj hf hg hy (hadj hv₀ y hy).ne' h₀.ne,
        h.affineValue_of_adj hf hg hwy (hadj hv₀ y hy).ne' (hpos w hw).ne']
  have hlt : ∀ {w y}, κ w = true → w ≠ v₀ → D.Adj v₀ y → ¬ D.Adj w y →
      affineValue f g (power (wall v₀)) y < affineValue f g (power (wall w)) y :=
    fun {w y} hκ hw hy hwy => by
      rw [h.affineValue_of_adj hf hg hy (hadj hv₀ y hy).ne' h₀.ne]
      exact h.lt_affineValue hf hg (fun e => h.colour_ne hy (by rw [e, hκ, hv₀])) hwy
        (hadj hv₀ y hy) (hpos w hw)
  intro z hz
  refine mem_inside (m₀ := power (wall u)) (m₁ := power (wall w)) (m₂ := power (wall x))
    ⟨hlt hu hu₀ ha hua, heq hu₀ hb hub, heq hu₀ hc huc⟩
    ⟨heq hw₀ ha hwa, hlt hw hw₀ hb hwb, heq hw₀ hc hwc⟩
    ⟨heq hx₀ ha hxa, heq hx₀ hb hxb, hlt hx hx₀ hc hxc⟩ ?_
  have key : ∀ w, κ w = true → w ≠ v₀ → (power (wall v₀)).1 + (power (wall v₀)).2.1 * z 0 +
      (power (wall v₀)).2.2 * z 1 < (power (wall w)).1 + (power (wall w)).2.1 * z 0 +
      (power (wall w)).2.2 * z 1 := fun w hw hw₀ => by
    have h1 := (h.isBelow_infinity hf hg hnb hv hv₀ hne (hadj hv) (hpos v hne).ne' h₀).lt hz
    rcases eq_or_ne v w with rfl | hvw
    · exact h1
    · exact h1.trans ((h.isBelow hf hg hnb hv hw hvw (hadj hv) (hpos v hne).ne' (hpos w hw₀)).lt hz)
  rintro _ (rfl | rfl | rfl)
  exacts [key u hu hu₀, key w hw hw₀, key x hx hx₀]

/-- **The triangles of a circle pattern**: if infinity lies beyond the circle of one shaded vertex,
the areas of the triangles of other ones add up to at most the area of its triangle. -/
theorem sum_abs_area_le {v₀ : F} (hv₀ : κ v₀ = true) (h₀ : (wall v₀).a < 0)
    (hpos : ∀ u, u ≠ v₀ → 0 < (wall u).a) (s : Finset F) (hs : ∀ v ∈ s, κ v = true ∧ v ≠ v₀) :
    ∑ v ∈ s, |area f g (nb v)| ≤ |area f g (nb v₀)| :=
  CirclePattern.sum_abs_area_le s (l := fun v => power (wall v))
    (fun v hv w hw hvw => h.isBelow hf hg hnb (hs v hv).1 (hs w hw).1 hvw
      (fun _ ha => hpos _ fun e => h.colour_ne ha (by rw [e, (hs v hv).1, hv₀]))
      (hpos v (hs v hv).2).ne' (hpos w (hs w hw).2))
    fun v hv => h.inside_subset hf hg hnb hv₀ (hs v hv).1 (hs v hv).2 h₀ hpos

end IsPattern

end Canon.CirclePattern

end
