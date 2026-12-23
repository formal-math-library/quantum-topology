import Canon.Lemmas.Links3.PolyhedralGluing.Passes
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Bool

/-!
# Examples of gluings of polyhedra and of surfaces in them

* `Published3.PolyhedralGluing.twoBalls`: two balls glued along a disc.
* `Published3.PolyhedralGluing.lens n k`: the lens space `L(n, k)`.
* `Published3.PolyhedralGluing.vertexLink`: the surface that cuts off all corners of the polyhedra.
-/

namespace Published3.PolyhedralGluing

open Equiv

/-- Two balls glued along a disc. The surface of each is cut by a loop into two faces; the dart
`(true, b)` is the side of the glued face of the ball `b`, and `(false, b)` that of its other
face. -/
def twoBalls : PolyhedralGluing (Bool × Bool) where
  next := 1
  flip := ⟨fun d => (!d.1, d.2), fun d => (!d.1, d.2), by decide, by decide⟩
  glue := ⟨fun d => (d.1, xor d.1 d.2), fun d => (d.1, xor d.1 d.2), by decide, by decide⟩
  flip_flip := by decide
  flip_ne := by decide
  glue_glue := by decide
  next_glue_next _ _ := rfl
  not_sameCycle_glue d h h1 := h (by
    obtain ⟨m, hm⟩ := h1
    rw [← hm, one_zpow]
    rfl)

/-- A quantity that a permutation does not change is constant on its cycles. -/
private theorem eq_of_sameCycle {α β : Type*} {f : Perm α} {g : α → β} (h : ∀ x, g (f x) = g x)
    {x y : α} (hxy : f.SameCycle x y) : g x = g y := by
  obtain ⟨m, rfl⟩ := hxy
  induction m with
  | zero => rfl
  | succ m ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, h, ih]
  | pred m ih =>
    rw [ih, ← h ((f ^ (-(m : ℤ) - 1)) x), ← Perm.mul_apply, ← zpow_one_add, add_sub_cancel]

/-- The **lens space** `L(n, k)`: a ball whose surface is cut by an equator with `n` edges into
an upper and a lower face, which are glued by a rotation through `k` edges. -/
def lens (n : ℕ) [NeZero n] (k : ZMod n) : PolyhedralGluing (ZMod n × Bool) where
  next :=
    { toFun := fun d => (cond d.2 (d.1 + 1) (d.1 - 1), d.2)
      invFun := fun d => (cond d.2 (d.1 - 1) (d.1 + 1), d.2)
      left_inv := by rintro ⟨i, _ | _⟩ <;> simp
      right_inv := by rintro ⟨i, _ | _⟩ <;> simp }
  flip := (Equiv.refl _).prodCongr Equiv.boolNot
  glue :=
    { toFun := fun d => (cond d.2 (d.1 + k) (d.1 - k), !d.2)
      invFun := fun d => (cond d.2 (d.1 + k) (d.1 - k), !d.2)
      left_inv := by rintro ⟨i, _ | _⟩ <;> simp
      right_inv := by rintro ⟨i, _ | _⟩ <;> simp }
  flip_flip := by rintro ⟨i, _ | _⟩ <;> rfl
  flip_ne := by rintro ⟨i, _ | _⟩ <;> simp
  glue_glue := by rintro ⟨i, _ | _⟩ <;> simp
  next_glue_next := by
    rintro ⟨i, _ | _⟩ - <;> simp <;> ring
  not_sameCycle_glue d _ h := by
    have h1 := eq_of_sameCycle (g := Prod.snd) (fun _ => rfl) h
    simp at h1

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- The arcs of the vertex links: they cut the corners off the faces. -/
private def cornerArc (p : Crossing fun _ : D => 2) : Crossing fun _ : D => 2 :=
  if p.2 = 1 then ⟨G.next p.1, 0⟩ else ⟨G.next.symm p.1, 1⟩

private theorem cornerArc_one (d : D) : cornerArc G ⟨d, 1⟩ = ⟨G.next d, 0⟩ :=
  rfl

private theorem cornerArc_zero (d : D) : cornerArc G ⟨d, 0⟩ = ⟨G.next.symm d, 1⟩ :=
  rfl

private theorem nextPlace_corner (d : D) : G.nextPlace (fun _ => 2) ⟨d, 2⟩ = ⟨G.next d, 0⟩ :=
  rfl

private theorem nextPlace_nextPlace_corner (d : D) :
    G.nextPlace (fun _ => 2) (G.nextPlace (fun _ => 2) ⟨d, 2⟩) = ⟨G.next d, 1⟩ :=
  rfl

/-- No crossing lies between the ends of an arc that cuts off a corner. -/
private theorem not_passes_corner (d : D) (q : Crossing fun _ : D => 2) :
    ¬ G.Passes (fun _ => 2) ⟨d, 2⟩ ⟨G.next d, 1⟩ q.place := by
  rintro ⟨k, hk, h1, h2⟩
  obtain rfl | hk : k = 1 ∨ 2 ≤ k := by omega
  · exact q.place_ne _ (h1.symm.trans (nextPlace_corner G d))
  · exact h2 2 hk (nextPlace_nextPlace_corner G d)

private theorem cornerArc_cornerArc (p : Crossing fun _ : D => 2) :
    cornerArc G (cornerArc G p) = p := by
  obtain ⟨d, i⟩ := p
  fin_cases i
  · exact congrArg (fun e => (⟨e, 0⟩ : Crossing fun _ : D => 2)) (G.next.apply_symm_apply d)
  · exact congrArg (fun e => (⟨e, 1⟩ : Crossing fun _ : D => 2)) (G.next.symm_apply_apply d)

private theorem cornerArc_ne (p : Crossing fun _ : D => 2) : cornerArc G p ≠ p := by
  rintro h
  have h1 := congrArg (fun p : Crossing fun _ : D => 2 => p.2) h
  obtain ⟨d, i⟩ := p
  fin_cases i
  · exact one_ne_zero h1
  · exact zero_ne_one h1

/-- A crossing near the start of a side comes two places after its partner. -/
private theorem nextPlace_cornerArc (p : Crossing fun _ : D => 2) (hp : p.2 = 0) :
    G.nextPlace _ (G.nextPlace _ (cornerArc G p).place) = p.place := by
  obtain ⟨d, i⟩ := p
  obtain rfl : i = 0 := hp
  exact congrArg (fun e => (⟨e, 1⟩ : Place fun _ : D => 2)) (G.next.apply_symm_apply d)

/-- The partner of a crossing near the start of a side is reached two steps earlier. -/
private theorem iterate_sub_two (p q : Crossing fun _ : D => 2) (hq : q.2 = 0) {k : ℕ} (hk : 0 < k)
    (h : (G.nextPlace _)^[k] p.place = q.place) :
    (G.nextPlace _)^[k - 2] p.place = (cornerArc G q).place := by
  have hinj : Function.Injective (G.nextPlace fun _ : D => 2) := G.nextPlace_injective
  rw [← nextPlace_cornerArc G q hq] at h
  obtain rfl | ⟨m, rfl⟩ : k = 1 ∨ ∃ m, k = m + 2 := by
    obtain rfl | hk2 := Nat.eq_or_lt_of_le hk
    · exact Or.inl rfl
    · exact Or.inr ⟨k - 2, by omega⟩
  · refine absurd (hinj h) ?_
    obtain ⟨e, i⟩ := q
    obtain rfl : i = 0 := hq
    exact p.place_ne _
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact hinj (hinj h)

private theorem passes_cornerArc (p q : Crossing fun _ : D => 2)
    (h : G.Passes (fun _ => 2) p.place (cornerArc G p).place q.place) :
    G.Passes (fun _ => 2) p.place (cornerArc G p).place (cornerArc G q).place := by
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  obtain hp | hp := h01 p.2
  · obtain ⟨k, hk, h1, h2⟩ := h
    have hqp : q ≠ p := fun h3 =>
      h2 (k - 2) (Nat.sub_le _ _) (iterate_sub_two G p p hp hk (h3 ▸ h1))
    have hqa : q ≠ cornerArc G p := fun h3 => h2 k le_rfl (h3 ▸ h1)
    obtain ⟨m, hm⟩ : ∃ m, (G.nextPlace _)^[m] p.place = (cornerArc G q).place := by
      obtain hq | hq := h01 q.2
      · exact ⟨k - 2, iterate_sub_two G p q hq hk h1⟩
      · refine ⟨k + 2, ?_⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
        obtain ⟨e, i⟩ := q
        obtain rfl : i = 1 := hq
        rfl
    refine (G.passes_or_passes hm ?_ ?_ ?_).resolve_right ?_
    · exact fun h => hqa (by rw [← Crossing.place_injective h, cornerArc_cornerArc])
    · exact fun h => hqp (by
        rw [← cornerArc_cornerArc G q, Crossing.place_injective h, cornerArc_cornerArc])
    · exact fun h => cornerArc_ne G p (Crossing.place_injective h)
    · obtain ⟨d, i⟩ := p
      obtain rfl : i = 0 := hp
      have h3 := not_passes_corner G (G.next.symm d) (cornerArc G q)
      rwa [Equiv.apply_symm_apply] at h3
  · obtain ⟨d, i⟩ := p
    obtain rfl : i = 1 := hp
    exact absurd h (not_passes_corner G d q)

/-- The **links of the vertices**: the surface that cuts off all corners of the polyhedra. -/
def vertexLink : G.Surface where
  count _ := 2
  arc := cornerArc G
  count_flip _ := rfl
  arc_arc := cornerArc_cornerArc G
  arc_ne := cornerArc_ne G
  sameCycle_arc := by
    rintro ⟨d, i⟩
    fin_cases i
    · exact ⟨-1, by simp [cornerArc]⟩
    · exact ⟨1, by simp [cornerArc]⟩
  passes_arc := passes_cornerArc G
  count_glue _ := rfl
  arc_glue := by
    rintro ⟨d, i⟩ h
    fin_cases i
    · exact congrArg (fun e => (⟨e, 0⟩ : Crossing fun _ : D => 2)) (G.next_glue h)
    · refine congrArg (fun e => (⟨e, 1⟩ : Crossing fun _ : D => 2)) ?_
      rw [Equiv.symm_apply_eq]
      exact (G.next_glue_next d h).symm

end Published3.PolyhedralGluing
