/-
Closed triangulated surfaces of Euler characteristic two are combinatorial spheres.
-/
import Canon.Lemmas.Geometry.CirclePattern.Sphere
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Triangulated surfaces of Euler characteristic two

A finite set of triangles forming a connected closed surface with `F + 4 = 2 V` is orientable: the
kernel of the transpose of its second coboundary over the rationals is not zero, as the first
coboundary alone has rank `V - 1`.  So it is a combinatorial sphere.

## Main results

* `CirclePattern.exists_sphere_of_closedSurface`
-/

open Finset

noncomputable section

namespace CirclePattern

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A connected closed surface made of a finite set of triangles. -/
structure IsClosedSurface (T : Finset (Finset V)) : Prop where
  card_eq_three : ∀ t ∈ T, t.card = 3
  two : ∀ t ∈ T, ∀ u ∈ t, ∀ v ∈ t, u ≠ v → ({s ∈ T | u ∈ s ∧ v ∈ s} : Finset (Finset V)).card = 2
  exists_mem : ∀ v, ∃ t ∈ T, v ∈ t
  link : ∀ v, ∀ s ∈ T, ∀ t ∈ T, v ∈ s → v ∈ t → Relation.ReflTransGen
    (fun x y => x ∈ T ∧ y ∈ T ∧ v ∈ x ∧ v ∈ y ∧ ∃ w, w ≠ v ∧ w ∈ x ∧ w ∈ y) s t
  connected : ∀ u v, Relation.ReflTransGen (fun x y => ∃ t ∈ T, x ∈ t ∧ y ∈ t) u v

namespace IsClosedSurface

variable {T : Finset (Finset V)} (h : IsClosedSurface T)
include h

omit [Fintype V] in
/-- The corners of a triangle in some order. -/
theorem exists_corner (t : T) :
    ∃ c : Fin 3 → V, Function.Injective c ∧ univ.image c = t.1 := by
  let e := (t.1.equivFinOfCardEq (h.card_eq_three _ t.2)).symm
  refine ⟨fun k => (e k).1, fun a b hab => e.injective (Subtype.ext hab), ?_⟩
  ext v
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ => hk ▸ (e k).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩⟩

omit [Fintype V] in
/-- A function of the triangles that agrees across edges is constant. -/
theorem eq_of_forall_adjacent {β : Type*} (g : T → β)
    (hg : ∀ s t : T, ∀ u ∈ s.1, u ∈ t.1 → ∀ v ∈ s.1, v ∈ t.1 → u ≠ v → g s = g t) (s t : T) :
    g s = g t := by
  have star : ∀ v (s t : T), v ∈ s.1 → v ∈ t.1 → g s = g t := fun v s t hs ht => by
    suffices ∀ y, Relation.ReflTransGen
        (fun x y => x ∈ T ∧ y ∈ T ∧ v ∈ x ∧ v ∈ y ∧ ∃ w, w ≠ v ∧ w ∈ x ∧ w ∈ y) s.1 y →
        ∀ hy : y ∈ T, g s = g ⟨y, hy⟩ from this t.1 (h.link v _ s.2 _ t.2 hs ht) t.2
    intro y hy
    induction hy with
    | refl => exact fun _ => rfl
    | tail _ hst ih =>
      obtain ⟨hx, -, hvx, hvy, w, hw, hwx, hwy⟩ := hst
      exact fun hy => (ih hx).trans (hg ⟨_, hx⟩ ⟨_, hy⟩ v hvx hvy w hwx hwy hw.symm)
  obtain ⟨a, ha⟩ : s.1.Nonempty := card_pos.1 (by rw [h.card_eq_three _ s.2]; norm_num)
  obtain ⟨b, hb⟩ : t.1.Nonempty := card_pos.1 (by rw [h.card_eq_three _ t.2]; norm_num)
  suffices ∀ b, Relation.ReflTransGen (fun x y => ∃ t ∈ T, x ∈ t ∧ y ∈ t) a b →
      ∀ t : T, b ∈ t.1 → g s = g t from this b (h.connected a b) t hb
  intro b hab
  induction hab with
  | refl => exact fun t ht => star a s t ha ht
  | tail _ hst ih =>
    obtain ⟨r, hr, hx, hy⟩ := hst
    exact fun t ht => (ih ⟨r, hr⟩ hx).trans (star _ ⟨r, hr⟩ t hy ht)

end IsClosedSurface

/-- An edge read from `u` to `v`. -/
private def readEdge {A : Type*} [AddCommGroup A] {p : V → V → Prop} [DecidableRel p]
    (w : {e : V × V // p e.1 e.2} → A) (u v : V) : A :=
  if huv : p u v then w ⟨(u, v), huv⟩ else if hvu : p v u then -w ⟨(v, u), hvu⟩ else 0

variable {T : Finset (Finset V)} {r : V → ℕ}

/-- The edges, each written upwards in the numbering `r`. -/
private abbrev IsEdge (T : Finset (Finset V)) (r : V → ℕ) (u v : V) : Prop :=
  r u < r v ∧ ∃ t ∈ T, u ∈ t ∧ v ∈ t

/-- The edges as a type. -/
private abbrev Edge (T : Finset (Finset V)) (r : V → ℕ) : Type _ :=
  {e : V × V // IsEdge T r e.1 e.2}

/-- The second coboundary. -/
private def coboundary (k : Type*) [Field k] (c : T → Fin 3 → V) :
    (Edge T r → k) →ₗ[k] (T → k) where
  toFun w t := ∑ i, readEdge (p := IsEdge T r) w (c t i) (c t (i + 1))
  map_add' w w' := funext fun t => by
    simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [readEdge]
    split_ifs <;> simp [add_comm]
  map_smul' a w := funext fun t => by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [readEdge]
    split_ifs <;> simp

/-- The direction in which a triangle runs along an edge. -/
private def sense (k : Type*) [Field k] (c : T → Fin 3 → V) (e : Edge T r) (t : T) : k :=
  ∑ i, if c t i = e.1.1 ∧ c t (i + 1) = e.1.2 then 1 else
    if c t i = e.1.2 ∧ c t (i + 1) = e.1.1 then -1 else 0

omit [Fintype V] in
/-- The matrix of the second coboundary. -/
private theorem coboundary_single {k : Type*} [Field k] (c : T → Fin 3 → V) (e : Edge T r)
    (t : T) : coboundary k c (Pi.single e 1) t = sense k c e t := by
  show ∑ i, readEdge (p := IsEdge T r) (Pi.single e (1 : k)) (c t i) (c t (i + 1)) = sense k c e t
  rw [sense]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨⟨x, y⟩, hxy⟩ := e
  simp only [readEdge, Pi.single_apply, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h1 : IsEdge T r (c t i) (c t (i + 1))
  · rw [dif_pos h1]
    have h2 : ¬(c t i = y ∧ c t (i + 1) = x) := fun ⟨a, b⟩ => by
      rw [a, b] at h1
      exact lt_asymm h1.1 hxy.1
    simp [h2]
  · rw [dif_neg h1]
    have h3 : ¬(c t i = x ∧ c t (i + 1) = y) := fun ⟨a, b⟩ => h1 (by rw [a, b]; exact hxy)
    by_cases h2 : IsEdge T r (c t (i + 1)) (c t i)
    · rw [dif_pos h2]
      simp only [if_neg h3]
      by_cases h4 : c t i = y ∧ c t (i + 1) = x
      · simp [h4]
      · simp [h4, show ¬(c t (i + 1) = x ∧ c t i = y) from fun ⟨a, b⟩ => h4 ⟨b, a⟩]
    · rw [dif_neg h2]
      have h4 : ¬(c t i = y ∧ c t (i + 1) = x) := fun ⟨a, b⟩ => h2 (by rw [a, b]; exact hxy)
      simp [h3, h4]

variable {c : T → Fin 3 → V} (h : IsClosedSurface T) (hc : ∀ t, Function.Injective (c t))
  (hct : ∀ t, univ.image (c t) = t.1)

omit [Fintype V] in
include hct in
/-- The corners of a triangle are its vertices. -/
private theorem mem_iff (t : T) (v : V) : v ∈ t.1 ↔ ∃ i, c t i = v := by
  rw [← hct t]
  simp

omit [Fintype V] in
include hc hct in
/-- The sense is a sign on the two triangles of an edge and zero elsewhere. -/
private theorem sense_eq {k : Type*} [Field k] (e : Edge T r) (t : T) :
    (e.1.1 ∈ t.1 ∧ e.1.2 ∈ t.1 → (sense k c e t = 1 ∧ ∃ i, c t i = e.1.1 ∧ c t (i + 1) = e.1.2) ∨
      (sense k c e t = -1 ∧ ∃ i, c t i = e.1.2 ∧ c t (i + 1) = e.1.1)) ∧
    (¬(e.1.1 ∈ t.1 ∧ e.1.2 ∈ t.1) → sense k c e t = 0) := by
  have hne : e.1.1 ≠ e.1.2 := fun he => (he ▸ e.2.1 : r e.1.2 < r e.1.2).ne rfl
  constructor
  · rintro ⟨hu, hv⟩
    obtain ⟨i, hi⟩ := (mem_iff hct t _).1 hu
    obtain ⟨j, hj⟩ := (mem_iff hct t _).1 hv
    have hij : i ≠ j := fun he => hne (by rw [← hi, ← hj, he])
    have h3 : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
    rcases h3 i j hij with rfl | rfl
    · refine Or.inl ⟨?_, i, hi, hj⟩
      rw [sense, sum_eq_single i]
      · rw [if_pos ⟨hi, hj⟩]
      · intro l _ hl
        have e1 : ¬(c t l = e.1.1 ∧ c t (l + 1) = e.1.2) := fun ⟨a, _⟩ =>
          hl (hc t (a.trans hi.symm))
        have e2 : ¬(c t l = e.1.2 ∧ c t (l + 1) = e.1.1) := fun ⟨a, b⟩ => by
          have x1 := hc t (a.trans hj.symm)
          have x2 := hc t (b.trans hi.symm)
          subst x1
          revert x2
          fin_cases i <;> decide
        rw [if_neg e1, if_neg e2]
      · simp
    · refine Or.inr ⟨?_, j, hj, hi⟩
      rw [sense, sum_eq_single j]
      · rw [if_neg fun ⟨a, _⟩ => hne (a.symm.trans hj), if_pos ⟨hj, hi⟩]
      · intro l _ hl
        have e1 : ¬(c t l = e.1.1 ∧ c t (l + 1) = e.1.2) := fun ⟨a, b⟩ => by
          have x1 := hc t (a.trans hi.symm)
          have x2 := hc t (b.trans hj.symm)
          subst x1
          revert x2
          fin_cases j <;> decide
        have e2 : ¬(c t l = e.1.2 ∧ c t (l + 1) = e.1.1) := fun ⟨a, _⟩ =>
          hl (hc t (a.trans hj.symm))
        rw [if_neg e1, if_neg e2]
      · simp
  · intro hnot
    refine sum_eq_zero fun i _ => ?_
    rw [if_neg fun ⟨a, b⟩ => hnot ⟨(mem_iff hct t _).2 ⟨_, a⟩, (mem_iff hct t _).2 ⟨_, b⟩⟩,
      if_neg fun ⟨a, b⟩ => hnot ⟨(mem_iff hct t _).2 ⟨_, b⟩, (mem_iff hct t _).2 ⟨_, a⟩⟩]

omit [Fintype V] in
/-- Two weights that cancel against signs have equal squares. -/
private theorem sq_eq_of_add {k : Type*} [Field k] {σ σ' a b : k} (hσ : σ = 1 ∨ σ = -1)
    (hσ' : σ' = 1 ∨ σ' = -1) (hsum : a * σ + b * σ' = 0) : a ^ 2 = b ^ 2 := by
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
  exacts [by linear_combination (a - b) * hsum, by linear_combination (a + b) * hsum,
    by linear_combination -(a + b) * hsum, by linear_combination -(a - b) * hsum]

omit [Fintype V] in
include h hc hct in
/-- Weights of the triangles that cancel at every edge have equal squares. -/
private theorem sq_eq_of_mem_ker {k : Type*} [Field k] (hr : Function.Injective r) {ψ : T → k}
    (hψ : ∀ e : Edge T r, ∑ t, ψ t * sense k c e t = 0) (s t : T) : ψ s ^ 2 = ψ t ^ 2 := by
  refine h.eq_of_forall_adjacent (fun t => ψ t ^ 2) (fun s t u hus hut v hvs hvt huv => ?_) s t
  rcases eq_or_ne s t with rfl | hst
  · rfl
  wlog hlt : r u < r v generalizing u v
  · exact this v hvs hvt u hus hut huv.symm
      (lt_of_le_of_ne (le_of_not_gt hlt) (hr.ne huv.symm))
  let e : Edge T r := ⟨(u, v), hlt, s.1, s.2, hus, hvs⟩
  have htwo : (univ.filter fun x : T => u ∈ x.1 ∧ v ∈ x.1) = {s, t} := by
    refine (eq_of_subset_of_card_le (by simp [insert_subset_iff, hus, hut, hvs, hvt]) ?_).symm
    rw [card_pair hst, ← h.two s.1 s.2 u hus v hvs huv]
    refine le_of_eq (card_bij (fun x _ => x.1) (fun x hx => ?_)
      (fun x _ y _ hxy => Subtype.ext hxy) fun x hx => ?_)
    · simpa [x.2] using hx
    · simp only [mem_filter] at hx
      exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩
  have hsum := hψ e
  rw [← sum_filter_of_ne (p := fun x : T => u ∈ x.1 ∧ v ∈ x.1) fun x _ hx => by
    by_contra hnot
    exact hx (by rw [(sense_eq hc hct e x).2 hnot, mul_zero]), htwo, sum_pair hst] at hsum
  exact sq_eq_of_add (((sense_eq hc hct e s).1 ⟨hus, hvs⟩).imp And.left And.left)
    (((sense_eq hc hct e t).1 ⟨hut, hvt⟩).imp And.left And.left) hsum

include h hc hct in
/-- The rank of the second coboundary is at most that of the edges less that of the first. -/
private theorem finrank_range_coboundary_le [Nonempty V] (hr : Function.Injective r)
    (k : Type) [Field k] :
    Module.finrank k (LinearMap.range (coboundary k c : (Edge T r → k) →ₗ[k] (T → k))) +
      Fintype.card V ≤ Fintype.card (Edge T r) + 1 := by
  let d₀ : (V → k) →ₗ[k] (Edge T r → k) :=
    { toFun := fun f e => f e.1.2 - f e.1.1
      map_add' := fun f g => funext fun e => by simp; ring
      map_smul' := fun a f => funext fun e => by simp; ring }
  have hread : ∀ (f : V → k), ∀ t ∈ T, ∀ u ∈ t, ∀ v ∈ t, u ≠ v →
      readEdge (p := IsEdge T r) (d₀ f) u v = f v - f u := fun f t ht u hu v hv huv => by
    rcases lt_or_gt_of_ne (hr.ne huv) with hlt | hlt
    · simp [readEdge, dif_pos (show IsEdge T r u v from ⟨hlt, t, ht, hu, hv⟩), d₀]
    · simp [readEdge, dif_neg (fun hh : IsEdge T r u v => lt_asymm hh.1 hlt),
        dif_pos (show IsEdge T r v u from ⟨hlt, t, ht, hv, hu⟩), d₀]
  have hle : LinearMap.range d₀ ≤
      LinearMap.ker (coboundary k c : (Edge T r → k) →ₗ[k] (T → k)) := by
    rintro _ ⟨f, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun t => ?_)
    show ∑ i, readEdge (p := IsEdge T r) (d₀ f) (c t i) (c t (i + 1)) = 0
    rw [Finset.sum_congr rfl fun i _ => hread f t.1 t.2 _ ((mem_iff hct t _).2 ⟨_, rfl⟩) _
      ((mem_iff hct t _).2 ⟨_, rfl⟩) ((hc t).ne (by fin_cases i <;> decide)),
      Fin.sum_univ_three]
    simp only [Fin.reduceAdd]
    ring
  have hker : Module.finrank k (LinearMap.ker d₀) = 1 := by
    have heq : LinearMap.ker d₀ = k ∙ (fun _ => (1 : k)) := by
      refine le_antisymm (fun f hf => ?_) ?_
      · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
        have hconst : ∀ v, f v = f v₀ := fun v => by
          induction h.connected v₀ v with
          | refl => rfl
          | @tail x y _ hst ih =>
            obtain ⟨t, ht, hx, hy⟩ := hst
            rcases eq_or_ne x y with rfl | hxy
            · exact ih
            have h0 := hread f t ht x hx y hy hxy
            rw [LinearMap.mem_ker.1 hf] at h0
            simp [readEdge] at h0
            exact (sub_eq_zero.1 h0.symm).trans ih
        exact Submodule.mem_span_singleton.2 ⟨f v₀, funext fun v => by simp [hconst v]⟩
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        exact funext fun e => by simp [d₀]
    rw [heq, finrank_span_singleton]
    exact fun h0 => one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have h0 := d₀.finrank_range_add_finrank_ker
  have h1 := (coboundary k c : (Edge T r → k) →ₗ[k] (T → k)).finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_mono hle
  simp only [Module.finrank_fintype_fun_eq_card, hker] at h0 h1
  omega

/-- The kernel of the transpose of a map of function spaces has complementary dimension. -/
private theorem finrank_transpose {k : Type*} [Field k] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (L : (ι → k) →ₗ[k] (κ → k)) :
    ∃ L' : (κ → k) →ₗ[k] (ι → k),
      (∀ ψ i, L' ψ i = ∑ j, ψ j * L (Pi.single i 1) j) ∧
      Module.finrank k (LinearMap.range L) + Module.finrank k (LinearMap.ker L') =
        Fintype.card κ := by
  classical
  refine ⟨(LinearMap.toMatrix' L).transpose.mulVecLin, fun ψ i => ?_, ?_⟩
  · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      LinearMap.toMatrix'_apply]
    exact sum_congr rfl fun j _ => by
      rw [mul_comm]
  · have h1 : Module.finrank k (LinearMap.range L) =
        Module.finrank k (LinearMap.range (LinearMap.toMatrix' L).transpose.mulVecLin) := by
      rw [← Matrix.rank, Matrix.rank_transpose, Matrix.rank]
      conv_lhs => rw [← Matrix.toLin'_toMatrix' L]
      rfl
    rw [h1, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

include h hc hct in
/-- An edge has two triangles and a triangle three edges. -/
private theorem card_edge (hr : Function.Injective r) :
    2 * Fintype.card (Edge T r) = 3 * Fintype.card T := by
  classical
  have hmem : ∀ t i, c t i ∈ t.1 := fun t i => (mem_iff hct t _).2 ⟨i, rfl⟩
  have hne : ∀ (d : T × Fin 3), c d.1 d.2 ≠ c d.1 (d.2 + 1) := fun d =>
    (hc d.1).ne (by generalize d.2 = i; fin_cases i <;> decide)
  let ε : T × Fin 3 → Edge T r := fun d =>
    if hlt : r (c d.1 d.2) < r (c d.1 (d.2 + 1)) then
      ⟨(c d.1 d.2, c d.1 (d.2 + 1)), hlt, d.1.1, d.1.2, hmem _ _, hmem _ _⟩
    else ⟨(c d.1 (d.2 + 1), c d.1 d.2), lt_of_le_of_ne (not_lt.1 hlt) (hr.ne (hne d).symm),
      d.1.1, d.1.2, hmem _ _, hmem _ _⟩
  have hfib : ∀ e : Edge T r, ({d | ε d = e} : Finset (T × Fin 3)).card = 2 := fun e => by
    have huv : e.1.1 ≠ e.1.2 := fun he => (he ▸ e.2.1 : r e.1.2 < r e.1.2).ne rfl
    obtain ⟨t, ht, hu, hv⟩ := e.2.2
    rw [← h.two t ht _ hu _ hv huv]
    refine card_bij (fun d _ => d.1.1) (fun d hd => ?_) (fun d hd d' hd' he => ?_) fun x hx => ?_
    · simp only [mem_filter, mem_univ, true_and] at hd ⊢
      subst hd
      simp only [ε]
      split_ifs <;> exact ⟨d.1.2, hmem _ _, hmem _ _⟩
    · simp only [mem_filter, mem_univ, true_and] at hd hd'
      obtain ⟨x, i⟩ := d
      obtain ⟨y, j⟩ := d'
      obtain rfl : x = y := Subtype.ext he
      have hcases : (c x i = c x j ∧ c x (i + 1) = c x (j + 1)) ∨
          (c x i = c x (j + 1) ∧ c x (i + 1) = c x j) := by
        have h' := congrArg Subtype.val (hd.trans hd'.symm)
        simp only [ε] at h'
        split_ifs at h' <;> simp only [Prod.mk.injEq] at h' <;> tauto
      rcases hcases with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rw [hc x h1]
      · have h3 : ∀ a b : Fin 3, ¬(a = b + 1 ∧ a + 1 = b) := by decide
        exact absurd ⟨hc x h1, hc x h2⟩ (h3 i j)
    · simp only [mem_filter] at hx
      rcases (sense_eq (k := ℚ) hc hct e ⟨x, hx.1⟩).1 hx.2 with
        ⟨-, i, h1, h2⟩ | ⟨-, i, h1, h2⟩
      · refine ⟨(⟨x, hx.1⟩, i), mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
        simp only [ε, h1, h2, e.2.1, dite_true]
      · refine ⟨(⟨x, hx.1⟩, i), mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
        simp only [ε, h1, h2, lt_asymm e.2.1, dite_false]
  have := card_eq_sum_card_fiberwise (f := ε) (s := univ) (t := univ) fun d _ => mem_univ _
  rw [sum_congr rfl fun e _ => hfib e, sum_const, card_univ, card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul] at this
  omega

include h hc hct in
/-- An orientation: corners in a cyclic order such that neighbours run oppositely. -/
private theorem exists_oriented [Nonempty V] (hr : Function.Injective r)
    (heuler : Fintype.card T + 4 = 2 * Fintype.card V) :
    ∃ c' : T → Fin 3 → V, (∀ t, Function.Injective (c' t)) ∧
      (∀ t, univ.image (c' t) = t.1) ∧
      ∀ s t i j, s ≠ t → c' s i = c' t j → c' s (i + 1) ≠ c' t (j + 1) := by
  classical
  have hcount := card_edge h hc hct hr
  have hrk := finrank_range_coboundary_le h hc hct hr ℚ
  obtain ⟨L', hL', hdim⟩ := finrank_transpose (coboundary ℚ c :
    (Edge T r → ℚ) →ₗ[ℚ] (T → ℚ))
  simp only [coboundary_single] at hL'
  obtain ⟨ψ, hψ, hψ0⟩ : ∃ ψ ∈ LinearMap.ker L', ψ ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => ?_
    rw [hbot, finrank_bot] at hdim
    omega
  have hker : ∀ e : Edge T r, ∑ t, ψ t * sense ℚ c e t = 0 := fun e =>
    (hL' ψ e).symm.trans (congrFun (LinearMap.mem_ker.1 hψ) e)
  have hsq := sq_eq_of_mem_ker h hc hct hr hker
  have hne : ∀ t, ψ t ≠ 0 := fun t h0 => hψ0 (funext fun s => by
    have := hsq s t
    rw [h0, zero_pow two_ne_zero] at this
    exact eq_zero_of_pow_eq_zero this)
  let c' : T → Fin 3 → V := fun t i => if 0 < ψ t then c t i else c t (-i)
  refine ⟨c', fun t a b hab => ?_, fun t => ?_, fun s t i j hst hi hi' => ?_⟩
  · by_cases hp : 0 < ψ t <;> simp only [c', hp, if_true, if_false] at hab
    · exact hc t hab
    · exact neg_injective (hc t hab)
  · rw [← hct t]
    ext v
    by_cases hp : 0 < ψ t <;> simp only [c', hp, if_true, if_false, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨-i, hi⟩, fun ⟨i, hi⟩ => ⟨-i, by rwa [neg_neg]⟩⟩
  · -- the edge of the dart and its two triangles
    set u := c' s i with hu
    set v := c' s (i + 1) with hv
    have hmem : ∀ x l, c' x l ∈ x.1 := fun x l => by
      by_cases hp : 0 < ψ x <;> simp only [c', hp, if_true, if_false] <;>
        exact (mem_iff hct x _).2 ⟨_, rfl⟩
    have huv : u ≠ v := fun e => by
      by_cases hp : 0 < ψ s <;> simp only [hu, hv, c', hp, if_true, if_false] at e <;>
        · have := hc s e
          revert this
          fin_cases i <;> decide
    -- the sense of a dart in the new order
    have key : ∀ (x : T) (l : Fin 3) (e : Edge T r),
        (c' x l = e.1.1 ∧ c' x (l + 1) = e.1.2 → 0 < ψ x * sense ℚ c e x) ∧
        (c' x l = e.1.2 ∧ c' x (l + 1) = e.1.1 → ψ x * sense ℚ c e x < 0) := fun x l e => by
      have hne' : e.1.1 ≠ e.1.2 := fun he => (he ▸ e.2.1 : r e.1.2 < r e.1.2).ne rfl
      have hfour : ∀ i₁ l : Fin 3, ¬(l = i₁ + 1 ∧ l + 1 = i₁) ∧ ¬(-l = i₁ ∧ -(l + 1) = i₁ + 1) := by
        decide
      rcases lt_or_gt_of_ne (hne x) with hp | hp <;>
        simp only [c', hp, not_lt.2 hp.le, if_true, if_false]
      · refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩ <;>
          rcases (sense_eq (k := ℚ) hc hct e x).1
            ⟨(mem_iff hct x _).2 (by first | exact ⟨_, a⟩ | exact ⟨_, b⟩),
            (mem_iff hct x _).2 (by first | exact ⟨_, b⟩ | exact ⟨_, a⟩)⟩ with
          ⟨hs, i₁, p, q⟩ | ⟨hs, i₁, p, q⟩
        · exact absurd ⟨hc x (a.trans p.symm), hc x (b.trans q.symm)⟩ (hfour i₁ l).2
        · rw [hs]; linarith
        · rw [hs]; linarith
        · exact absurd ⟨hc x (a.trans p.symm), hc x (b.trans q.symm)⟩ (hfour i₁ l).2
      · refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩ <;>
          rcases (sense_eq (k := ℚ) hc hct e x).1
            ⟨(mem_iff hct x _).2 (by first | exact ⟨_, a⟩ | exact ⟨_, b⟩),
            (mem_iff hct x _).2 (by first | exact ⟨_, b⟩ | exact ⟨_, a⟩)⟩ with
          ⟨hs, i₁, p, q⟩ | ⟨hs, i₁, p, q⟩
        · rw [hs]; linarith
        · exact absurd ⟨hc x (a.trans q.symm), hc x (b.trans p.symm)⟩ (hfour i₁ l).1
        · exact absurd ⟨hc x (a.trans q.symm), hc x (b.trans p.symm)⟩ (hfour i₁ l).1
        · rw [hs]; linarith
    have hfin : ∀ e : Edge T r, (u = e.1.1 ∧ v = e.1.2) ∨ (u = e.1.2 ∧ v = e.1.1) → False := by
      intro e he
      have hsu : u ∈ s.1 := hmem s i
      have hsv : v ∈ s.1 := hmem s (i + 1)
      have htu : u ∈ t.1 := hi ▸ hmem t j
      have htv : v ∈ t.1 := hi' ▸ hmem t (j + 1)
      have hthree : ∀ x : T, x ≠ s → x ≠ t → sense ℚ c e x = 0 := fun x hxs hxt => by
        refine (sense_eq hc hct e x).2 fun hx => ?_
        have hx' : u ∈ x.1 ∧ v ∈ x.1 := by
          rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
          · exact hx
          · exact ⟨hx.2, hx.1⟩
        have hsub : ({x.1, s.1, t.1} : Finset (Finset V)) ⊆ {y ∈ T | u ∈ y ∧ v ∈ y} := by
          simp [insert_subset_iff, x.2, s.2, t.2, hx'.1, hx'.2, hsu, hsv, htu, htv]
        have := card_le_card hsub
        rw [h.two s.1 s.2 u hsu v hsv huv, card_insert_of_notMem (by
          simp [Subtype.coe_injective.ne hxs, Subtype.coe_injective.ne hxt]),
          card_pair (Subtype.coe_injective.ne hst)] at this
        omega
      have hsum := hker e
      rw [Fintype.sum_eq_add s t hst fun x hx => by rw [hthree x hx.1 hx.2, mul_zero]] at hsum
      rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := (key s i e).1 ⟨ha, hb⟩
        have := (key t j e).1 ⟨hi ▸ ha, hi' ▸ hb⟩
        linarith
      · have := (key s i e).2 ⟨ha, hb⟩
        have := (key t j e).2 ⟨hi ▸ ha, hi' ▸ hb⟩
        linarith
    rcases lt_or_gt_of_ne (hr.ne huv) with hlt | hlt
    · exact hfin ⟨(u, v), hlt, s.1, s.2, hmem s i, hmem s (i + 1)⟩ (Or.inl ⟨rfl, rfl⟩)
    · exact hfin ⟨(v, u), hlt, s.1, s.2, hmem s (i + 1), hmem s i⟩ (Or.inr ⟨rfl, rfl⟩)

/-- **Spheres.**  A connected closed triangulated surface of Euler characteristic two is a
combinatorial sphere, with simple darts. -/
theorem exists_sphere_of_closedSurface [Nonempty V] {T : Finset (Finset V)}
    (h : IsClosedSurface T) (heuler : T.card + 4 = 2 * Fintype.card V) :
    ∃ S : Sphere V T, Function.Injective (fun d => (S.tail d, S.head d)) ∧
      ∀ t, univ.image (S.corner t) = t.1 := by
  rw [← Fintype.card_coe] at heuler
  classical
  let r : V → ℕ := fun v => Fintype.equivFin V v
  have hr : Function.Injective r := fun a b hab =>
    (Fintype.equivFin V).injective (Fin.ext hab)
  choose c₀ hc₀ hct₀ using h.exists_corner
  obtain ⟨c, hc, hct, hor⟩ := exists_oriented h hc₀ hct₀ hr heuler
  have hmem : ∀ t i, c t i ∈ t.1 := fun t i => (mem_iff hct t _).2 ⟨i, rfl⟩
  have hne : ∀ (d : T × Fin 3), c d.1 d.2 ≠ c d.1 (d.2 + 1) := fun d e => by
    have := hc d.1 e
    revert this
    generalize d.2 = i
    fin_cases i <;> decide
  have hsimple : ∀ d e : T × Fin 3, c d.1 d.2 = c e.1 e.2 →
      c d.1 (d.2 + 1) = c e.1 (e.2 + 1) → d = e := fun d e h1 h2 => by
    by_cases hs : d.1 = e.1
    · exact Prod.ext hs (hc e.1 (hs ▸ h1))
    · exact absurd h2 (hor _ _ _ _ hs h1)
  have hmate : ∀ d : T × Fin 3, ∃ e : T × Fin 3,
      c e.1 e.2 = c d.1 (d.2 + 1) ∧ c e.1 (e.2 + 1) = c d.1 d.2 := fun d => by
    have h2 := h.two d.1.1 d.1.2 _ (hmem d.1 d.2) _ (hmem d.1 (d.2 + 1)) (hne d)
    obtain ⟨s, hs, hsne⟩ := exists_mem_ne (s := {s ∈ T | c d.1 d.2 ∈ s ∧ c d.1 (d.2 + 1) ∈ s})
      (by omega) d.1.1
    rw [mem_filter] at hs
    obtain ⟨i, hi⟩ := (mem_iff hct ⟨s, hs.1⟩ _).1 hs.2.1
    obtain ⟨j, hj⟩ := (mem_iff hct ⟨s, hs.1⟩ _).1 hs.2.2
    have h3 : ∀ a b : Fin 3, a = b ∨ b = a + 1 ∨ a = b + 1 := by decide
    rcases h3 i j with rfl | rfl | rfl
    · exact absurd (hi.symm.trans hj) (hne d)
    · exact absurd hj.symm (hor d.1 ⟨s, hs.1⟩ d.2 i (fun e => hsne (by rw [e])) hi.symm)
    · exact ⟨(⟨s, hs.1⟩, j), hj, hi⟩
  choose mate hm1 hm2 using hmate
  have hmm : ∀ d, mate (mate d) = d := fun d =>
    hsimple _ _ ((hm1 _).trans (hm2 d)) ((hm2 _).trans (hm1 d))
  let rot : T × Fin 3 → T × Fin 3 := fun d => ((mate d).1, (mate d).2 + 1)
  have hrot : ∀ d, c (rot d).1 (rot d).2 = c d.1 d.2 := hm2
  let P : Equiv.Perm (T × Fin 3) :=
    { toFun := rot
      invFun := fun d => mate (d.1, d.2 - 1)
      left_inv := fun d => by simp [rot, hmm]
      right_inv := fun d => by simp [rot, hmm] }
  have hcycle : ∀ d e : T × Fin 3, c d.1 d.2 = c e.1 e.2 → ∃ n : ℕ, rot^[n] d = e := by
    intro d e hde
    set v := c d.1 d.2 with hv
    suffices ∀ y, Relation.ReflTransGen
        (fun x y => x ∈ T ∧ y ∈ T ∧ v ∈ x ∧ v ∈ y ∧ ∃ w, w ≠ v ∧ w ∈ x ∧ w ∈ y) d.1.1 y →
        ∀ e : T × Fin 3, e.1.1 = y → c e.1 e.2 = v → P.SameCycle d e by
      have hr' := this e.1.1 (h.link v _ d.1.2 _ e.1.2 (hmem _ _) (hde ▸ hmem e.1 e.2)) e rfl
        hde.symm
      obtain ⟨n, hn⟩ := hr'.exists_nat_pow_eq
      exact ⟨n, by rw [Equiv.Perm.coe_pow] at hn; exact hn⟩
    intro y hy
    induction hy with
    | refl =>
      intro e he hev
      have h1 : e.1 = d.1 := Subtype.ext he
      rw [show e = d from
        Prod.ext h1 (hc d.1 ((congrArg (fun x => c x e.2) h1).symm.trans (hev.trans hv)))]
    | @tail x y _ hst ih =>
      obtain ⟨hx, -, hvx, -, w, hw, hwx, hwy⟩ := hst
      rintro ⟨e₁, e₂⟩ hey hev
      obtain ⟨k, hk⟩ := (mem_iff hct ⟨x, hx⟩ _).1 hvx
      have h1 := ih (⟨x, hx⟩, k) rfl hk
      subst hey
      rcases eq_or_ne x e₁.1 with hxy | hxy
      · subst hxy
        rwa [show (⟨e₁.1, hx⟩, k) = (e₁, e₂) from Prod.ext rfl (hc e₁ (hk.trans hev.symm))] at h1
      obtain ⟨l, hl⟩ := (mem_iff hct ⟨x, hx⟩ _).1 hwx
      obtain ⟨m, hmw⟩ := (mem_iff hct e₁ _).1 hwy
      refine h1.trans ?_
      have h3 : ∀ a b : Fin 3, a = b ∨ b = a + 1 ∨ a = b + 1 := by decide
      rcases h3 k l with rfl | rfl | rfl
      · exact absurd (hl.symm.trans hk) hw
      · rcases h3 e₂ m with rfl | rfl | rfl
        · exact absurd (hmw.symm.trans hev) hw
        · exact absurd (hl.trans hmw.symm) (hor ⟨x, hx⟩ e₁ k e₂
            (fun he => hxy (congrArg Subtype.val he)) (hk.trans hev.symm))
        · refine ⟨1, ?_⟩
          have hmx : mate (⟨x, hx⟩, k) = (e₁, m) :=
            hsimple _ _ ((hm1 _).trans (hl.trans hmw.symm)) ((hm2 _).trans (hk.trans hev.symm))
          show rot (⟨x, hx⟩, k) = (e₁, m + 1)
          simp [rot, hmx]
      · rcases h3 e₂ m with rfl | rfl | rfl
        · exact absurd (hmw.symm.trans hev) hw
        · refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
          have hme : mate (e₁, e₂) = (⟨x, hx⟩, l) :=
            hsimple _ _ ((hm1 _).trans (hmw.trans hl.symm)) ((hm2 _).trans (hev.trans hk.symm))
          show rot (e₁, e₂) = (⟨x, hx⟩, l + 1)
          simp [rot, hme]
        · exact absurd (hk.trans hev.symm) (hor ⟨x, hx⟩ e₁ l m
            (fun he => hxy (congrArg Subtype.val he)) (hl.trans hmw.symm))
  refine ⟨{ corner := c, mate := mate, corner_injective := hc, mate_mate := hmm
            corner_mate := hm1, cycle := hcycle
            exists_corner := fun v => ?_, connected := fun v w => ?_, euler := heuler },
    fun d e hde => hsimple d e (congrArg Prod.fst hde) (congrArg Prod.snd hde), hct⟩
  · obtain ⟨t, ht, hv⟩ := h.exists_mem v
    obtain ⟨i, hi⟩ := (mem_iff hct ⟨t, ht⟩ _).1 hv
    exact ⟨(⟨t, ht⟩, i), hi⟩
  · induction h.connected v w with
    | refl => exact .refl
    | @tail x y _ hst ih =>
      obtain ⟨t, ht, hx, hy⟩ := hst
      obtain ⟨i, hi⟩ := (mem_iff hct ⟨t, ht⟩ _).1 hx
      obtain ⟨j, hj⟩ := (mem_iff hct ⟨t, ht⟩ _).1 hy
      have h3 : ∀ a b : Fin 3, a = b ∨ b = a + 1 ∨ a = b + 1 := by decide
      rcases h3 i j with rfl | rfl | rfl
      · rwa [← hj, hi]
      · exact ih.tail ⟨(⟨t, ht⟩, i), hi, hj⟩
      · exact ih.tail ⟨mate (⟨t, ht⟩, j), (hm1 _).trans hi, (hm2 _).trans hj⟩

end CirclePattern
