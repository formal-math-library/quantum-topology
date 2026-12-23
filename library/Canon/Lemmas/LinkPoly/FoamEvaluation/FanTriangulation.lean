/-
Triangulations made of fans about centres.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHandSides
import Mathlib.Data.Fintype.EquivFin

/-!
# Triangulations made of fans

The last vertex of every triangle is the centre of its fan and the first two are a step of the rim
of the fan.  If no centre is on a rim and every rim closes up, the spokes are regular edges and the
other edges are those of steps of rims, so only these have to be looked at.

* `GlFoam.IsFanTriangulation`: the triangulation consists of fans with closed rims.
* `GlFoam.IsFanTriangulation.edgeShape_of_rims`: every edge is that of a foam if those of the rims
  are.
* `GlFoam.edgeShape_of_balance`: an edge with two or three sides whose labels balance.
-/

namespace GlFoam

open Triangulation

variable {T : ℕ} (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ) (label : Fin T → ℕ)

/-- The triangles are those of fans with closed rims: the last vertex is the centre and the first
two follow each other on the rim. -/
structure IsFanTriangulation : Prop where
  /-- No centre is on a rim. -/
  apex_ne : ∀ t t', vertex t 2 ≠ vertex t' 0
  /-- A rim leaves a point once. -/
  tail_inj : ∀ {t t'}, vertex t 2 = vertex t' 2 → vertex t 0 = vertex t' 0 → t = t'
  /-- A rim arrives at a point once. -/
  head_inj : ∀ {t t'}, vertex t 2 = vertex t' 2 → vertex t 1 = vertex t' 1 → t = t'
  /-- A rim does not turn back at once. -/
  no_turn_back : ∀ {t t'}, vertex t 2 = vertex t' 2 → vertex t' 0 = vertex t 1 →
    vertex t' 1 ≠ vertex t 0
  /-- A rim goes on, with one label. -/
  exists_succ : ∀ t, ∃ t', vertex t' 2 = vertex t 2 ∧ vertex t' 0 = vertex t 1 ∧
    label t' = label t

namespace IsFanTriangulation

variable {vertex label} (h : IsFanTriangulation vertex label)

include h

/-- No centre is the second point of a step of a rim. -/
theorem apex_ne_head (t t' : Fin T) : vertex t 2 ≠ vertex t' 1 := by
  obtain ⟨u, -, hu, -⟩ := h.exists_succ t'
  rw [← hu]
  exact h.apex_ne t u

/-- A step of a rim is not a point. -/
theorem tail_ne_head (t : Fin T) : vertex t 0 ≠ vertex t 1 :=
  fun e => h.no_turn_back rfl e e.symm

/-- The three vertices of a triangle differ. -/
theorem vertex_injective (t : Fin T) : Function.Injective (vertex t) := by
  have h₁ := h.tail_ne_head t
  have h₂ := h.apex_ne t t
  have h₃ := h.apex_ne_head t t
  intro j k hjk
  fin_cases j <;> fin_cases k <;> first | rfl | simp_all [eq_comm]

/-- A triangle is fixed by its vertices. -/
theorem triangle_injective : Function.Injective fun t => Finset.univ.image (vertex t) := by
  intro t t' he
  have hmem : ∀ k, vertex t k = vertex t' 0 ∨ vertex t k = vertex t' 1 ∨
      vertex t k = vertex t' 2 := fun k => by
    have : vertex t k ∈ Finset.univ.image (vertex t') := by
      simp only at he
      rw [← he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 this
    fin_cases l <;> simp_all
  have ha : vertex t 2 = vertex t' 2 :=
    ((hmem 2).resolve_left (h.apex_ne t t')).resolve_left (h.apex_ne_head t t')
  have n₀ : vertex t 0 ≠ vertex t' 2 := fun e => h.apex_ne t t (ha.trans e.symm)
  have n₁ : vertex t 1 ≠ vertex t' 2 := fun e => h.apex_ne_head t t (ha.trans e.symm)
  rcases hmem 0 with e | e | e
  · exact h.tail_inj ha e
  · rcases hmem 1 with e' | e' | e'
    · exact absurd e.symm (h.no_turn_back ha e'.symm)
    · exact absurd (e.trans e'.symm) (h.tail_ne_head t)
    · exact absurd e' n₁
  · exact absurd e n₀

/-- The sides along a step of a rim are steps of rims. -/
theorem mem_sidesAlong_rim (t : Fin T) (x : Fin T × Fin 3) :
    x ∈ sidesAlong vertex (t, 0) ↔
      x.2 = 0 ∧ s(vertex x.1 0, vertex x.1 1) = s(vertex t 0, vertex t 1) := by
  obtain ⟨u, k⟩ := x
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and]
  show edge vertex (u, k) = edge vertex (t, 0) ↔ _
  simp only [edge, tail, head, Sym2.eq_iff]
  have a₁ := h.apex_ne u t
  have a₂ := h.apex_ne_head u t
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals simp
  all_goals tauto

/-- The sides along the spoke between two triangles that follow each other. -/
theorem sidesAlong_spoke {a b : Fin T} (hf : vertex b 2 = vertex a 2)
    (hc : vertex b 0 = vertex a 1) : sidesAlong vertex (a, 1) = {(a, 1), (b, 2)} := by
  classical
  ext x
  obtain ⟨c, l⟩ := x
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  show edge vertex (c, l) = edge vertex (a, 1) ↔ _
  simp only [edge, tail, head, Sym2.eq_iff]
  constructor
  · intro hx
    have n₁ := h.apex_ne a c
    have n₂ := h.apex_ne_head a c
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    all_goals simp at hx
    · tauto
    · rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact Or.inl ⟨h.head_inj e₂ e₁, rfl⟩
      · exact absurd e₁.symm n₂
    · rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact absurd e₂.symm n₁
      · exact Or.inr ⟨h.tail_inj (e₁.trans hf.symm) (e₂.trans hc.symm), rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · simp [hf, hc]

/-- The sides along a spoke are two opposite ones of one label. -/
theorem exists_sidesAlong_spoke (t : Fin T) {k : Fin 3} (hk : k ≠ 0) :
    ∃ s', sidesAlong vertex (t, k) = {(t, k), s'} ∧ (t, k) ≠ s' ∧
      tail vertex s' = head vertex (t, k) ∧ label s'.1 = label t := by
  classical
  choose succ hsucc using h.exists_succ
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · obtain ⟨hf, hc, hl⟩ := hsucc t
    exact ⟨_, h.sidesAlong_spoke hf hc, by simp, by simp [tail, head, hf], hl⟩
  · have hinj : Function.Injective succ := fun a b e => by
      obtain ⟨ha, ha', -⟩ := hsucc a
      obtain ⟨hb, hb', -⟩ := hsucc b
      rw [e] at ha ha'
      exact h.head_inj (ha.symm.trans hb) (ha'.symm.trans hb')
    obtain ⟨a, rfl⟩ := Finite.surjective_of_injective hinj t
    obtain ⟨hf, hc, hl⟩ := hsucc a
    have hs := h.sidesAlong_spoke hf hc
    refine ⟨(a, 1), ?_, by simp, by simp [tail, head, hc], hl.symm⟩
    rw [sidesAlong_eq_of_mem (s := (a, 1)) (by rw [hs]; simp), hs, Finset.pair_comm]

/-- A spoke has the two triangles at its end of the rim. -/
theorem edgeShape_spoke (t : Fin T) {k : Fin 3} (hk : k ≠ 0) :
    EdgeShape vertex label (t, k) :=
  Or.inr (Or.inl (h.exists_sidesAlong_spoke t hk))

/-- Bindings run along rims only. -/
theorem rim_of_binding {s : Fin T × Fin 3} (hb : IsBinding vertex s) : s.2 = 0 := by
  by_contra hk
  obtain ⟨s', hs, hne, -⟩ := h.exists_sidesAlong_spoke s.1 hk
  rw [IsBinding, hs, Finset.card_pair hne] at hb
  omega

/-- Every edge is that of a foam, if the edges of the rims are. -/
theorem edgeShape_of_rims (hrim : ∀ t, EdgeShape vertex label (t, 0)) (s : Fin T × Fin 3) :
    EdgeShape vertex label s := by
  obtain ⟨t, k⟩ := s
  by_cases hk : k = 0
  · subst hk
    exact hrim t
  · exact h.edgeShape_spoke t hk

end IsFanTriangulation

variable {vertex label}

open Classical in
/-- An edge with at most three sides whose labels balance, counted by their directions, is that of
a foam, if three sides lie in a cyclic order one way or the other. -/
theorem edgeShape_of_balance (hinj : ∀ t, Function.Injective (vertex t))
    (hpos : ∀ t, 0 < label t) (s : Fin T × Fin 3) (hcard : (sidesAlong vertex s).card ≤ 3)
    (hbal : ∑ x ∈ sidesAlong vertex s,
      (if tail vertex x = tail vertex s then (label x.1 : ℤ) else -(label x.1 : ℤ)) = 0)
    (horder : ∀ a b c, sidesAlong vertex s = {a, b, c} → a ≠ b → b ≠ c → a ≠ c →
      RightHandOrder (tail vertex a - head vertex a) (vertex a.1 (a.2 + 2) - head vertex a)
          (vertex b.1 (b.2 + 2) - head vertex a) (vertex c.1 (c.2 + 2) - head vertex a) ∨
        RightHandOrder (tail vertex a - head vertex a) (vertex a.1 (a.2 + 2) - head vertex a)
          (vertex c.1 (c.2 + 2) - head vertex a) (vertex b.1 (b.2 + 2) - head vertex a)) :
    EdgeShape vertex label s := by
  have hne : head vertex s ≠ tail vertex s := fun e => by
    have := hinj s.1 e
    omega
  have hdir : ∀ x ∈ sidesAlong vertex s,
      (tail vertex x = tail vertex s ∧ head vertex x = head vertex s) ∨
        (tail vertex x = head vertex s ∧ head vertex x = tail vertex s) := fun x hx => by
    have : edge vertex x = edge vertex s := by simpa [sidesAlong] using hx
    exact Sym2.eq_iff.1 this
  have hopp : ∀ x ∈ sidesAlong vertex s, ¬ tail vertex x = tail vertex s →
      tail vertex x = head vertex s ∧ head vertex x = tail vertex s := fun x hx hn =>
    (hdir x hx).resolve_left fun e => hn e.1
  have hsame : ∀ x ∈ sidesAlong vertex s, tail vertex x = tail vertex s →
      head vertex x = head vertex s := fun x hx he =>
    ((hdir x hx).resolve_right fun e => hne (e.1.symm.trans he)).2
  have hpos' : ∀ x : Fin T × Fin 3, 0 < (label x.1 : ℤ) := fun x => by exact_mod_cast hpos x.1
  have hs := self_mem_sidesAlong (vertex := vertex) s
  obtain h1 | h2 | h3 : (sidesAlong vertex s).card = 1 ∨ (sidesAlong vertex s).card = 2 ∨
      (sidesAlong vertex s).card = 3 := by
    have := Finset.card_pos.2 ⟨s, hs⟩
    omega
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    rw [hx] at hbal
    have := hpos' x
    rw [Finset.sum_singleton] at hbal
    split_ifs at hbal <;> omega
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1
      (show ((sidesAlong vertex s).erase s).card = 1 by rw [Finset.card_erase_of_mem hs, h2])
    have hA : sidesAlong vertex s = {s, x} := by rw [← Finset.insert_erase hs, hx]
    have hxm : x ∈ (sidesAlong vertex s).erase s := by simp [hx]
    obtain ⟨hxs, hxm⟩ := Finset.mem_erase.1 hxm
    rw [hA, Finset.sum_pair hxs.symm, if_pos rfl] at hbal
    have := hpos' s
    have := hpos' x
    split_ifs at hbal with hd
    · omega
    · exact Or.inr (Or.inl ⟨x, hA, hxs.symm, (hopp x hxm hd).1, by omega⟩)
  · obtain ⟨u, v, w, huv, huw, hvw, hA⟩ := Finset.card_eq_three.1 h3
    obtain ⟨a, b, c, hA, hab, hbc, hac, hb, hb', hc, hc', hl⟩ : ∃ a b c,
        sidesAlong vertex s = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        tail vertex b = head vertex a ∧ head vertex b = tail vertex a ∧
        tail vertex c = head vertex a ∧ head vertex c = tail vertex a ∧
        label a.1 = label b.1 + label c.1 := by
      have hu : u ∈ sidesAlong vertex s := by simp [hA]
      have hv : v ∈ sidesAlong vertex s := by simp [hA]
      have hw : w ∈ sidesAlong vertex s := by simp [hA]
      rw [hA, Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw] at hbal
      have := hpos' u
      have := hpos' v
      have := hpos' w
      have p₁ : ({u, v, w} : Finset (Fin T × Fin 3)) = {v, u, w} := by ext; simp; tauto
      have p₂ : ({u, v, w} : Finset (Fin T × Fin 3)) = {w, u, v} := by ext; simp; tauto
      by_cases du : tail vertex u = tail vertex s <;>
        by_cases dv : tail vertex v = tail vertex s <;>
        by_cases dw : tail vertex w = tail vertex s <;>
        simp only [du, dv, dw, if_true, if_false] at hbal
      · omega
      · obtain ⟨g₁, g₂⟩ := hopp w hw dw
        exact ⟨w, u, v, hA.trans p₂, huw.symm, huv, hvw.symm, by rw [g₂, du],
          by rw [g₁, hsame u hu du], by rw [g₂, dv], by rw [g₁, hsame v hv dv], by omega⟩
      · obtain ⟨g₁, g₂⟩ := hopp v hv dv
        exact ⟨v, u, w, hA.trans p₁, huv.symm, huw, hvw, by rw [g₂, du],
          by rw [g₁, hsame u hu du], by rw [g₂, dw], by rw [g₁, hsame w hw dw], by omega⟩
      · obtain ⟨g₁, g₂⟩ := hopp v hv dv
        obtain ⟨g₃, g₄⟩ := hopp w hw dw
        exact ⟨u, v, w, hA, huv, hvw, huw, by rw [g₁, hsame u hu du], by rw [g₂, du],
          by rw [g₃, hsame u hu du], by rw [g₄, du], by omega⟩
      · obtain ⟨g₁, g₂⟩ := hopp u hu du
        exact ⟨u, v, w, hA, huv, hvw, huw, by rw [g₂, dv], by rw [g₁, hsame v hv dv],
          by rw [g₂, dw], by rw [g₁, hsame w hw dw], by omega⟩
      · obtain ⟨g₁, g₂⟩ := hopp u hu du
        obtain ⟨g₃, g₄⟩ := hopp w hw dw
        exact ⟨v, u, w, hA.trans p₁, huv.symm, huw, hvw, by rw [g₁, hsame v hv dv],
          by rw [g₂, dv], by rw [g₃, hsame v hv dv], by rw [g₄, dv], by omega⟩
      · obtain ⟨g₁, g₂⟩ := hopp u hu du
        obtain ⟨g₃, g₄⟩ := hopp v hv dv
        exact ⟨w, u, v, hA.trans p₂, huw.symm, huv, hvw.symm, by rw [g₁, hsame w hw dw],
          by rw [g₂, dw], by rw [g₃, hsame w hw dw], by rw [g₄, dw], by omega⟩
      · omega
    have hshape : ∀ {a b c : Fin T × Fin 3}, sidesAlong vertex s = {a, b, c} →
        RightHandThree vertex label a b c → EdgeShape vertex label s := fun hA h3 => by
      refine Or.inr (Or.inr ⟨_, _, _, h3, ?_⟩)
      simpa [hA] using hs
    have hsa : sidesAlong vertex a = {a, b, c} := by
      rw [sidesAlong_eq_of_mem (s := s) (by simp [hA]), hA]
    rcases horder a b c hA hab hbc hac with ho | ho
    · exact hshape hA ⟨hsa, hab, hbc, hac, hb, hb', hc, hc', hl, ho⟩
    · exact hshape (hA.trans (by rw [Finset.pair_comm]))
        ⟨hsa.trans (by rw [Finset.pair_comm]), hac, hbc.symm, hab, hc, hc', hb, hb',
          by omega, ho⟩

end GlFoam
