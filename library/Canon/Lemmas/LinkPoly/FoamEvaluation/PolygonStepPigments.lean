/-
Pigments on the triangles of a polygon step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PigmentFlow
import Canon.Lemmas.LinkPoly.FoamEvaluation.FanTriangulation
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamColouringBalance
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneFans
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepIndex
import Canon.LinkPoly.MOYEvaluation

/-!
# Pigments on the triangles of a polygon step

Pigments on the segments of the two webs and on the membrane give pigments on the triangles.  They
balance at every interior edge exactly when, pigment by pigment, the flow of the second web is
that of the first plus the flow round the polygon for the pigments of the membrane.

* `GlFoam.polygonTurns`: how often the polygon runs from one point to the next.
* `GlFoam.polygonPigments`: the pigments on the triangles.
* `GlFoam.IsPigmentStep`: the condition on the flows.
* `GlFoam.pigmentBalance_polygon`, `GlFoam.isPigmentStep_of_balance`: the two directions.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}
  (γ : Fin Γ.numEdges → Finset (Fin N)) (γ' : Fin Γ'.numEdges → Finset (Fin N))
  (S : Finset (Fin N))

/-- The sides of the polygon from `p` to `q` less those from `q` to `p`. -/
noncomputable def polygonTurns (P : Fin n → ℝ × ℝ) (p q : ℝ × ℝ) : ℤ :=
  ∑ j, ((if P j = p ∧ P (j + 1) = q then 1 else 0) - if P j = q ∧ P (j + 1) = p then 1 else 0)

/-- The pigments of the walls over the two webs and of the membrane. -/
def polygonPigments (n : ℕ) : Fin (polygonSize Γ Γ' n) → Finset (Fin N) :=
  Fin.append (fun i => γ (finProdFinEquiv.symm i).1)
    (Fin.append (fun i => γ' (finProdFinEquiv.symm i).1) fun _ => S)

/-- The flows of the pigments differ by those round the polygon for the pigments in `S`. -/
def IsPigmentStep (P : Fin n → ℝ × ℝ) : Prop :=
  ∀ i p q, Γ'.pigmentFlow γ' i p q =
    Γ.pigmentFlow γ i p q + if i ∈ S then polygonTurns P p q else 0

omit [NeZero n] in
/-- The pigments of a triangle of the walls below. -/
theorem polygonPigments_lower (x : Fin Γ.numEdges × Fin 4) :
    polygonPigments γ γ' S n (polygonLower Γ Γ' n x) = γ x.1 := by
  simp [polygonPigments, polygonLower, -finProdFinEquiv_symm_apply]

omit [NeZero n] in
/-- The pigments of a triangle of the walls above. -/
theorem polygonPigments_upper (x : Fin Γ'.numEdges × Fin 4) :
    polygonPigments γ γ' S n (polygonUpper Γ Γ' n x) = γ' x.1 := by
  simp [polygonPigments, polygonUpper, -finProdFinEquiv_symm_apply]

omit [NeZero n] in
/-- The pigments of a triangle of the membrane. -/
theorem polygonPigments_membrane (j : Fin n) :
    polygonPigments γ γ' S n (polygonMembrane Γ Γ' j) = S := by
  simp [polygonPigments, polygonMembrane]

omit [NeZero n] in
/-- A sum over the triangles, kind by kind. -/
theorem sum_polygonTriangle {M : Type*} [AddCommMonoid M]
    (f : Fin (polygonSize Γ Γ' n) → M) :
    ∑ t, f t = ∑ e, ∑ j, f (polygonLower Γ Γ' n (e, j)) +
      (∑ e, ∑ j, f (polygonUpper Γ Γ' n (e, j)) + ∑ j, f (polygonMembrane Γ Γ' j)) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← finProdFinEquiv.sum_comp fun i => f (Fin.natAdd _ (Fin.castAdd _ i)), Fintype.sum_prod_type]
  rfl

/-- The pigments of a fan are those at its centre. -/
theorem polygonPigments_eq_of_apex {t t' : Fin (polygonSize Γ Γ' n)}
    (h : polygonVertex Γ Γ' P C t 2 = polygonVertex Γ Γ' P C t' 2) :
    polygonPigments γ γ' S n t = polygonPigments γ γ' S n t' := by
  have hl : ∀ x : Fin Γ.numEdges × Fin 4, polygonVertex Γ Γ' P C (polygonLower Γ Γ' n x) 2 =
      ((1 / 2 : ℝ) • (Γ.head x.1 + Γ.tail x.1), (0 + 1 / 2) / 2) := fun ⟨e, j⟩ => by
    rw [polygonVertex_lower]; fin_cases j <;> rfl
  have hu : ∀ x : Fin Γ'.numEdges × Fin 4, polygonVertex Γ Γ' P C (polygonUpper Γ Γ' n x) 2 =
      ((1 / 2 : ℝ) • (Γ'.tail x.1 + Γ'.head x.1), (1 + 1 / 2) / 2) := fun ⟨e, j⟩ => by
    rw [polygonVertex_upper]; fin_cases j <;> rfl
  have hm : ∀ j, polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' j) 2 = (C, 1 / 2) := fun j => by
    rw [polygonVertex_membrane]; rfl
  rcases polygonTriangle_cases Γ Γ' t with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases polygonTriangle_cases Γ Γ' t' with ⟨x', rfl⟩ | ⟨x', rfl⟩ | ⟨j', rfl⟩ <;>
    simp only [hl, hu, hm, Prod.mk.injEq] at h <;>
    simp only [polygonPigments_lower, polygonPigments_upper, polygonPigments_membrane] <;>
    first
      | (exfalso; linarith [h.2])
      | rw [middle_inj Γ (e := x.1) (e' := x'.1) (by simpa [add_comm] using h.1)]
      | rw [middle_inj Γ' (e := x.1) (e' := x'.1) (by simpa [add_comm] using h.1)]

open Classical in
/-- The balance at a step of a rim, as a sum over the steps of all rims. -/
theorem pigmentBalance_rim {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {label : Fin T → ℕ}
    (hfan : IsFanTriangulation vertex label) (π : Fin T → Finset (Fin N)) (i : Fin N) (t : Fin T) :
    pigmentBalance vertex π i (t, 0) = ∑ u, if i ∈ π u then
      (if vertex u 0 = vertex t 0 ∧ vertex u 1 = vertex t 1 then 1 else 0) -
        (if vertex u 0 = vertex t 1 ∧ vertex u 1 = vertex t 0 then 1 else 0)
      else 0 := by
  have hset : sidesAlong vertex (t, 0) =
      ((Finset.univ.filter fun u => s(vertex u 0, vertex u 1) = s(vertex t 0, vertex t 1)).image
        fun u => (u, (0 : Fin 3))) := by
    ext ⟨u, k⟩
    rw [hfan.mem_sidesAlong_rim t]
    simp [and_comm, eq_comm]
  rw [pigmentBalance, hset, Finset.sum_image fun a _ b _ h => congrArg Prod.fst h,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hne := hfan.tail_ne_head t
  simp only [tail, Sym2.eq_iff]
  by_cases hi : i ∈ π u
  · simp only [hi, if_true]
    by_cases h₁ : vertex u 0 = vertex t 0 <;> by_cases h₂ : vertex u 1 = vertex t 1 <;>
      simp_all [hne.symm] ; split_ifs <;> simp
  · simp [hi]

/-- At a corner of a colouring a pigment leaves as often as it arrives. -/
theorem PlaneWeb.IsColouring.sum_out_sub_in {Δ : PlaneWeb}
    {c : Fin Δ.numEdges → Finset (Fin N)} (hc : Δ.IsColouring c) (p : ℝ × ℝ) (i : Fin N) :
    ∑ e, (if i ∈ c e then
      (if Δ.tail e = p then 1 else 0) - (if Δ.head e = p then (1 : ℤ) else 0) else 0) = 0 := by
  classical
  have hsplit : ∀ e, (if i ∈ c e then
      (if Δ.tail e = p then 1 else 0) - (if Δ.head e = p then (1 : ℤ) else 0) else 0) =
      (if Δ.tail e = p ∧ i ∈ c e then 1 else 0) - if Δ.head e = p ∧ i ∈ c e then 1 else 0 :=
    fun e => by by_cases h : i ∈ c e <;> simp [h]
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]
  have hone : ∀ (f : Fin Δ.numEdges → ℝ × ℝ), (∀ e e', e ≠ e' → f e = f e' →
      Disjoint (c e) (c e')) → (Finset.univ.filter fun e => f e = p ∧ i ∈ c e).card ≤ 1 :=
    fun f hf => Finset.card_le_one.2 fun e he e' he' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
      by_contra hne
      exact Finset.disjoint_left.1 (hf e e' hne (he.1.trans he'.1.symm)) he.2 he'.2
  have h₁ := hone Δ.tail hc.2.2.1
  have h₂ := hone Δ.head hc.2.1
  have h₃ : 0 < (Finset.univ.filter fun e => Δ.head e = p ∧ i ∈ c e).card ↔
      0 < (Finset.univ.filter fun e => Δ.tail e = p ∧ i ∈ c e).card := by
    simpa [Finset.card_pos, Finset.filter_nonempty_iff] using hc.2.2.2 p i
  omega

variable {lab : Fin (polygonSize Γ Γ' n) → ℕ}
  (hfan : IsFanTriangulation (polygonVertex Γ Γ' P C) lab)

include hfan

omit hfan in
/-- A spoke has at most two sides, all with one centre. -/
theorem spoke_sides {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {label : Fin T → ℕ}
    (hfan : IsFanTriangulation vertex label) (t : Fin T) {k : Fin 3} (hk : k ≠ 0) :
    (sidesAlong vertex (t, k)).card ≤ 2 ∧
      ∀ x ∈ sidesAlong vertex (t, k), vertex x.1 2 = vertex t 2 := by
  have key : ∀ x ∈ sidesAlong vertex (t, k), x.2 ≠ 0 ∧ vertex x.1 2 = vertex t 2 ∧
      (x.2 = 1 → vertex x.1 1 = vertex t (if k = 1 then 1 else 0)) ∧
      (x.2 = 2 → vertex x.1 0 = vertex t (if k = 1 then 1 else 0)) := fun ⟨u, l⟩ hx => by
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, edge, tail, head,
      Sym2.eq_iff] at hx
    have n₁ := hfan.apex_ne t u
    have n₂ := hfan.apex_ne_head t u
    have n₃ := hfan.apex_ne u t
    have n₄ := hfan.apex_ne_head u t
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    all_goals obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    all_goals simp at hx ⊢
    all_goals rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> simp_all [eq_comm]
  refine ⟨?_, fun x hx => (key x hx).2.1⟩
  refine le_trans (Finset.card_le_card_of_injOn (fun x => x.2)
    (t := ({1, 2} : Finset (Fin 3))) (fun x hx => ?_) fun x hx y hy hxy => ?_) Finset.card_le_two
  · have := (key x hx).1
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · obtain ⟨h₀, h₂, ha, hb⟩ := key x hx
    obtain ⟨-, h₂', ha', hb'⟩ := key y hy
    obtain ⟨u, l⟩ := x
    obtain ⟨u', l'⟩ := y
    obtain rfl : l = l' := hxy
    obtain rfl | rfl : l = 1 ∨ l = 2 := by simp only at h₀; omega
    · exact Prod.ext (hfan.head_inj (h₂.trans h₂'.symm) ((ha rfl).trans (ha' rfl).symm)) rfl
    · exact Prod.ext (hfan.tail_inj (h₂.trans h₂'.symm) ((hb rfl).trans (hb' rfl).symm)) rfl

/-- The balance at an edge of the middle plane. -/
theorem pigmentBalance_middle (i : Fin N) {t : Fin (polygonSize Γ Γ' n)} {p q : ℝ × ℝ}
    (h₀ : polygonVertex Γ Γ' P C t 0 = (p, 1 / 2)) (h₁ : polygonVertex Γ Γ' P C t 1 = (q, 1 / 2)) :
    pigmentBalance (polygonVertex Γ Γ' P C) (polygonPigments γ γ' S n) i (t, 0) =
      Γ.pigmentFlow γ i p q - Γ'.pigmentFlow γ' i p q +
        if i ∈ S then polygonTurns P p q else 0 := by
  classical
  rw [pigmentBalance_rim hfan, sum_polygonTriangle, h₀, h₁, ← add_assoc, sub_eq_add_neg,
    PlaneWeb.pigmentFlow, PlaneWeb.pigmentFlow, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  congr 1
  · congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;>
      simp only [Fin.sum_univ_four, polygonVertex_lower, polygonVertex_upper,
        polygonPigments_lower, polygonPigments_upper]
    · by_cases hi : i ∈ γ e <;> simp [collarFan, hi, Prod.ext_iff, and_comm]
    · by_cases hi : i ∈ γ' e <;> simp [collarFan, hi, Prod.ext_iff, and_comm]
  · simp only [polygonVertex_membrane, polygonPigments_membrane, polygonTurns]
    by_cases hi : i ∈ S <;> simp [hi]

/-- The balance at an upright edge over a point: at the height `z` the first web, and at `1 - z` the
second one, has the pigment going in as often as out. -/
theorem pigmentBalance_upright (hγ : Γ.IsColouring γ) (hγ' : Γ'.IsColouring γ') (i : Fin N)
    {t : Fin (polygonSize Γ Γ' n)} {p : ℝ × ℝ} {z z' : ℝ} (hz : z = 0 ∧ z' = 1 / 2 ∨
      z = 1 / 2 ∧ z' = 0 ∨ z = 1 ∧ z' = 1 / 2 ∨ z = 1 / 2 ∧ z' = 1)
    (h₀ : polygonVertex Γ Γ' P C t 0 = (p, z)) (h₁ : polygonVertex Γ Γ' P C t 1 = (p, z')) :
    pigmentBalance (polygonVertex Γ Γ' P C) (polygonPigments γ γ' S n) i (t, 0) = 0 := by
  classical
  rw [pigmentBalance_rim hfan, sum_polygonTriangle, h₀, h₁]
  have kL := hγ.sum_out_sub_in p i
  have kU := hγ'.sum_out_sub_in p i
  have kM : ∑ j : Fin n, (if i ∈ polygonPigments γ γ' S n (polygonMembrane Γ Γ' j) then
      (if polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' j) 0 = (p, z) ∧
          polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' j) 1 = (p, z') then (1 : ℤ) else 0) -
        (if polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' j) 0 = (p, z') ∧
          polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' j) 1 = (p, z) then 1 else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [polygonVertex_membrane]
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rw [kM, add_zero]
  have neg : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ), ∑ a, f a = 0 → ∑ a, -f a = 0 :=
    fun f hf => by rw [Finset.sum_neg_distrib, hf, neg_zero]
  simp only [Fin.sum_univ_four, polygonVertex_lower, polygonVertex_upper, polygonPigments_lower,
    polygonPigments_upper]
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Finset.sum_eq_zero (s := Finset.univ (α := Fin Γ'.numEdges)) fun e _ => by simp [collarFan],
      add_zero]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) kL
    by_cases hi : i ∈ γ e <;> simp [collarFan, hi]; ring
  · rw [Finset.sum_eq_zero (s := Finset.univ (α := Fin Γ'.numEdges)) fun e _ => by simp [collarFan],
      add_zero]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (neg _ kL)
    by_cases hi : i ∈ γ e <;> simp [collarFan, hi]; ring
  · rw [Finset.sum_eq_zero (s := Finset.univ (α := Fin Γ.numEdges)) fun e _ => by simp [collarFan],
      zero_add]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (neg _ kU)
    by_cases hi : i ∈ γ' e <;> simp [collarFan, hi]; ring
  · rw [Finset.sum_eq_zero (s := Finset.univ (α := Fin Γ.numEdges)) fun e _ => by simp [collarFan],
      zero_add]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) kU
    by_cases hi : i ∈ γ' e <;> simp [collarFan, hi]; ring

/-- The balance vanishes at the interior edges, if the two webs are coloured and their flows differ
by the step. -/
theorem pigmentBalance_polygon (hγ : Γ.IsColouring γ) (hγ' : Γ'.IsColouring γ')
    (hstep : IsPigmentStep γ γ' S P) (i : Fin N) (s : Fin (polygonSize Γ Γ' n) × Fin 3)
    (hs : ¬ IsBoundary (polygonVertex Γ Γ' P C) s) :
    pigmentBalance (polygonVertex Γ Γ' P C) (polygonPigments γ γ' S n) i s = 0 := by
  classical
  obtain ⟨t, k⟩ := s
  by_cases hk : k = 0
  swap
  · obtain ⟨hcard, hapex⟩ := spoke_sides hfan t hk
    rcases hfan.edgeShape_spoke t hk with ⟨h, -⟩ | ⟨s', h, hne, ht, -⟩ | ⟨a, b, c, h, hm⟩
    · exact absurd h hs
    · have hne' : tail (polygonVertex Γ Γ' P C) s' ≠ tail (polygonVertex Γ Γ' P C) (t, k) := by
        rw [ht]
        exact fun e => by
          have := hfan.vertex_injective t e
          omega
      rw [pigmentBalance, h, Finset.sum_pair hne,
        polygonPigments_eq_of_apex γ γ' S (hapex s' (by rw [h]; simp))]
      simp only [hne', if_true, if_false]
      split_ifs <;> norm_num
    · exfalso
      rw [sidesAlong_eq_of_mem (s := a) (x := (t, k)) (by rw [h.sides]; simpa using hm), h.sides,
        Finset.card_eq_three.2 ⟨a, b, c, h.ne_ab, h.ne_ac, h.ne_bc, rfl⟩] at hcard
      omega
  subst hk
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · fin_cases j
    · refine absurd ?_ hs
      rw [IsBoundary, Finset.card_eq_one]
      refine ⟨_, Finset.eq_singleton_iff_unique_mem.2 ⟨self_mem_sidesAlong _, fun x hx => ?_⟩⟩
      obtain ⟨hx₀, hx⟩ := (hfan.mem_sidesAlong_rim _ x).1 hx
      obtain ⟨u, l⟩ := x
      obtain rfl : l = 0 := hx₀
      simp only [polygonVertex_lower] at hx
      rcases polygonTriangle_cases Γ Γ' u with ⟨⟨e', j'⟩, rfl⟩ | ⟨⟨e', j'⟩, rfl⟩ | ⟨j', rfl⟩ <;>
        simp only [polygonVertex_lower, polygonVertex_upper, polygonVertex_membrane] at hx
      · fin_cases j' <;> simp [collarFan] at hx ⊢
        · rw [Γ.eq_of_ends (e := e') (e' := e) (by rw [Sym2.eq_iff]; tauto)]
      · fin_cases j' <;> simp [collarFan] at hx
      · simp [collarFan] at hx
    · exact pigmentBalance_upright γ γ' S hfan hγ hγ' i (Or.inl ⟨rfl, rfl⟩)
        (p := Γ.tail e) (by rw [polygonVertex_lower]; rfl) (by rw [polygonVertex_lower]; rfl)
    · show pigmentBalance _ _ i (polygonLower Γ Γ' n (e, 2), 0) = 0
      rw [pigmentBalance_middle γ γ' S hfan i (p := Γ.tail e) (q := Γ.head e)
        (by rw [polygonVertex_lower]; rfl) (by rw [polygonVertex_lower]; rfl), hstep]
      ring
    · exact pigmentBalance_upright γ γ' S hfan hγ hγ' i (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (p := Γ.head e) (by rw [polygonVertex_lower]; rfl) (by rw [polygonVertex_lower]; rfl)
  · fin_cases j
    · refine absurd ?_ hs
      rw [IsBoundary, Finset.card_eq_one]
      refine ⟨_, Finset.eq_singleton_iff_unique_mem.2 ⟨self_mem_sidesAlong _, fun x hx => ?_⟩⟩
      obtain ⟨hx₀, hx⟩ := (hfan.mem_sidesAlong_rim _ x).1 hx
      obtain ⟨u, l⟩ := x
      obtain rfl : l = 0 := hx₀
      simp only [polygonVertex_upper] at hx
      rcases polygonTriangle_cases Γ Γ' u with ⟨⟨e', j'⟩, rfl⟩ | ⟨⟨e', j'⟩, rfl⟩ | ⟨j', rfl⟩ <;>
        simp only [polygonVertex_lower, polygonVertex_upper, polygonVertex_membrane] at hx
      · fin_cases j' <;> simp [collarFan] at hx
      · fin_cases j' <;> simp [collarFan] at hx ⊢
        · rw [Γ'.eq_of_ends (e := e') (e' := e) (by rw [Sym2.eq_iff]; tauto)]
      · simp [collarFan] at hx
    · exact pigmentBalance_upright γ γ' S hfan hγ hγ' i (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (p := Γ'.head e) (by rw [polygonVertex_upper]; rfl) (by rw [polygonVertex_upper]; rfl)
    · show pigmentBalance _ _ i (polygonUpper Γ Γ' n (e, 2), 0) = 0
      rw [pigmentBalance_middle γ γ' S hfan i (p := Γ'.head e) (q := Γ'.tail e)
        (by rw [polygonVertex_upper]; rfl) (by rw [polygonVertex_upper]; rfl), hstep]
      ring
    · exact pigmentBalance_upright γ γ' S hfan hγ hγ' i (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        (p := Γ'.tail e) (by rw [polygonVertex_upper]; rfl) (by rw [polygonVertex_upper]; rfl)
  · rw [pigmentBalance_middle γ γ' S hfan i (p := P j) (q := P (j + 1))
      (by rw [polygonVertex_membrane]; rfl) (by rw [polygonVertex_membrane]; rfl), hstep]
    ring

/-- Pigments that balance in the middle plane differ by the step. -/
theorem isPigmentStep_of_balance
    (hbal : ∀ t p q, polygonVertex Γ Γ' P C t 0 = (p, 1 / 2) →
      polygonVertex Γ Γ' P C t 1 = (q, 1 / 2) → ∀ i,
        pigmentBalance (polygonVertex Γ Γ' P C) (polygonPigments γ γ' S n) i (t, 0) = 0) :
    IsPigmentStep γ γ' S P := by
  intro i p q
  have hswapP : polygonTurns P q p = -polygonTurns P p q := by
    rw [polygonTurns, polygonTurns, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (neg_sub _ _).symm
  have key : ∀ t a b, polygonVertex Γ Γ' P C t 0 = (a, 1 / 2) →
      polygonVertex Γ Γ' P C t 1 = (b, 1 / 2) → (a = p ∧ b = q ∨ a = q ∧ b = p) →
      Γ'.pigmentFlow γ' i p q =
        Γ.pigmentFlow γ i p q + if i ∈ S then polygonTurns P p q else 0 := by
    intro t a b h₀ h₁ hab
    have h := hbal t a b h₀ h₁ i
    rw [pigmentBalance_middle γ γ' S hfan i h₀ h₁] at h
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · rw [Γ.pigmentFlow_swap, Γ'.pigmentFlow_swap, hswapP] at h
      split_ifs at h ⊢ <;> linarith
  by_cases h₁ : ∃ e, Γ.tail e = p ∧ Γ.head e = q ∨ Γ.tail e = q ∧ Γ.head e = p
  · obtain ⟨e, he⟩ := h₁
    exact key (polygonLower Γ Γ' n (e, 2)) _ _ (by rw [polygonVertex_lower]; rfl)
      (by rw [polygonVertex_lower]; rfl) he
  by_cases h₂ : ∃ e, Γ'.tail e = p ∧ Γ'.head e = q ∨ Γ'.tail e = q ∧ Γ'.head e = p
  · obtain ⟨e, he⟩ := h₂
    exact key (polygonUpper Γ Γ' n (e, 2)) _ _ (by rw [polygonVertex_upper]; rfl)
      (by rw [polygonVertex_upper]; rfl) (by tauto)
  by_cases h₃ : ∃ j, P j = p ∧ P (j + 1) = q ∨ P j = q ∧ P (j + 1) = p
  · obtain ⟨j, hj⟩ := h₃
    exact key (polygonMembrane Γ Γ' j) _ _ (by rw [polygonVertex_membrane]; rfl)
      (by rw [polygonVertex_membrane]; rfl) hj
  simp only [not_exists, not_or] at h₁ h₂ h₃
  rw [Γ'.pigmentFlow_eq_zero γ' i fun e he => (Sym2.eq_iff.1 he).elim (h₂ e).1 (h₂ e).2,
    Γ.pigmentFlow_eq_zero γ i fun e he => (Sym2.eq_iff.1 he).elim (h₁ e).1 (h₁ e).2]
  simp [polygonTurns, fun e => (h₃ e).1, fun e => (h₃ e).2]

/-- A spoke is a regular edge, so the two triangles at it lie in one facet. -/
theorem regularAdj_of_spoke (t u : Fin (polygonSize Γ Γ' n))
    (h₂ : polygonVertex Γ Γ' P C u 2 = polygonVertex Γ Γ' P C t 2)
    (h₀ : polygonVertex Γ Γ' P C u 0 = polygonVertex Γ Γ' P C t 1) :
    RegularAdj (polygonVertex Γ Γ' P C) t u := by
  have hne : t ≠ u := fun e => hfan.tail_ne_head t (by rw [← h₀, e])
  refine ⟨hne, 1, 2, by simp [edge, tail, head, h₀, h₂], ?_⟩
  refine le_antisymm (spoke_sides hfan t (by decide)).1
    (Finset.one_lt_card.2 ⟨(t, 1), ?_, (u, 2), ?_,
    fun e => hne (congrArg Prod.fst e)⟩)
  · exact self_mem_sidesAlong _
  · simp [sidesAlong, edge, tail, head, h₀, h₂]

/-- A function of the triangles that is constant on facets is constant on every fan. -/
theorem eq_polygonPigments (π : Fin (polygonSize Γ Γ' n) → Finset (Fin N))
    (hadj : ∀ t u, RegularAdj (polygonVertex Γ Γ' P C) t u → π t = π u) :
    π = polygonPigments (fun e => π (polygonLower Γ Γ' n (e, 0)))
      (fun e => π (polygonUpper Γ Γ' n (e, 0))) (π (polygonMembrane Γ Γ' 0)) n := by
  have low : ∀ (e : Fin Γ.numEdges) (j : Fin 4),
      π (polygonLower Γ Γ' n (e, j)) = π (polygonLower Γ Γ' n (e, j + 1)) := fun e j =>
    hadj _ _ (regularAdj_of_spoke hfan _ _
      (by simp only [polygonVertex_lower]; fin_cases j <;> rfl)
      (by simp only [polygonVertex_lower]; fin_cases j <;> rfl))
  have up : ∀ (e : Fin Γ'.numEdges) (j : Fin 4),
      π (polygonUpper Γ Γ' n (e, j)) = π (polygonUpper Γ Γ' n (e, j + 1)) := fun e j =>
    hadj _ _ (regularAdj_of_spoke hfan _ _
      (by simp only [polygonVertex_upper]; fin_cases j <;> rfl)
      (by simp only [polygonVertex_upper]; fin_cases j <;> rfl))
  have mid : ∀ j : Fin n, π (polygonMembrane Γ Γ' j) = π (polygonMembrane Γ Γ' (j + 1)) :=
    fun j => hadj _ _ (regularAdj_of_spoke hfan _ _
      (by simp only [polygonVertex_membrane]; rfl) (by simp only [polygonVertex_membrane]; rfl))
  funext t
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonPigments_lower]
    fin_cases j
    exacts [rfl, (low e 0).symm, ((low e 0).trans (low e 1)).symm,
      (((low e 0).trans (low e 1)).trans (low e 2)).symm]
  · rw [polygonPigments_upper]
    fin_cases j
    exacts [rfl, (up e 0).symm, ((up e 0).trans (up e 1)).symm,
      (((up e 0).trans (up e 1)).trans (up e 2)).symm]
  · rw [polygonPigments_membrane]
    obtain ⟨k, hk⟩ := j
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih (by omega), mid ⟨k, by omega⟩]
      congr 2
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt hk]

end GlFoam
