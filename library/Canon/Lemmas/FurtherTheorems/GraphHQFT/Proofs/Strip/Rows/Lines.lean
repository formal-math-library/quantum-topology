/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.FaceLabels
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Through
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Corners
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Row
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap
import Canon.Lemmas.Triangulation.SimplexRange

/-!
# The triangles of a plexus in the coordinates of the strips

A plexus cuts every strip of its graph into a row of triangles.  In the coordinates of the strip
they are the images of the linear triangles of a row, under a bijection that keeps the corners of
the strip.

## Main definitions

* `FurtherTheory.GraphHQFT.PlexusPresentation.lineVertex`: the ends of the lines of a row.
* `FurtherTheory.GraphHQFT.PlexusPresentation.IsStripMap`: such bijections for all strips.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.exists_stripMap`: they exist.
-/

open Set Function RibbonGraphB

universe v'

noncomputable section

namespace TriangulationB.Simplex

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {d : ℕ} (s : T.Simplex d)

/-- The coordinates of a point of a simplex. -/
theorem symm_toSingular_apply (y : stdSimplex ℝ (Fin (d + 1))) (v : Fin T.numVertices) :
    (T.toHomeomorph.symm (s.toSingular y)).1 v = ∑ i, if s.vertex i = v then y i else 0 := by
  have h : T.toHomeomorph.symm (s.toSingular y) = ⟨stdSimplex.map s.vertex y, _⟩ :=
    T.toHomeomorph.symm_apply_apply _
  rw [h]
  change (stdSimplex.map s.vertex y : Fin T.numVertices → ℝ) v = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

end TriangulationB.Simplex

namespace FurtherTheory.GraphHQFT.PlexusPresentation

open RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : PlexusPresentation P)
  (l : P.graph.Leg)

/-- The marks of the triangles of a strip. -/
abbrev mark (i : Fin (Q.number l)) : Bool :=
  (Q.strip l i).2

/-- The ends of the lines between the triangles of a strip, behind and in front. -/
def lineVertex (i : Fin (Q.number l + 1)) (z : Bool) : Fin Q.T.numVertices :=
  ((Q.isRow l).choose i).vertex (bif z then 1 else 0)

theorem lineVertex_zero (z : Bool) :
    Q.lineVertex l 0 z = (Q.edge (.inr l.1)).vertex (bif z then 1 else 0) := by
  rw [lineVertex, (Q.isRow l).choose_spec.1]

theorem lineVertex_last (z : Bool) :
    Q.lineVertex l (Fin.last _) z = (Q.edge (.inl l.tip.1)).vertex (bif z then 1 else 0) := by
  rw [lineVertex, (Q.isRow l).choose_spec.2.1]

variable {l}

theorem lineVertex_castSucc (i : Fin (Q.number l)) (z : Bool) :
    Q.lineVertex l i.castSucc z = (Q.strip l i).1.vertex (bif z then 2 else 0) := by
  rw [lineVertex, ← ((Q.isRow l).choose_spec.2.2 i).1, TriangulationB.Simplex.face_vertex]
  cases z <;> rfl

theorem lineVertex_succ (i : Fin (Q.number l)) (z : Bool) :
    Q.lineVertex l i.succ z = (Q.strip l i).1.vertex
      (if z = Q.mark l i then 1 else bif z then 2 else 0) := by
  rw [lineVertex, ← ((Q.isRow l).choose_spec.2.2 i).2, TriangulationB.Simplex.face_vertex, mark]
  cases (Q.strip l i).2 <;> cases z <;> rfl

/-- The corners of a triangle of a strip. -/
theorem strip_vertex (i : Fin (Q.number l)) : ⇑(Q.strip l i).1.vertex =
    ![Q.lineVertex l i.castSucc false, Q.lineVertex l i.succ (Q.mark l i),
      Q.lineVertex l i.castSucc true] := by
  rw [lineVertex_succ, if_pos rfl, lineVertex_castSucc, lineVertex_castSucc]
  funext j
  fin_cases j <;> rfl

theorem lineVertex_succ_not (i : Fin (Q.number l)) :
    Q.lineVertex l i.succ (!Q.mark l i) = Q.lineVertex l i.castSucc (!Q.mark l i) := by
  rw [lineVertex_succ, lineVertex_castSucc, if_neg (by simp)]

/-- The ends of the lines in an order in which they only fall. -/
def rank (i : Fin (Q.number l + 1)) (z : Bool) : ℤ :=
  bif z then (Q.lineVertex l i true : ℕ) else -(Q.lineVertex l i false : ℕ)

theorem rank_lt (i : Fin (Q.number l)) :
    Q.rank i.succ (Q.mark l i) < Q.rank i.castSucc (Q.mark l i) := by
  have h₁ : ((Q.strip l i).1.vertex 0 : ℕ) < (Q.strip l i).1.vertex 1 :=
    (Q.strip l i).1.vertex.strictMono (by decide)
  have h₂ : ((Q.strip l i).1.vertex 1 : ℕ) < (Q.strip l i).1.vertex 2 :=
    (Q.strip l i).1.vertex.strictMono (by decide)
  unfold rank
  simp only [lineVertex_succ, lineVertex_castSucc]
  cases Q.mark l i <;> simp [h₁, h₂]

theorem rank_succ (i : Fin (Q.number l)) :
    Q.rank i.succ (!Q.mark l i) = Q.rank i.castSucc (!Q.mark l i) := by
  have h := Q.lineVertex_succ_not i
  unfold rank
  revert h
  cases Q.mark l i <;> simp <;> exact fun h => by rw [h]

/-- The ends behind come before those in front. -/
theorem lineVertex_lt (i k : Fin (Q.number l + 1)) :
    Q.lineVertex l i false < Q.lineVertex l k true := by
  have h₁ := Row.antitone_of_lt Q.rank_lt Q.rank_succ false (le_max_left i k)
  have h₂ := Row.antitone_of_lt Q.rank_lt Q.rank_succ true (le_max_right i k)
  have h₃ : ((Q.lineVertex l (max i k) false : Fin _) : ℕ) < Q.lineVertex l (max i k) true :=
    ((Q.isRow l).choose _).vertex.strictMono (by decide : (0 : Fin 2) < 1)
  simp only [rank, cond_true, cond_false] at h₁ h₂
  refine Fin.lt_def.2 ?_
  omega

/-- A vertex has one place on the strip. -/
theorem line_eq (x : Row (Q.mark l)) {i k : Fin (Q.number l + 1)} {z z' : Bool}
    (h : Q.lineVertex l i z = Q.lineVertex l k z') : z = z' ∧ x.line i z = x.line k z' := by
  obtain rfl : z = z' := by
    cases z <;> cases z'
    exacts [rfl, ((Q.lineVertex_lt i k).ne h).elim, ((Q.lineVertex_lt k i).ne' h).elim, rfl]
  have h' : Q.rank i z = Q.rank k z := by cases z <;> simp only [rank, h, cond_true, cond_false]
  rcases le_total i k with hi | hi
  exacts [⟨rfl, Row.eq_of_eq Q.rank_lt Q.rank_succ x.line_succ hi h'⟩,
    ⟨rfl, (Row.eq_of_eq Q.rank_lt Q.rank_succ x.line_succ hi h'.symm).symm⟩]

/-- The coordinates of a point of a strip in the triangulation. -/
theorem symm_strip (i : Fin (Q.number l)) (q : stdSimplex ℝ (Fin 3)) (v : Fin Q.T.numVertices) :
    (Q.T.toHomeomorph.symm ((Q.strip l i).1.toSingular q)).1 v =
      Row.value (Q.mark l) (fun k z => if Q.lineVertex l k z = v then 1 else 0) i q := by
  rw [TriangulationB.Simplex.symm_toSingular_apply, Q.strip_vertex, Fin.sum_univ_three, Row.value]
  simp only [mul_ite, mul_one, mul_zero]
  rfl

theorem sum_corner (x : Row (Q.mark l)) : ∃ pos : Fin Q.T.numVertices → ℝ × ℝ, ∀ i,
    ∀ q : stdSimplex ℝ (Fin 3), ∑ j, q j • x.corner i j =
      ∑ v, (Q.T.toHomeomorph.symm ((Q.strip l i).1.toSingular q)).1 v • pos v := by
  let pos : Fin Q.T.numVertices → ℝ × ℝ :=
    extend (fun a : Fin (Q.number l + 1) × Bool => Q.lineVertex l a.1 a.2)
      (fun a => (x.line a.1 a.2, outward a.2)) 0
  have hpos : ∀ k z, pos (Q.lineVertex l k z) = (x.line k z, outward z) := fun k z =>
    FactorsThrough.extend_apply (f := fun a : Fin (Q.number l + 1) × Bool => Q.lineVertex l a.1 a.2)
      (fun a b h => by
        obtain ⟨h₁, h₂⟩ := Q.line_eq x h
        exact Prod.ext h₂ (congrArg outward h₁)) _ (k, z)
  refine ⟨pos, fun i q => ?_⟩
  simp only [TriangulationB.Simplex.symm_toSingular_apply, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Q.strip_vertex]
  refine congrArg _ ?_
  fin_cases j
  exacts [(hpos _ _).symm, (hpos _ _).symm, (hpos _ _).symm]

/-- **Triangles of a strip meet** as those of the row do. -/
theorem toSingular_eq_iff (x : Row (Q.mark l)) {i i' : Fin (Q.number l)}
    {q q' : stdSimplex ℝ (Fin 3)} :
    (Q.strip l i).1.toSingular q = (Q.strip l i').1.toSingular q' ↔
      ∑ j, q j • x.corner i j = ∑ j, q' j • x.corner i' j := by
  obtain ⟨pos, hpos⟩ := Q.sum_corner x
  refine ⟨fun h => by rw [hpos, hpos, h], fun h => Q.T.toHomeomorph.symm.injective
    (Subtype.ext (funext fun v => ?_))⟩
  rw [Q.symm_strip, Q.symm_strip]
  exact x.sum_eq_of_eq (fun i => by simp only [Q.lineVertex_succ_not]) h

variable (l)

theorem strip_eq_union : l.strip = ⋃ i, range (Q.strip l i).1.toSingular := by
  rw [Q.strip_eq]
  exact iUnion_congr fun i => ((Q.strip l i).1.range_toSingular_eq_simplex).symm

/-- **A strip in the coordinates of its row.** -/
theorem exists_bijOn (x : Row (Q.mark l)) : ∃ α : ℝ × ℝ → ℝ × ℝ, ContinuousOn α stripBox ∧
    BijOn α stripBox stripBox ∧ ∀ i q o, (Q.strip l i).1.toSingular q =
      block (l.tip, o) ((α (∑ j, q j • x.corner i j)).1, 0, (α (∑ j, q j • x.corner i j)).2) := by
  have hc := fun i => l.exists_coord (Q.strip l i).1.toSingular fun q => by
    rw [Q.strip_eq_union]
    exact mem_iUnion.2 ⟨i, mem_range_self q⟩
  choose c hc hcb using hc
  have hinj := injOn_strip (l.tip, true)
  have heq : ∀ i i' q q', c i q = c i' q' ↔
      ∑ j, q j • x.corner i j = ∑ j, q' j • x.corner i' j := by
    intro i i' q q'
    rw [← Q.toSingular_eq_iff x, ← hcb i true q, ← hcb i' true q']
    exact ⟨fun h => by rw [h], fun h => hinj (hc _ _) (hc _ _) h⟩
  let π : Fin (Q.number l) × stdSimplex ℝ (Fin 3) → stripBox := fun y =>
    ⟨_, x.sum_corner_mem y.1 y.2⟩
  have hπ : Surjective π := fun p => by
    obtain ⟨i, q, h⟩ := x.exists_corner_sum p.2
    exact ⟨(i, q), Subtype.ext h⟩
  have hπc : Continuous π := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i => ?_) _
    exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp
      continuous_subtype_val).smul (continuous_const (y := x.corner i j))
  have hq : Topology.IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc hπ
  let β : stripBox → ℝ × ℝ := fun p => c (surjInv hπ p).1 (surjInv hπ p).2
  have hβ : ∀ y, β (π y) = c y.1 y.2 := fun y =>
    (heq _ _ _ _).2 (congrArg Subtype.val (surjInv_eq hπ (π y)))
  have hβc : Continuous β := hq.continuous_iff.2 (by
    rw [show β ∘ π = fun y => c y.1 y.2 from funext hβ]
    exact continuous_prod_of_discrete_left.2 fun i => (c i).continuous)
  classical
  let α : ℝ × ℝ → ℝ × ℝ := fun p => if h : p ∈ stripBox then β ⟨p, h⟩ else p
  have hα : ∀ i q, α (∑ j, q j • x.corner i j) = c i q := fun i q =>
    (dif_pos (x.sum_corner_mem i q)).trans (hβ (i, q))
  have hα' : ∀ p ∈ stripBox, ∃ i, ∃ q : stdSimplex ℝ (Fin 3),
      ∑ j, q j • x.corner i j = p ∧ α p = c i q := fun p hp => by
    obtain ⟨i, q, rfl⟩ := x.exists_corner_sum hp
    exact ⟨i, q, rfl, hα i q⟩
  refine ⟨α, continuousOn_iff_continuous_domRestrict.2 ?_, ⟨fun p hp => ?_, fun p hp p' hp' h => ?_,
    fun p hp => ?_⟩, fun i q o => ?_⟩
  · rw [show stripBox.domRestrict α = β from funext fun p => dif_pos p.2]
    exact hβc
  · obtain ⟨i, q, -, h⟩ := hα' p hp
    rw [h]
    exact hc i q
  · obtain ⟨i, q, rfl, h₁⟩ := hα' p hp
    obtain ⟨i', q', rfl, h₂⟩ := hα' p' hp'
    exact (heq _ _ _ _).1 (h₁.symm.trans (h.trans h₂))
  · have : block (l.tip, true) (p.1, 0, p.2) ∈ l.strip := by
      rw [l.strip_eq true]
      exact ⟨p, hp, rfl⟩
    rw [Q.strip_eq_union] at this
    obtain ⟨i, q, h⟩ := mem_iUnion.1 this
    rw [← hcb i true q] at h
    exact ⟨_, x.sum_corner_mem i q, (hα i q).trans (hinj (hc i q) hp h)⟩
  · rw [hα]
    exact (hcb i o q).symm

/-- The line over the middle of the coupon (`true`) or of the arc (`false`). -/
def lastLine (e : Bool) : Fin (Q.number l + 1) :=
  bif e then 0 else Fin.last _

theorem vertex_lastLine (e z o : Bool) : Q.T.vertex (Q.lineVertex l (Q.lastLine l e) z) =
    block (l.tip, o) (level e, 0, outward z) := by
  have key : Q.T.vertex (Q.lineVertex l (Q.lastLine l e) z) =
      P.graph.thick (bif e then .inr l.1 else .inl l.tip.1) (1 / 2, 1 / 2, outward z) := by
    cases e <;> simp only [lastLine, cond_true, cond_false, lineVertex_zero, lineVertex_last] <;>
      cases z
    exacts [Q.vertex_back _, Q.vertex_front _, Q.vertex_back _, Q.vertex_front _]
  rw [key]
  cases e
  · refine Eq.symm ((block_zero_arm l o (s := 0) (by norm_num) _).trans ?_)
    simp
    rfl
  · obtain ⟨q, rfl, e⟩ := block_zero_seat l o (s := 1) (by norm_num) le_rfl (outward_mem z)
    refine Eq.symm (e.trans ?_)
    simp
    rfl

include Q in
/-- All ends of arcs are on coupons. -/
theorem exists_tip (h : Fin P.graph.arcs × Bool) : ∃ l : P.graph.Leg, l.tip = h :=
  Q.exists_tip_eq h.1 h.2

variable {l}

/-- The coordinates of a point on the first or on the last line. -/
theorem symm_strip_of_level (x : Row (Q.mark l)) {i : Fin (Q.number l)} {q : stdSimplex ℝ (Fin 3)}
    {e : Bool} {ζ : ℝ} (h : ∑ j, q j • x.corner i j = (level e, ζ)) (v : Fin Q.T.numVertices) :
    (Q.T.toHomeomorph.symm ((Q.strip l i).1.toSingular q)).1 v =
      (1 - ζ) / 2 * (if Q.lineVertex l (Q.lastLine l e) false = v then 1 else 0) +
        (1 + ζ) / 2 * (if Q.lineVertex l (Q.lastLine l e) true = v then 1 else 0) := by
  rw [Q.symm_strip]
  have hF : ∀ i : Fin (Q.number l),
      (if Q.lineVertex l i.succ (!Q.mark l i) = v then (1 : ℝ) else 0) =
        if Q.lineVertex l i.castSucc (!Q.mark l i) = v then 1 else 0 :=
    fun i => by rw [Q.lineVertex_succ_not]
  cases e
  · exact x.value_of_last (F := fun k z => if Q.lineVertex l k z = v then (1 : ℝ) else 0) hF h
  · exact x.value_of_zero (F := fun k z => if Q.lineVertex l k z = v then (1 : ℝ) else 0) hF h

/-- The bijections `A` of the strips carry the triangles of the rows `x` to those of the plexus. -/
def IsStripMap (x : ∀ l, Row (Q.mark l)) (A : P.graph.StripMap) : Prop :=
  ∀ l i q o, (Q.strip l i).1.toSingular q =
    block (l.tip, o) ((A.map l.tip (∑ j, q j • (x l).corner i j)).1, 0,
      (A.map l.tip (∑ j, q j • (x l).corner i j)).2)

/-- **The strips in the coordinates of their rows.** -/
theorem exists_stripMap (x : ∀ l, Row (Q.mark l)) : ∃ A, Q.IsStripMap x A := by
  choose α hα hb hαb using fun l => Q.exists_bijOn l (x l)
  choose leg hleg using Q.exists_tip
  have hleg' : ∀ l : P.graph.Leg, leg l.tip = l := fun l => Leg.injective_tip (hleg _)
  -- the coordinates on the first and on the last line
  have key : ∀ l o e, ∀ ζ ∈ Icc (-1 : ℝ) 1, ∀ v, (Q.T.toHomeomorph.symm
      (block (l.tip, o) ((α l (level e, ζ)).1, 0, (α l (level e, ζ)).2))).1 v =
        (1 - ζ) / 2 * (if Q.lineVertex l (Q.lastLine l e) false = v then 1 else 0) +
          (1 + ζ) / 2 * (if Q.lineVertex l (Q.lastLine l e) true = v then 1 else 0) := by
    intro l o e ζ hζ v
    obtain ⟨i, q, h⟩ := (x l).exists_corner_sum (p := (level e, ζ)) ⟨level_mem e, hζ⟩
    rw [← h, ← hαb, Q.symm_strip_of_level (x l) h]
  have hcorner : ∀ l (s z : Bool), α l (level s, outward z) = (level s, outward z) := by
    intro l s z
    have hm : ((level s, outward z) : ℝ × ℝ) ∈ stripBox := ⟨level_mem s, outward_mem z⟩
    refine injOn_strip (l.tip, true) ((hb l).mapsTo hm) hm ?_
    refine Eq.trans ?_ (Q.vertex_lastLine l s z true)
    refine Q.T.toHomeomorph.symm.injective (Subtype.ext (funext fun v => ?_))
    rw [key l true s _ (outward_mem z), TriangulationB.vertex, Homeomorph.symm_apply_apply,
      AbstractSimplicialComplex.coe_vertex, Pi.single_apply]
    cases z <;> simp [outward, eq_comm]
  refine ⟨⟨fun h => α (leg h), fun h => hα _, fun h => hb _, fun h => hcorner _, ?_⟩,
    fun l i q o => ?_⟩
  · rintro ⟨h, o⟩ ⟨h', o'⟩ ⟨s, ζ⟩ hp ⟨s', ζ'⟩ hq e
    obtain ⟨l, rfl⟩ : ∃ l : P.graph.Leg, l.tip = h := ⟨_, hleg h⟩
    obtain ⟨l', rfl⟩ : ∃ l : P.graph.Leg, l.tip = h' := ⟨_, hleg h'⟩
    simp only [hleg']
    obtain ⟨h₃, h⟩ := strip_cases l l' o o' hp hq e
    obtain rfl : ζ = ζ' := h₃
    have hlevel : ∀ e, s = level e → s' = level e →
        (∀ z, Q.lineVertex l (Q.lastLine l e) z = Q.lineVertex l' (Q.lastLine l' e) z) →
          block (l.tip, o) ((α l (s, ζ)).1, 0, (α l (s, ζ)).2) =
            block (l'.tip, o') ((α l' (s', ζ)).1, 0, (α l' (s', ζ)).2) := by
      rintro b rfl rfl h
      refine Q.T.toHomeomorph.symm.injective (Subtype.ext (funext fun v => ?_))
      rw [key l o b ζ hp.2, key l' o' b ζ hp.2, h, h]
    rcases h with ⟨rfl, h₁⟩ | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩
    · obtain rfl : s = s' := h₁
      exact block_zero_eq l.tip o o' ((hb l).mapsTo hp)
    · exact hlevel false h₁ h₂ fun z => by
        simp only [lastLine, cond_false, lineVertex_last, h]
    · exact hlevel true h₁ h₂ fun z => by
        simp only [lastLine, cond_true, lineVertex_zero, h]
  · simp only [hleg']
    exact hαb l i q o

end FurtherTheory.GraphHQFT.PlexusPresentation

end
