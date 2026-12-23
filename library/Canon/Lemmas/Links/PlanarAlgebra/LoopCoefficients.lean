/-
Values of the coefficients at the loops of a graph.
-/
import Canon.Lemmas.Links.PlanarAlgebra.EdgeBasisWeights
import Canon.Published.PlanarAlgebra.LoopCoefficients

/-!
# Values of the coefficients at the loops of a graph

The element of a loop is computed in the calculus of the planar algebra. The map of a reversed edge
is a multiple of the adjoint of the map of the edge, and it follows that one strand has the same
coefficients as in the planar algebra of the graph with the weights of the edge basis.

## Main results

* `Published.PlanarAlgebra.EdgeBasis.towerSingle_loopDiagram`: the closed diagram in the calculus.
* `Published.PlanarAlgebra.EdgeBasis.loopCoeff_unit`: the coefficients of one strand.
-/

noncomputable section

namespace Published.PlanarAlgebra

open ShadedPlanar PlanarEmbedding BipartiteMultigraph

universe u v

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}
  {δ : ℝ} (h : IsSubfactor O δ) {V : Type v} [Fintype V] {G : BipartiteMultigraph V}
  (B : EdgeBasis O G)

namespace EdgeBasis

/-- The projections are idempotent. -/
theorem act_projBox (v : V) :
    (subfactorCalculus h).act (B.depth v) (B.depth v) (B.projBox v) (B.projBox v) =
      B.projBox v := by
  have e := (B.isMinimalProjection v).1.2
  rw [projBox, ← towerSingle_mul' h, e]

/-- The map of a reversed edge, in the calculus. -/
theorem edgeBox_reverse {v w : V} (i : Fin (G.adj v w)) :
    B.edgeBox (i.cast (G.adj_comm v w)) = (√(B.weight v / B.weight w) : ℂ) •
      (subfactorCalculus h).act (B.depth v) (B.depth v) (B.projBox v)
        ((subfactorCalculus h).adj (B.edgeBox i)) := by
  have e := congrArg (towerSingle (c := (false, mid B.depth w v))) (B.box_reverse v w i)
  rw [map_smul, bend, towerSingle_join h, towerSingle_star h (c := (false, mid B.depth v w)),
    show 2 * B.depth v - B.depth v = B.depth v by omega] at e
  exact e

/-- The points of the adjoint of the map of an edge. -/
theorem adj_edgeBox_mem {v w : V} (i : Fin (G.adj v w)) :
    (subfactorCalculus h).adj (B.edgeBox i) ∈
      (subfactorCalculus h).gr false (B.depth v + 1 + B.depth w) := by
  rw [show B.depth v + 1 + B.depth w = B.depth w + (B.depth v + 1) by omega]
  exact (subfactorCalculus h).adj_mem (B.edgeBox_mem h i)

/-- The projection at the end of an edge does not change the map of the edge. -/
theorem act_projBox_edgeBox {v w : V} (i : Fin (G.adj v w)) :
    (subfactorCalculus h).act (B.depth w) (B.depth w) (B.projBox w) (B.edgeBox i) =
      B.edgeBox i := by
  set K := subfactorCalculus h
  have hi : (i.cast (G.adj_comm v w)).cast (G.adj_comm w v) = i := by
    ext
    rfl
  have e := B.edgeBox_reverse h (i.cast (G.adj_comm v w))
  have hb := B.adj_edgeBox_mem h (i.cast (G.adj_comm v w))
  rw [hi] at e
  rw [e, map_smul, ← K.act_assoc (B.projBox_mem h w) (B.projBox_mem h w) (r := 1 + B.depth v)
    (by convert hb using 2; omega), B.act_projBox h]

/-- The adjoint of the map of an edge, by the map of the reversed edge. -/
theorem adj_edgeBox {v w : V} (i : Fin (G.adj v w)) :
    (subfactorCalculus h).adj (B.edgeBox i) = (√(B.weight w / B.weight v) : ℂ) •
      (subfactorCalculus h).act (B.depth v + 1) (B.depth w)
        (B.edgeBox (i.cast (G.adj_comm v w))) (B.projBox w) := by
  have hi : (i.cast (G.adj_comm v w)).cast (G.adj_comm w v) = i := by
    ext
    rfl
  have hp : (subfactorCalculus h).adj (B.projBox w) = B.projBox w := by
    rw [projBox, ← towerSingle_star h (c := (false, B.depth w)), (B.isMinimalProjection w).1.1]
  have e := B.edgeBox_reverse h (i.cast (G.adj_comm v w))
  have hb := B.adj_edgeBox_mem h (i.cast (G.adj_comm v w))
  rw [hi] at e
  have hpar : Even (B.depth w + (B.depth v + 1)) := ⟨mid B.depth v w, by
    have := two_mul_mid B.bodd_depth i
    omega⟩
  rw [e, map_smulₛₗ, Complex.conj_ofReal,
    (subfactorCalculus h).adj_act hpar (B.projBox_mem h w) (by convert hb using 2; omega), hp,
    (subfactorCalculus h).adj_adj]

/-- The projection at the start of an edge does not change the map of the edge. -/
theorem act_projBox_adj_edgeBox {v w : V} (i : Fin (G.adj v w)) :
    (subfactorCalculus h).act (B.depth v) (B.depth v) (B.projBox v)
      ((subfactorCalculus h).adj (B.edgeBox i)) = (subfactorCalculus h).adj (B.edgeBox i) := by
  have hb := B.edgeBox_mem h (i.cast (G.adj_comm v w))
  rw [B.adj_edgeBox h i, map_smul, ← (subfactorCalculus h).act_assoc_add (B.projBox_mem h v)
    (by convert hb using 2; omega) (B.projBox_mem h w), B.act_projBox_edgeBox h]

/-- The map of a reversed edge is a multiple of the adjoint of the map of the edge. -/
theorem edgeBox_reverse' {v w : V} (i : Fin (G.adj v w)) :
    B.edgeBox (i.cast (G.adj_comm v w)) =
      (√(B.weight v / B.weight w) : ℂ) • (subfactorCalculus h).adj (B.edgeBox i) := by
  rw [B.edgeBox_reverse h, B.act_projBox_adj_edgeBox h]

include h in
/-- The element of a path without edges. -/
theorem towerSingle_pathBox_nil (v : V) :
    towerSingle (B.pathBox [] (rfl : IsPath v ([] : List G.Dart) v)) = B.projBox v := by
  have e : B.pathBox [] (rfl : IsPath v ([] : List G.Dart) v) =
    join O (B.depth v) (B.proj v) (B.proj v) _ _ _ := rfl
  rw [e, towerSingle_join h, show 2 * B.depth v - B.depth v = B.depth v by omega]
  exact B.act_projBox h v

/-- The element of a path with a first edge. -/
theorem towerSingle_pathBox_cons {w : V} (d : G.Dart) {l : List G.Dart} (hl : IsPath d.dst l w) :
    towerSingle (B.pathBox (d :: l) (⟨rfl, hl⟩ : IsPath d.src (d :: l) w)) =
      (subfactorCalculus h).act (B.depth w + l.length) (B.depth d.dst)
        (towerSingle (B.pathBox l hl)) (B.edgeBox d.index) := by
  have e : B.pathBox (d :: l) (⟨rfl, hl⟩ : IsPath d.src (d :: l) w) =
    join O (B.depth d.dst) (B.pathBox l hl) (B.box d.src d.dst d.index) _ _ _ := rfl
  rw [e, towerSingle_join h, B.exists_two_mul_eq hl, Nat.add_sub_cancel]

/-- The closed diagram of an element and a loop. -/
theorem towerSingle_loopDiagram {c : Colour} (x : P c) (γ : G.Loop c) :
    towerSingle (B.loopDiagram x γ) = (subfactorCalculus h).contract 0 (B.depth γ.1.1)
      ((subfactorCalculus h).contract (B.depth γ.1.1) (2 * c.2)
        ((subfactorCalculus h).ins (B.depth γ.1.1 + 2 * c.2) (towerSingle x)
          (towerSingle (B.pathBox γ.1.2 γ.2.2.2)))) := by
  rw [loopDiagram, single_act_eq_towerWord h.toIsPlanarAlgebra]
  simp only [pairTangle, towerWord, List.foldl_cons, List.foldl_append, foldl_maxes, towerStep]
  rw [towerIns_unit]
  rfl

include h in
/-- The element of a path with one edge is the map of the edge. -/
theorem towerSingle_pathBox_singleton (d : G.Dart) :
    towerSingle (B.pathBox [d] (⟨rfl, rfl⟩ : IsPath d.src [d] d.dst)) = B.edgeBox d.index := by
  rw [B.towerSingle_pathBox_cons h d (l := []) (w := d.dst) rfl, B.towerSingle_pathBox_nil h]
  exact B.act_projBox_edgeBox h d.index

/-- The closure of the maps of two edges in opposite directions. -/
theorem coeff_contract_act_edgeBox {v w : V} (i : Fin (G.adj v w)) (j : Fin (G.adj w v)) :
    (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 (B.depth v)
      ((subfactorCalculus h).act (B.depth v) (B.depth w + 1) (B.edgeBox j) (B.edgeBox i))) =
      if j = i.cast (G.adj_comm v w) then (√(B.weight v / B.weight w) * B.weight w : ℂ) else 0 := by
  set K := subfactorCalculus h
  obtain ⟨j, rfl⟩ : ∃ k : Fin (G.adj v w), k.cast (G.adj_comm v w) = j :=
    ⟨j.cast (G.adj_comm w v), by ext; rfl⟩
  have hij : j.cast (G.adj_comm v w) = i.cast (G.adj_comm v w) ↔ i = j :=
    ⟨fun e => (Fin.cast_injective _ e).symm, fun e => e ▸ rfl⟩
  have hpar : Even (B.depth v + 1 + B.depth w) := ⟨mid B.depth v w, by
    have := two_mul_mid B.bodd_depth i
    omega⟩
  have hshift : ∀ f g : Tower P false, K.contract 0 (B.depth v)
      (K.act (B.depth v) (B.depth w + 1) f g) =
      K.contract 0 (B.depth v + 1) (K.act (B.depth v + 1) (B.depth w) f g) := by
    intro f g
    rw [SliceCalculus.act_apply, SliceCalculus.act_apply]
    have h1 := K.contract_add (B.depth v) (B.depth w + 1) 0 (K.ins 0 f g)
    have h2 := K.contract_add (B.depth v + 1) (B.depth w) 0 (K.ins 0 f g)
    rw [Nat.zero_add] at h1 h2
    rw [← h1, ← h2, Nat.add_right_comm, Nat.add_assoc]
  rw [B.edgeBox_reverse' h j, map_smul, LinearMap.smul_apply, map_smul, map_smul, hshift,
    K.contract_act_comm hpar (B.adj_edgeBox_mem h j) (B.edgeBox_mem h i), B.act_adj_edgeBox h i j]
  simp only [hij]
  split_ifs
  · rw [B.ofReal_weight h w, trace_eq h, smul_eq_mul]
  · simp

/-- The coefficients of the empty diagram are one. -/
theorem loopCoeff_empty (s : Bool) : B.loopCoeff h (s, 0) (O.empty s) = 1 := by
  set K := subfactorCalculus h
  funext γ
  obtain ⟨⟨v, l⟩, hs, hl, hp⟩ := γ
  obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hl
  have hv : s = PlanarEmbedding.shade false (B.depth v) := by
    rw [shade_eq_shade, ← show G.side v = s from hs, ← B.bodd_depth]
    simp [ShadedPlanar.shade]
  have hu : towerSingle (O.empty s) = K.unit s := towerSingle_unit h 0
  have key : towerSingle (B.loopDiagram (O.empty s) (⟨(v, []), hs, hl, hp⟩ : G.Loop (s, 0))) =
      K.contract 0 (B.depth v) (B.projBox v) := by
    refine (B.towerSingle_loopDiagram h (O.empty s) _).trans ?_
    show K.contract 0 (B.depth v) (K.ins (B.depth v) (towerSingle (O.empty s))
      (towerSingle (B.pathBox [] _))) = _
    rw [B.towerSingle_pathBox_nil h, hu, K.unit_ins hv (B.projBox_mem h v) (by omega)]
  show O.scalar false (B.loopDiagram (O.empty s) _) / (B.weight v : ℂ) = 1
  rw [div_eq_one_iff_eq (Complex.ofReal_ne_zero.2 (B.weight_pos h v).ne'), ← towerCoeff_single h]
  refine (congrArg (towerCoeff h) key).trans ?_
  rw [B.ofReal_weight h, trace_eq h]
  rfl

omit [Fintype V] in
/-- A loop of length two runs along an edge and comes back. -/
theorem exists_loop_eq {s : Bool} (γ : G.Loop (s, 1)) :
    ∃ (v w : V) (i : Fin (G.adj v w)) (j : Fin (G.adj w v)) (hv : G.side v = s),
      γ = ⟨(v, [⟨v, w, i⟩, ⟨w, v, j⟩]), hv, rfl, rfl, rfl, rfl⟩ := by
  obtain ⟨⟨v, l⟩, hs, hl, hp⟩ := γ
  obtain ⟨⟨a, b, i⟩, ⟨b', a', j⟩, rfl⟩ : ∃ d d', l = [d, d'] := by
    match l with
    | [d, d'] => exact ⟨d, d', rfl⟩
  have h1 : a = v := hp.1
  have h2 : b' = b := hp.2.1
  have h3 : a' = v := hp.2.2
  subst h1 h2 h3
  exact ⟨a', b', i, j, hs, rfl⟩

/-- The coefficients of one strand are those of one strand in the graph planar algebra with the
weights of the edge basis. -/
theorem loopCoeff_unit (s : Bool) :
    B.loopCoeff h (s, 1) (O.unit s 1) = (G.planarAlgebra B.weight (B.weight_pos h)).unit s 1 := by
  set K := subfactorCalculus h
  funext γ
  obtain ⟨v, w, i, j, hv, rfl⟩ := exists_loop_eq γ
  have hm : B.depth w + (B.depth v + 1) = 2 * mid B.depth v w := by
    rw [two_mul_mid B.bodd_depth i]
    omega
  have key : towerSingle (B.loopDiagram (O.unit s 1)
      (⟨(v, [⟨v, w, i⟩, ⟨w, v, j⟩]), hv, rfl, rfl, rfl, rfl⟩ : G.Loop (s, 1))) =
      K.contract 0 (B.depth v)
        (K.act (B.depth v) (B.depth w + 1) (B.edgeBox j) (B.edgeBox i)) := by
    have hpath : IsPath v [(⟨v, w, i⟩ : G.Dart), ⟨w, v, j⟩] v := ⟨rfl, rfl, rfl⟩
    have e : towerSingle (B.pathBox [⟨v, w, i⟩, ⟨w, v, j⟩] hpath) =
        K.act (B.depth v + 1) (B.depth w) (B.edgeBox j) (B.edgeBox i) :=
      (B.towerSingle_pathBox_cons h ⟨v, w, i⟩ (l := [⟨w, v, j⟩]) (w := v) ⟨rfl, rfl⟩).trans
        (congrArg (fun y => K.act (B.depth v + 1) (B.depth w) y (B.edgeBox i))
          (B.towerSingle_pathBox_singleton h ⟨w, v, j⟩))
    have hs : s = PlanarEmbedding.shade false (B.depth v + 2) := by
      rw [shade_add_two, shade_eq_shade, ← hv, ← B.bodd_depth]
      simp [ShadedPlanar.shade]
    have hy : K.act (B.depth v + 1) (B.depth w) (B.edgeBox j) (B.edgeBox i) ∈
        K.gr false (B.depth v + 1 + (B.depth v + 1)) :=
      K.act_mem (by convert B.edgeBox_mem h j using 2; omega) (B.edgeBox_mem h i)
    refine (B.towerSingle_loopDiagram h (O.unit s 1) _).trans ?_
    show K.contract 0 (B.depth v) (K.contract (B.depth v) 2 (K.ins (B.depth v + 2)
      (towerSingle (O.unit s 1)) (towerSingle (B.pathBox [⟨v, w, i⟩, ⟨w, v, j⟩] hpath)))) = _
    rw [e, towerSingle_unit h, SliceCalculus.idn_succ, SliceCalculus.idn_zero,
      K.ins_cup hs (K.unit_mem s) hy (by omega) le_rfl, K.unit_ins hs hy (by omega), Nat.add_zero]
    show K.contract 0 (B.depth v) (K.cap (B.depth v) (K.cap (B.depth v + 1)
      (K.cup (B.depth v + 1 + 1) _))) = _
    rw [K.cap_cup_succ hy (by omega)]
    rfl
  have hd : (⟨w, v, j⟩ : G.Dart) = Dart.rev ⟨v, w, i⟩ ↔ j = i.cast (G.adj_comm v w) := by
    simp [Dart.rev]
  have hreal : √(B.weight v / B.weight w) * B.weight w =
      √(B.weight w / B.weight v) * B.weight v := by
    have h1 := B.weight_pos h v
    have h2 := B.weight_pos h w
    have h3 := Real.sqrt_pos.2 h1
    have h4 := Real.sqrt_pos.2 h2
    rw [Real.sqrt_div h1.le, Real.sqrt_div h2.le, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff h4.ne' h3.ne']
    linear_combination B.weight w * Real.mul_self_sqrt h1.le -
      B.weight v * Real.mul_self_sqrt h2.le
  have hunit : (G.planarAlgebra B.weight (B.weight_pos h)).unit s 1
      (⟨(v, [⟨v, w, i⟩, ⟨w, v, j⟩]), hv, rfl, rfl, rfl, rfl⟩ : G.Loop (s, 1)) =
      if j = i.cast (G.adj_comm v w) then (√(B.weight w / B.weight v) : ℂ) else 0 := by
    show stateSum (X := (Empty.elim : Empty → Colour)) B.weight nofun [Slice.min 0]
      (v, [⟨v, w, i⟩, ⟨w, v, j⟩]) = _
    simp [stateSum, sliceStep, hd]
  rw [hunit]
  show O.scalar false (B.loopDiagram (O.unit s 1) _) / (B.weight v : ℂ) = _
  rw [← towerCoeff_single h]
  refine (congrArg (fun y => towerCoeff h y / (B.weight v : ℂ)) key).trans ?_
  refine (congrArg (· / (B.weight v : ℂ)) (B.coeff_contract_act_edgeBox h i j)).trans ?_
  split_ifs
  · rw [div_eq_iff (Complex.ofReal_ne_zero.2 (B.weight_pos h v).ne')]
    exact_mod_cast hreal
  · exact zero_div _

end EdgeBasis

end Published.PlanarAlgebra
