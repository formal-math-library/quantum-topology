/-
Signs of the crossings of drawn cables.
-/
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.FoamCategories.Kirby.CableShift
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.DrawnReadings

/-!
# Signs of drawn cables

A framed tangle diagram without ends is read off the projection of a link.  The cables of the
mirrored link in narrow ribbon tubes, directed alternately and mirrored, have as many crossings of
each sign as the cables of the diagram.

## Main definitions

* `FoamCat.IsAlternating`: the parallels of a drawn link are directed alternately.

## Main results

* `FoamCat.IsParallelPicture.card_sign_eq`: the crossings of each sign in a picture of parallels.
* `FoamCat.StrandParameters.numPositive_placedCable`,
  `FoamCat.StrandParameters.numNegative_placedCable`: those of a drawn cable.
-/

noncomputable section

open Diagram Diagram.Layered KhRTwo Set
open FoamCat.KirbyColour
open FurtherProofs.LasagnaAlgebra (mirrorMap_mirrorMap)
open scoped Manifold

namespace FoamCat

variable {r : ℕ}

/-- The direction of the parallel number `a` from the left. -/
theorem exists_getElem?_parallelStrands {n a : ℕ} (x : TangleStrand r) (ha : a < n) :
    ∃ z, (parallelStrands n x)[a]? = some z ∧
      upSign z.2 = upSign x.2 * parallelSign (laneIndex n x.2 a) := by
  have h : ∀ j : ℕ, (if Even j then (1 : ℝ) else -1) = parallelSign j := fun j => by
    rcases Nat.even_or_odd j with hj | hj
    · rw [if_pos hj, parallelSign, hj.neg_one_pow]
    · rw [if_neg (Nat.not_even_iff_odd.2 hj), parallelSign, hj.neg_one_pow]
  obtain ⟨i, up⟩ := x
  cases up
  · refine ⟨(i, !decide (Even (n - 1 - a))), ?_, ?_⟩
    · simp [parallelStrands, ha, TangleStrand.reverse]
    · simp only [upSign, ← h, laneIndex, Bool.false_eq_true, if_false]
      by_cases hj : Even (n - 1 - a) <;> simp [hj]
  · refine ⟨(i, decide (Even a)), ?_, ?_⟩
    · simp [parallelStrands, ha]
    · simp [upSign, ← h, laneIndex]

/-- The signs of the crossings of a strand that passes others. -/
theorem crossingCount_pass (ε : ℤ) (z : TangleStrand r) (o : Bool) (a b : List (TangleStrand r)) :
    ∀ p ws, crossingCount ε ((Layer.pass z o p ws).map (Layer.whisker a b)) =
      (ws.map fun w => if crossingSign z w o = ε then 1 else 0).sum
  | _, [] => rfl
  | p, x :: ws => by
    have h := crossingCount_pass ε z o a b (p ++ [x]) ws
    rw [Layer.pass, List.map_cons, List.map_cons, List.sum_cons, ← h, crossingCount,
      List.countP_cons, add_comm]
    exact congrArg (· + _) (if_congr decide_eq_true_iff rfl rfl)

/-- **The signs of the crossings in the cable of a layer.** -/
theorem crossingCount_cableLayer (ε : ℤ) (e : ℕ → List (TangleStrand r)) (l : TangleLayer r) :
    crossingCount ε (cableLayer e l) = match l.2.1 with
      | .inr (.inr (.inr (_, _, o))) => ((e l.1.length).map fun z =>
          ((e (l.1.length + 1)).map fun w => if crossingSign z w o = ε then 1 else 0).sum).sum
      | _ => 0 := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  · refine List.countP_eq_zero.2 fun c hc => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hc
    exact Bool.false_ne_true
  · refine List.countP_eq_zero.2 fun c hc => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hc
    exact Bool.false_ne_true
  · simp only [cableLayer, crossingCount]
    rw [List.countP_flatten, List.map_reverse, List.sum_reverse]
    refine congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => ?_)
    simp only [List.getElem_map, List.getElem_mapIdx]
    exact crossingCount_pass _ _ _ _ _ _ _

/-- The parallels of the two strands that cross in a layer, and whether the first one is above. -/
def crossedParallels (m : Fin r → ℕ) (l : TangleLayer r) :
    List (TangleStrand r) × List (TangleStrand r) × Bool :=
  match l.2.1 with
  | .inr (.inr (.inr (y, y', o))) =>
    (parallelStrands (cableBase m y.1) y, parallelStrands (cableBase m y'.1) y', o)
  | _ => ([], [], true)

/-- **The signs of the crossings of a cable.** -/
theorem crossingCount_cabledLayers (ε : ℤ) (ls : List (TangleLayer r)) (m : Fin r → ℕ) :
    crossingCount ε (cabledLayers ls (segmentBase ls m)).flatten = ∑ j : Fin ls.length,
      let P := crossedParallels m ls[j.1]
      ∑ a : Fin P.1.length, ∑ b : Fin P.2.1.length,
        if crossingSign P.1[a.1] P.2.1[b.1] P.2.2 = ε then 1 else 0 := by
  rw [crossingCount, List.countP_flatten, ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp) fun j h₁ h₂ => ?_)
  have hj : j < ls.length := by simpa using h₂
  simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range, List.getElem_ofFn]
  have hl := List.getElem?_eq_getElem hj
  have key : ∀ s z, ((layerSegments ls[j] 0).map Segment.strand)[s]? = some z →
      ((layerSegments ls[j] 0)[s]?).elim []
          (fun σ => parallelStrands (segmentBase ls m (j, s)) σ.strand) =
        parallelStrands (cableBase m z.1) z := fun s z hz => by
    have hz' := hz
    rw [map_strand_layerSegments _ 0, ← map_strand_layerSegments _ j] at hz'
    rw [List.getElem?_map, Option.map_eq_some_iff] at hz hz'
    obtain ⟨σ, hσ, rfl⟩ := hz
    obtain ⟨τ, hτ, h⟩ := hz'
    simp [segmentBase, segmentAt, hl, hσ, hτ, h]
  have hsum : ∀ (A B : List (TangleStrand r)) (o : Bool),
      (∑ a : Fin A.length, ∑ b : Fin B.length, if crossingSign A[a.1] B[b.1] o = ε then 1 else 0) =
        (A.map fun z => (B.map fun w => if crossingSign z w o = ε then 1 else 0).sum).sum :=
    fun A B o => (Finset.sum_congr rfl fun a _ => Fin.sum_univ_fun_getElem B
      fun w => if crossingSign A[a.1] w o = ε then 1 else 0).trans (Fin.sum_univ_fun_getElem A
        fun z => (B.map fun w => if crossingSign z w o = ε then 1 else 0).sum)
  refine (crossingCount_cableLayer ε _ ls[j]).trans (Eq.trans ?_ (hsum _ _ _).symm)
  clear hl
  generalize ls[j] = l at key ⊢
  obtain ⟨p, f | x | x | ⟨y, y', o⟩, q⟩ := l
  · exact f.elim
  · rfl
  · rfl
  · have h1 := key p.length y (by simp [map_strand_layerSegments])
    have h2 := key (p.length + 1) y' (by simp [map_strand_layerSegments])
    simp only [h1, h2, crossedParallels]
    rfl

/-- **The parallels are directed alternately**: where the drawn link runs along the parallel number
`n`, it has the direction `(-1) ^ n`. -/
def IsAlternating (Z : Canon.DrawnDiagram) (D : PlaneDiagram r) (z : Fin r → ℝ → ℝ) (m : Fin r → ℕ)
    (lev : Fin r → ℕ → ℝ) (G : Fin r → ℕ → Set ℝ) : Prop :=
  ∀ κ u i, ∀ n < m i, ∀ θ ∉ G i n, Z.link.curve κ u = ribbonPoint D z i (lev i n) θ →
    ∃ c > 0, deriv (Z.link.shadow κ) u =
      (c * parallelSign n * deriv (parallel (D i) (lev i n)) θ 0,
        c * parallelSign n * deriv (parallel (D i) (lev i n)) θ 1)

namespace IsParallelPicture

variable {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ ε : ℝ} {Z : Canon.DrawnDiagram}
  {z : Fin r → ℝ → ℝ} {m : Fin r → ℕ} {lev : Fin r → ℕ → ℝ} {G : Fin r → ℕ → Set ℝ}
  (h : IsParallelPicture Z D z ε δ m lev G) (ha : IsAlternating Z D z m lev G)
  (S : StrandParameters T D δ)
include h ha

/-- **The sign of a crossing of two parallels.** -/
theorem exists_isMeeting_sign (c : Fin Z.diagram.numCrossings) :
    ∃ (j a b : ℕ) (p q : List (TangleStrand r)) (y y' w w' : TangleStrand r) (o : Bool),
      T.layers[j]? = some (p, .inr (.inr (.inr (y, y', o))), q) ∧ IsMeeting S Z m lev j a b c ∧
      (parallelStrands (cableBase m y.1) y)[a]? = some w ∧
      (parallelStrands (cableBase m y'.1) y')[b]? = some w' ∧
      Z.diagram.sign c = crossingSign w w' o := by
  set P : Bool → EuclideanSpace ℝ (Fin 3) := fun s =>
    Z.link.curve (Z.drawing.strand (c, s)).1 (Z.drawing.strand (c, s)).2
  have hPc : ∀ s, planePoint (P s) = Z.drawing.crossingPoint c := fun s =>
    shadow_strand Z.drawing (c, s)
  choose i l θ hlev hP hG using fun s => h.exists_eq_ribbonPoint
    (show P s ∈ Z.link.image from mem_iUnion.2 ⟨_, _, rfl⟩)
  have hpar : ∀ s, parallel (D (i s)) (l s) (θ s) = parallel (D (i !s)) (l !s) (θ !s) := fun s =>
    planePoint_ribbonPoint_eq_iff.1 (by rw [hP, hP, hPc, hPc])
  have hz : z (i false) (θ false) < z (i true) (θ true) := by
    have h1 : P false 2 < P true 2 := Z.drawing.higher c
    rwa [← hP, ← hP] at h1
  obtain ⟨α, hα⟩ : ∃ α : Bool → ℝ, ∀ s, D.IsCrossingParam (i s) (i !s) (α s) (α !s) ∧
      |θ s - α s| < δ := by
    rcases h.grid.complete _ _ _ _ _ _ (hlev true) (hlev false) (hpar true) with
      ⟨h1, h2⟩ | ⟨a, b, hab, ha, hb⟩
    · exact absurd (congrArg (fun P : EuclideanSpace ℝ (Fin 3) => P 2)
        (h.ribbonPoint_eq_of_sameParam (l true) h2)) hz.ne'
    · exact ⟨fun s => if s then a else b, Bool.forall_bool.2 ⟨⟨hab.symm, hb⟩, ⟨hab, ha⟩⟩⟩
  choose n hn hl using fun s => hG s fun n => h.notMem_of_abs_sub_le (hα s).1 (hα s).2.le n
  choose f hf hf' using fun s => ha _ _ _ (n s) (hn s) (θ s)
    (h.notMem_of_abs_sub_le (hα s).1 (hα s).2.le _) (by rw [← hl, hP s])
  have hover : ∀ s, D.IsOver (i s) (α s) ↔ s = true := by
    have h1 : D.IsOver (i true) (α true) := (h.isOver_iff (hα true).1).2
      ((h.grid.height _ _ _ _ (hα false).1 _ _ (hα false).2 (hα true).2).1 hz)
    refine Bool.forall_bool.2 ⟨?_, by simpa using h1⟩
    simpa using (D.isOver_xor (hα true).1.1 (hα true).1.2).1 h1
  obtain ⟨j, ⟨p, y, y', o, q, k, hj, hy, hk⟩, -⟩ := S.existsUnique _ _ _ _ (hα true).1
  obtain ⟨k₁, k', hy₁, hy', hcr, hdet, ho, -⟩ := S.crossing j _ _ _ _ _ hj
  obtain rfl : k₁ = k := Option.some_injective _ (hy₁.symm.trans hy)
  obtain ⟨s, hp⟩ : ∃ s, SameParam k₁ (i s) (S.cross j).1 (α s) := by
    rcases D.no_triple hk (hα true).1.1 with hp | hp | hp
    · exact ⟨_, hp⟩
    · exact absurd hp (hα true).1.2
    · exact ⟨_, hp⟩
  have hp' := hcr.sameParam ((hα s).1.of_sameParam hp)
  obtain ⟨w, hw, hw'⟩ := exists_getElem?_parallelStrands y (laneIndex_lt y.2 (hn s))
  obtain ⟨w₁, hw₁, hw₁'⟩ := exists_getElem?_parallelStrands y' (laneIndex_lt y'.2 (hn !s))
  rw [laneIndex_laneIndex _ (hn _)] at hw' hw₁'
  refine ⟨j, _, _, p, q, y, y', w, w₁, o, hj, isMeeting_of_parallel_eq S hj (hα s).1 hy hp (hn s)
    (hn !s) (hα s).2 (hα !s).2 (by rw [← hl, ← hl, hpar]) (z := z) (by rw [← hl, hP, hPc]),
    by rwa [hy, hp.1], by rwa [hy', hp'.1], ?_⟩
  have hgrid := h.grid.planeDet_pos _ _ _ _ (hα s).1 _ _ _ _ (hlev s) (hlev !s) (hα s).2 (hα !s).2
  rw [D.deriv_eq_of_sameParam hp, D.deriv_eq_of_sameParam hp'] at hdet
  rw [D.over_iff_of_sameParam hp, hover] at ho
  obtain rfl : o = s := Bool.eq_iff_iff.2 ho
  have hpos : 0 < (crossingSign w w₁ o : ℝ) * Canon.Link.planeCross
      (deriv (Z.link.shadow (Z.drawing.strand (c, true)).1) (Z.drawing.strand (c, true)).2)
      (deriv (Z.link.shadow (Z.drawing.strand (c, false)).1) (Z.drawing.strand (c, false)).2) := by
    have h1 : (crossingSign w w₁ o : ℝ) =
        (if o then 1 else -1) * (upSign w.2 * upSign w₁.2) := by
      obtain ⟨_, d⟩ := w
      obtain ⟨_, d'⟩ := w₁
      cases d <;> cases d' <;> cases o <;> simp [crossingSign, upSign]
    have h2 : ∀ a : Bool → ℝ × ℝ, (if o then 1 else -1) * Canon.Link.planeCross (a true) (a false) =
        Canon.Link.planeCross (a o) (a !o) := fun a => by
      cases o
      · simp [Canon.Link.planeCross]
        ring
      · simp
    have h3 : ∀ (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 2)),
        Canon.Link.planeCross (a * v 0, a * v 1) (b * w 0, b * w 1) = a * b * planeDet v w :=
      fun a b v w => by
        simp only [Canon.Link.planeCross, planeDet]
        ring
    rw [h1, mul_right_comm, h2 fun s => deriv (Z.link.shadow (Z.drawing.strand (c, s)).1)
      (Z.drawing.strand (c, s)).2, hf', hf', h3, hw', hw₁', ← hl, ← hl]
    set A := planeDet (deriv (parallel (D (i o)) (l o)) (θ o))
      (deriv (parallel (D (i !o)) (l !o)) (θ !o))
    set B := planeDet (deriv (D (i o)) (α o)) (deriv (D (i !o)) (α !o))
    refine pos_of_mul_pos_left ((mul_pos (mul_pos (hf o) (hf !o))
      (mul_pos hdet hgrid)).trans_eq ?_) (sq_nonneg B)
    linear_combination (-f o * f (!o) * upSign y.2 * upSign y'.2 * A * B ^ 2) *
      (parallelSign_mul_self (n o) * parallelSign (n !o) ^ 2 + parallelSign_mul_self (n !o))
  have h2 : crossingSign w w₁ o = 1 ∨ crossingSign w w₁ o = -1 := by
    unfold crossingSign
    split_ifs <;> simp
  rw [Canon.LinkDiagram.sign]
  rcases h2 with h2 | h2 <;> rw [h2] at hpos ⊢
  · exact if_pos ((Z.drawing.positive c).2 (by simpa using hpos))
  · refine if_neg fun h3 => ?_
    have := (Z.drawing.positive c).1 h3
    push_cast at hpos
    linarith

omit ha in
/-- Each two parallels of the strands of a crossing cross. -/
theorem exists_isMeeting {j : ℕ} {p q : List (TangleStrand r)} {y y' : TangleStrand r} {o : Bool}
    (hl : T.layers[j]? = some (p, .inr (.inr (.inr (y, y', o))), q)) {a b : ℕ}
    (ha : a < cableBase m y.1) (hb : b < cableBase m y'.1) : ∃ c, IsMeeting S Z m lev j a b c := by
  obtain ⟨i, i', hi, hi', hcr, hdet, ho, -⟩ := S.crossing j _ _ _ _ _ hl
  rw [hi] at ha
  rw [hi'] at hb
  have : Nonempty (CodeArc Z.diagram) := by
    obtain ⟨κ, u, -⟩ := mem_iUnion.1 (h.mem i a ha (S.cross j).1
      (h.notMem_of_abs_sub_le hcr (by simpa using h.grid.δ_pos.le) a))
    exact ⟨codeArc _ (pointAt Z κ u)⟩
  obtain ⟨ξ, η, -, -, hc⟩ := h.exists_arcGrid hcr y.2 y'.2 o hdet ho
  obtain ⟨c, θ, θ', hθ, hθ', he, hx, -⟩ := hc a ha b hb
  exact ⟨c, p, q, y, y', o, i, i', θ, θ', hl, hi, hi', ha, hb, hθ, hθ', he, hx⟩

include S in
/-- **The drawn link has the signs of the cable.** -/
theorem card_sign_eq (τ : ℤ) : (Finset.univ.filter fun c => Z.diagram.sign c = τ).card =
    crossingCount τ (cabledLayers T.layers (segmentBase T.layers m)).flatten := by
  have hf : ∀ t : Σ j : Fin T.layers.length, Fin (crossedParallels m T.layers[j.1]).1.length ×
      Fin (crossedParallels m T.layers[j.1]).2.1.length, ∃ c,
        IsMeeting S Z m lev t.1 t.2.1 t.2.2 c := by
    rintro ⟨⟨j, hj⟩, ⟨a, ha⟩, b, hb⟩
    change ∃ c, IsMeeting S Z m lev j a b c
    have hl := List.getElem?_eq_getElem hj
    generalize T.layers[j] = l at ha hb hl
    obtain ⟨p, g | x | x | ⟨y, y', o⟩, q⟩ := l
    · exact g.elim
    · exact absurd ha (Nat.not_lt_zero _)
    · exact absurd ha (Nat.not_lt_zero _)
    · exact h.exists_isMeeting S hl (ha.trans_eq (length_parallelStrands _ _))
        (hb.trans_eq (length_parallelStrands _ _))
  choose f hf using hf
  have hsign : ∀ t, Z.diagram.sign (f t) =
      crossingSign (crossedParallels m T.layers[t.1.1]).1[t.2.1.1]
        (crossedParallels m T.layers[t.1.1]).2.1[t.2.2.1]
        (crossedParallels m T.layers[t.1.1]).2.2 := by
    intro t
    obtain ⟨j, a, b, p, q, y, y', w, w', o, hl, hm, hw, hw', hs⟩ :=
      h.exists_isMeeting_sign ha S (f t)
    have he := (h.existsUnique_isMeeting S (f t)).unique (y₁ := (j, a, b)) (y₂ := (_, _, _)) hm
      (hf t)
    obtain ⟨rfl, rfl, rfl⟩ : j = t.1 ∧ a = t.2.1 ∧ b = t.2.2 := by simpa using he
    simp only [hs, (List.getElem?_eq_some_iff.1 hl).2, crossedParallels,
      (List.getElem?_eq_some_iff.1 hw).2, (List.getElem?_eq_some_iff.1 hw').2]
  have hbij : Function.Bijective f := by
    refine ⟨fun t t' e => ?_, fun c => ?_⟩
    · have he := (h.existsUnique_isMeeting S (f t)).unique (y₁ := (_, _, _)) (y₂ := (_, _, _))
        (hf t) (e ▸ hf t')
      obtain ⟨⟨j, hj⟩, ⟨a, ha⟩, b, hb⟩ := t
      obtain ⟨⟨j', hj'⟩, ⟨a', ha'⟩, b', hb'⟩ := t'
      obtain ⟨rfl, rfl, rfl⟩ : j = j' ∧ a = a' ∧ b = b' := by simpa using he
      rfl
    · obtain ⟨j, a, b, p, q, y, y', w, w', o, hl, hm, hw, hw', -⟩ := h.exists_isMeeting_sign ha S c
      obtain ⟨hj, hl'⟩ := List.getElem?_eq_some_iff.1 hl
      have ha : a < (crossedParallels m T.layers[j]).1.length := by
        rw [hl']
        exact (List.getElem?_eq_some_iff.1 hw).1
      have hb : b < (crossedParallels m T.layers[j]).2.1.length := by
        rw [hl']
        exact (List.getElem?_eq_some_iff.1 hw').1
      exact ⟨⟨⟨j, hj⟩, ⟨a, ha⟩, b, hb⟩, h.eq_of_isMeeting S (hf _) hm⟩
  rw [Finset.card_filter, ← Fintype.sum_bijective f hbij _ _ fun _ => rfl, Fintype.sum_sigma,
    crossingCount_cabledLayers]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [hsign]

include S in
/-- The number of positive crossings. -/
theorem numPositive_eq : Z.diagram.numPositive =
    crossingCount 1 (cabledLayers T.layers (segmentBase T.layers m)).flatten := by
  rw [← h.card_sign_eq ha S]
  refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
  rw [Canon.LinkDiagram.sign]
  cases Z.diagram.isPositive c <;> simp

include S in
/-- The number of negative crossings. -/
theorem numNegative_eq : Z.diagram.numNegative =
    crossingCount (-1) (cabledLayers T.layers (segmentBase T.layers m)).flatten := by
  rw [← h.card_sign_eq ha S]
  refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
  rw [Canon.LinkDiagram.sign]
  cases Z.diagram.isPositive c <;> simp

end IsParallelPicture

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} {D : PlaneDiagram r}
  (hD : D.IsProjectionOf L) {ε₀ δ : ℝ} (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ)
  {τ : Knot.Tube L.mirror} {ε : ℝ} (hτ : τ.IsRibbon ε) (hε : 2 * ε ≤ ε₀) {m : Fin r → ℕ}
  {x : Parallel m → ℝ} (hx : ArePlaces x) {X : DrawnLink} (e : Fin X.numComponents ≃ Parallel m)
  (hX : ∀ l t, X.link l t = τ (e l).1 (parallelSign (e l).2 * t, (x (e l) : ℂ)))

include hX in
/-- The points of a cable whose components are named. -/
theorem carrier_eq_placedCable : X.link.carrier = (placedCable τ hx).carrier := by
  ext P
  rw [mem_carrier_placedCable]
  constructor
  · intro hP
    obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hP
    exact ⟨e l, _, (hX l t).symm⟩
  · rintro ⟨a, θ, rfl⟩
    refine mem_iUnion.2 ⟨e.symm a, parallelSign a.2 * θ, ?_⟩
    show X.link _ _ = _
    rw [hX, e.apply_symm_apply, ← mul_assoc, parallelSign_mul_self, one_mul]

include hD hτ hx hX in
/-- **A drawn cable is directed alternately.** -/
theorem isAlternating_placedCable : IsAlternating (mirrorDrawn X) D (fun i t => L i t 2) m
    (fun i a => -(ε * Real.arctan (placeAt x i a))) fun _ _ => ∅ := by
  rintro (κ : Fin X.numComponents) u i n hn θ - hP
  have hc : ∀ t, (mirrorDrawn X).link.curve κ t = ribbonPoint D (fun i t => L i t 2) (e κ).1
      (-(ε * Real.arctan (x (e κ)))) (parallelSign (e κ).2 * (2 * Real.pi * t)) := fun t =>
    (congrArg Knot.mirrorMap ((hX κ _).trans (mirrorMap_ribbonPoint hD hτ _ _ _).symm)).trans
      (mirrorMap_mirrorMap _)
  simp only [placeAt_of_lt hn] at hP ⊢
  have hP' := congrArg Knot.mirrorMap ((hc u).symm.trans hP)
  rw [mirrorMap_ribbonPoint hD hτ, mirrorMap_ribbonPoint hD hτ] at hP'
  obtain ⟨h1, h2, k, hk⟩ := τ.injective hP'
  obtain h3 := hx.eq_of_eq h1 (Complex.ofReal_injective h2)
  rw [h3] at hc hk
  have h4 : HasDerivAt (fun t => parallelSign n * (2 * Real.pi * t))
      (parallelSign n * (2 * Real.pi)) u := by
    simpa using ((hasDerivAt_id u).const_mul (2 * Real.pi)).const_mul (parallelSign n)
  set s := -(ε * Real.arctan (x ⟨i, n, hn⟩))
  have h5 := HasDerivAt.scomp u
    ((contDiff_parallel_right (D.contDiff i) s).differentiable (by simp) _).hasDerivAt h4
  have h6 := fun j : Fin 2 =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u h5
  have h7 : deriv (parallel (D i) s) (parallelSign n * (2 * Real.pi * u)) =
      deriv (parallel (D i) s) θ := by
    rw [show parallelSign n * (2 * Real.pi * u) = θ + k * (2 * Real.pi) from by linarith,
      ← deriv_comp_add_const]
    exact congrArg (fun f => deriv f θ) (funext ((parallel_periodic (D.periodic i) s).int_mul k))
  refine ⟨2 * Real.pi, Real.two_pi_pos, Eq.trans (congrArg (fun f => deriv f u)
    (funext fun t => congrArg planePoint (hc t))) (((h6 0).prodMk (h6 1)).deriv.trans ?_)⟩
  rw [h7, mul_comm (2 * Real.pi)]
  rfl

include hD hg hτ hε hx hX

/-- **The positive crossings of a drawn cable** are those of the cable of the diagram. -/
theorem StrandParameters.numPositive_placedCable {T : FramedTangle r [] []}
    (S : StrandParameters T D δ) : (mirrorDrawn X).diagram.numPositive =
      crossingCount 1 (cabledLayers T.layers (segmentBase T.layers m)).flatten :=
  (isParallelPicture_placedCable hD hg hτ hε hx (carrier_eq_placedCable hx e hX)).numPositive_eq
    (isAlternating_placedCable hD hτ hx e hX) S

/-- **The negative crossings of a drawn cable** are those of the cable of the diagram. -/
theorem StrandParameters.numNegative_placedCable {T : FramedTangle r [] []}
    (S : StrandParameters T D δ) : (mirrorDrawn X).diagram.numNegative =
      crossingCount (-1) (cabledLayers T.layers (segmentBase T.layers m)).flatten :=
  (isParallelPicture_placedCable hD hg hτ hε hx (carrier_eq_placedCable hx e hX)).numNegative_eq
    (isAlternating_placedCable hD hτ hx e hX) S

end FoamCat

end
