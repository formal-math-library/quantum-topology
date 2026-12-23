/-
Pulling straight all the strands in a disc whose arcs join neighbouring points.
-/
import Canon.Lemmas.LinkPoly.Mutation.Erase
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.Diagram.CrossingChanges

/-!
# Straight strands in a disc

When the two arcs in a disc join neighbouring points, all crossings inside can be erased: the
strands pulled straight do not meet.  In the code this is the flow criterion of planarity, and
the one place where the circle is used: two neighbouring points in one piece border one face.
Hence the value of a diagram with stacked strands in such a disc does not depend on their order.

## Main statements

* `Diagram.PD.CutDisc.exists_erases_inside`: all crossings inside can be erased.
* `LinkPoly.Descent.homflyValue_crossingChanges_of_layouts`: two orders of the strands in the disc
  give the same value.
-/

namespace Diagram

namespace PD

/-- Changing crossings does not change the arcs pulled straight. -/
theorem straightened_crossingChanges (D : PD) (S : Finset D.Crossing) (cs : List D.Crossing) :
    (D.crossingChanges S).straightened cs = D.straightened cs := by
  induction cs with
  | nil => rfl
  | cons c₁ cs ih =>
    exact congrArg (fun e => detach (detach e (c₁, 0) (c₁, 2)) (c₁, 1) (c₁, 3)) ih

/-- Changing crossings does not change the number of strands that close up. -/
theorem closedStrands_crossingChanges (D : PD) (S : Finset D.Crossing) (cs : List D.Crossing) :
    (D.crossingChanges S).closedStrands cs = D.closedStrands cs := by
  induction cs with
  | nil => rfl
  | cons c₁ cs ih =>
    exact congrArg₂ (fun (n : ℕ) (E : D.Dart → D.Dart) =>
      n + (if E (c₁, 0) = (c₁, 2) then 1 else 0) +
        (if detach E (c₁, 0) (c₁, 2) (c₁, 1) = (c₁, 3) then 1 else 0)) ih
      (D.straightened_crossingChanges S cs)

/-- Erasing crossings forgets whether they were changed. -/
theorem ErasesVia.crossingChanges_of_mem {D X : PD} {cs : List D.Crossing}
    {f : X.Crossing → D.Crossing} {r : X.Crossing → ZMod 4} (h : D.ErasesVia cs X f r)
    {S : Finset D.Crossing} (hS : ∀ c ∈ S, c ∈ cs) :
    (D.crossingChanges S).ErasesVia cs X f r := by
  obtain ⟨hl, hf, hr, he, ho⟩ := h
  exact ⟨hl.trans (congrArg (D.loops + ·) (D.closedStrands_crossingChanges S cs).symm), hf, hr,
    fun x i => (congrFun (D.straightened_crossingChanges S cs) _).trans (he x i),
    fun x i => (if_neg fun hm => (hr (f x)).1 (hS _ hm) x rfl).trans (ho x i)⟩

namespace CutDisc

variable {D : PD} (Δ : CutDisc D)

/-- Neighbouring points of the circle border one face, unless they lie in different pieces. -/
def HasSegments : Prop :=
  ∀ k, (D.rotPerm * D.edgePerm).SameCycle (Δ.outerEnd k) (Δ.innerEnd (k + 1)) ∨
    ¬ D.pieceSetoid (Δ.innerEnd k).1 (Δ.innerEnd (k + 1)).1

/-- A cut strand stays in one piece. -/
theorem pieceSetoid_of_joined {x y : D.Dart} (h : Δ.joinedSetoid x y) :
    D.pieceSetoid x.1 y.1 := by
  have hle : Δ.joinedSetoid ≤ D.pieceSetoid.comap Prod.fst := by
    refine Setoid.eqvGen_le ?_
    rintro u v (rfl | rfl)
    · show D.pieceSetoid u.1 (Δ.cutEdge u).1
      rw [cutEdge]
      split_ifs
      · exact Relation.ReflTransGen.single ⟨u.2, rfl⟩
      · exact Setoid.refl' _ _
    · exact Setoid.refl' D.pieceSetoid u.1
  exact hle h

variable {Δ} {o : D.Orientation} {m : ZMod 4 → ZMod 4} {cs : List D.Crossing}

/-- A strand pulled straight through the disc leaves it at the other end of its arc. -/
theorem exits_innerEnd (o : D.Orientation)
    (hj : ∀ k j, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd j) ↔ j = k ∨ j = m k)
    (hcs : ∀ c, c ∈ cs ↔ Δ.inside c = true) (k : ZMod 4) :
    D.Exits cs (Δ.innerEnd k) (Δ.outerEnd (m k)) := by
  classical
  let x : ℕ → D.Dart := fun n => (Δ.cutNext ^ n) (Δ.innerEnd k)
  have hJ : ∀ n, Δ.joinedSetoid (Δ.innerEnd k) (x n) := fun n =>
    Δ.joined_of_sameCycle ⟨n, rfl⟩
  have hin : ∀ n, Δ.inside (x n).1 = true := fun n =>
    (Δ.inside_eq_of_joined (hJ n)).symm.trans (Δ.inside_innerEnd k)
  have hs : ∀ n, x (n + 1) = Δ.cutEdge (D.opp (x n)) := fun n => by
    show (Δ.cutNext ^ (n + 1)) (Δ.innerEnd k) = _
    rw [pow_succ', Equiv.Perm.mul_apply]
    rfl
  have hex : ∃ n, Δ.cutEdge (D.opp (x n)) = D.opp (x n) := by
    have hJ' : Δ.joinedSetoid (D.opp (Δ.innerEnd (m k))) (Δ.innerEnd k) := Setoid.trans' _
      (Δ.joined_opp _) (Setoid.symm' _ ((hj k (m k)).2 (Or.inr rfl)))
    obtain ⟨n, hn⟩ := (Δ.sameCycle_innerEnd_of_joined hJ').symm.exists_nat_pow_eq
    exact ⟨n, by show Δ.cutEdge (D.opp (x n)) = _; rw [show x n = _ from hn, D.opp_opp,
      Δ.cutEdge_innerEnd]⟩
  obtain ⟨N, hN, hmin⟩ : ∃ N, Δ.cutEdge (D.opp (x N)) = D.opp (x N) ∧
      ∀ n, n < N → Δ.cutEdge (D.opp (x n)) ≠ D.opp (x n) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn => Nat.find_min hex hn⟩
  have hout : ∀ n, n ≤ N → o.out (x n) = o.out (Δ.innerEnd k) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      have hne := hmin n (by omega)
      rw [hs, cutEdge] at *
      split_ifs at hne ⊢ with hh
      · rw [o.out_edge, o.out_opp, Bool.not_not, ih (by omega)]
      · exact absurd rfl hne
  obtain ⟨j, hj'⟩ := Δ.exists_innerEnd_of_cutEdge_eq (d := D.opp (x N)) (hin N) hN
  have ej : j = m k := by
    refine ((hj k j).1 ?_).resolve_left fun e => ?_
    · rw [← hj']
      exact Setoid.trans' _ (hJ N) (Setoid.symm' _ (Δ.joined_opp _))
    · have h1 := hout N le_rfl
      have h2 := o.out_opp (x N)
      rw [hj', e, h1] at h2
      simp at h2
  suffices ∀ i, i ≤ N → D.Exits cs (x (N - i)) (Δ.outerEnd (m k)) by
    have := this N le_rfl
    rwa [Nat.sub_self] at this
  intro i
  induction i with
  | zero =>
    refine fun _ => Exits.step ((hcs _).2 (hin N)) ?_
    rw [Nat.sub_zero, hj', Δ.edge_innerEnd, ej]
    exact Exits.done fun h => Bool.false_ne_true
      ((Δ.inside_outerEnd _).symm.trans ((hcs _).1 h))
  | succ i ih =>
    intro hi
    refine Exits.step ((hcs _).2 (hin _)) ?_
    have hne := hmin (N - (i + 1)) (by omega)
    have e : D.edge (D.opp (x (N - (i + 1)))) = x (N - i) := by
      rw [show N - i = N - (i + 1) + 1 by omega, hs, cutEdge]
      rw [cutEdge] at hne
      split_ifs at hne ⊢
      · rfl
      · exact absurd rfl hne
    rw [e]
    exact ih (by omega)

/-- **All crossings inside can be erased** when the arcs join neighbouring points. -/
theorem exists_erases_inside (hD : D.IsPlanar) (hseg : Δ.HasSegments)
    (hm : ∀ k, o.out (Δ.innerEnd (m k)) = !o.out (Δ.innerEnd k))
    (hj : ∀ k j, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd j) ↔ j = k ∨ j = m k)
    (hadj : ∀ k, m k = k + 1 ∨ m k + 1 = k) (hcs : cs.Nodup)
    (hmem : ∀ c, c ∈ cs ↔ Δ.inside c = true) : ∃ X, D.Erases cs X := by
  classical
  refine D.exists_erases cs fun w hw0 hwS hwc => ?_
  have hnot : ∀ d : D.Dart, d.1 ∉ cs → Δ.inside d.1 = false := fun d hd =>
    eq_false_of_ne_true fun e => hd ((hmem _).2 e)
  have houtn : ∀ d : D.Dart, Δ.inside d.1 = false → d.1 ∉ cs := fun d hd e => by
    rw [(hmem _).1 e] at hd
    simp at hd
  have hstr : ∀ k, D.straightened cs (Δ.outerEnd k) = Δ.outerEnd (m k) := fun k =>
    straightened_eq_of_exits hcs (houtn _ (Δ.inside_outerEnd k))
      (by rw [Δ.edge_outerEnd]; exact exits_innerEnd o hj hmem k)
  have hwk : ∀ k, w (Δ.outerEnd (m k)) = -w (Δ.outerEnd k) := fun k => by rw [← hstr, hwS]
  let V : ZMod 4 → D.Dart → ℤ := fun k d =>
    if o.out d = o.out (Δ.innerEnd k) then -w (Δ.outerEnd k) else w (Δ.outerEnd k)
  have hV : ∀ k d, V (m k) d = V k d := by
    intro k d
    simp only [V, hm, hwk]
    cases o.out d <;> cases o.out (Δ.innerEnd k) <;> simp
  let z : D.Dart → ℤ := fun d =>
    if Δ.inside d.1 = false then w d
    else if h : ∃ k, Δ.joinedSetoid d (Δ.innerEnd k) then V h.choose d else 0
  have hzout : ∀ d, Δ.inside d.1 = false → z d = w d := fun d hd => if_pos hd
  have hzk : ∀ d k, Δ.joinedSetoid d (Δ.innerEnd k) → z d = V k d := by
    intro d k hk
    have hd : ¬ Δ.inside d.1 = false := by
      rw [(Δ.inside_eq_of_joined hk).trans (Δ.inside_innerEnd k)]
      decide
    have h : ∃ k, Δ.joinedSetoid d (Δ.innerEnd k) := ⟨k, hk⟩
    show (if _ then _ else dite _ _ _) = _
    rw [if_neg hd, dif_pos h]
    rcases (hj k h.choose).1 (Setoid.trans' _ (Setoid.symm' _ hk) h.choose_spec) with e | e <;>
      rw [e]
    exact hV k d
  have hflip : ∀ d d', Δ.inside d.1 = true → Δ.joinedSetoid d d' →
      o.out d' = (!o.out d) → z d' = -z d := by
    intro d d' hd hdd' ho
    by_cases h : ∃ k, Δ.joinedSetoid d (Δ.innerEnd k)
    · obtain ⟨k, hk⟩ := h
      rw [hzk d k hk, hzk d' k (Setoid.trans' _ (Setoid.symm' _ hdd') hk)]
      simp only [V, ho]
      cases o.out d <;> cases o.out (Δ.innerEnd k) <;> simp
    · have hd' : Δ.inside d'.1 = true := (Δ.inside_eq_of_joined hdd').symm.trans hd
      have h' : ¬ ∃ k, Δ.joinedSetoid d' (Δ.innerEnd k) := fun ⟨k, hk⟩ =>
        h ⟨k, Setoid.trans' _ hdd' hk⟩
      show (if _ then _ else dite _ _ _) = -(if _ then _ else dite _ _ _)
      rw [if_neg (by simp [hd']), dif_neg h', if_neg (by simp [hd]), dif_neg h, neg_zero]
  have hgate : ∀ k, z (Δ.innerEnd k) = -w (Δ.outerEnd k) := fun k => by
    rw [hzk _ k (Setoid.refl' _ _)]
    exact if_pos rfl
  have hz : ∀ d, z (D.edge d) = -z d := by
    intro d
    by_cases hc : Δ.inside (D.edge d).1 = Δ.inside d.1
    · cases hd : Δ.inside d.1
      · rw [hd] at hc
        rw [hzout _ hd, hzout _ hc,
          ← straightened_eq_edge_of_notMem hcs (houtn _ hd) (houtn _ hc), hwS]
      · exact hflip d (D.edge d) hd (Relation.EqvGen.rel _ _ (Or.inl (if_pos hc).symm))
          (o.out_edge d)
    · obtain ⟨k, rfl | rfl⟩ := Δ.edge_crossing d hc
      · rw [Δ.edge_innerEnd, hgate, hzout _ (Δ.inside_outerEnd k), neg_neg]
      · rw [Δ.edge_outerEnd, hgate, hzout _ (Δ.inside_outerEnd k)]
  have hsum : ∀ c, ∑ i : ZMod 4, z (c, i) = 0 := by
    intro c
    cases hc : Δ.inside c
    · rw [Finset.sum_congr rfl fun i _ => hzout (c, i) hc]
      exact hwc c (houtn (c, 0) hc)
    · have e : ∀ i : ZMod 4, z (c, i + 2) = -z (c, i) := fun i =>
        hflip (c, i) (c, i + 2) hc (Relation.EqvGen.rel _ _ (Or.inr rfl)) (o.out_opp (c, i))
      have e0 := e 0
      have e1 := e 1
      rw [zero_add] at e0
      rw [show (1 : ZMod 4) + 2 = 3 by decide] at e1
      rw [show ∑ i : ZMod 4, z (c, i) = z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) from
        Fin.sum_univ_four fun i : ZMod 4 => z (c, i), e0, e1]
      ring
  obtain ⟨g, hg1, hg2⟩ := hD.exists_flow_potential z hz hsum
  refine ⟨g, potential_straightened g hg1 w (fun d hd => ?_) fun d hd => ?_⟩
  · rw [← hzout d (hnot d hd)]
    exact hg2 d
  by_cases hc : (D.edge d).1 ∉ cs
  · rw [straightened_eq_edge_of_notMem hcs hd hc]
  rw [not_not, hmem] at hc
  obtain ⟨k, rfl | rfl⟩ := Δ.edge_crossing d (by rw [hc, hnot d hd]; decide)
  · exact absurd ((hmem _).2 (Δ.inside_innerEnd k)) hd
  rw [hstr, Δ.edge_outerEnd]
  -- two neighbouring points joined by an arc border one face
  have hface : ∀ j, m j = j + 1 → g (Δ.outerEnd j) = g (Δ.innerEnd (j + 1)) := by
    intro j e
    have hp : D.pieceSetoid (Δ.innerEnd j).1 (Δ.innerEnd (j + 1)).1 :=
      Δ.pieceSetoid_of_joined ((hj j _).2 (Or.inr e.symm))
    obtain ⟨n, hn⟩ := ((hseg j).resolve_right fun h => h hp).exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      exact (hg1 _).symm
  have hmm := CutDisc.mate_spec hm hj
  rcases hadj k with e | e
  · have h1 := hg2 (Δ.outerEnd k)
    have h2 := hg2 (Δ.outerEnd (m k))
    have h3 := hface k e
    rw [hzout _ (Δ.inside_outerEnd _), Δ.edge_outerEnd] at h1
    rw [hzout _ (Δ.inside_outerEnd _), Δ.edge_outerEnd, hwk] at h2
    rw [← e] at h3
    push_cast at h2
    linarith
  · have h3 := hface (m k) ((hmm k).1.trans e.symm)
    rwa [e] at h3

end CutDisc

end PD

end Diagram

namespace LinkPoly

namespace Descent

open Diagram Diagram.PD
open KauffmanDescent (target)

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- **The order of stacked strands that join neighbouring points does not matter**: changing the
crossings inside from the order of one layout to the order of another keeps the value. -/
theorem homflyValue_crossingChanges_of_layouts (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    {Y : Σ D : PD, D.Orientation} (hY : Y.1.IsPlanar) (Δ : CutDisc Y.1) (hΔ : Δ.IsCurled)
    (hseg : Δ.HasSegments) {m : ZMod 4 → ZMod 4}
    (hmate : ∀ k, Y.2.out (Δ.innerEnd (m k)) = !Y.2.out (Δ.innerEnd k))
    (hj : ∀ k j, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd j) ↔ j = k ∨ j = m k)
    (hadj : ∀ k, m k = k + 1 ∨ m k + 1 = k)
    {k₁ k₂ : ZMod 4} {h : Y.1.Dart → ℕ} {zone : Y.1.Dart → Fin 4}
    (hL : Δ.IsLayout m k₁ k₂ h zone) (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁)
    {l₁ l₂ : ZMod 4} {h' : Y.1.Dart → ℕ} {zone' : Y.1.Dart → Fin 4}
    (hL' : Δ.IsLayout m l₁ l₂ h' zone') (hl21 : l₂ ≠ l₁) (hl2m : l₂ ≠ m l₁)
    (hstd : ∀ c, Δ.inside c = true → Y.1.oddOver c = target Y.1 h c)
    {S : Finset Y.1.Crossing}
    (hS : ∀ c, c ∈ S ↔ Δ.inside c = true ∧ Y.1.oddOver c ≠ target Y.1 h' c) :
    homflyValue a z δ ⟨Y.1.crossingChanges S, Y.2.crossingChanges S⟩ = homflyValue a z δ Y := by
  classical
  have hm := CutDisc.mate_spec hmate hj
  let cs := (Finset.univ.filter fun c => Δ.inside c = true).toList
  have hmem : ∀ c, c ∈ cs ↔ Δ.inside c = true := fun c => by simp [cs]
  obtain ⟨X, hX⟩ := CutDisc.exists_erases_inside hY hseg hmate hj hadj (Finset.nodup_toList _) hmem
  obtain ⟨oX, f, r, hvia, hdir⟩ := hX.exists_erasesCarrying Y.2
  have hvia' : (Y.1.crossingChanges S).ErasesVia cs X f r :=
    hvia.crossingChanges_of_mem fun c hc => (hmem c).2 ((hS c).1 hc).1
  have hXp : X.IsPlanar := X.isPlanar
  have hY' : (Y.1.crossingChanges S).IsPlanar := (Y.1.crossingChanges_isPlanar_iff S).2 hY
  let Δ' : CutDisc (Y.1.crossingChanges S) := ⟨Δ.inside, Δ.innerEnd, Δ.outerEnd,
    Δ.innerEnd_injective, Δ.inside_innerEnd, Δ.inside_outerEnd, Δ.edge_innerEnd, Δ.edge_crossing⟩
  have hstd' : ∀ c, Δ.inside c = true →
      (Y.1.crossingChanges S).oddOver c = target Y.1 h' c := fun c hc => by
    rw [oddOver_crossingChanges]
    by_cases hb : Y.1.oddOver c = target Y.1 h' c
    · rw [if_neg fun hm' => ((hS c).1 hm').2 hb, hb]
    · rw [if_pos ((hS c).2 ⟨hc, hb⟩)]
      cases hq : Y.1.oddOver c <;> cases hq' : target Y.1 h' c <;> simp_all
  rw [← homflyValue_eq_of_erases_inside hδ (X := ⟨X, oX⟩) hXp hY Δ hΔ hL hm h21 h2m hstd
      (Finset.nodup_toList _) (fun c hc => (hmem c).1 hc) ⟨f, r, hvia, hdir⟩,
    ← homflyValue_eq_of_erases_inside hδ (X := ⟨X, oX⟩)
      (Y := ⟨Y.1.crossingChanges S, Y.2.crossingChanges S⟩) hXp hY' Δ'
      (fun c hc => hΔ c hc) (h := h') (zone := zone')
      ⟨hL'.opp, hL'.injective, hL'.lt_of_zone_lt, hL'.zone_edge, hL'.zone_innerEnd, hL'.between₁,
        hL'.between₂, hL'.arc_cut, hL'.circle_cut⟩ hm hl21 hl2m hstd'
      (Finset.nodup_toList _) (fun c hc => (hmem c).1 hc) ⟨f, r, hvia', hdir⟩]

end Descent

end LinkPoly
