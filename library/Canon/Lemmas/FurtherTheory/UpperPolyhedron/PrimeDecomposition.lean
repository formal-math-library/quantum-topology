/-
A link diagram has exactly one prime decomposition.
-/
import Canon.Diagram.Circle
import Canon.Diagram.Isthmus
import Canon.Lemmas.Combinatorics.CycleAgreement
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.PrimeWalk
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Walks
import Canon.Lemmas.Graph.TruncationPlanar

/-!
# The prime decomposition of a link diagram

The balls below the plane make a map of genus zero.  To see this, let the flip fix the overcrossing
ends.  Composed with the rotation round the crossings it becomes the pairing of the ends along the
all-`A` state circles, and the circles cut the plane into one piece more than there are circles, for
every piece of the diagram.  Leaving out points that the flip fixes keeps genus zero.

So the cuts along non-prime arcs end with the same white faces, whatever arcs are taken.

## Main results

* `FurtherTheory.isGenusZero_firstReturn`: leaving out points that one of two permutations fixes.
* `FurtherTheory.isGenusZero_regionWalk`: the balls below the plane.
* `FurtherTheory.existsUnique_isWhiteFaceWalk`: the prime decomposition exists and is unique.
-/

open Equiv Equiv.Perm CombinatorialMapB Diagram Relation

namespace FurtherTheory

section FirstReturn

variable {D : Type*} [Fintype D] {p : D → Prop} [DecidablePred p]

/-- Points of the set are on one cycle of the first return exactly when they are on one cycle. -/
theorem sameCycle_firstReturn (f : Perm D) (x y : {x // p x}) :
    (firstReturn f p).SameCycle x y ↔ f.SameCycle x y := by
  refine IsFirstReturn.sameCycle_iff (T := {x | p x}) (ψ := firstReturn f p) (fun x => ?_) x y
  obtain ⟨j, h, hj⟩ := exists_firstReturn_eq f x
  refine ⟨j + 1, j.succ_pos, h.trans (by rw [iterate_eq_pow]), fun i hi hij => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [← iterate_eq_pow]
  exact hj i (by omega)

/-- A permutation that moves only points of the set can be applied before or after the first
return is taken. -/
theorem firstReturn_mul {t : Perm D} (ht : ∀ d, ¬p d → t d = d) (f : Perm D) :
    firstReturn (t * f) p = t.subtypePerm (apply_mem_iff_of_fix ht) * firstReturn f p := by
  refine Equiv.ext fun x => ?_
  obtain ⟨j, h, hj⟩ := exists_firstReturn_eq f x
  have hiter : ∀ i ≤ j, (t * f)^[i] x = f^[i] x := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply', mul_apply]
      exact ht _ (by rw [← Function.iterate_succ_apply' f]; exact hj i (by omega))
  have hstep := fun (g : Perm D) i => Function.iterate_succ_apply' (⇑g) i x.1
  refine firstReturn_eq (j := j) ?_ fun i hi => ?_
  · rw [hstep, hiter j le_rfl, mul_apply, ← hstep, ← h]
    rfl
  · rw [hiter _ (by omega)]
    exact hj i hi

/-- **Leaving out points that one of two permutations fixes** keeps genus zero. -/
theorem isGenusZero_firstReturn {f t : Perm D} (ht : ∀ d, ¬p d → t d = d) (h : IsGenusZero f t) :
    IsGenusZero (firstReturn f p) (t.subtypePerm (apply_mem_iff_of_fix ht)) := by
  classical
  set t' := t.subtypePerm (apply_mem_iff_of_fix ht)
  have hcount : ∀ (r : Setoid D) (s : Setoid {x // p x}), (∀ a b : {x // p x}, s a b ↔ r a b) →
      Nat.card (Quotient r) = Nat.card (Quotient s) +
        Nat.card {q : Quotient r // ∀ y : {x // p x}, q ≠ Quotient.mk r y} := fun r s h =>
    Setoid.card_quotient_eq_add_card_not_range r s Subtype.val h
  have h₁ := hcount (SameCycle.setoid f) (SameCycle.setoid (firstReturn f p))
    (sameCycle_firstReturn f)
  have h₂ := hcount (SameCycle.setoid (t * f)) (SameCycle.setoid (firstReturn (t * f) p))
    (sameCycle_firstReturn _)
  have h₃ := card_quotient_eq_add_card_not (SameCycle.setoid t) p
    fun u d hd hud => eq_of_sameCycle_of_apply_eq (ht d hd) hud
  have h₄ := card_cycles_avoiding_eq (f := f) (g := t * f) (p := p) (fun x hx => ht _ hx)
    fun x => apply_mem_iff_of_fix ht _
  set r := SameCycle.setoid f ⊔ SameCycle.setoid t
  set s := SameCycle.setoid (firstReturn f p) ⊔ SameCycle.setoid t'
  -- the pieces: one that avoids the set is a cycle of `f`
  let G : D → Quotient s ⊕ Quotient (SameCycle.setoid f) := fun d =>
    if h : ∃ x : {x // p x}, f.SameCycle d x then .inl (Quotient.mk s h.choose) else
      .inr (Quotient.mk _ d)
  have hG : ∀ (d : D) (x : {x // p x}), f.SameCycle d x → G d = .inl (Quotient.mk s x) := by
    intro d x hx
    have h : ∃ x : {x // p x}, f.SameCycle d x := ⟨x, hx⟩
    have h' : s h.choose x := (le_sup_left : _ ≤ s)
      ((sameCycle_firstReturn f _ _).2 (h.choose_spec.symm.trans hx))
    simp only [G, dif_pos h]
    exact congrArg Sum.inl (Quotient.sound h')
  have hG' : ∀ d, (∀ x : {x // p x}, ¬f.SameCycle d x) → G d = .inr (Quotient.mk _ d) :=
    fun d hd => dif_neg (not_exists.2 hd)
  have hr : r ≤ Setoid.ker G := by
    refine sup_le (fun u v huv => ?_) fun u v huv => ?_
    · show G u = G v
      by_cases hu : ∃ x : {x // p x}, f.SameCycle u x
      · obtain ⟨x, hx⟩ := hu
        rw [hG u x hx, hG v x ((SameCycle.symm huv).trans hx)]
      · rw [hG' u (not_exists.1 hu), hG' v fun x hx => hu ⟨x, SameCycle.trans huv hx⟩]
        exact congrArg Sum.inr (Quotient.sound huv)
    · refine SameCycle.rel_of_forall_rel_apply (Setoid.ker G).iseqv (fun d => ?_) huv
      show G d = G (t d)
      by_cases hd : p d
      · rw [hG d ⟨d, hd⟩ .rfl, hG (t d) ⟨t d, (apply_mem_iff_of_fix ht d).2 hd⟩ .rfl]
        exact congrArg Sum.inl (Quotient.sound ((le_sup_right : _ ≤ s) ⟨1, rfl⟩))
      · rw [ht d hd]
  have h₅ := hcount r s fun a b => ⟨fun hab => ?_, fun hab => ?_⟩
  rotate_left
  · refine (sup_le (fun u v huv => ?_) fun u v huv => ?_ : s ≤ r.comap Subtype.val) hab
    · exact (le_sup_left : _ ≤ r) ((sameCycle_firstReturn f _ _).1 huv)
    · exact (le_sup_right : _ ≤ r) (sameCycle_subtypePerm.1 huv)
  · have := hr hab
    rw [Setoid.ker_def, hG a a .rfl, hG b b .rfl] at this
    exact Quotient.exact (Sum.inl_injective this)
  have h₆ : Nat.card {q : Quotient (SameCycle.setoid f) //
        ∀ y : {x // p x}, q ≠ Quotient.mk _ y.1} ≤
      Nat.card {q : Quotient r // ∀ y : {x // p x}, q ≠ Quotient.mk r y} := by
    have hout : ∀ q : {q : Quotient (SameCycle.setoid f) //
        ∀ y : {x // p x}, q ≠ Quotient.mk _ y.1}, ∀ x : {x // p x}, ¬f.SameCycle q.1.out x :=
      fun q x hx => q.2 x ((Quotient.out_eq q.1).symm.trans (Quotient.sound hx))
    refine Nat.card_le_card_of_injective (fun q => ⟨Quotient.mk r q.1.out, fun y e => ?_⟩)
      fun q q' e => Subtype.ext ?_
    · have := hr (Quotient.exact e)
      rw [Setoid.ker_def, hG' _ (hout q), hG y y .rfl] at this
      exact Sum.inr_ne_inl this
    · have := hr (Quotient.exact (congrArg Subtype.val e))
      rw [Setoid.ker_def, hG' _ (hout q), hG' _ (hout q'), Sum.inr.injEq, Quotient.out_eq,
        Quotient.out_eq] at this
      exact this
  have h₇ : Nat.card D = Nat.card {d // p d} + Nat.card {d // ¬p d} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl p).symm
  have h₈ := card_cycles_add_le (firstReturn f p) t'
  have hcomm : ∀ {E : Type _} (a b : Perm E), Nat.card (Quotient (SameCycle.setoid (a * b))) =
      Nat.card (Quotient (SameCycle.setoid (b * a))) := fun a b => by
    rw [← numOrbits_singleton, ← numOrbits_singleton, numOrbits_mul_comm]
  rw [isGenusZero_iff, hcomm] at h ⊢
  rw [show firstReturn (t * f) p = t' * firstReturn f p from firstReturn_mul ht f] at h₂
  rw [hcomm] at h₈
  change _ = _ + 2 * Nat.card (Quotient s)
  change _ = _ + 2 * Nat.card (Quotient r) at h
  change _ ≤ _ + 2 * Nat.card (Quotient s) at h₈
  rw [show (SameCycle.setoid t).comap Subtype.val = SameCycle.setoid t' from
    Setoid.ext fun x y => sameCycle_subtypePerm.symm] at h₃
  omega

end FirstReturn

/-- **Smoothing the vertices.**  Let a map of genus zero have rotation `ρ` and flip `ε`, and let `t`
turn the rotation into an involution without fixed points, which smooths the vertices.  If `t` has
as many cycles as there are vertices and edges, then `t` and the face walk have genus zero, and each
closed curve of the smoothing has its two sides in different pieces of the map that they make. -/
theorem isGenusZero_of_smoothing {D : Type*} [Fintype D] {ρ ε t : Perm D} (h : IsGenusZero ρ ε)
    (hε : ∀ d, ε (ε d) = d) (hε' : ∀ d, ε d ≠ d) (ht : ∀ d, (t * ρ) ((t * ρ) d) = d)
    (ht' : ∀ d, (t * ρ) d ≠ d)
    (hcard : Nat.card (Quotient (SameCycle.setoid ρ)) + Nat.card (Quotient (SameCycle.setoid ε)) ≤
      Nat.card (Quotient (SameCycle.setoid t))) :
    IsGenusZero (ρ * ε) t ∧ (SameCycle.setoid (ρ * ε) ⊔ SameCycle.setoid t) ⊓
      (SameCycle.setoid (t * ρ) ⊔ SameCycle.setoid ε) ≤ SameCycle.setoid (t * ρ * ε) := by
  classical
  have hcomm : ∀ a b : Perm D, Nat.card (Quotient (SameCycle.setoid (a * b))) =
      Nat.card (Quotient (SameCycle.setoid (b * a))) := fun a b => by
    rw [← numOrbits_singleton, ← numOrbits_singleton, numOrbits_mul_comm]
  rw [isGenusZero_iff] at h ⊢
  rw [hcomm (ρ * ε), ← mul_assoc]
  have h₁ := two_mul_numOrbits_involution ε hε hε'
  have h₂ := two_mul_numOrbits_involution (t * ρ) ht ht'
  rw [numOrbits_singleton, ← Nat.card_eq_fintype_card] at h₁ h₂
  have h₃ := card_cycles_add_le (t * ρ) ε
  have h₄ := card_cycles_add_le (ρ * ε) t
  rw [hcomm (ρ * ε), ← mul_assoc] at h₄
  set r := SameCycle.setoid (ρ * ε) ⊔ SameCycle.setoid t
  set s := SameCycle.setoid (t * ρ) ⊔ SameCycle.setoid ε
  have h₅ := Setoid.card_quotient_add_le_inf_add_sup r s
  have hle : SameCycle.setoid (t * ρ * ε) ≤ r ⊓ s := fun u v huv =>
    ⟨(mul_assoc t ρ ε ▸ (sameCycle_setoid_mul_le t (ρ * ε)).trans (sup_comm _ _).le) huv,
      sameCycle_setoid_mul_le _ _ huv⟩
  let F : Quotient (SameCycle.setoid (t * ρ * ε)) → Quotient (r ⊓ s) :=
    Quotient.map id fun u v huv => hle huv
  have hF : Function.Surjective F := fun q => by
    induction q using Quotient.inductionOn with | h u => exact ⟨Quotient.mk _ u, rfl⟩
  have h₆ := Nat.card_le_card_of_surjective F hF
  have h₇ : Nat.card (Quotient (r ⊔ s)) ≤
      Nat.card (Quotient (SameCycle.setoid ρ ⊔ SameCycle.setoid ε)) := by
    have hle : SameCycle.setoid ρ ⊔ SameCycle.setoid ε ≤ r ⊔ s := by
      refine sup_le ?_ (le_sup_right.trans le_sup_right)
      have h := sameCycle_setoid_mul_le t⁻¹ (t * ρ)
      rw [inv_mul_cancel_left] at h
      exact h.trans (sup_le (fun u v huv => (le_sup_right.trans le_sup_left : _ ≤ r ⊔ s)
        (sameCycle_inv.1 huv)) (le_sup_left.trans le_sup_right))
    exact Nat.card_le_card_of_surjective (Quotient.map id fun u v huv => hle huv) fun q => by
      induction q using Quotient.inductionOn with | h u => exact ⟨Quotient.mk _ u, rfl⟩
  refine ⟨by omega, fun u v huv => Quotient.exact
    ((hF.bijective_of_nat_card_le (by omega)).injective (Quotient.sound huv))⟩

variable (P : PD)

/-- The walk round the regions of the diagram, from one undercrossing end to the next.  As for
`Diagram.PD.nextCorner`, an end names the corner before it in the counterclockwise order, so the two
undercrossing ends of a crossing name the corners beside its edge of the all-`A` state graph. -/
def regionWalk : Perm (UnderEnd P) := firstReturn P.nextCorner fun d => P.isOver d = false

/-- The white faces `w'` arise from the white faces `w` by a cut along a **non-prime arc**, which
joins two ideal edges `e` and `f` of one white face that follow the same circle of the all-`A`
state.  Each of the two edges then starts as before and follows the arc to the end of the other. -/
def IsArcCut (w w' : Perm (UnderEnd P)) : Prop :=
  ∃ e f, e ≠ f ∧ w.SameCycle e f ∧
    P.dartCircle (fun _ => false) e.1 = P.dartCircle (fun _ => false) f.1 ∧ w' = w * swap e f

/-- The permutation `w` leads round the **white faces of the prime decomposition**: it arises from
the regions of the diagram by cuts along non-prime arcs, and there is no non-prime arc left. -/
def IsWhiteFaceWalk (w : Perm (UnderEnd P)) : Prop :=
  ReflTransGen (IsArcCut P) (regionWalk P) w ∧ ∀ w', ¬IsArcCut P w w'

/-- Turning to the next end and then, if it lies below, through the crossing smooths the crossings
as the all-`A` state does. -/
theorem ofSubtype_throughCrossing_rotPerm (d : P.Dart) :
    (ofSubtype (throughCrossing P) * P.rotPerm) d = P.smooth (fun _ => false) d := by
  have hrot : P.isOver (P.rotPerm d) = !P.isOver d := P.isOver_rot d.1 d.2
  rw [mul_apply, PD.smooth]
  split_ifs with h
  · exact ofSubtype_apply_of_not_mem _ (by rw [hrot, h]; decide)
  · have h' : P.isOver (P.rotPerm d) = false := by rw [hrot]; simpa using h
    refine (ofSubtype_apply_of_mem (p := fun d => P.isOver d = false) (throughCrossing P)
      h').trans ?_
    exact Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 1 + 2 = i - 1) d.2)

/-- The walk round the regions and the strands below the crossings have genus zero, and a region
does not meet both sides of an all-`A` state circle. -/
theorem isGenusZero_nextCorner :
    IsGenusZero P.nextCorner (ofSubtype (throughCrossing P)) ∧ ∀ d d' : P.Dart,
      P.nextCorner.SameCycle d d' →
        P.dartCircle (fun _ => false) d = P.dartCircle (fun _ => false) d' →
          (ofSubtype (throughCrossing P) * P.nextCorner).SameCycle d d' := by
  classical
  let t : Perm P.Dart := ofSubtype (throughCrossing P)
  have ht : ∀ d, P.isOver d ≠ false → t d = d := fun d hd => ofSubtype_apply_of_not_mem _ hd
  have hs : ∀ d, (t * P.rotPerm) d = P.smooth (fun _ => false) d :=
    ofSubtype_throughCrossing_rotPerm P
  have h := isGenusZero_of_smoothing P.isGenusZero P.edge_edge P.edge_ne (t := t) ?_ ?_ ?_
  · refine ⟨h.1, fun d d' hd hc => h.2 ⟨(le_sup_left : _ ≤ _ ⊔ SameCycle.setoid t) hd, ?_⟩⟩
    refine Setoid.eqvGen_le (fun x y hxy => ?_) ((P.dartCircle_eq_iff_circleSetoid _ _ _).1 hc)
    rcases hxy with rfl | rfl
    · exact (le_sup_right : _ ≤ SameCycle.setoid (t * P.rotPerm) ⊔ _)
        (sameCycle_apply_right.2 .rfl : P.edgePerm.SameCycle x _)
    · rw [← hs]
      exact (le_sup_left : _ ≤ _ ⊔ SameCycle.setoid P.edgePerm)
        (sameCycle_apply_right.2 .rfl : (t * P.rotPerm).SameCycle x _)
  · intro d
    rw [hs, hs]
    exact P.smooth_involutive _ d
  · intro d hd
    have h := congrArg Prod.snd ((hs d).symm.trans hd)
    rw [PD.smooth] at h
    split_ifs at h
    · exact (by decide : ∀ i : ZMod 4, i + 1 ≠ i) d.2 h
    · exact (by decide : ∀ i : ZMod 4, i - 1 ≠ i) d.2 h
  · have h₁ := card_quotient_eq_add_card_not (SameCycle.setoid t) (fun d => P.isOver d = false)
      fun u d hd hud => eq_of_sameCycle_of_apply_eq (ht d hd) hud
    have h₂ : Nat.card {d // P.isOver d = false} = Nat.card {d // ¬P.isOver d = false} :=
      Nat.card_congr (P.rotPerm.subtypeEquiv fun d => by
        rw [show P.isOver (P.rotPerm d) = !P.isOver d from P.isOver_rot d.1 d.2]; simp)
    have h₃ : Nat.card P.Dart = Nat.card {d // P.isOver d = false} +
        Nat.card {d // ¬P.isOver d = false} := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl _).symm
    have h₄ : 2 * Nat.card (Quotient (SameCycle.setoid (throughCrossing P))) =
        Nat.card {d // P.isOver d = false} := by
      rw [← numOrbits_singleton, Nat.card_eq_fintype_card]
      exact two_mul_numOrbits_involution _ (throughCrossing_throughCrossing P)
        (throughCrossing_ne P)
    have h₅ : SameCycle.setoid (throughCrossing P) =
        (SameCycle.setoid t).comap Subtype.val := by
      have : throughCrossing P = t.subtypePerm _ := (subtypePerm_ofSubtype _).symm
      rw [this]
      exact Setoid.ext fun x y => sameCycle_subtypePerm
    have h₆ : Nat.card P.Dart = P.numCrossings * 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    rw [← numOrbits_singleton, ← numOrbits_singleton, P.numOrbits_rotPerm, P.numOrbits_edgePerm]
    rw [h₅] at h₄
    rw [h₆, h₂] at h₃
    rw [h₂] at h₄
    generalize Nat.card {d // ¬P.isOver d = false} = a at h₁ h₃ h₄
    omega

/-- The pair of the walk round the white faces and the flip of the balls below the plane, whose
shaded faces are the sides of the all-`A` state circles, has genus zero. -/
theorem isGenusZero_regionWalk : IsGenusZero (regionWalk P) (throughCrossing P) := by
  have h := isGenusZero_firstReturn (p := fun d => P.isOver d = false)
    (fun _ hd => ofSubtype_apply_of_not_mem _ hd) (isGenusZero_nextCorner P).1
  rwa [subtypePerm_ofSubtype] at h

/-- Two ends of one region are on one state circle exactly when they are at one shaded face of the
balls below the plane. -/
theorem dartCircle_eq_iff_sameCycle {e f : UnderEnd P} (h : (regionWalk P).SameCycle e f) :
    P.dartCircle (fun _ => false) e.1 = P.dartCircle (fun _ => false) f.1 ↔
      (throughCrossing P * regionWalk P).SameCycle e f := by
  have ht : ∀ d, P.isOver d ≠ false → ofSubtype (throughCrossing P) d = d := fun d hd =>
    ofSubtype_apply_of_not_mem _ hd
  have hmul := firstReturn_mul ht P.nextCorner
  rw [subtypePerm_ofSubtype] at hmul
  rw [regionWalk, ← hmul, sameCycle_firstReturn]
  refine ⟨(isGenusZero_nextCorner P).2 _ _ ((sameCycle_firstReturn _ _ _).1 h), fun h => ?_⟩
  refine SameCycle.rel_of_forall_rel_apply (Setoid.ker (P.dartCircle fun _ => false)).iseqv
    (fun d => ?_) h
  show P.dartCircle _ d = P.dartCircle _ ((ofSubtype (throughCrossing P) * P.rotPerm) (P.edge d))
  rw [ofSubtype_throughCrossing_rotPerm, P.dartCircle_smooth, P.dartCircle_edge]

/-- **A cut along a non-prime arc** is a cut of the map with the inverse walk. -/
theorem isArcCut_iff {w : Perm (UnderEnd P)}
    (hw : IsCutFrom (regionWalk P)⁻¹ (throughCrossing P) w⁻¹) (w' : Perm (UnderEnd P)) :
    IsArcCut P w w' ↔ IsPrimeCut (throughCrossing P) w⁻¹ w'⁻¹ := by
  have hl : (throughCrossing P)⁻¹ = throughCrossing P :=
    inv_eq_of_mul_eq_one_left (Equiv.ext (throughCrossing_throughCrossing P))
  refine exists_congr fun e => exists_congr fun f => and_congr_right fun _ => ?_
  rw [← and_assoc, ← and_assoc]
  refine and_congr ?_ (by rw [← inv_inj, mul_inv_rev, swap_inv])
  rw [← sameCycle_inv]
  refine and_congr_right fun h => ?_
  have hr : (regionWalk P).SameCycle e f := sameCycle_inv.1 (hw.faces.le h).1
  rw [dartCircle_eq_iff_sameCycle P hr, ← sameCycle_inv, mul_inv_rev, hl]
  exact ⟨fun h' => hw.vertices.ge ⟨h', (le_sup_left : _ ≤ mapPieces w⁻¹ _) h⟩,
    fun h' => (hw.vertices.le h').1⟩

/-- The inverse walk round the regions, too, makes a map of genus zero with the crossings. -/
theorem isGenusZero_regionWalk_inv : IsGenusZero (regionWalk P)⁻¹ (throughCrossing P) := by
  have hl : (throughCrossing P)⁻¹ = throughCrossing P :=
    inv_eq_of_mul_eq_one_left (Equiv.ext (throughCrossing_throughCrossing P))
  have hinv : ∀ a : Perm (UnderEnd P), SameCycle.setoid a⁻¹ = SameCycle.setoid a := fun a =>
    Setoid.ext fun _ _ => sameCycle_inv
  have h := isGenusZero_regionWalk P
  rw [isGenusZero_iff] at h ⊢
  rwa [hinv, ← hinv (_ * _), mul_inv_rev, inv_inv, hl, ← numOrbits_singleton (_ * _),
    numOrbits_mul_comm, numOrbits_singleton (_ * _)]

/-- Cuts along non-prime arcs are cuts of the map with the inverse walk. -/
theorem reflTransGen_isArcCut_iff (w : Perm (UnderEnd P)) :
    ReflTransGen (IsArcCut P) (regionWalk P) w ↔
      ReflTransGen (IsPrimeCut (throughCrossing P)) (regionWalk P)⁻¹ w⁻¹ := by
  have hg := isGenusZero_regionWalk_inv P
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hcut ih => exact ih.tail ((isArcCut_iff P (.of_reflTransGen hg ih) _).1 hcut)
  · intro h
    suffices ∀ σ, ReflTransGen (IsPrimeCut (throughCrossing P)) (regionWalk P)⁻¹ σ →
        ReflTransGen (IsArcCut P) (regionWalk P) σ⁻¹ by simpa using this _ h
    intro σ hσ
    induction hσ with
    | refl => rw [inv_inv]
    | @tail a b ha hcut ih =>
      exact ih.tail ((isArcCut_iff P (by rw [inv_inv]; exact .of_reflTransGen hg ha) _).2
        (by rwa [inv_inv, inv_inv]))

/-- The white faces of the prime decomposition are those that the cuts of the map with the inverse
walk end with. -/
theorem isWhiteFaceWalk_iff (w : Perm (UnderEnd P)) : IsWhiteFaceWalk P w ↔
    ReflTransGen (IsPrimeCut (throughCrossing P)) (regionWalk P)⁻¹ w⁻¹ ∧
      IsPrimeWalk (throughCrossing P) w⁻¹ := by
  rw [IsWhiteFaceWalk, reflTransGen_isArcCut_iff]
  refine and_congr_right fun h => ?_
  have hw := IsCutFrom.of_reflTransGen (isGenusZero_regionWalk_inv P) h
  refine ⟨fun h p q h₁ h₂ => ?_, fun h w' hw' => ?_⟩
  · by_contra hne
    exact h (swap p q * w⁻¹)⁻¹ ((isArcCut_iff P hw _).2 ⟨p, q, hne, h₁, h₂, inv_inv _⟩)
  · obtain ⟨p, q, hne, h₁, h₂, -⟩ := (isArcCut_iff P hw _).1 hw'
    exact hne (h p q h₁ h₂)

/-- **A link diagram has exactly one prime decomposition**: the order in which the balls below the
plane are cut along non-prime arcs does not matter. -/
theorem existsUnique_isWhiteFaceWalk : ∃! w, IsWhiteFaceWalk P w := by
  obtain ⟨σ, hσ, huniq⟩ :=
    existsUnique_primeWalk (isGenusZero_regionWalk_inv P) (throughCrossing_throughCrossing P)
  exact ⟨σ⁻¹, (isWhiteFaceWalk_iff P _).2 (by rwa [inv_inv]),
    fun w hw => inv_eq_iff_eq_inv.1 (huniq _ ((isWhiteFaceWalk_iff P w).1 hw))⟩

variable {P} in
/-- The white faces are the regions when no region meets a state circle twice. -/
theorem isWhiteFaceWalk_regionWalk (h : ∀ e f, (regionWalk P).SameCycle e f →
    P.dartCircle (fun _ => false) e.1 = P.dartCircle (fun _ => false) f.1 → e = f) :
    IsWhiteFaceWalk P (regionWalk P) :=
  ⟨.refl, fun _ ⟨e, f, hne, hef, hc, _⟩ => hne (h e f hef hc)⟩

end FurtherTheory
