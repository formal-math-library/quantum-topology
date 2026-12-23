import Canon.Lemmas.Jacobi.SmoothingWalk
import Canon.Lemmas.Diagram.MarkedWord
import Canon.Lemmas.LinkPoly.ConwayParity
import Canon.Lemmas.LinkPoly.AscendingSmooth

/-!
# Smoothing marked crossings of a knot diagram and the chords of their Gauss word

The walk along an oriented knot diagram with some crossings smoothed differs from the walk along
the diagram by a turn at each passage through a smoothed crossing.  It runs through all the
passages in one cycle exactly when the smoothing of all the chords of the Gauss word of the
smoothed crossings has one cycle.

## Main results

* `LinkPoly.conway.forall_sameCycle_walk_iff_smoothingPerm`
-/

namespace Jacobi

/-- The condition that the smoothing of a Gauss word has one cycle, for two equal words. -/
theorem forall_sameCycle_smoothingPerm_congr {w w' : List ℕ} (h : w = w')
    (hw : ∀ a ∈ w, w.count a = 2) (hw' : ∀ a ∈ w', w'.count a = 2) :
    (∀ p q, (smoothingPerm w hw).SameCycle p q) ↔ ∀ p q, (smoothingPerm w' hw').SameCycle p q := by
  subst h
  rfl

end Jacobi

namespace LinkPoly

open Diagram PD Equiv Descent

namespace conway

variable {D : PD} (o : D.Orientation)

/-- Without smoothed crossings the walk is the passage from a dart to the next. -/
theorem walk_empty (d : D.Dart) : walk o ∅ d = nextPass D d :=
  walk_of_notMem o (Finset.notMem_empty _)

/-- The darts of the walk along the diagram on the darts at which strands arrive. -/
theorem coe_arrivingWalk_empty_pow (x : {d : D.Dart // o.out d = false}) (i : ℕ) :
    (((arrivingWalk o ∅ ^ i) x : {d : D.Dart // o.out d = false}) : D.Dart) =
      (nextPass D)^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply, arrivingWalk_apply, walk_empty, ih,
      Function.iterate_succ_apply']

/-- **Smoothing marked crossings of a knot diagram.** Let the walk along an oriented diagram run
through all the darts at which strands arrive, and let `c j` be `k` different crossings.  The
diagram with the crossings `c j` smoothed is again one closed curve exactly when the smoothing of
all the chords of the Gauss word of the marked crossings has one cycle. -/
theorem forall_sameCycle_walk_iff_smoothingPerm {k : ℕ} (c : Fin k → D.Crossing)
    (hc : Function.Injective c)
    (h1 : ∀ x y : D.Dart, o.out x = false → o.out y = false → (walk o ∅).SameCycle x y)
    (a : D.Dart) (ha : o.out a = false)
    (hw : ∀ b ∈ PD.markedWord c a, (PD.markedWord c a).count b = 2) :
    (∀ x y : D.Dart, o.out x = false → o.out y = false →
        (walk o (Finset.univ.image c)).SameCycle x y) ↔
      ∀ p q, (Jacobi.smoothingPerm (PD.markedWord c a) hw).SameCycle p q := by
  classical
  set U : Finset D.Crossing := Finset.univ.image c with hU
  set τ : Perm {d : D.Dart // o.out d = false} :=
    ((turn_involutive o U).toPerm).subtypePerm fun d => by
      show o.out (turn o U d) = false ↔ o.out d = false
      rw [out_turn] with hτ
  have hτapp : ∀ x : {d : D.Dart // o.out d = false}, ((τ x : _) : D.Dart) = turn o U x :=
    fun x => rfl
  have hmul : arrivingWalk o ∅ * τ = arrivingWalk o U := by
    refine Equiv.ext fun x => Subtype.ext ?_
    rw [Perm.mul_apply, arrivingWalk_apply, walk_empty, hτapp, arrivingWalk_apply, walk_apply]
  set lab : {d : D.Dart // o.out d = false} → Option ℕ := fun x =>
    Option.map (fun j : Fin k => (j : ℕ))
      ((List.finRange k).find? fun j => decide (c j = x.1.1)) with hlab
  have hfind : ∀ (x : {d : D.Dart // o.out d = false}) (j : Fin k), c j = x.1.1 →
      lab x = some (j : ℕ) := by
    intro x j hj
    have h2 : (List.finRange k).find? (fun j => decide (c j = x.1.1)) = some j := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simpa using hj, ?_⟩
      obtain ⟨s, t, hst⟩ := List.append_of_mem (List.mem_finRange j)
      refine ⟨s, t, hst, fun i hi => ?_⟩
      have hnd : (List.finRange k).Nodup := List.nodup_finRange k
      rw [hst] at hnd
      have hij : i ≠ j := fun hij => by
        subst hij
        have := (List.nodup_append.1 hnd).2.2 i hi i (List.mem_cons_self ..)
        exact this rfl
      simpa using fun h : c i = x.1.1 => hij (hc (h.trans hj.symm))
    rw [hlab]
    simp only
    rw [h2]
    rfl
  have hnone : ∀ x : {d : D.Dart // o.out d = false}, lab x = none ↔ x.1.1 ∉ U := by
    intro x
    constructor
    · intro h hx
      rw [hU, Finset.mem_image] at hx
      obtain ⟨j, -, hj⟩ := hx
      rw [hfind x j hj] at h
      exact absurd h (by simp)
    · intro hx
      rw [hlab]
      simp only [Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
      intro j _ hj
      exact hx (by rw [hU, Finset.mem_image]; exact ⟨j, Finset.mem_univ _, hj⟩)
  have hsome : ∀ x : {d : D.Dart // o.out d = false}, x.1.1 ∈ U →
      ∃ j : Fin k, c j = x.1.1 ∧ lab x = some (j : ℕ) := by
    intro x hx
    rw [hU, Finset.mem_image] at hx
    obtain ⟨j, -, hj⟩ := hx
    exact ⟨j, hj, hfind x j hj⟩
  have key := Jacobi.forall_sameCycle_mul_iff_smoothingPerm (arrivingWalk o ∅) τ
    (fun x y => Perm.sameCycle_subtypePerm.2 (h1 x y x.2 y.2))
    (fun x => Subtype.ext (by rw [hτapp, hτapp]; exact turn_involutive o U x)) lab
    (fun x => by
      rw [hnone]
      constructor
      · intro hx
        refine Subtype.ext ?_
        rw [hτapp, turn, if_neg hx]
      · intro hx hmem
        have := congrArg Subtype.val hx
        rw [hτapp, turn, if_pos hmem] at this
        exact partner_ne o x this)
    (fun x y hx => by
      have hxU : x.1.1 ∈ U := by
        by_contra hxU
        exact hx ((hnone x).2 hxU)
      obtain ⟨j, hj, hlj⟩ := hsome x hxU
      have hτx : τ x = ⟨partner o x, (out_partner o x).trans x.2⟩ := by
        refine Subtype.ext ?_
        rw [hτapp, turn, if_pos hxU]
      constructor
      · intro hy
        have hyU : y.1.1 ∈ U := by
          by_contra hyU
          rw [(hnone y).2 hyU, hlj] at hy
          exact absurd hy (by simp)
        obtain ⟨j', hj', hlj'⟩ := hsome y hyU
        rw [hlj, hlj'] at hy
        have hjj : j' = j := Fin.ext (by simpa using hy)
        subst hjj
        rcases eq_or_eq_partner o (d := x.1) (w := y.1) (hj'.symm.trans hj) (y.2.trans x.2.symm)
          with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (by rw [hτx]; exact Subtype.ext h)
      · rintro (rfl | rfl)
        · rfl
        · rw [hlj, hτx]
          exact hfind _ j (by rw [hj]; exact (partner_fst o x).symm)) ⟨a, ha⟩
  have hcard : Fintype.card {d : D.Dart // o.out d = false} = 2 * D.numCrossings := by
    rw [Fintype.card_subtype, card_filter_out_eq_false]
  have hword : ((List.range (Fintype.card {d : D.Dart // o.out d = false})).filterMap fun i =>
      lab ((arrivingWalk o ∅ ^ i) ⟨a, ha⟩)) = PD.markedWord c a := by
    rw [hcard]
    unfold PD.markedWord
    refine congrArg (fun f => List.filterMap f (List.range (2 * D.numCrossings)))
      (funext fun i => ?_)
    rw [hlab]
    simp only
    rw [coe_arrivingWalk_empty_pow]
  have key' := key (by rw [hword]; exact hw)
  rw [hmul] at key'
  rw [← Jacobi.forall_sameCycle_smoothingPerm_congr hword (by rw [hword]; exact hw) hw, ← key']
  constructor
  · intro h x y
    exact Perm.sameCycle_subtypePerm.2 (h x y x.2 y.2)
  · intro h x y hx hy
    exact Perm.sameCycle_subtypePerm.1 (h ⟨x, hx⟩ ⟨y, hy⟩)

end conway

end LinkPoly
