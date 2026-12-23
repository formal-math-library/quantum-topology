/-
The string of the toric code on the patch of a plaquette.
-/
import Canon.HigherFusion.WalkerWang.Patch
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Semions
import Canon.Lemmas.HigherFusion.WalkerWang.Double.Operators
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.GaugeShift
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.SignSteps
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.ToricProjective

/-!
# The string of the toric code on the patch of a plaquette

On every patch, whatever the orientations and whatever the loop passes under, the loop crosses
the middle of each edge of the cycle once and of no other edge. So the string of the charges of
the toric code changes the signs of the cycle and nothing else, with no phase, and the plaquette
operator is the mean of doing so and doing nothing.

## Main results

* `HigherFusion.WalkerWang.toricPatch_loopOp`: the string on a configuration whose copy of the
  cycle repeats the cycle.
* `HigherFusion.WalkerWang.loopEntries_prismLabels`: the string on a configuration with the vacuum
  on the copy.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory
open LatticeConjectures.PointedLift

variable {k : ℕ} [NeZero k] (ori : Fin k → Bool) (route : Fin k → Option (Fin 3 × Bool))
  (b : {dir : Patch.Edge k → Patch.Dart k // (Patch.prism ori).IsBranching dir})

/-- The sign of a chord of the only curve of a patch is plus or minus one. -/
theorem toricPatch_flux_smul
    (x : (Patch.prism ori).SidePoint (Patch.loopCurves ori route).mid
      (Patch.loopCurves ori route).corner) (s : Additive ℤˣ) :
    (Patch.loopCurves ori route).flux () x • s = s := by
  classical
  have hneg : -s = s := Int.units_inv_eq_self s.toMul
  obtain ⟨⟨⟩, ⟨n, hn | hn⟩, -⟩ := (Patch.loopCurves ori route).cover x
  · have h1 : EntersAt (Patch.loopCurves ori route).chord joinPoint
        (Patch.loopCurves ori route).start () x := ⟨n, hn⟩
    have h2 := (Patch.loopCurves ori route).isCurveFamily.not_entersAt_chord (q := ()) h1
    simp [PlaquetteCurves.flux, h1, h2, hneg]
  · have h1 : EntersAt (Patch.loopCurves ori route).chord joinPoint
        (Patch.loopCurves ori route).start () ((Patch.loopCurves ori route).chord x) := ⟨n, hn⟩
    have h2 := (Patch.loopCurves ori route).isCurveFamily.not_entersAt_chord (q := ()) h1
    rw [(Patch.loopCurves ori route).chord_chord] at h2
    simp [PlaquetteCurves.flux, h1, h2]

/-- Whether an edge of the patch is an edge of the cycle. -/
def onCycle : Patch.Edge k → Bool
  | Sum.inl (false, _) => true
  | _ => false

/-- The boundary of the loop is the cycle. -/
theorem toricPatch_chainBoundary (s : Additive ℤˣ) (e : Patch.Edge k) :
    (Patch.loopCurves ori route).chainBoundary b.1 (fun _ : Unit => s) e =
      if onCycle e then s else 0 := by
  classical
  set L := Patch.loopCurves ori route
  have h := L.edgeFlow_chainBoundary_eq_sum b.1 b.2 (fun _ : Unit => s) (b.1 e)
  simp only [edgeFlow_apply, flow, b.2.1 e, if_true, Finset.univ_unique, Finset.sum_singleton]
    at h
  rw [h]
  clear h
  change (∑ x : (Patch.prism ori).SidePoint L.mid L.corner,
      if x.2.1 = false ∧ x.1 = b.1 e then L.flux () x else 0) • s = _
  rw [Finset.sum_smul]
  simp only [ite_smul, zero_smul]
  have he : Patch.edgeOf (b.1 e) = e := b.2.1 e
  generalize b.1 e = d at he
  subst he
  by_cases hd : onCycle (Patch.edgeOf d) = true
  · rw [if_pos hd]
    have hs : d.1 = false ∧ d.2.2 ≠ 2 := by
      obtain ⟨c, i, j⟩ := d
      fin_cases j <;> cases c <;> simp_all [Patch.edgeOf, onCycle]
    have hpos : 0 < (Patch.prism ori).sidePoints L.mid L.corner d false true := by
      change 0 < (Patch.prism ori).sidePoints Patch.midCount (Patch.cornerCount ori route) d
        false true
      rw [Patch.sidePoints_eq]
      simp [hs.1, Patch.onSide, hs.2]
    rw [Fintype.sum_eq_single ⟨d, false, true, ⟨0, hpos⟩⟩ fun x hx => ?_]
    · rw [if_pos ⟨rfl, rfl⟩]
      exact toricPatch_flux_smul ori route _ s
    · rw [if_neg]
      rintro ⟨hc, rfl⟩
      obtain ⟨d, c, t, i⟩ := x
      obtain rfl : c = false := hc
      have h' := (Patch.onSide_point ori route ⟨d, false, t, i⟩).2
      simp only [Patch.onSide, Bool.and_eq_true] at h'
      exact hx (Patch.sidePoint_ext ori route rfl rfl h'.1)
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun x _ => if_neg ?_
    rintro ⟨hc, rfl⟩
    obtain ⟨⟨c₀, i, j⟩, c, t, n⟩ := x
    obtain rfl : c = false := hc
    obtain ⟨h₁, h₂⟩ := Patch.onSide_point ori route ⟨(c₀, i, j), false, t, n⟩
    simp only [Patch.onSide, Bool.and_eq_true, decide_eq_true_eq] at h₂
    revert hd
    obtain rfl : c₀ = false := h₁
    fin_cases j <;> simp_all [Patch.edgeOf, onCycle]

/-- The labels of the edges of a patch: those of the cycle and of the legs, and the cycle again
on the copy. -/
def repeatLabels (cyc leg : Fin k → ℤˣ) : Patch.Edge k → ℤˣ
  | Sum.inl (_, i) => cyc i
  | Sum.inr i => leg i

/-- The labels after the string: those of the cycle times its sign. -/
def flippedLabels (s : ℤˣ) (cyc leg : Fin k → ℤˣ) : Patch.Edge k → ℤˣ :=
  fun e => if onCycle e then s * repeatLabels cyc leg e else repeatLabels cyc leg e

/-- **The string of the toric code on a patch**: on signs that multiply to one at each vertex it
changes those of the cycle, with no phase. -/
theorem toricPatch_loopOp (s : ℤˣ) (cyc leg : Fin k → ℤˣ)
    (h : ∀ i, cyc ((finRotate k).symm i) * cyc i * leg i = 1) :
    (Patch.loopCurves ori route).loopOp (signTheory false) (signBraiding false) b () s
        (EuclideanSpace.single (signConfig false (repeatLabels cyc leg)) 1) =
      EuclideanSpace.single (signConfig false (flippedLabels s cyc leg)) 1 := by
  classical
  set L := Patch.loopCurves ori route
  have hflow : ∀ (d : Patch.Dart k) (x : Additive ℤˣ),
      flow (Patch.prism ori) b.1 d x = x := fun d x => by
    unfold flow
    split_ifs
    · rfl
    · exact Int.units_inv_eq_self x.toMul
  set lam : Patch.Edge k → Additive ℤˣ := fun e => Additive.ofMul (repeatLabels cyc leg e) with hlam
  have hout : outflow (Patch.prism ori) b.1 lam = 0 := by
    funext v
    obtain ⟨c, i⟩ := v
    change outflow (Patch.prism ori) b.1 lam ((Patch.prism ori).vert (c, i, 0)) = 0
    rw [outflow_eq L.trivalent lam (c, i, 0)]
    simp only [hflow, hlam]
    refine Additive.toMul.injective ?_
    simp only [toMul_add, toMul_ofMul, toMul_zero]
    have hi := h i
    have hcases : ∀ o : Bool,
        (Patch.succSlot o 0 = 1 ∧ Patch.succSlot o (Patch.succSlot o 0) = 2) ∨
        (Patch.succSlot o 0 = 2 ∧ Patch.succSlot o (Patch.succSlot o 0) = 1) := by decide
    rcases hcases (bif c then !ori i else ori i) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      cases c <;>
      simp_all [Patch.prism, Patch.rot, Patch.edgeOf, repeatLabels] <;>
      first
      | exact h i
      | (rw [mul_right_comm]; exact h i)
  choose r hr hroot using fun v =>
    (CombinatorialMapB.IsBranching.existsUnique_isRoot b.2 L.trivalent v).exists
  obtain ⟨c', hc', he⟩ := toricLift.loopOp_column L b hr hroot () (Additive.ofMul s)
    (signConfig false (repeatLabels cyc leg)) lam ⟨fun e => by
      change repeatLabels cyc leg ((Patch.prism ori).edge (b.1 e)) = _
      rw [b.2.1 e]
      rfl, hout⟩
  have hphase : toricLift.plaquettePhase L b.1 r (Pi.single () (Additive.ofMul s)) lam = 0 := by
    have hb : toricLift.bichar = 0 := AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => rfl
    have hw : ∀ l, toricLift.gaugeWeight (Patch.prism ori) b.1 r l = 1 := fun l =>
      Finset.prod_eq_one fun v _ => by simp [PointedLift.vertexWeight, toricLift]
    simp [PointedLift.plaquettePhase, PhaseForm.phase, hb, hw]
  rw [hphase, toMul_zero, Circle.coe_one, one_smul] at he
  refine he.trans (congrArg (EuclideanSpace.single · 1) ?_)
  refine (toricLift.config_eq_iff b.2 _ _).2 fun e => ?_
  rw [hc'.1 e]
  change _ = flippedLabels s cyc leg ((Patch.prism ori).edge (b.1 e))
  rw [b.2.1 e, Pi.add_apply,
    show (Pi.single () (Additive.ofMul s) : Unit → Additive ℤˣ) = fun _ => Additive.ofMul s from
      funext fun _ => by simp,
    toricPatch_chainBoundary]
  unfold flippedLabels
  split_ifs with hc
  · exact mul_comm _ _
  · exact mul_one _

/-- The vertices of the loop of the patch are on its cycle. -/
theorem fst_of_mem_plaquetteVertices {v : Bool × Fin k}
    (hv : v ∈ (Patch.loopCurves ori route).plaquetteVertices ()) : v.1 = false := by
  simp only [PlaquetteCurves.plaquetteVertices, List.mem_toFinset, List.mem_map] at hv
  obtain ⟨x, -, rfl⟩ := hv
  exact (Patch.onSide_point ori route x).1

/-- A point on the middle of an edge is on the cycle of the patch. -/
theorem edge_of_mid {x : (Patch.prism ori).SidePoint (Patch.loopCurves ori route).mid
    (Patch.loopCurves ori route).corner} (hm : x.2.1 = false) :
    ∃ j, (Patch.prism ori).edge x.1 = Sum.inl (false, j) := by
  obtain ⟨hs, hon⟩ := Patch.onSide_point ori route x
  obtain ⟨⟨s, i, j⟩, c, t, l⟩ := x
  simp only at hs hm hon
  subst hs hm
  fin_cases j
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · simp [Patch.onSide] at hon

/-- The loop passes the middle of every edge of the cycle of the patch. -/
theorem mem_loop_cycle (i : Fin k) :
    ∃ x ∈ (Patch.loopCurves ori route).loop (), x.2.1 = false ∧
      (Patch.prism ori).edge x.1 = Sum.inl (false, i) := by
  set L := Patch.loopCurves ori route with hL
  let x : (Patch.prism ori).SidePoint Patch.midCount (Patch.cornerCount ori route) :=
    ⟨(false, i, 1), false, true, ⟨0, by simp [sidePoints, Patch.prism, Patch.edgeOf,
      Patch.midCount]⟩⟩
  obtain ⟨⟨⟩, ⟨n, hn⟩, -⟩ := L.cover x
  have hmem : ∀ m, L.next^[m] (L.start ()) ∈ L.loop () := fun m =>
    List.mem_iterate.2 ⟨m % Function.minimalPeriod L.next (L.start ()),
      Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts
        (L.isCurveFamily.next_injective.mem_periodicPts _)),
      Function.iterate_mod_minimalPeriod_eq.symm⟩
  rcases hn with h | h
  · exact ⟨x, h ▸ hmem n, rfl, rfl⟩
  · refine ⟨L.next (L.chord x), ?_, ?_, ?_⟩
    · have h' : L.chord x = L.next^[n] (L.start ()) := h.symm
      rw [h', ← Function.iterate_succ_apply' L.next n]
      exact hmem (n + 1)
    · exact (congrArg (fun y => (joinPoint y).2.1) (L.chord_chord x)).trans rfl
    · exact (congrArg (fun y => (Patch.prism ori).edge (joinPoint y).1)
        (L.chord_chord x)).trans (edge_flip_apply _ _)

/-- A string on the patch with the vacuum on the copy: one entry, at the signs changed on the
cycle. -/
theorem loopEntries_prismLabels (s : ℤˣ) (cyc leg : Fin k → ℤˣ)
    (h : ∀ i, cyc ((finRotate _).symm i) * cyc i * leg i = 1)
    (l : Patch.Edge k → ℤˣ) :
    loopEntries (Patch.loopCurves ori route) (signTheory false) (signBraiding false)
        b () s (signConfig false l)
        (signConfig false (prismLabels cyc leg)) =
      if l = prismLabels (fun i => s * cyc i) leg then 1 else 0 := by
  classical
  set L := Patch.loopCurves ori route
  set cop := repeatLabels cyc leg with hcop
  have hentry : ∀ a c, loopEntries L (signTheory false) (signBraiding false) b () s a c =
      L.loopOp (signTheory false) (signBraiding false) b () s (EuclideanSpace.single c 1) a :=
    fun a c => (entry_eq_symm_apply _ _ _).symm
  have hlab : ∀ (l : Patch.Edge k → ℤˣ) e,
      (signTheory false).dartLabel (Patch.prism ori) (signConfig false l)
        (b.1 e) = l e := fun l e => congrArg l (b.2.1 e)
  have hoff : ∀ e, onCycle e = false → ∀ x ∈ L.loop (), x.2.1 = false →
      (Patch.prism ori).edge x.1 ≠ e := fun e he x _ hm hxe => by
    obtain ⟨j, hj⟩ := edge_of_mid ori route hm
    rw [← hxe, hj] at he
    simp [onCycle] at he
  by_cases hl : ∀ e, onCycle e = false → l e = prismLabels cyc leg e
  swap
  · rw [if_neg fun hn => hl fun e he => by
      rw [hn]
      rcases e with ⟨_ | _, i⟩ | i
      exacts [by simp [onCycle] at he, rfl, rfl]]
    by_contra hne
    refine hl fun e he => ?_
    simpa only [hlab] using (agree_of_loopEntries_ne_zero L _ _ b hne).1 e (hoff e he)
  set l' : Patch.Edge k → ℤˣ :=
    fun e => if onCycle e then l e else cop e with hl'
  have hin : ∀ d, (Patch.prism ori).vert d ∈ L.plaquetteVertices () →
      ∀ i, Patch.edgeOf d ≠ Sum.inl (true, i) := fun d hd i => by
    have := fst_of_mem_plaquetteVertices ori route hd
    obtain ⟨c, m, j⟩ := d
    simp only [Patch.prism] at this
    subst this
    fin_cases j <;> simp [Patch.edgeOf]
  have hrun : ∀ i, ¬ ∀ x ∈ L.loop (), x.2.1 = false →
      (Patch.prism ori).edge x.1 ≠ Sum.inl (false, i) := fun i hi => by
    obtain ⟨x, hx, hm, hxe⟩ := mem_loop_cycle ori route i
    exact hi x hx hm hxe
  have hcongr := loopOp_entry_congr L b false () s (prismLabels cyc leg) l cop l'
    (fun d hd => by
      have hne := hin d hd
      change (_ : ℤˣ) = _ ∧ (_ : ℤˣ) = _
      change prismLabels cyc leg (Patch.edgeOf d) = cop (Patch.edgeOf d) ∧
        l (Patch.edgeOf d) = l' (Patch.edgeOf d)
      generalize Patch.edgeOf d = e at hne
      rcases e with ⟨_ | _, i⟩ | i
      · exact ⟨rfl, rfl⟩
      · exact absurd rfl (hne i)
      · exact ⟨rfl, by rw [hl _ rfl]; rfl⟩)
    (fun e he => by
      rcases e with ⟨_ | _, i⟩ | i
      · exact absurd he (hrun i)
      · exact ⟨hl _ rfl, rfl⟩
      · exact ⟨hl _ rfl, rfl⟩)
    ⟨rfl, rfl⟩
  rw [hentry, hcongr]
  change L.loopOp (signTheory false) (signBraiding false) b () s
    (EuclideanSpace.single (signConfig false (repeatLabels cyc leg)) 1) (signConfig false l') = _
  rw [show L = Patch.loopCurves _ _ from rfl, toricPatch_loopOp _ _ b s cyc leg h,
    PiLp.single_apply]
  refine if_congr ⟨fun he => funext fun e => ?_, fun he => ?_⟩ rfl rfl
  · have he' : l' e = flippedLabels s cyc leg e := by
      have := congrArg (fun c => (signTheory false).dartLabel
        (Patch.prism ori) c (b.1 e)) he
      simpa only [hlab] using this
    rcases e with ⟨_ | _, i⟩ | i
    · exact he'
    · exact hl _ rfl
    · exact hl _ rfl
  · refine congrArg (signConfig false) (funext fun e => ?_)
    subst he
    rcases e with ⟨_ | _, i⟩ | i <;> rfl

end HigherFusion.WalkerWang
