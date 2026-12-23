/-
Erasing the crossings in a disc whose strands are stacked.
-/
import Canon.Lemmas.LinkPoly.Mutation.Completion
import Canon.Lemmas.LinkPoly.Mutation.Valley
import Canon.Lemmas.LinkPoly.KauffmanStacking
import Canon.Lemmas.LinkPoly.DescentInvariance
import Canon.Lemmas.Diagram.SmoothedErase

/-!
# The value of a diagram with stacked strands in a disc

If the strands in a disc with four ends at curls lie in layers, each rising from one end to the
other, then any crossings inside can be erased, the strands being pulled straight, without a
change of the value computed by switching crossings.  The proof switches the crossings outside
towards a stacking of the whole diagram that extends the layers
(`Diagram.PD.CutDisc.IsLayout.exists_completion`): the smoothings have fewer crossings, and at
the end both diagrams are stacked and have the same number of components.

## Main statements

* `LinkPoly.Descent.homflyValue_switched_of_isCurlAt`: changing a curl keeps the value.
* `LinkPoly.Descent.homflyValue_eq_of_erases_inside`: erasing crossings inside the disc.
-/

namespace Diagram

namespace PD

namespace CutDisc

variable {D : PD} (Δ : CutDisc D) {c : D.Crossing}

/-- A disc in a diagram with a crossing changed. -/
@[reducible]
def crossingChange (c : D.Crossing) : CutDisc (D.crossingChange c) :=
  ⟨Δ.inside, Δ.innerEnd, Δ.outerEnd, Δ.innerEnd_injective, Δ.inside_innerEnd, Δ.inside_outerEnd,
    Δ.edge_innerEnd, Δ.edge_crossing⟩

/-- An arc from inside does not reach a crossing outside that is no end. -/
theorem edge_fst_ne_of_inside (hc : ¬ Δ.IsEnd c) (hco : Δ.inside c = false) {d : D.Dart}
    (hd : Δ.inside d.1 = true) : (D.edge d).1 ≠ c := by
  intro e
  obtain ⟨k, h | h⟩ := Δ.edge_crossing d (by rw [e, hco, hd]; decide)
  · exact hc ⟨k, Or.inr (by rw [← Δ.edge_innerEnd, ← h, e])⟩
  · rw [h, Δ.inside_outerEnd] at hd
    exact Bool.false_ne_true hd

/-- A smoothing outside the disc keeps a layout of the strands inside. -/
theorem IsLayout.resolve {m : ZMod 4 → ZMod 4} {k₁ k₂ : ZMod 4} {h : D.Dart → ℕ}
    {zone : D.Dart → Fin 4} {Δ : CutDisc D} (hL : Δ.IsLayout m k₁ k₂ h zone) (hc : ¬ Δ.IsEnd c)
    (hco : Δ.inside c = false) (b : Bool) :
    (Δ.resolve hc b).IsLayout m k₁ k₂ (h ∘ D.resolveDart c b) (zone ∘ D.resolveDart c b) := by
  have hE : ∀ x, Δ.inside (D.resolveDart c b x).1 = true →
      D.resolveDart c b ((D.resolve c b).edge x) = D.edge (D.resolveDart c b x) := fun x hx => by
    rw [D.resolveDart_edge, D.resolveEdge_of_ne c b _ (D.resolveDart_fst_ne c b x)
      (Δ.edge_fst_ne_of_inside hc hco hx)]
  have hcard : ∀ z t, (Finset.univ.filter fun x : (D.resolve c b).Dart =>
      (Δ.resolve hc b).inside x.1 = true ∧
        (Δ.resolve hc b).inside ((D.resolve c b).edge x).1 = true ∧
        (zone ∘ D.resolveDart c b) x = z ∧
        (h ∘ D.resolveDart c b) ((D.resolve c b).edge x) < t ∧
        t ≤ (h ∘ D.resolveDart c b) x).card ≤
      (Finset.univ.filter fun d : D.Dart => Δ.inside d.1 = true ∧ Δ.inside (D.edge d).1 = true ∧
        zone d = z ∧ h (D.edge d) < t ∧ t ≤ h d).card := by
    intro z t
    refine Finset.card_le_card_of_injOn (D.resolveDart c b) ?_
      (D.resolveDart_injective c b).injOn
    intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
      Function.comp_apply] at hx ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx
    have h1' : Δ.inside (D.resolveDart c b x).1 = true := h1
    have h2' : Δ.inside (D.resolveDart c b ((D.resolve c b).edge x)).1 = true := h2
    rw [hE x h1'] at h2' h4
    exact ⟨h1, h2', h3, h4, h5⟩
  refine ⟨fun x => hL.opp (D.resolveDart c b x), fun x y hx hy e => ?_,
    fun x y hx hy e => hL.lt_of_zone_lt _ _ hx hy e, fun x hx hy => ?_, fun k => ?_,
    fun x hx e => ?_, fun x hx e => ?_, fun z hz t => (hcard z t).trans (hL.arc_cut z hz t),
    fun z hz t => (hcard z t).trans (hL.circle_cut z hz t)⟩
  · exact (hL.injective _ _ hx hy e).imp (fun e => D.resolveDart_injective c b e)
      fun e => D.resolveDart_injective c b e
  · have hy' : Δ.inside (D.resolveDart c b ((D.resolve c b).edge x)).1 = true := hy
    simp only [Function.comp_apply, hE x hx] at hy' ⊢
    exact hL.zone_edge _ hx hy'
  · simp only [Function.comp_apply, resolveDart_keptDart]
    exact hL.zone_innerEnd k
  · simp only [Function.comp_apply, resolveDart_keptDart]
    exact hL.between₁ _ hx e
  · simp only [Function.comp_apply, resolveDart_keptDart]
    exact hL.between₂ _ hx e

end CutDisc

end PD

end Diagram

namespace LinkPoly

namespace Descent

open Diagram Diagram.PD
open KauffmanDescent (IsStacking target)

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- **Changing a curl keeps the value.** -/
theorem homflyValue_switched_of_isCurlAt (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (Y : Σ D : PD, D.Orientation) (hY : Y.1.IsPlanar) {c : Y.1.Crossing} (hc : Y.1.IsCurlAt c) :
    homflyValue a z δ (switched Y c) = homflyValue a z δ Y := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨X, he, hX⟩ := hY.exists_erases_curl (d := (c, j)) hj
  obtain ⟨o, ho⟩ := he.exists_erasesCarrying Y.2
  have ho' : (switched Y c).1.ErasesCarrying [c] X (switched Y c).2.out o.out := by
    obtain ⟨f, r, ⟨hl, hf, hrange, hedge, hover⟩, hdir⟩ := ho
    refine ⟨f, r, ⟨hl.trans (congrArg (Y.1.loops + ·)
      (Y.1.closedStrands_crossingChange c [c]).symm), hf, hrange, fun x i => ?_, fun x i => ?_⟩,
      hdir⟩
    · exact (congrFun (Y.1.straightened_crossingChange c [c]) _).trans (hedge x i)
    · exact (if_neg ((hrange c).1 (List.mem_singleton.2 rfl) x)).trans (hover x i)
  have L := invariantUpTo (a := a) hδ Y.1.numCrossings
  rw [← L.curl ⟨X, o⟩ Y hX hY le_rfl (c, j) hj ho,
    ← L.curl ⟨X, o⟩ (switched Y c) hX (isPlanar_switched hY c) le_rfl (c, j) hj ho']

/-- **Stacked strands in a disc can be pulled straight.**  Let the strands in a disc whose ends
are curls have a layout, and let the smaller height be on top at every crossing inside.  Then the
diagram with some crossings inside erased has the same value. -/
theorem homflyValue_eq_of_erases_inside (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    {X Y : Σ D : PD, D.Orientation} (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar) (Δ : CutDisc Y.1)
    (hΔ : Δ.IsCurled) {m : ZMod 4 → ZMod 4} {k₁ k₂ : ZMod 4} {h : Y.1.Dart → ℕ}
    {zone : Y.1.Dart → Fin 4} (hL : Δ.IsLayout m k₁ k₂ h zone)
    (hm : ∀ k, m (m k) = k ∧ m k ≠ k) (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁)
    (hin : ∀ c, Δ.inside c = true → Y.1.oddOver c = target Y.1 h c)
    {cs : List Y.1.Crossing} (hcs : cs.Nodup) (hsub : ∀ c ∈ cs, Δ.inside c = true)
    (he : Y.1.ErasesCarrying cs X.1 Y.2.out X.2.out) :
    homflyValue a z δ X = homflyValue a z δ Y := by
  classical
  induction hn : Y.1.numCrossings using Nat.strong_induction_on generalizing X Y with
  | _ n ih =>
  obtain ⟨H, hH, htarget⟩ := hL.exists_completion hY hm h21 h2m
  have hinH : ∀ c, Δ.inside c = true → Y.1.oddOver c = target Y.1 H c := fun c hc =>
    (hin c hc).trans (htarget c hc).symm
  clear htarget
  induction hk : (KauffmanDescent.badSet Y.1 (target Y.1 H)).card using Nat.strong_induction_on
    generalizing X Y with
  | _ k ih' =>
  obtain ⟨f, r, hvia, hdir⟩ := he
  by_cases hb : (KauffmanDescent.badSet Y.1 (target Y.1 H)).Nonempty
  · obtain ⟨c, hc⟩ := hb
    have hco : Δ.inside c = false := by
      cases hci : Δ.inside c
      · rfl
      · exact absurd (hinH c hci) (KauffmanDescent.mem_badSet.1 hc)
    obtain ⟨x, rfl⟩ := hvia.exists_eq_of_notMem (y := c) fun hmem => by
      simp [hsub c hmem] at hco
    obtain ⟨hsign, hsw, hsm⟩ := erasesCarrying_switched_smoothed hvia hdir x
    have hlt : (KauffmanDescent.badSet (switched Y (f x)).1
        (target (switched Y (f x)).1 H)).card < k := by
      refine hk ▸ Finset.card_lt_card ?_
      refine Finset.ssubset_iff_of_subset (fun c' hc' => ?_) |>.2 ⟨f x, hc, fun hc' => ?_⟩
      · by_cases e : c' = f x
        · exact e ▸ hc
        · refine KauffmanDescent.mem_badSet.2 fun hh => KauffmanDescent.mem_badSet.1 hc' ?_
          exact (if_neg e).trans hh
      · refine KauffmanDescent.mem_badSet.1 hc' ?_
        have h1 := KauffmanDescent.mem_badSet.1 hc
        show (if f x = f x then !Y.1.isOver (f x, 1) else Y.1.isOver (f x, 1)) = _
        rw [if_pos rfl]
        have h1' : Y.1.isOver (f x, 1) ≠ target Y.1 H (f x) := h1
        show _ = target Y.1 H (f x)
        cases hq : Y.1.isOver (f x, 1) <;> cases ht : target Y.1 H (f x) <;> simp_all
    have hinS : ∀ (g : Y.1.Dart → ℕ),
        (∀ c', Δ.inside c' = true → Y.1.oddOver c' = target Y.1 g c') →
        ∀ c', Δ.inside c' = true →
          (switched Y (f x)).1.oddOver c' = target (switched Y (f x)).1 g c' :=
      fun g hg c' hc' => (if_neg (fun e : c' = f x => by rw [e, hco] at hc'; simp at hc')).trans
        (hg c' hc')
    have eSw : homflyValue a z δ (switched X x) = homflyValue a z δ (switched Y (f x)) :=
      ih' _ hlt (X := switched X x) (Y := switched Y (f x)) (isPlanar_switched hX x)
        (isPlanar_switched hY (f x)) (Δ.crossingChange (f x)) (fun c' hc' => hΔ c' hc')
        ⟨hL.opp, hL.injective, hL.lt_of_zone_lt, hL.zone_edge, hL.zone_innerEnd, hL.between₁,
          hL.between₂, hL.arc_cut, hL.circle_cut⟩
        (hinS h hin) hcs hsub hsw hn H (hH.switch (f x)) (hinS H hinH) rfl
    by_cases hce : Δ.IsEnd (f x)
    · -- an end: both changes are changes of curls
      have hXc : homflyValue a z δ (switched X x) = homflyValue a z δ X := by
        have hcurl : X.1.IsCurlAt x := by
          obtain ⟨j, hj⟩ := hΔ _ hce
          refine ⟨j - r x, ?_⟩
          have he1 := hvia.2.2.2.1 x (j - r x)
          have hfx : f x ∉ cs := fun hm => by simp [hsub _ hm] at hco
          rw [sub_add_cancel, straightened_eq_edge_of_notMem hcs (d := (f x, j)) hfx
            (by rw [hj]; exact hfx), hj] at he1
          simp only [Prod.mk.injEq] at he1
          refine Prod.ext (hvia.2.1 he1.1.symm) ?_
          rw [show j - r x + 1 = j + 1 - r x by ring, he1.2,
            show (X.1.edge (x, j - r x)).1 = x from hvia.2.1 he1.1.symm, add_sub_cancel_right]
        exact homflyValue_switched_of_isCurlAt hδ X hX hcurl
      rw [← hXc, eSw, homflyValue_switched_of_isCurlAt hδ Y hY (hΔ _ hce)]
    · have hcs' : ∀ c' ∈ cs, c' ≠ f x := fun c' hc' e => by
        rw [← e, hsub c' hc'] at hco; simp at hco
      let cs₁ : List (smoothed Y (f x)).1.Crossing :=
        cs.pmap (fun c' hc' => unskip (f x) c' hc') hcs'
      have hmap : cs₁.map (skip (f x)) = cs := by
        show (cs.pmap _ hcs').map _ = cs
        rw [List.map_pmap]
        exact (List.pmap_congr_left cs (g := fun c' (_ : c' ≠ f x) => c') (H₂ := hcs')
          fun _ _ _ _ => skip_unskip _ _ _).trans (List.pmap_eq_self.2 fun _ _ => rfl)
      have hcs₁ : cs₁.Nodup := List.Nodup.of_map _ (hmap.symm ▸ hcs)
      have hlt' : (smoothed Y (f x)).1.numCrossings < n := by
        have := numCrossings_smoothed_add_one Y (f x)
        omega
      have eSm : homflyValue a z δ (smoothed X x) = homflyValue a z δ (smoothed Y (f x)) := by
        refine ih _ hlt' (X := smoothed X x) (Y := smoothed Y (f x)) (IsPlanar.smoothed hX x)
          (IsPlanar.smoothed hY (f x)) (Δ.resolve hce _) (hΔ.resolve hce _)
          (hL.resolve hce hco _) (fun y hy => hin _ hy) hcs₁ (fun y hy => ?_) (hsm _ hmap) rfl
        have : skip (f x) y ∈ cs := hmap ▸ List.mem_map_of_mem hy
        exact hsub _ this
      have L := invariantUpTo (a := a) hδ (max X.1.numCrossings Y.1.numCrossings)
      rw [L.skein X hX (le_max_left _ _) x, L.skein Y hY (le_max_right _ _) (f x), eSw, eSm,
        hsign]
  · -- both diagrams are stacked
    rw [Finset.not_nonempty_iff_eq_empty] at hb
    have hstdY : ∀ c, Y.1.oddOver c = target Y.1 H c := fun c => by
      by_contra hne
      exact Finset.notMem_empty c (hb ▸ KauffmanDescent.mem_badSet.2 hne)
    have hstdX : ∀ x, X.1.oddOver x = target X.1 (H ∘ relabelDart f r) x := fun x => by
      by_contra hne
      have := (KauffmanDescent.mem_badSet_of_erasesVia hvia hH x).1
        (KauffmanDescent.mem_badSet.2 hne)
      exact KauffmanDescent.mem_badSet.1 this (hstdY _)
    rw [homflyValue_of_isStacking hδ X hX (hH.of_erasesVia hcs hvia) hstdX,
      homflyValue_of_isStacking hδ Y hY hH hstdY,
      ErasesCarrying.numComponents_eq hcs ⟨f, r, hvia, hdir⟩]

end Descent

end LinkPoly
