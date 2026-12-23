/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Line
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.CutColouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Middle

/-!
# Refinements and erased coupons

A graph with cut arcs refines the graph without one coupon, and the latter refines all graphs that
the old one refines and to which the coupon does not belong.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.oldStrand`: the old strand whose colour a strand of
  the graph without the coupon has.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.refinement`: the old graph as a refinement.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.coarsen`: the graph without the coupon as a
  refinement.
-/

open Set RibbonGraphB
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph.IsErasable

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (h : Γ.IsErasable D e)

/-- The old strand that keeps its colour: the strand above the erased coupon if this goes down
(`e = false`), and that below it if it goes up. -/
def oldStrand (r : h.erase.Strand) : Γ.Strand :=
  Γ.strand (h.old r.1.1 e) r.1.2

theorem oldStrand_strand (b : h.erase.Arc) (i : Bool) :
    h.oldStrand (h.erase.strand b i) = Γ.strand (h.old b e) i := by
  by_cases hb : b ∈ h.erase.cut
  · rw [strand, dif_pos hb, oldStrand]
  · have hn : h.old b e ∉ Γ.cut := fun hn => hb (by cases e; exacts [.inl hn, .inr hn])
    rw [strand, dif_neg hb, oldStrand]
    exact Γ.strand_eq_iff.2 (Γ.strand_eq_iff.1 rfl |>.imp_right fun _ h => (hn h).elim)

/-- The old arc that ends, or starts, at a place on a coupon. -/
theorem legStrand_keep (top : Bool) (c : Fin h.erase.coupons) (i : Fin (h.erase.size c)) :
    ∃ b, h.erase.legStrand top ⟨c, i⟩ = h.erase.strand b top ∧
      Γ.legStrand top ⟨Γ.keep D c, i⟩ = Γ.strand (h.old b top) top := by
  cases top
  · exact ⟨⟨c, i⟩, rfl, rfl⟩
  · refine ⟨h.restPerm.symm ⟨c, i⟩, rfl, ?_⟩
    change Γ.strand _ true = Γ.strand (Γ.perm.symm (h.keepArc (h.restPerm _))) true
    rw [Equiv.apply_symm_apply]
    rfl

include h in
/-- At the erased coupon one of the two arcs is not cut. -/
theorem legStrand_first (i : Bool) : Γ.legStrand e (Γ.first D) =
    Γ.strand (cond e (Γ.above D) (Γ.first D)) i := by
  have hn := h.notMem_cut
  cases e
  · exact (Γ.strand_eq_iff).2 ⟨(Γ.strand_eq_iff.1 rfl).1, fun h => (hn h).elim⟩
  · exact (Γ.strand_eq_iff).2 ⟨(Γ.strand_eq_iff.1 rfl).1, fun h => (hn h).elim⟩

/-- The strand at a place on a coupon keeps its colour, or it is the strand between this coupon and
the erased one and has the colour of that on the other side of the erased coupon. -/
theorem oldStrand_legStrand (top : Bool) (c : Fin h.erase.coupons) (i : Fin (h.erase.size c)) :
    h.oldStrand (h.erase.legStrand top ⟨c, i⟩) = Γ.legStrand top ⟨Γ.keep D c, i⟩ ∨
      top = !e ∧ Γ.legStrand top ⟨Γ.keep D c, i⟩ = Γ.legStrand e (Γ.first D) ∧
        h.oldStrand (h.erase.legStrand top ⟨c, i⟩) = Γ.legStrand (!e) (Γ.first D) := by
  obtain ⟨b, h₁, h₂⟩ := h.legStrand_keep top c i
  rw [h₁, h₂, h.oldStrand_strand]
  by_cases hb : h.old b false = Γ.above D
  · have hb' := h.old_true_of_eq hb
    by_cases ht : top = e
    · exact .inl (by rw [ht])
    · obtain rfl : top = !e := Bool.eq_not.2 ht
      refine .inr ⟨rfl, ?_, ?_⟩
      · rw [h.legStrand_first (!e)]
        cases e
        exacts [by rw [Bool.not_false, hb']; rfl, by rw [Bool.not_true, hb]; rfl]
      · cases e
        exacts [by rw [hb]; rfl, by rw [hb']; rfl]
  · have hb' := h.old_true_of_ne hb
    exact .inl (by cases top <;> cases e <;> simp [hb'])

include h in
theorem port_first (p : ℝ × ℝ × ℝ) :
    Γ.port (Γ.first D) p = Γ.coupon D (portPlace 1 0 p.1, p.2) :=
  congrArg (fun n : ℕ => Γ.coupon D (portPlace n 0 p.1, p.2)) h.size_eq

/-- An old arc that is kept. -/
theorem old_eq {b : h.erase.Arc} {i : Bool}
    (hb : ¬(h.old b false = Γ.above D ∧ h.old b i ∉ Γ.cut)) : h.old b e = h.old b i := by
  by_cases hb' : h.old b false = Γ.above D
  · have hi : h.old b i ∈ Γ.cut := not_not.1 fun hi => hb ⟨hb', hi⟩
    have hn := h.notMem_cut
    have h₁ := h.old_true_of_eq hb'
    congr 1
    cases i <;> cases e <;> simp_all
  · have := h.old_true_of_ne hb'
    cases i <;> cases e <;> simp [this]

/-- The strand through the place of the erased coupon. -/
theorem strand_old_of_notMem {b : h.erase.Arc} {i : Bool} (hb : h.old b false = Γ.above D)
    (hi : h.old b i ∉ Γ.cut) : Γ.strand (h.old b e) i = Γ.legStrand (!e) (Γ.first D) := by
  have hb' := h.old_true_of_eq hb
  refine Γ.strand_eq_iff.2 ?_
  cases e
  · refine ⟨hb.trans (Γ.strand_eq_iff.1 rfl).1, fun hc => ?_⟩
    cases i
    exacts [(hi hc).elim, (Γ.strand_eq_iff.1 rfl).2 (show Γ.above D ∈ Γ.cut from hb ▸ hc)]
  · refine ⟨hb'.trans (Γ.strand_eq_iff.1 rfl).1, fun hc => ?_⟩
    cases i
    exacts [(Γ.strand_eq_iff.1 rfl).2 (hb' ▸ hc), (hi hc).elim]

/-- The old strand `r'` runs on the strand `r` of the graph without the coupon. -/
def RunsOn (r' : Γ.Strand) (r : h.erase.Strand) : Prop :=
  ∀ q ∈ box, ∃ t ∈ Icc (0 : ℝ) 1, Γ.thick r' q = h.erase.thick r (q.1, t, q.2.2)

variable {h}

theorem RunsOn.eq {r' : Γ.Strand} {r₁ r₂ : h.erase.Strand} (h₁ : h.RunsOn r' r₁)
    (h₂ : h.RunsOn r' r₂) : r₁ = r₂ := by
  by_contra hr
  have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box := by norm_num [box]
  obtain ⟨t, ht, e₁⟩ := h₁ _ hq
  obtain ⟨t', ht', e₂⟩ := h₂ _ hq
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := fun t ht => ⟨hq.1, ht, hq.2.2⟩
  exact (h.erase.toUpright.arc_disjoint r₁ r₂ hr).ne_of_mem (mem_image_of_mem _ (hm t ht))
    (mem_image_of_mem _ (hm t' ht')) (e₁.symm.trans e₂)

variable (h)

theorem runsOn_strand {b : h.erase.Arc} {i j : Bool} (hj : j = e ∨ j = i) :
    h.RunsOn (Γ.strand (h.old b j) i) (h.erase.strand b i) := fun q hq => by
  obtain ⟨θ, -, -, -, hθ⟩ := h.exists_place (b := b) hj
  rw [Γ.thick_strand, h.erase.thick_strand]
  exact ⟨_, (θ ⟨q.2.1, hq.2.1⟩).2, hθ q.1 hq.1 q.2.2 hq.2.2 ⟨q.2.1, hq.2.1⟩⟩

theorem runsOn_oldStrand (r : h.erase.Strand) : h.RunsOn (h.oldStrand r) r := by
  have := h.runsOn_strand (b := r.1.1) (i := r.1.2) (.inl rfl)
  rwa [h.erase.strand_eq_iff.2 ⟨rfl, fun _ => rfl⟩] at this

theorem runsOn_legStrand (top : Bool) (c : Fin h.erase.coupons) (i : Fin (h.erase.size c)) :
    h.RunsOn (Γ.legStrand top ⟨Γ.keep D c, i⟩) (h.erase.legStrand top ⟨c, i⟩) := by
  obtain ⟨b, h₁, h₂⟩ := h.legStrand_keep top c i
  rw [h₁, h₂]
  exact h.runsOn_strand (.inr rfl)

/-- The arc through the place of the erased coupon. -/
def joined : h.erase.Arc :=
  h.keepArc.symm ⟨Γ.above D, h.above_ne⟩

theorem old_joined_false : h.old h.joined false = Γ.above D :=
  congrArg Subtype.val (h.keepArc.apply_symm_apply _)

theorem old_joined_true : h.old h.joined true = Γ.first D :=
  h.old_true_of_eq h.old_joined_false

theorem runsOn_first (top : Bool) :
    h.RunsOn (Γ.legStrand top (Γ.first D)) (h.erase.strand h.joined !e) := by
  have : Γ.legStrand top (Γ.first D) = Γ.strand (h.old h.joined !top) !e := by
    by_cases ht : top = e
    · subst ht
      rw [h.legStrand_first (!top)]
      cases top
      exacts [by rw [Bool.not_false, old_joined_true]; rfl,
        by rw [Bool.not_true, old_joined_false]; rfl]
    · obtain rfl : top = !e := Bool.eq_not.2 ht
      cases e
      exacts [by rw [Bool.not_false, Bool.not_true, old_joined_false]; rfl,
        by rw [Bool.not_true, Bool.not_false, old_joined_true]; rfl]
  rw [this]
  exact h.runsOn_strand (by cases top <;> cases e <;> simp)

theorem exists_runsOn (r' : Γ.Strand) : ∃ r, h.RunsOn r' r := by
  obtain ⟨top, ⟨c, i⟩, rfl⟩ : ∃ top a, Γ.legStrand top a = r' := by
    obtain ⟨⟨a, i⟩, ha⟩ := r'
    cases i
    · exact ⟨false, a, Γ.strand_eq_iff.2 ⟨rfl, fun _ => rfl⟩⟩
    · exact ⟨true, Γ.perm a, Γ.strand_eq_iff.2 ⟨Γ.perm.symm_apply_apply a, fun _ => rfl⟩⟩
  by_cases hc : c = D
  · exact ⟨_, h.eq_first (a := ⟨c, i⟩) hc ▸ h.runsOn_first top⟩
  · obtain ⟨c', hc'⟩ := (Γ.keep D).surjective ⟨c, hc⟩
    obtain rfl : (Γ.keep D c' : Fin Γ.coupons) = c := congrArg Subtype.val hc'
    exact ⟨_, h.runsOn_legStrand top c' i⟩

theorem exists_coupon_eq {s t z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : ∃ t' ∈ Icc (0 : ℝ) 1, Γ.coupon D (portPlace 1 0 s, t, z) =
      h.erase.thick (h.erase.strand h.joined !e) (s, t', z) := by
  obtain ⟨θ, -, hθ, -⟩ := exists_spliceHeight_eq (Γ.place D e) continuous_id strictMono_id
    (by norm_num) (by norm_num)
  have hn : h.old h.joined (!e) ∉ Γ.cut := by
    have := h.notMem_cut
    cases e
    exacts [h.old_joined_true ▸ this, h.old_joined_false ▸ this]
  refine ⟨θ ⟨t, ht⟩, (θ _).2, ?_⟩
  rw [h.erase.thick_strand]
  refine Eq.trans ?_ (congrFun (h.restArc_of_mem h.old_joined_false hn) _).symm
  rw [h.spliced_of_mem_Icc ⟨hs, trivial, hz⟩ (by simpa only [hθ, id] using ht), lift, hθ,
    h.port_first]
  rfl

theorem eq_of_notMem {c : Fin Γ.coupons} (hc : c ∉ range fun c => (Γ.keep D c).1) : D = c := by
  by_contra hcD
  exact hc ⟨(Γ.keep D).symm ⟨c, Ne.symm hcD⟩, by simp⟩

theorem runsOn_slot (top : Bool) (i : Fin (Γ.size D)) :
    h.RunsOn (Γ.legStrand top ⟨D, i⟩) (h.erase.strand h.joined !e) :=
  h.eq_first (a := ⟨D, i⟩) rfl ▸ h.runsOn_first top

/-- **The old graph as a refinement** of the graph without the coupon `D`. -/
def refinement : Γ.toUpright.Refinement h.erase.toUpright id where
  continuous := continuous_id
  injective := Function.injective_id
  mapsTo_boundary := mapsTo_id _
  mapsTo_support := by
    rw [support_toUpright, support_toUpright]
    exact h.support_erase_subset
  arc r := (h.exists_runsOn r).choose
  coupon c := (Γ.keep D c).1
  injective_coupon c c' hc := (Γ.keep D).injective (Subtype.ext hc)
  size_eq _ := rfl
  arc_leg top c i := (h.exists_runsOn _).choose_spec.eq (h.runsOn_legStrand top c i)
  coupon_eq _ := fun _ _ => rfl
  arc_eq r := (h.exists_runsOn r).choose_spec
  size_inserted c hc := by rw [← eq_of_notMem hc]; exact h.size_eq
  arc_inserted c hc i i' := by
    obtain rfl := eq_of_notMem hc
    exact ((h.exists_runsOn _).choose_spec.eq (h.runsOn_slot true i)).trans
      ((h.exists_runsOn _).choose_spec.eq (h.runsOn_slot false i')).symm
  coupon_inserted c hc i s hs t ht z hz := by
    obtain rfl := eq_of_notMem hc
    obtain ⟨t', ht', he⟩ := h.exists_coupon_eq hs ht hz
    exact ⟨t', ht', he.trans (congrArg (fun r => h.erase.thick r (s, t', z))
      ((h.exists_runsOn _).choose_spec.eq (h.runsOn_slot false i)).symm)⟩

/-! ### The graph without the coupon as a refinement -/

variable {V : HQFT.Cobordism.{0} 2} {Δ : UprightGraph V} {j : V.W → W.W}
  (F : Γ.toUpright.Refinement Δ j) (hD : D ∉ range F.coupon)

include hD in
theorem arc_oldStrand_legStrand (top : Bool) (c : Fin h.erase.coupons)
    (i : Fin (h.erase.size c)) : F.arc (h.oldStrand (h.erase.legStrand top ⟨c, i⟩)) =
      F.arc (Γ.legStrand top ⟨Γ.keep D c, i⟩) := by
  rcases h.oldStrand_legStrand top c i with h₁ | ⟨-, h₁, h₂⟩
  · rw [h₁]
  · rw [h₁, h₂]
    cases e
    exacts [F.arc_inserted D hD _ _, (F.arc_inserted D hD _ _).symm]

include hD in
theorem exists_arc_eq (r : h.erase.Strand) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    ∃ t ∈ Icc (0 : ℝ) 1, h.erase.thick r q = j (Δ.arc (F.arc (h.oldStrand r)) (q.1, t, q.2.2)) := by
  obtain ⟨⟨b, i⟩, -⟩ := r
  change ∃ t ∈ Icc (0 : ℝ) 1, h.restArc b i q = j (Δ.arc (F.arc (Γ.strand _ i)) _)
  by_cases hs : h.old b false = Γ.above D ∧ h.old b i ∉ Γ.cut
  swap
  · rw [show h.restArc b i = Γ.arc (h.old b i) i from if_neg hs, ← h.old_eq hs]
    obtain ⟨t, ht, he⟩ := F.arc_eq (Γ.strand (h.old b e) i) q hq
    exact ⟨t, ht, (congrFun (Γ.thick_strand _ _).symm _).trans he⟩
  have hr := h.strand_old_of_notMem hs.1 hs.2
  have hr' : F.arc (Γ.strand (h.old b e) i) = F.arc (Γ.legStrand false (Γ.first D)) := by
    rw [hr]
    cases e
    exacts [F.arc_inserted D hD _ _, rfl]
  have hr'' : F.arc (Γ.strand (h.old b e) i) = F.arc (Γ.legStrand true (Γ.first D)) :=
    hr'.trans (F.arc_inserted D hD _ _).symm
  rw [h.restArc_of_mem hs.1 hs.2]
  rcases h.exists_spliced_eq hq with ⟨t, ht, he, -⟩ | ⟨t, ht, he⟩ | ⟨t, ht, he, -⟩ <;> rw [he]
  · obtain ⟨t', ht', he'⟩ := F.arc_eq (Γ.legStrand true (Γ.first D)) (q.1, t, q.2.2)
      ⟨hq.1, ht, hq.2.2⟩
    refine ⟨t', ht', ?_⟩
    rw [hr'', ← he']
    exact congrFun (Γ.thick_strand _ _).symm _
  · obtain ⟨t', ht', he'⟩ := F.coupon_inserted D hD ⟨0, Γ.size_pos D⟩ q.1 hq.1 t ht q.2.2 hq.2.2
    refine ⟨t', ht', ?_⟩
    rw [hr']
    exact (h.port_first _).trans he'
  · obtain ⟨t', ht', he'⟩ := F.arc_eq (Γ.legStrand false (Γ.first D)) (q.1, t, q.2.2)
      ⟨hq.1, ht, hq.2.2⟩
    refine ⟨t', ht', ?_⟩
    rw [hr', ← he']
    exact congrFun (Γ.thick_strand _ _).symm _

theorem keep_notMem {c : Fin h.erase.coupons} (hc : c ∉ range fun c =>
    (Γ.keep D).symm ⟨F.coupon c, fun hc => hD ⟨c, hc⟩⟩) : (Γ.keep D c : Fin Γ.coupons) ∉
      range F.coupon :=
  fun ⟨c', hc'⟩ => hc ⟨c', (Γ.keep D).symm_apply_eq.2 (Subtype.ext hc')⟩

include h hD in
theorem mapsTo_support : MapsTo j Δ.support h.erase.toUpright.support := fun v hv => by
  rcases F.mapsTo_support hv with hw | hw <;> simp only [mem_iUnion, mem_image] at hw
  · obtain ⟨c, ⟨s, t, _⟩, ⟨hs, ht, rfl⟩, hw⟩ := hw
    by_cases hc : c = D
    · subst hc
      obtain rfl := F.eq_half_of_mem hD hv hs ht hw.symm
      obtain ⟨t', ht', he⟩ := h.exists_coupon_eq hs ht (z := 0) (by norm_num)
      rw [show portPlace 1 0 (1 / 2) = 1 / 2 by norm_num [portPlace]] at he
      exact .inr (mem_iUnion.2 ⟨_, (1 / 2, t', 0), ⟨rfl, ht', rfl⟩, he.symm.trans hw⟩)
    · exact .inl (mem_iUnion.2 ⟨(Γ.keep D).symm ⟨c, hc⟩, (s, t, 0), ⟨hs, ht, rfl⟩, by
        rw [← hw]
        change Γ.coupon (Γ.keep D _) _ = _
        rw [Equiv.apply_symm_apply]
        rfl⟩)
  · obtain ⟨r, ⟨_, t, _⟩, ⟨rfl, ht, rfl⟩, hw⟩ := hw
    obtain ⟨r', hr⟩ := h.exists_runsOn r
    obtain ⟨t', ht', he⟩ := hr (1 / 2, t, 0) ⟨by norm_num, ht, by norm_num⟩
    exact .inr (mem_iUnion.2 ⟨r', (1 / 2, t', 0), ⟨rfl, ht', rfl⟩, he.symm.trans hw⟩)

/-- **The graph without the coupon `D` as a refinement** of every graph that the old one refines and
to which `D` does not belong. -/
def coarsen : h.erase.toUpright.Refinement Δ j where
  continuous := F.continuous
  injective := F.injective
  mapsTo_boundary := F.mapsTo_boundary
  mapsTo_support := h.mapsTo_support F hD
  arc r := F.arc (h.oldStrand r)
  coupon c := (Γ.keep D).symm ⟨F.coupon c, fun hc => hD ⟨c, hc⟩⟩
  injective_coupon c c' hc := F.injective_coupon
    (congrArg Subtype.val ((Γ.keep D).symm.injective hc))
  size_eq c := by
    change Γ.size (Γ.keep D _) = _
    rw [Equiv.apply_symm_apply]
    exact F.size_eq c
  arc_leg top c i := by
    refine (h.arc_oldStrand_legStrand F hD top _ i).trans ?_
    have key : ∀ (d : Fin Γ.coupons) (hd : d = F.coupon c) (i : Fin (Γ.size d)),
        F.arc (Γ.legStrand top ⟨d, i⟩) =
          Δ.leg top ⟨c, i.cast ((congrArg Γ.size hd).trans (F.size_eq c))⟩ := by
      rintro _ rfl i
      exact F.arc_leg top c i
    exact key _ (congrArg Subtype.val ((Γ.keep D).apply_symm_apply _)) i
  coupon_eq c := by
    change EqOn (Γ.coupon (Γ.keep D _)) _ _
    rw [Equiv.apply_symm_apply]
    exact F.coupon_eq c
  arc_eq r q hq := h.exists_arc_eq F hD r hq
  size_inserted c hc := F.size_inserted _ (h.keep_notMem F hD hc)
  arc_inserted c hc i i' := by
    refine (h.arc_oldStrand_legStrand F hD true c i).trans (Eq.trans ?_
      (h.arc_oldStrand_legStrand F hD false c i').symm)
    exact F.arc_inserted _ (h.keep_notMem F hD hc) i i'
  coupon_inserted c hc i s hs t ht z hz := by
    obtain ⟨t', ht', he⟩ := F.coupon_inserted _ (h.keep_notMem F hD hc) i s hs t ht z hz
    exact ⟨t', ht', he.trans (congrArg (fun r => j (Δ.arc r (s, t', z)))
      (h.arc_oldStrand_legStrand F hD false c i).symm)⟩

end FurtherTheorems.GraphHQFT.CutGraph.IsErasable

end
