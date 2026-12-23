/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Sheets

/-!
# The tracks of an embedded cut graph

A coloured cut graph is embedded in a larger one, and the tracks of its strands go on in the strands
to the tracks of the larger graph.  Then the paths to the base point at the corners of its sheets go
along with those at the corners of the larger graph.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.strandLine`: the line in a strand between its base
  points in both graphs.
* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.TracksAgree`: the tracks go along.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.trans_homotopic_of_line`: curves on the same lines of an arc.
* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.TracksAgree.cornerPath_homotopic`: the paths at the
  corners.
-/

open Set Function CategoryTheory TensorCat
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherProofs.HQFTComparison (boxMix boxMix_mem poleBox_mem)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- What holds along the parts of two composed curves holds along the curves. -/
theorem forall_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (R : X → Y → Prop)
    {x y z : X} {x' y' z' : Y} {p : Path x y} {q : Path y z} {p' : Path x' y'} {q' : Path y' z'}
    (h : ∀ s, R (p s) (p' s)) (h' : ∀ s, R (q s) (q' s)) (s : I) :
    R (p.trans q s) (p'.trans q' s) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [h _, h' _]

namespace CutGraph

section Lines

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- Two points on the same line of an arc. -/
def OnLine (a : Γ.Arc) (e : Bool) (x y : W.W) : Prop :=
  ∃ p ∈ box, ∃ q ∈ box, p.1 = q.1 ∧ p.2.2 = q.2.2 ∧ x = Γ.arc a e p ∧ y = Γ.arc a e q

/-- Between two points off the graph a line of an arc is off the graph. -/
theorem lineMix_notMem {a : Γ.Arc} {e : Bool} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h₁ : p.1 = q.1) (h₂ : p.2.2 = q.2.2) (hp' : Γ.arc a e p ∈ Γ.supportᶜ)
    (hq' : Γ.arc a e q ∈ Γ.supportᶜ) (t : I) : Γ.arc a e (boxMix p q t) ∈ Γ.supportᶜ := by
  obtain ⟨s, l, z⟩ := p
  obtain ⟨_, m, _⟩ := q
  obtain rfl : s = _ := h₁
  obtain rfl : z = _ := h₂
  have e₀ : boxMix (s, l, z) (s, m, z) t = (s, (1 - t) * l + t * m, z) := by
    simp [boxMix, ← add_mul]
  have hb := boxMix_mem hp hq t
  rw [e₀] at hb ⊢
  by_cases hz : z = 0
  · subst hz
    have hs : s ≠ 1 / 2 := by
      rintro rfl
      exact hp' (.inr (mem_iUnion₂.2 ⟨a, e, (1 / 2, l, 0), ⟨rfl, hp.2.1, rfl⟩, rfl⟩))
    by_cases h : (1 - t) * l + t * m = l ∨ (1 - t) * l + t * m = m
    · rcases h with h | h <;> rwa [h]
    · push Not at h
      have ht := sub_nonneg.2 t.2.2
      refine Γ.arc_notMem_beside a e hb hs (fun h₀ => ?_) fun h₀ => ?_
      · exact absurd h₀ (convex_Ioi (0 : ℝ) (hp.2.1.1.lt_of_ne fun e => h.1 (h₀.trans e))
          (hq.2.1.1.lt_of_ne fun e => h.2 (h₀.trans e)) ht t.2.1 (by ring)).ne'
      · exact absurd h₀ (convex_Iio (1 : ℝ) (hp.2.1.2.lt_of_ne fun e => h.1 (h₀.trans e.symm))
          (hq.2.1.2.lt_of_ne fun e => h.2 (h₀.trans e.symm)) ht t.2.1 (by ring)).ne
  · exact Γ.arc_notMem a e hb hz

variable {Γ} {a : Γ.Arc} {e : Bool}

/-- **Two curves on the same lines of an arc**, off the graph, go along with each other. -/
theorem trans_homotopic_of_line {x y x' y' : ↥Γ.supportᶜ} {p : Path x y} {q : Path x' y'}
    {l : Path x x'} {m : Path y y'} (h : ∀ s, Γ.OnLine a e (p s) (q s))
    (hl : ∃ P ∈ box, ∃ Q ∈ box, ∀ s : I, (l s : W.W) = Γ.arc a e (boxMix P Q s))
    (hm : ∃ P ∈ box, ∃ Q ∈ box, ∀ s : I, (m s : W.W) = Γ.arc a e (boxMix P Q s)) :
    (p.trans m).Homotopic (l.trans q) := by
  choose P hP Q hQ h₁ h₂ hp hq using h
  have : CompactSpace box := isCompact_iff_compactSpace.1
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hj : Topology.IsEmbedding fun b : box => Γ.arc a e b :=
    (((Γ.continuousOn_arc a e).comp_continuous continuous_subtype_val
      Subtype.prop).isClosedEmbedding fun b b' hb =>
        Subtype.ext (Γ.injOn_arc a e b.2 b'.2 hb)).isEmbedding
  have hc : ∀ {z w : ↥Γ.supportᶜ} (r : Path z w) {R : I → ℝ × ℝ × ℝ} (hR : ∀ s, R s ∈ box),
      (∀ s, (r s : W.W) = Γ.arc a e (R s)) → Continuous R := fun r R hR hr =>
    continuous_subtype_val.comp (f := fun s => (⟨R s, hR s⟩ : box)) (hj.continuous_iff.2
      ((continuous_subtype_val.comp r.continuous).congr hr))
  have hPc := hc p hP hp
  have hQc := hc q hQ hq
  let H : (p : C(I, ↥Γ.supportᶜ)).Homotopy q :=
    { toFun := fun z : I × I => ⟨Γ.arc a e (boxMix (P z.2) (Q z.2) z.1), Γ.lineMix_notMem (hP _)
        (hQ _) (h₁ _) (h₂ _) (hp z.2 ▸ (p z.2).2) (hq z.2 ▸ (q z.2).2) z.1⟩
      continuous_toFun := by
        refine ((Γ.continuousOn_arc a e).comp_continuous ?_ fun z : I × I =>
          boxMix_mem (hP _) (hQ _) z.1).subtype_mk _
        unfold boxMix
        fun_prop
      map_zero_left := fun s => Subtype.ext (by simp [boxMix, hp])
      map_one_left := fun s => Subtype.ext (by simp [boxMix, hq]) }
  have key := (Path.Homotopic.map_trans_evalAt H Path.id).pathCast p.source.symm q.target.symm
  have ends : ∀ {s : I} {z w : ↥Γ.supportᶜ} (r : Path z w) (hz : p s = z) (hw : q s = w)
      (_ : ∃ P ∈ box, ∃ Q ∈ box, ∀ s : I, (r s : W.W) = Γ.arc a e (boxMix P Q s)),
      r = (H.evalAt s).cast hz.symm hw.symm := by
    rintro s z w r rfl rfl ⟨P', hP', Q', hQ', hr⟩
    refine Path.ext (funext fun t => Subtype.ext ((hr t).trans ?_))
    have e₁ : P' = P s := Γ.injOn_arc a e hP' (hP s) (by
      rw [← hp, ← r.source, hr]
      simp [boxMix])
    have e₂ : Q' = Q s := Γ.injOn_arc a e hQ' (hQ s) (by
      rw [← hq, ← r.target, hr]
      simp [boxMix])
    rw [e₁, e₂]
    rfl
  rw [ends l p.source q.source hl, ends m p.target q.target hm]
  exact key

/-- Two curves with the same ends on the same lines of an arc are homotopic. -/
theorem homotopic_of_line {x y : ↥Γ.supportᶜ} {p q : Path x y}
    (h : ∀ s, Γ.OnLine a e (p s) (q s)) : p.Homotopic q := by
  have key : ∀ {z : ↥Γ.supportᶜ} (s : I), p s = z →
      ∃ P ∈ box, ∃ Q ∈ box, ∀ t : I, (Path.refl z t : W.W) = Γ.arc a e (boxMix P Q t) := by
    rintro _ s rfl
    obtain ⟨P, hP, -, -, -, -, h, -⟩ := h s
    exact ⟨P, hP, P, hP, fun t => h.trans (by simp [boxMix, ← add_smul])⟩
  exact (Path.Homotopic.trans_refl p).symm.trans
    ((trans_homotopic_of_line h (key 0 p.source) (key 1 p.target)).trans
      (Path.Homotopic.refl_trans q))

end Lines

namespace Embedding

variable {V W : HQFT.Cobordism.{0} 2} {Γ : CutGraph V} {Δ : CutGraph W} (F : Embedding Γ Δ)

/-- A segment in an arc of the embedded graph is on the lines of that in the larger graph. -/
theorem onLine {a : Γ.Arc} {e : Bool} {b : Δ.Arc} {e' : Bool}
    (h : Δ.arc b e' = Δ.arc (F.arc a e) e) {p q p' q' : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (hp' : p' ∈ box) (hq' : q' ∈ box) (h₁ : p'.1 = p.1) (h₂ : q'.1 = q.1) (h₃ : p'.2.2 = p.2.2)
    (h₄ : q'.2.2 = q.2.2) (s : I) :
    Δ.OnLine b e' (Δ.arc b e' (boxMix p' q' s)) (F.map (Γ.arc a e (boxMix p q s))) := by
  have hm := boxMix_mem hp hq s
  obtain ⟨t, ht, e₁⟩ := F.exists_map_arc a e _ hm
  exact ⟨_, boxMix_mem hp' hq' s, ((boxMix p q s).1, t, (boxMix p q s).2.2), ⟨hm.1, ht, hm.2.2⟩,
    by simp [boxMix, h₁, h₂], by simp [boxMix, h₃, h₄], rfl, e₁.trans (congrFun h.symm _)⟩

variable (hs : ∀ v ∉ Γ.support, F.map v ∉ Δ.support)

/-- The map of the points off the graphs. -/
def offMap : C(↥Γ.supportᶜ, ↥Δ.supportᶜ) :=
  ⟨fun v => ⟨F.map v, hs v v.2⟩, (F.map.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The curve round the first arc of a coupon is that in the larger graph. -/
theorem topCurve_homotopic (c : Fin Γ.coupons) : ∃ h h', (Δ.topCurve (F.coupon c)).Homotopic
    (((Γ.topCurve c).map (F.offMap hs).continuous).cast h h') := by
  have key : ∀ {x y z w : ↥Δ.supportᶜ} {x' y' z' w' : ↥Γ.supportᶜ} {p : Path x y} {q : Path y z}
      {r : Path z w} {p' : Path x' y'} {q' : Path y' z'} {r' : Path z' w'},
      (∀ s, p s = F.offMap hs (p' s)) →
      (∀ s, Δ.OnLine (F.arc (Γ.firstArc c) false) false (q s) (F.map (q' s))) →
      (∀ s, r s = F.offMap hs (r' s)) → ∃ h h', (p.trans (q.trans r)).Homotopic
        (((p'.trans (q'.trans r')).map (F.offMap hs).continuous).cast h h') := by
    intro x y z w x' y' z' w' p q r p' q' r' hp hq hr
    obtain rfl : x = F.offMap hs x' := by simpa using hp 0
    obtain rfl : y = F.offMap hs y' := by simpa using hp 1
    obtain rfl : z = F.offMap hs z' := by simpa using hr 0
    obtain rfl : w = F.offMap hs w' := by simpa using hr 1
    obtain rfl : p = p'.map (F.offMap hs).continuous := Path.ext (funext hp)
    obtain rfl : r = r'.map (F.offMap hs).continuous := Path.ext (funext hr)
    refine ⟨rfl, rfl, ?_⟩
    rw [Path.cast_rfl_rfl, Path.map_trans, Path.map_trans]
    exact (Path.Homotopic.refl _).hcomp ((homotopic_of_line hq).hcomp (.refl _))
  have hc : ∀ {p q p' q' : ℝ × ℝ × ℝ}, p ∈ box → q ∈ box → p' = p → q' = q → ∀ s : I,
      Δ.coupon (F.coupon c) (boxMix p' q' s) = F.map (Γ.coupon c (boxMix p q s)) := by
    rintro p q _ _ hp hq rfl rfl s
    exact (F.map_coupon c _ (boxMix_mem hp hq s)).symm
  have hp : ∀ z : ℝ, (portPlace (Δ.size (F.coupon c)) 0 0, (0 : ℝ), z) =
      (portPlace (Γ.size c) 0 0, 0, z) := fun z => by rw [F.size_eq]
  have hl : ∀ {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box) (s : I),
      Δ.OnLine (F.arc (Γ.firstArc c) false) false (Δ.arc (F.arc (Γ.firstArc c) false) false
        (boxMix p q s)) (F.map (Γ.arc (Γ.firstArc c) false (boxMix p q s))) := fun hp hq =>
    F.onLine rfl hp hq hp hq rfl rfl rfl rfl
  have m₁ : ((0 : ℝ), (1 : ℝ), (-1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have m₂ : ((0 : ℝ), (1 / 2 : ℝ), (-1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have m₃ : ((0 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have m₄ : ((0 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  let R (x : ↥Δ.supportᶜ) (y : ↥Γ.supportᶜ) : Prop :=
    Δ.OnLine (F.arc (Γ.firstArc c) false) false x (F.map y)
  exact key (fun s => Subtype.ext (hc (poleBox_mem true)
    (Γ.firstPort_mem c ⟨le_rfl, by norm_num⟩) rfl (hp _) s))
      (forall_trans R (hl m₁ m₂) (forall_trans R (hl m₂ m₃) (hl m₃ m₄))) fun s => Subtype.ext
        (hc (Γ.firstPort_mem c ⟨by norm_num, le_rfl⟩) (poleBox_mem false) (hp _) rfl s)

theorem offMap_couponBase (c : Fin Γ.coupons) :
    F.offMap hs (Γ.couponBase c) = Δ.couponBase (F.coupon c) :=
  Subtype.ext (F.map_coupon c _ (poleBox_mem false))

/-- The curves at the corners of a coupon are those in the larger graph. -/
theorem couponCurve_homotopic (c : Fin Γ.coupons) (b : Bool) :
    ∃ h h', (Δ.cornerCurve (.inl (F.coupon c, b))).Homotopic
      (((Γ.cornerCurve (.inl (c, b))).map (F.offMap hs).continuous).cast h h') := by
  cases b
  · have h := (F.offMap_couponBase hs c).symm
    have e : Δ.cornerCurve (.inl (F.coupon c, false)) =
        ((Γ.cornerCurve (.inl (c, false))).map (F.offMap hs).continuous).cast h h :=
      Path.ext (funext fun _ => h)
    exact ⟨h, h, e ▸ .refl _⟩
  · exact F.topCurve_homotopic hs c

theorem exists_map_thick (r : Γ.Strand) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : ∃ t ∈ Icc (0 : ℝ) 1,
    F.map (Γ.thick r p) = Δ.thick (F.strand r) (p.1, t, p.2.2) := by
  obtain ⟨t, ht, h⟩ := F.exists_map_arc r.1.1 r.1.2 p hp
  exact ⟨t, ht, h.trans (congrFun (Δ.thick_strand _ _).symm _)⟩

theorem base_mem : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box :=
  ⟨by norm_num, by norm_num, by norm_num⟩

theorem base_mem' (r : Γ.Strand) :
    ((1 / 2 : ℝ), (F.exists_map_thick r base_mem).choose, (1 : ℝ)) ∈ box :=
  ⟨by norm_num, (F.exists_map_thick r base_mem).choose_spec.1, by norm_num⟩

/-- **The line in a strand** from its base point in the embedded graph to that in the larger one. -/
def strandLine (r : Γ.Strand) :
    Path (F.offMap hs (Γ.strandBase r)) (Δ.strandBase (F.strand r)) :=
  (Δ.boxSegment (Δ.continuousOn_arc (F.strand r).1.1 (F.strand r).1.2) (F.base_mem' r) base_mem
    (Δ.arcMix_notMem _ _ (F.base_mem' r) base_mem (by norm_num))).cast
      (Subtype.ext (F.exists_map_thick r base_mem).choose_spec.2) (Subtype.ext rfl)

/-- The curves at the ends of the slit of a strand go along with those in the larger graph. -/
theorem strandCurve_homotopic {H : Δ.Halves} (hH : F.IsOver H) (r : Γ.Strand) (b : Bool) :
    ((Δ.cornerCurve (F.corner (.inr (r, b)))).trans (F.strandLine hs r).symm).Homotopic
      ((H.way (F.corner (.inr (r, b)))).trans (((Γ.cornerCurve (.inr (r, b))).map
        (F.offMap hs).continuous).cast (Subtype.ext (hH.corner_corner (.inr (r, b)))) rfl)) := by
  have he : Δ.arc (F.strand r).1.1 (F.strand r).1.2 = Δ.arc (F.arc r.1.1 r.1.2) r.1.2 :=
    Δ.thick_strand _ _
  refine trans_homotopic_of_line (a := (F.strand r).1.1) (e := (F.strand r).1.2) ?_
    ⟨_, Δ.endPlace_mem (F.strand r) b, _, H.endPlace_mem (F.strand r) b, fun _ => rfl⟩
    ⟨_, base_mem, _, F.base_mem' r, fun s => congrArg (Δ.thick (F.strand r))
      (by simp [boxMix, add_comm])⟩
  cases b
  · exact F.onLine he (Γ.endPlace_mem r false) base_mem (Δ.endPlace_mem (F.strand r) false)
      base_mem rfl rfl rfl rfl
  · have hm : ∀ {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} (r : Γ.Strand),
        ((1 : ℝ), Γ.slitLevel r, (1 : ℝ)) ∈ box := fun {W Γ} r =>
      ⟨by norm_num, Γ.slitLevel_mem r, by norm_num⟩
    exact forall_trans (fun (x : ↥Δ.supportᶜ) (y : ↥Γ.supportᶜ) =>
      Δ.OnLine (F.strand r).1.1 (F.strand r).1.2 x (F.map y))
        (F.onLine he (Γ.endPlace_mem r true) (hm r) (Δ.endPlace_mem (F.strand r) true) (hm _)
          rfl rfl rfl rfl) (F.onLine he (hm r) base_mem (hm _) base_mem rfl rfl rfl rfl)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {g : C(↥Γ.supportᶜ, X)}
  {g' : C(↥Δ.supportᶜ, X)}

/-- **The tracks of an embedded graph go along with those of the larger one**: those of coupons are
the same, and that of a strand goes on in the strand. -/
structure TracksAgree (hg : ∀ v, g' (F.offMap hs v) = g v) (u : Γ.Colouring S φ g)
    (u' : Δ.Colouring S φ g') : Prop where
  coupon : ∀ c, (u'.couponTrack (F.coupon c)).Homotopic ((u.couponTrack c).cast rfl
    ((congrArg g' (F.offMap_couponBase hs c)).symm.trans (hg _)))
  strand : ∀ r, (u'.strandTrack (F.strand r)).Homotopic
    (((u.strandTrack r).cast rfl (hg _)).trans ((F.strandLine hs r).map g'.continuous))

variable {F hs} {hg : ∀ v, g' (F.offMap hs v) = g v} {u : Γ.Colouring S φ g}
  {u' : Δ.Colouring S φ g'} {H : Δ.Halves}

/-- **The paths to the base point at the corners** of an embedded graph go along with those of the
larger one. -/
theorem TracksAgree.cornerPath_homotopic (hu : F.TracksAgree hs hg u u') (hH : F.IsOver H)
    (v : Γ.Corner) : (u'.cornerPath (F.corner v)).Homotopic
      (((H.way (F.corner v)).map g'.continuous).trans ((u.cornerPath v).cast
        ((congrArg g' (Subtype.ext (hH.corner_corner v))).trans (hg _)) rfl)) := by
  obtain rfl : g = g'.comp (F.offMap hs) := ContinuousMap.ext fun v => (hg v).symm
  rcases v with ⟨c, b⟩ | ⟨r, b⟩
  · have key : ∀ {a b a' b' : ↥Δ.supportᶜ} {p : Path a b} {l : Path a a'} {q : Path a' b'}
        {t : Path (g' b) x} {t' : Path (g' b') x} (h : a = a') (h' : b = b'),
        p.Homotopic (q.cast h h') → (∀ s, l s = a) → t.Homotopic (t'.cast (congrArg g' h') rfl) →
          ((p.map g'.continuous).trans t).Homotopic
            ((l.map g'.continuous).trans ((q.map g'.continuous).trans t')) := by
      rintro a b _ _ p l q t t' rfl rfl hp hl ht
      obtain rfl : l = Path.refl a := Path.ext (funext hl)
      exact ((hp.map g').hcomp ht).trans (Path.Homotopic.refl_trans _).symm
    obtain ⟨_, h, hp⟩ := F.couponCurve_homotopic hs c b
    have h := key (l := H.way (F.corner (.inl (c, b)))) (q := ((Γ.cornerCurve (.inl (c, b))).map
      (F.offMap hs).continuous).cast (Subtype.ext (hH.corner_corner (.inl (c, b)))) rfl)
        (t := (u'.couponTrack (F.coupon c)).symm) (t' := (u.couponTrack c).symm) (Subtype.ext rfl) h
          hp (fun _ => rfl) (hu.coupon c).symm₂
    exact h
  · have key : ∀ {a b a' b' : ↥Δ.supportᶜ} {p : Path a b} {m : Path b b'} {l : Path a a'}
        {q : Path a' b'} {t : Path (g' b) x} {t' : Path (g' b') x},
        (p.trans m).Homotopic (l.trans q) → t.Homotopic ((m.map g'.continuous).trans t') →
          ((p.map g'.continuous).trans t).Homotopic
            ((l.map g'.continuous).trans ((q.map g'.continuous).trans t')) := by
      intro a b a' b' p m l q t t' h ht
      have h := h.map g'
      rw [Path.map_trans, Path.map_trans] at h
      exact ((Path.Homotopic.refl _).hcomp ht).trans ((Path.Homotopic.trans_assoc _ _ _).symm.trans
        ((h.hcomp (.refl _)).trans (Path.Homotopic.trans_assoc _ _ _)))
    have ht := (hu.strand r).symm₂
    rw [Path.trans_symm] at ht
    have h := key (F.strandCurve_homotopic hs hH r b) (t := (u'.strandTrack (F.strand r)).symm)
      (t' := (u.strandTrack r).symm) ht
    exact h

end Embedding

end CutGraph

end FurtherTheorems.GraphHQFT

end
