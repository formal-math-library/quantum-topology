/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Tracks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.CutColouring

/-!
# The elements at the coupons of an embedded graph

If the tracks of an embedded graph go along with those of the larger one, then the degrees of the
strands and the elements at the coupons are the same.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.TracksAgree.degree_eq`, `inElem_eq`, `outElem_eq`.
-/

open Set CategoryTheory TensorCat
open FieldTheoryResults.SurgeryHQFT (box portPlace LiesAlong meridianLoop)
open FurtherProofs.HQFTComparison (boxMix boxMix_mem)
open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem meridian_mem_box)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A path along a curve off the graph is the image of this curve. -/
theorem exists_map_eq_of_liesAlong {W : Type} [TopologicalSpace W] {Ω : Set W} {g : C(↥Ωᶜ, X)}
    {γ : ℝ → W} (hγ : Continuous fun s : I => γ s) {y z : X} {p : Path y z}
    (h : LiesAlong g γ p) {a b : ↥Ωᶜ} (ha : γ 0 = a) (hb : γ 1 = b) :
    ∃ (q : Path a b) (hy : y = g a) (hz : z = g b), (∀ s : I, (q s : W) = γ s) ∧
      p = (q.map g.continuous).cast hy hz := by
  have ha : ⟨γ 0, by simpa using (h 0).1⟩ = a := Subtype.ext ha
  have hb : ⟨γ 1, by simpa using (h 1).1⟩ = b := Subtype.ext hb
  subst ha hb
  refine ⟨⟨⟨fun s => ⟨γ s, (h s).1⟩, hγ.subtype_mk _⟩, by simp, by simp⟩, ?_, ?_, fun _ => rfl,
    Path.ext (funext fun s => (h s).2)⟩
  · obtain ⟨_, e⟩ := h 0
    simpa using e
  · obtain ⟨_, e⟩ := h 1
    simpa using e

/-- Tracks that go on to other ones differ by the same elements. -/
theorem homotopic_of_lines {Y : Type*} [TopologicalSpace Y] (g : C(Y, X)) {b c b' c' : Y}
    {p : Path b c} {q : Path b' c'} {l : Path b' b} {m : Path c' c}
    (h : (p.trans m.symm).Homotopic (l.symm.trans q)) {T' : Path x (g b)} {T : Path x (g b')}
    {A' : Path x (g c)} {A : Path x (g c')} (hT : T'.Homotopic (T.trans (l.map g.continuous)))
    (hA : A'.Homotopic (A.trans (m.map g.continuous))) :
    ((T'.trans (p.map g.continuous)).trans A'.symm).Homotopic
      ((T.trans (q.map g.continuous)).trans A.symm) := by
  have h := h.map g
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, ← Path.map_symm] at h
  have hA := hA.symm₂
  rw [Path.trans_symm] at hA
  rw [← Path.Homotopic.Quotient.eq] at h hT hA ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h hT hA ⊢
  rw [hT, hA]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (.mk (p.map _)), h]
  simp only [← Path.Homotopic.Quotient.trans_assoc]
  rw [Path.Homotopic.Quotient.trans_assoc (.mk T), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

section Constant

variable {Y : Type*} [TopologicalSpace Y] {a b c a' b' c' : Y}

theorem cast_homotopic_trans (g : C(Y, X)) {l : Path a b} (hl : ∀ s, l s = a) (T : Path x (g a))
    (h : g b = g a) : (T.cast rfl h).Homotopic (T.trans (l.map g.continuous)) := by
  obtain rfl : a = b := by simpa using (hl 1).symm
  obtain rfl : l = Path.refl a := Path.ext (funext hl)
  exact (Path.Homotopic.trans_refl T).symm

theorem trans_symm_homotopic {p : Path a b} {p' : Path a' b'} {l : Path a' a} {m : Path b' b}
    (h : ∀ s, p s = p' s) (hl : ∀ s, l s = a') {n : Path b b'} (hn : ∀ s, n s = b)
    (hm : m.symm.Homotopic n) : (p.trans m.symm).Homotopic (l.symm.trans p') := by
  obtain rfl : a = a' := by simpa using h 0
  obtain rfl : b = b' := by simpa using h 1
  obtain rfl : p = p' := Path.ext (funext h)
  obtain rfl : l = Path.refl a := Path.ext (funext hl)
  obtain rfl : n = Path.refl b := Path.ext (funext hn)
  exact ((Path.Homotopic.refl p).hcomp hm).trans ((Path.Homotopic.trans_refl p).trans
    (Path.Homotopic.refl_trans p).symm)

theorem trans_trans_symm_homotopic {p : Path a b} {q : Path b c} {p' : Path a' b'} {q' : Path b' c'}
    {l : Path a' a} {m : Path c' c} (h : ∀ s, p s = p' s) (hl : ∀ s, l s = a') {n : Path b b'}
    (hn : ∀ s, n s = b) (hq : (q.trans m.symm).Homotopic (n.trans q')) :
    ((p.trans q).trans m.symm).Homotopic (l.symm.trans (p'.trans q')) := by
  obtain rfl : a = a' := by simpa using h 0
  obtain rfl : b = b' := by simpa using h 1
  obtain rfl : p = p' := Path.ext (funext h)
  obtain rfl : l = Path.refl a := Path.ext (funext hl)
  obtain rfl : n = Path.refl b := Path.ext (funext hn)
  exact (Path.Homotopic.trans_assoc _ _ _).trans (((Path.Homotopic.refl p).hcomp
    (hq.trans (Path.Homotopic.refl_trans q'))).trans (Path.Homotopic.refl_trans _).symm)

end Constant

namespace CutGraph

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace Colouring

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {g : C(↥Γ.supportᶜ, X)}
  (u : Γ.Colouring S φ g)

/-- The degree of a strand, by curves off the graph. -/
theorem exists_degree_eq (r : Γ.Strand) : ∃ (y : ↥Γ.supportᶜ) (p : Path (Γ.strandBase r) y)
    (l : Path y y), (∀ s : I, (p s : W.W) = Γ.thick r (1 / 2, 1 - s / 2, 1)) ∧
      (∀ s : I, (l s : W.W) = Γ.thick r (meridianLoop s)) ∧
      φ (.mk (((u.strandTrack r).trans (((p.trans l).trans p.symm).map g.continuous)).trans
        (u.strandTrack r).symm)) = u.degree r := by
  obtain ⟨y, p, l, hp, hl, h⟩ := u.degree_eq r
  have hb : ∀ s : I, ((1 / 2 : ℝ), (1 - s / 2 : ℝ), (1 : ℝ)) ∈ box := fun s =>
    ⟨by norm_num, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num⟩
  have hl₀ : Γ.thick r (meridianLoop 0) = Γ.thick r (1 / 2, 1 / 2, 1) := by simp [meridianLoop]
  have hl₁ : Γ.thick r (meridianLoop 1) = Γ.thick r (1 / 2, 1 / 2, 1) := by simp [meridianLoop]
  let z : ↥Γ.supportᶜ := ⟨Γ.thick r (1 / 2, 1 / 2, 1), Γ.arc_notMem r.1.1 r.1.2
    ⟨by norm_num, by norm_num, by norm_num⟩ one_ne_zero⟩
  obtain ⟨p', hy, hz, hp', rfl⟩ := exists_map_eq_of_liesAlong
    ((Γ.continuousOn_arc r.1.1 r.1.2).comp_continuous (by fun_prop) hb) hp (a := Γ.strandBase r)
      (b := z) (congrArg (Γ.thick r) (by norm_num)) (congrArg (Γ.thick r) (by norm_num))
  subst hz
  obtain ⟨l', _, _, hl', rfl⟩ := exists_map_eq_of_liesAlong
    ((Γ.continuousOn_arc r.1.1 r.1.2).comp_continuous (f := fun s : I => meridianLoop s)
      (by unfold meridianLoop; fun_prop) fun s => meridian_mem_box s) hl (a := z) (b := z) hl₀ hl₁
  refine ⟨z, p', l', hp', hl', ?_⟩
  rw [← h, Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

/-- The element at an input, by a curve off the graph. -/
theorem exists_inElem_eq (c : Fin Γ.coupons) (i : Fin (Γ.size c)) :
    ∃ p : Path (Γ.couponBase c) (Γ.strandBase (Γ.strand ⟨c, i⟩ false)),
      (∀ s : I, (p s : W.W) = Γ.coupon c
        ((1 - s) / 2 + s * portPlace (Γ.size c) i (1 / 2), (1 - s) / 2, 1)) ∧
      φ (.mk (((u.couponTrack c).trans (p.map g.continuous)).trans (u.strandTrack _).symm)) =
        u.inElem c i := by
  obtain ⟨p, hp, h⟩ := u.inElem_eq c i
  have hb : ∀ s : I, ((1 - s) / 2 + s * portPlace (Γ.size c) i (1 / 2), (1 - s : ℝ) / 2, (1 : ℝ)) ∈
      box := fun s => by
    have hi := portPlace_mem i (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    have h₀ := s.2.1
    have h₁ := s.2.2
    exact ⟨⟨by nlinarith [hi.1], by nlinarith [hi.2]⟩, ⟨by linarith, by linarith⟩, by norm_num⟩
  have e : Γ.coupon c (portPlace (Γ.size c) i (1 / 2), 0, 1) =
    Γ.thick (Γ.strand ⟨c, i⟩ false) (1 / 2, 1, 1) :=
      congrArg Subtype.val (Γ.toUpright.couponFront_port false ⟨c, i⟩)
  obtain ⟨p', _, _, hp', rfl⟩ := exists_map_eq_of_liesAlong
    ((Γ.continuousOn_coupon c).comp_continuous (by fun_prop) hb) hp (a := Γ.couponBase c)
      (b := Γ.strandBase (Γ.strand ⟨c, i⟩ false)) (congrArg (Γ.coupon c) (by norm_num))
      (Eq.trans (congrArg (Γ.coupon c) (by norm_num)) e)
  exact ⟨p', hp', h⟩

/-- The element at an output, by curves off the graph. -/
theorem exists_outElem_eq (c : Fin Γ.coupons) (j : Fin (Γ.size c)) :
    ∃ (y : ↥Γ.supportᶜ) (p : Path (Γ.couponBase c) y)
      (q : Path y (Γ.strandBase (Γ.strand (Γ.perm.symm ⟨c, j⟩) true))),
      (∀ s : I, (p s : W.W) = Γ.coupon c
        ((1 - s) / 2 + s * portPlace (Γ.size c) j (1 / 2), (1 + s) / 2, 1)) ∧
      (∀ s : I, (q s : W.W) = Γ.thick (Γ.strand (Γ.perm.symm ⟨c, j⟩) true) (1 / 2, s, 1)) ∧
      φ (.mk (((u.couponTrack c).trans ((p.trans q).map g.continuous)).trans
        (u.strandTrack _).symm)) = u.outElem c j := by
  obtain ⟨y, p, q, hp, hq, h⟩ := u.outElem_eq c j
  have hb : ∀ s : I, ((1 - s) / 2 + s * portPlace (Γ.size c) j (1 / 2), (1 + s : ℝ) / 2, (1 : ℝ)) ∈
      box := fun s => by
    have hi := portPlace_mem j (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    have h₀ := s.2.1
    have h₁ := s.2.2
    exact ⟨⟨by nlinarith [hi.1], by nlinarith [hi.2]⟩, ⟨by linarith, by linarith⟩, by norm_num⟩
  have e : Γ.coupon c (portPlace (Γ.size c) j (1 / 2), 1, 1) =
    Γ.thick (Γ.strand (Γ.perm.symm ⟨c, j⟩) true) (1 / 2, 0, 1) :=
      congrArg Subtype.val (Γ.toUpright.couponFront_port true ⟨c, j⟩)
  let z : ↥Γ.supportᶜ := ⟨Γ.coupon c (portPlace (Γ.size c) j (1 / 2), 1, 1), Γ.coupon_notMem c
    ⟨portPlace_mem j (by norm_num), by norm_num, by norm_num⟩ one_ne_zero⟩
  obtain ⟨p', _, hz, hp', rfl⟩ := exists_map_eq_of_liesAlong
    ((Γ.continuousOn_coupon c).comp_continuous (by fun_prop) hb) hp (a := Γ.couponBase c)
      (b := z) (congrArg (Γ.coupon c) (by norm_num)) (congrArg (Γ.coupon c) (by norm_num))
  subst hz
  obtain ⟨q', _, _, hq', rfl⟩ := exists_map_eq_of_liesAlong
    ((Γ.continuousOn_arc _ _).comp_continuous (f := fun s : I => (1 / 2, (s : ℝ), (1 : ℝ)))
      (by fun_prop) fun s => ⟨by norm_num, s.2, by norm_num⟩) hq (a := z)
      (b := Γ.strandBase (Γ.strand (Γ.perm.symm ⟨c, j⟩) true)) e.symm rfl
  refine ⟨_, p', q', hp', hq', ?_⟩
  rw [← h, Path.map_trans]
  rfl

end Colouring

namespace Embedding

variable {V W : HQFT.Cobordism.{0} 2} {Γ : CutGraph V} {Δ : CutGraph W} {F : Embedding Γ Δ}

theorem onLine_thick (r : Γ.Strand) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Δ.OnLine (F.strand r).1.1 (F.strand r).1.2 (Δ.thick (F.strand r) p) (F.map (Γ.thick r p)) := by
  obtain ⟨t, ht, h⟩ := F.exists_map_thick r hp
  exact ⟨p, hp, (p.1, t, p.2.2), ⟨hp.1, ht, hp.2.2⟩, rfl, rfl, rfl, h⟩

variable (F) in
theorem portPlace_cast {c : Fin Γ.coupons} (i : Fin (Γ.size c)) (s : ℝ) :
    portPlace (Δ.size (F.coupon c)) (i.cast (F.size_eq c)) s = portPlace (Γ.size c) i s := by
  rw [Fin.val_cast, ← F.size_eq]

variable {hs : ∀ v ∉ Γ.support, F.map v ∉ Δ.support}

theorem exists_strandLine_symm_eq (r : Γ.Strand) : ∃ P ∈ box, ∃ Q ∈ box, ∀ s : I,
    ((F.strandLine hs r).symm s : W.W) = Δ.arc (F.strand r).1.1 (F.strand r).1.2 (boxMix P Q s) :=
  ⟨_, base_mem, _, F.base_mem' r, fun s => congrArg (Δ.thick (F.strand r))
    (by simp [boxMix, add_comm])⟩

/-- If the base points are equal the line between them is constant. -/
theorem strandLine_symm_homotopic {r : Γ.Strand}
    (h : F.offMap hs (Γ.strandBase r) = Δ.strandBase (F.strand r)) :
    (F.strandLine hs r).symm.Homotopic ((Path.refl _).cast rfl h) :=
  homotopic_of_line (a := (F.strand r).1.1) (e := (F.strand r).1.2) fun s =>
    ⟨_, boxMix_mem (F.base_mem' r) base_mem (σ s), _, base_mem, by simp [boxMix, ← add_mul],
      by simp [boxMix], rfl, rfl⟩

variable {g : C(↥Γ.supportᶜ, X)} {g' : C(↥Δ.supportᶜ, X)} {hg : ∀ v, g' (F.offMap hs v) = g v}
  {u : Γ.Colouring S φ g} {u' : Δ.Colouring S φ g'}

namespace TracksAgree

variable (hu : F.TracksAgree hs hg u u')

include hu

theorem degree_eq (r : Γ.Strand) : u.degree r = u'.degree (F.strand r) := by
  obtain rfl : g = g'.comp (F.offMap hs) := ContinuousMap.ext fun v => (hg v).symm
  obtain ⟨y, p, l, hp, hl, h⟩ := u.exists_degree_eq r
  obtain ⟨y', p', l', hp', hl', h'⟩ := u'.exists_degree_eq (F.strand r)
  have hb : ∀ s : I, ((1 / 2 : ℝ), (1 - s / 2 : ℝ), (1 : ℝ)) ∈ box := fun s =>
    ⟨by norm_num, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num⟩
  let R (x : ↥Δ.supportᶜ) (y : ↥Γ.supportᶜ) : Prop :=
    Δ.OnLine (F.strand r).1.1 (F.strand r).1.2 x (F.map y)
  have h₁ : ∀ s, R (p' s) (p s) := fun s => by
    show Δ.OnLine _ _ _ _
    rw [hp, hp']
    exact onLine_thick r (hb s)
  have h₂ : ∀ s, R (l' s) (l s) := fun s => by
    show Δ.OnLine _ _ _ _
    rw [hl, hl']
    exact onLine_thick r (meridian_mem_box s)
  have key := trans_homotopic_of_line (q := ((p.trans l).trans p.symm).map (F.offMap hs).continuous)
    (forall_trans R (q := p'.symm) (q' := p.symm) (forall_trans R h₁ h₂) fun s => h₁ (σ s))
      (exists_strandLine_symm_eq (hs := hs) r) (exists_strandLine_symm_eq r)
  rw [← h, ← h']
  have := homotopic_of_lines g' key (hu.strand r) (hu.strand r)
  exact congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
    (Path.Homotopic.Quotient.eq.2 this.symm)

omit hu in
theorem exists_couponLine (c : Fin Γ.coupons) : ∃ l : Path (F.offMap hs (Γ.couponBase c))
    (Δ.couponBase (F.coupon c)), ∀ s, l s = F.offMap hs (Γ.couponBase c) :=
  ⟨(Path.refl _).cast rfl (F.offMap_couponBase hs c).symm, fun _ => rfl⟩

theorem inElem_eq (c : Fin Γ.coupons) (i : Fin (Γ.size c)) :
    u'.inElem (F.coupon c) (i.cast (F.size_eq c)) = u.inElem c i := by
  obtain rfl : g = g'.comp (F.offMap hs) := ContinuousMap.ext fun v => (hg v).symm
  obtain ⟨p, hp, h⟩ := u.exists_inElem_eq c i
  have H := u'.exists_inElem_eq (F.coupon c) (i.cast (F.size_eq c))
  have e : F.strand (Γ.strand ⟨c, i⟩ false) = Δ.strand ⟨F.coupon c, i.cast (F.size_eq c)⟩ false :=
    F.strand_strand ⟨c, i⟩ false
  rw [← e] at H
  obtain ⟨p', hp', h'⟩ := H
  have h₁ : ∀ s, p' s = (p.map (F.offMap hs).continuous) s := fun s => Subtype.ext (by
    refine (hp' s).trans (Eq.trans ?_ (congrArg F.map (hp s)).symm)
    have hi := portPlace_mem i (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    have h₀ := s.2.1
    have h₁ := s.2.2
    rw [F.map_coupon c _ ⟨⟨by nlinarith [hi.1], by nlinarith [hi.2]⟩, ⟨by linarith, by linarith⟩,
      by norm_num⟩, F.portPlace_cast])
  obtain ⟨l, hl⟩ := exists_couponLine (F := F) (hs := hs) c
  have e₁ : F.offMap hs (Γ.strandBase (Γ.strand ⟨c, i⟩ false)) =
      Δ.strandBase (F.strand (Γ.strand ⟨c, i⟩ false)) := by simpa using (h₁ 1).symm
  have key := trans_symm_homotopic (m := F.strandLine hs (Γ.strand ⟨c, i⟩ false)) h₁ hl
    (n := (Path.refl _).cast rfl e₁) (fun _ => rfl) (strandLine_symm_homotopic e₁)
  rw [← h, ← h']
  have := homotopic_of_lines g' key ((hu.coupon c).trans (cast_homotopic_trans g' hl _ _))
    (hu.strand _)
  exact congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
    (Path.Homotopic.Quotient.eq.2 this)

theorem outElem_eq (c : Fin Γ.coupons) (j : Fin (Γ.size c)) :
    u'.outElem (F.coupon c) (j.cast (F.size_eq c)) = u.outElem c j := by
  obtain rfl : g = g'.comp (F.offMap hs) := ContinuousMap.ext fun v => (hg v).symm
  obtain ⟨y, p, q, hp, hq, h⟩ := u.exists_outElem_eq c j
  have H := u'.exists_outElem_eq (F.coupon c) (j.cast (F.size_eq c))
  have e : F.strand (Γ.strand (Γ.perm.symm ⟨c, j⟩) true) =
      Δ.strand (Δ.perm.symm ⟨F.coupon c, j.cast (F.size_eq c)⟩) true := by
    refine (F.strand_strand (Γ.perm.symm ⟨c, j⟩) true).trans (congrArg (Δ.strand · true) ?_)
    exact congrArg (fun a => Δ.perm.symm (F.slot a)) (Γ.perm.apply_symm_apply ⟨c, j⟩)
  rw [← e] at H
  obtain ⟨y', p', q', hp', hq', h'⟩ := H
  have h₁ : ∀ s, p' s = (p.map (F.offMap hs).continuous) s := fun s => Subtype.ext (by
    refine (hp' s).trans (Eq.trans ?_ (congrArg F.map (hp s)).symm)
    have hi := portPlace_mem j (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    have h₀ := s.2.1
    have h₁ := s.2.2
    rw [F.map_coupon c _ ⟨⟨by nlinarith [hi.1], by nlinarith [hi.2]⟩, ⟨by linarith, by linarith⟩,
      by norm_num⟩, F.portPlace_cast])
  obtain ⟨l, hl⟩ := exists_couponLine (F := F) (hs := hs) c
  have e₁ : F.offMap hs y = y' := by simpa using (h₁ 1).symm
  have key := trans_trans_symm_homotopic (m := F.strandLine hs _) h₁ hl
    (n := (Path.refl y').cast rfl e₁) (fun _ => rfl) (q := q')
      (q' := q.map (F.offMap hs).continuous) (trans_homotopic_of_line (fun s => ?_) ?_
        (exists_strandLine_symm_eq _))
  · rw [← Path.map_trans] at key
    rw [← h, ← h']
    have := homotopic_of_lines g' key ((hu.coupon c).trans (cast_homotopic_trans g' hl _ _))
      (hu.strand _)
    exact congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
      (Path.Homotopic.Quotient.eq.2 this)
  · have := onLine_thick (F := F) (Γ.strand (Γ.perm.symm ⟨c, j⟩) true) (p := (1 / 2, (s : ℝ), 1))
      ⟨by norm_num, s.2, by norm_num⟩
    rwa [← hq, ← hq'] at this
  · have h₀ := hq' 0
    rw [q'.source] at h₀
    have hb : ((1 / 2 : ℝ), ((0 : I) : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
    exact ⟨_, hb, _, hb, fun s => h₀.trans (congrArg _ (by simp [boxMix, ← add_mul]))⟩

end TracksAgree

end Embedding

end CutGraph

end FurtherTheorems.GraphHQFT

end
