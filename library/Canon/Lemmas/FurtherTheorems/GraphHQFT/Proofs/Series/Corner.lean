/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RimCurves
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Half
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Series
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.BoxPath
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Corner

/-!
# The corners of a graph without one coupon

A coupon `D` of a cut graph has one slot below and one above and is erased. The corners of the new
graph, which are the poles of its coupons and the ends of its slits, are corners of the old one, and
so are their paths to the base point, up to homotopy.

## Main definitions

* `CutGraph.cornerBox`: the places of the box of a strand next to which the ends of its slit go to
  the base point.
* `CutGraph.IsErasable.oldCorner`: the old corner at a corner of the new graph.

## Main results

* `CutGraph.IsErasable.corner_oldCorner`: these are the same points.
* `CutGraph.IsErasable.homotopic_cornerPath`: the paths from there to the base point stay.
-/

open Set CategoryTheory TensorCat RibbonGraphB FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior
open FurtherProofs.HQFTComparison
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

theorem trans_mem {A : Type*} [TopologicalSpace A] {a b c : A} {P : Path a b} {Q : Path b c}
    {K : Set A} (hP : ∀ t, P t ∈ K) (hQ : ∀ t, Q t ∈ K) (t : I) : P.trans Q t ∈ K := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hP _, hQ _]

section Strand

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W) (r : Γ.Strand)

/-- The places of the box of a strand in front of the graph or on the right of the slit. -/
def cornerBox : Set (ℝ × ℝ × ℝ) :=
  box ∩ {q | 0 < q.2.2 ∨ q.1 = 1 ∧ q.2.1 = Γ.slitLevel r}

theorem starConvex_cornerBox : StarConvex ℝ ((1 : ℝ), Γ.slitLevel r, (1 : ℝ)) (Γ.cornerBox r) := by
  rintro q ⟨hq, hq'⟩ a b ha hb hab
  have hm : ((1 : ℝ), Γ.slitLevel r, (1 : ℝ)) ∈ box :=
    ⟨by norm_num, Γ.slitLevel_mem r, by norm_num⟩
  refine ⟨((convex_Icc (0 : ℝ) 1).prod ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)))
    hm hq ha hb hab, ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rcases hq' with h | ⟨h₁, h₂⟩
  · left
    rcases hb.eq_or_lt with rfl | hb
    · simp_all
    · nlinarith [mul_pos hb h]
  · right
    rw [h₁, h₂, ← add_mul, ← add_mul, hab, one_mul, one_mul]
    exact ⟨rfl, rfl⟩

theorem mapsTo_thick_cornerBox : MapsTo (Γ.thick r) (Γ.cornerBox r) Γ.supportᶜ := by
  rintro q ⟨hq, h | ⟨h₁, h₂⟩⟩
  · exact Γ.arc_notMem _ _ hq h.ne'
  · exact Γ.arc_notMem_beside _ _ hq (by rw [h₁]; norm_num) (by rw [h₂]; exact (Γ.slitLevel_eq r).1)
      (by rw [h₂]; exact (Γ.slitLevel_eq r).2)

/-- The curve from an end of the slit of a strand. -/
theorem cornerCurve_mem (b : Bool) (s : I) :
    (Γ.cornerCurve (.inr (r, b)) s : W.W) ∈ Γ.thick r '' Γ.cornerBox r := by
  have hL := Γ.slitLevel_mem r
  cases b
  · refine ⟨boxMix (Γ.endPlace r false) (1 / 2, 1, 1) s, ⟨boxMix_mem (Γ.endPlace_mem r false)
      ⟨by norm_num, by norm_num, by norm_num⟩ s, .inl ?_⟩, rfl⟩
    simp [boxMix, endPlace, endBox]
    nlinarith [s.2.1, s.2.2]
  · have hc : (Γ.rightCurve r s : W.W) = _ := congrArg Subtype.val (Path.trans_apply _ _ s)
    change (Γ.rightCurve r s : W.W) ∈ _
    rw [hc]
    split_ifs
    · exact ⟨_, ⟨boxMix_mem (Γ.endPlace_mem r true) ⟨by norm_num, hL, by norm_num⟩ _,
        .inr ⟨by simp [boxMix, endPlace, endBox], by simp [boxMix, endPlace, ← add_mul]⟩⟩, rfl⟩
    · exact ⟨_, ⟨boxMix_mem (p := (1, Γ.slitLevel r, 1)) ⟨by norm_num, hL, by norm_num⟩
        (q := (1 / 2, 1, 1)) ⟨by norm_num, by norm_num, by norm_num⟩ _,
          .inl (by simp [boxMix])⟩, rfl⟩

/-- The curve from the top of a coupon: on the coupon to the left end of its first port, round the
first arc on the left and back on the coupon. -/
theorem exists_topCurve_eq (c : Fin Γ.coupons) : ∃ (h₀ h₁ : _)
    (p : Path (⟨Γ.corner (.inl (c, true)), Γ.corner_mem _⟩ : ↥Γ.supportᶜ)
      ⟨Γ.arc (Γ.firstArc c) false (0, 1, -1), h₀⟩)
    (q : Path (⟨Γ.arc (Γ.firstArc c) false (0, 1, -1), h₀⟩ : ↥Γ.supportᶜ)
      ⟨Γ.arc (Γ.firstArc c) false (0, 1, 1), h₁⟩)
    (r : Path (⟨Γ.arc (Γ.firstArc c) false (0, 1, 1), h₁⟩ : ↥Γ.supportᶜ) (Γ.couponBase c)),
    Γ.topCurve c = p.trans (q.trans r) ∧
    (∀ t, (p t : W.W) = Γ.coupon c (boxMix (poleBox true) (portPlace (Γ.size c) 0 0, 0, -1) t)) ∧
    (∀ t, (r t : W.W) = Γ.coupon c (boxMix (portPlace (Γ.size c) 0 0, 0, 1) (1 / 2, 1 / 2, 1) t)) ∧
    ∀ t, ∃ τ ∈ Icc (0 : ℝ) 1, ∃ z ∈ Icc (-1 : ℝ) 1, (z = 0 → τ = 1 / 2) ∧
      (q t : W.W) = Γ.arc (Γ.firstArc c) false (0, τ, z) := by
  refine ⟨_, _, _, _, _, rfl, fun _ => rfl, fun _ => rfl, fun t => ?_⟩
  have key : ∀ {p q : ℝ × ℝ × ℝ}, p ∈ box → q ∈ box → p.1 = 0 → q.1 = 0 → (∀ t : I,
      (boxMix p q t).2.2 = 0 → (boxMix p q t).2.1 = 1 / 2) → ∀ t : I,
      ∃ τ ∈ Icc (0 : ℝ) 1, ∃ z ∈ Icc (-1 : ℝ) 1, (z = 0 → τ = 1 / 2) ∧
        Γ.arc (Γ.firstArc c) false (boxMix p q t) = Γ.arc (Γ.firstArc c) false (0, τ, z) :=
    fun {p q} hp hq hp₀ hq₀ H t => by
      have hm := boxMix_mem hp hq t
      exact ⟨_, hm.2.1, _, hm.2.2, H t, congrArg _ (Prod.ext (by simp [boxMix, hp₀, hq₀]) rfl)⟩
  refine trans_mem (K := {w : ↥Γ.supportᶜ | ∃ τ ∈ Icc (0 : ℝ) 1, ∃ z ∈ Icc (-1 : ℝ) 1,
    (z = 0 → τ = 1 / 2) ∧ (w : W.W) = Γ.arc (Γ.firstArc c) false (0, τ, z)}) ?_
      (trans_mem ?_ ?_) t
  · exact key ⟨by norm_num, by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num, by norm_num⟩ rfl
      rfl fun t h => by
        simp only [boxMix, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h
        linarith
  · exact key ⟨by norm_num, by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num, by norm_num⟩ rfl
      rfl fun t _ => by simp [boxMix]; ring
  · exact key ⟨by norm_num, by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num, by norm_num⟩ rfl
      rfl fun t h => by simp [boxMix] at h

end Strand

namespace IsErasable

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (h : Γ.IsErasable D e)

/-- The middle of a half of an arc of the graph without the coupon is that of an old one. -/
theorem half_erase_middle (a : h.erase.Arc) (i : Bool) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    h.erase.half a i (s, 1 / 2, z) = Γ.half (h.old a e) i (s, 1 / 2, z) := by
  have hp : (s, (1 / 2 : ℝ), z) ∈ column := ⟨hs, trivial, hz⟩
  by_cases ha : h.old a false = Γ.above D
  · have h₁ := h.old_true_of_eq ha
    cases e <;> cases i
    · rw [h.half_erase_false ha hp le_rfl, ha]
    · obtain ⟨α, β, -, -, -, -, -, -, -, hβ, H⟩ := h.exists_half_erase_true ha
      rw [(H _ hp).2.2 (by norm_num), ha]
      exact congrArg _ (Prod.ext rfl (Prod.ext hβ rfl))
    · obtain ⟨α, β, -, -, -, -, -, -, hβ, -, H⟩ := h.exists_half_erase_false ha
      rw [(H _ hp).2.2 (by norm_num), h₁]
      exact congrArg _ (Prod.ext rfl (Prod.ext hβ rfl))
    · rw [h.half_erase_true ha hp le_rfl, h₁]
  · rw [h.half_erase_of_ne ha]
    cases e
    exacts [rfl, by rw [h.old_true_of_ne ha]]

/-- The old corner at a corner of the graph without the coupon `D`. -/
def oldCorner : h.erase.Corner → Γ.Corner :=
  Sum.map (Prod.map (fun c => (Γ.keep D c).1) id) (Prod.map h.oldStrand id)

/-- **The corners stay.** -/
theorem corner_oldCorner (v : h.erase.Corner) : Γ.corner (h.oldCorner v) = h.erase.corner v := by
  rcases v with v | ⟨r, b⟩
  · rfl
  · rw [h.erase.corner_inr]
    exact (Γ.half_endBox _ _ b).symm.trans (h.half_erase_middle _ _ (endBox_mem b).1
      (endBox_mem b).2.2).symm

/-- The box of an old strand in that of the strand on which it runs. -/
theorem exists_thick_oldStrand (r : h.erase.Strand) : ∃ θ : C(I, I),
    (∀ t, (θ t : ℝ) = h.erase.slitLevel r ↔ (t : ℝ) = Γ.slitLevel (h.oldStrand r)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : I,
        Γ.thick (h.oldStrand r) (s, t, z) = h.erase.thick r (s, θ t, z) := by
  obtain ⟨θ, hθ, -, -, H⟩ := h.exists_place (b := r.1.1) (i := r.1.2) (.inl rfl)
  have H' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : I,
      Γ.thick (h.oldStrand r) (s, t, z) = h.erase.thick r (s, θ t, z) := fun s hs z hz t =>
    (congrFun (Γ.thick_strand _ _) _).trans (H s hs z hz t)
  refine ⟨θ, ?_, H'⟩
  have e : Γ.corner _ = _ := h.corner_oldCorner (.inr (r, false))
  let τ : I := ⟨_, Γ.slitLevel_mem (h.oldStrand r)⟩
  have hτ : (θ τ : ℝ) = h.erase.slitLevel r := by
    have := (H' _ (endBox_mem false).1 _ (endBox_mem false).2.2 τ).symm.trans e
    exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (h.erase.injOn_arc _ _
      (show ((endBox false).1, (θ τ : ℝ), (endBox false).2.2) ∈ box from
        ⟨(endBox_mem false).1, (θ τ).2, (endBox_mem false).2.2⟩)
      (h.erase.endPlace_mem r false) this)
  refine fun t => ⟨fun ht => ?_, fun ht => ?_⟩
  · exact congrArg Subtype.val (hθ.injective (Subtype.ext (ht.trans hτ.symm)) : t = τ)
  · obtain rfl : t = τ := Subtype.ext ht
    exact hτ

/-- The curve from an end of the slit of an old strand. -/
theorem cornerCurve_oldStrand_mem (r : h.erase.Strand) (b : Bool) (s : I) :
    (Γ.cornerCurve (.inr (h.oldStrand r, b)) s : W.W) ∈ h.erase.thick r '' h.erase.cornerBox r := by
  obtain ⟨⟨u, t, z⟩, ⟨hq, hq'⟩, e⟩ := Γ.cornerCurve_mem (h.oldStrand r) b s
  obtain ⟨θ, hθ, H⟩ := h.exists_thick_oldStrand r
  refine ⟨(u, θ ⟨t, hq.2.1⟩, z), ⟨⟨hq.1, (θ _).2, hq.2.2⟩, ?_⟩, ?_⟩
  · exact hq'.imp id fun h => ⟨h.1, (hθ _).2 h.2⟩
  · rw [← e]
    exact (H u hq.1 z hq.2.2 ⟨t, hq.2.1⟩).symm

section Paths

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- **Ways to the start of a track** and of this track led on: the ways back to the base point are
homotopic. -/
theorem homotopic_trans_symm {a a' b b' c : X} {A : Path a c} {B : Path a' b} {Q : Path b' c}
    {T₁ : Path x c} {T : Path x b} (ha : a = a') (hb : b = b')
    (h₁ : A.Homotopic ((B.cast ha rfl).trans (Q.cast hb rfl)))
    (h₂ : T₁.Homotopic (T.trans (Q.cast hb rfl))) :
    (A.trans T₁.symm).Homotopic ((B.trans T.symm).cast ha rfl) := by
  subst ha hb
  refine (h₁.hcomp h₂.symm₂).trans (Path.Homotopic.Quotient.eq.1 ?_)
  simp only [Path.trans_symm, Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans]
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (.mk Q),
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

theorem homotopic_map_trans {A A₁ : Type*} [TopologicalSpace A] [TopologicalSpace A₁] {j : C(A, A₁)}
    {g : C(A, X)} {g₁ : C(A₁, X)} (hg : ∀ q, g q = g₁ (j q)) {a b : A} {a₁ c : A₁} {C₁ : Path a₁ c}
    {C₀ : Path a b} {Q : Path (j b) c} (ha : a₁ = j a)
    (hC : C₁.Homotopic (((C₀.map j.continuous).cast ha rfl).trans Q)) :
    (C₁.map g₁.continuous).Homotopic (((C₀.map g.continuous).cast
      ((congrArg g₁ ha).trans (hg a).symm) rfl).trans ((Q.map g₁.continuous).cast (hg b) rfl)) := by
  subst ha
  refine (hC.map g₁).trans ?_
  rw [Path.map_trans]
  obtain rfl : g = g₁.comp j := ContinuousMap.ext hg
  exact .refl _

variable {g : C(↥Γ.supportᶜ, X)} {g₁ : C(↥h.erase.supportᶜ, X)} (hg : ∀ q, g q = g₁ (h.offErase q))
  (hg' : UprightGraph.Refinement.Agree id (Γ.uprightMap g) (h.erase.uprightMap g₁))
  {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} (u : Γ.Colouring S φ g) (u₁ : h.erase.Colouring S φ g₁)

/-- The path at an end of the slit of a strand. -/
theorem homotopic_cornerPath_strand (r : h.erase.Strand)
    (hr : .mk (u₁.strandTrack r) = h.track hg' (fun r => .mk (u.strandTrack r)) r) (b : Bool) :
    (u₁.cornerPath (.inr (r, b))).Homotopic ((u.cornerPath (.inr (h.oldStrand r, b))).cast
      ((congrArg g₁ (Subtype.ext (h.corner_oldCorner (.inr (r, b))).symm)).trans (hg _).symm)
        rfl) := by
  set r' := h.oldStrand r
  set F := h.refinement
  set τ := F.height r' 1
  have hτ : (h.offErase (Γ.strandBase r') : W.W) = h.erase.thick r (1 / 2, τ, 1) :=
    (F.front_eq r' 1).trans (congrArg (fun r => h.erase.thick r (1 / 2, (τ : ℝ), 1))
      (h.arc_oldStrand r))
  have hoff : ∀ t : I, h.erase.thick r (1 / 2, t, 1) ∈ h.erase.supportᶜ := fun t =>
    h.erase.arc_notMem _ _ ⟨by norm_num, t.2, by norm_num⟩ one_ne_zero
  let Q : Path (h.offErase (Γ.strandBase r')) (h.erase.strandBase r) :=
    { toFun := fun t => ⟨h.erase.thick r (1 / 2, straight τ 1 t, 1), hoff _⟩
      continuous_toFun := ((h.erase.continuousOn_arc _ _).comp_continuous
        (f := fun t : I => ((1 / 2 : ℝ), (straight τ 1 t : ℝ), (1 : ℝ))) (by fun_prop)
        fun t => ⟨by norm_num, (straight τ 1 t).2, by norm_num⟩).subtype_mk _
      source' := Subtype.ext (by rw [hτ, Path.source])
      target' := Subtype.ext (by rw [Path.target]; rfl) }
  have ha : (⟨h.erase.corner (.inr (r, b)), h.erase.corner_mem _⟩ : ↥h.erase.supportᶜ) =
      h.offErase ⟨Γ.corner (.inr (r', b)), Γ.corner_mem _⟩ :=
    Subtype.ext (h.corner_oldCorner (.inr (r, b))).symm
  refine homotopic_trans_symm (Q := Q.map g₁.continuous) _ (hg _) (homotopic_map_trans
    (C₀ := Γ.cornerCurve (.inr (r', b))) (Q := Q) hg ha
    (homotopic_of_mem_image (h.erase.continuousOn_arc _ _) (h.erase.injOn_arc _ _)
      (h.erase.starConvex_cornerBox r) inter_subset_left (h.erase.mapsTo_thick_cornerBox r) _ _
      (h.erase.cornerCurve_mem r b) fun t => ?_)) (Path.Homotopic.Quotient.eq.1 (hr.trans
        ((congrArg _ ?_).trans (Path.Homotopic.Quotient.mk_trans _ _).symm)))
  · exact trans_mem (K := {w | (w : W.W) ∈ h.erase.thick r '' h.erase.cornerBox r})
      (P := ((Γ.cornerCurve (.inr (r', b))).map h.offErase.continuous).cast ha rfl) (Q := Q)
      (h.cornerCurve_oldStrand_mem r b)
      (fun t => ⟨_, ⟨⟨by norm_num, (straight τ 1 t).2, by norm_num⟩, .inl one_pos⟩, rfl⟩) t
  · refine (mk_eq_along _ _ _ (straight τ 1) fun t => ?_).symm
    rfl

theorem homotopic_trans_symm_of_eq {a a' b b' : X} {A : Path a b} {B : Path a' b'} {T₁ : Path x b}
    {T : Path x b'} (ha : a = a') (hb : b = b') (h₁ : A.Homotopic (B.cast ha hb))
    (h₂ : T₁.Homotopic (T.cast rfl hb)) :
    (A.trans T₁.symm).Homotopic ((B.trans T.symm).cast ha rfl) := by
  subst ha hb
  exact h₁.hcomp h₂.symm₂

theorem homotopic_trans_trans {a b c d a' b' c' d' : X} {p : Path a b} {q : Path b c} {r : Path c d}
    {p' : Path a' b'} {q' : Path b' c'} {r' : Path c' d'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') (hp : ∀ t, p t = p' t) (hq : q.Homotopic (q'.cast hb hc)) (hr : ∀ t, r t = r' t) :
    (p.trans (q.trans r)).Homotopic ((p'.trans (q'.trans r')).cast ha hd) := by
  subst ha hb hc hd
  obtain rfl : p = p' := Path.ext (funext hp)
  obtain rfl : r = r' := Path.ext (funext hr)
  exact (Path.Homotopic.refl _).hcomp (hq.hcomp (.refl _))

theorem trans_along_self {K : Type*} [TopologicalSpace K] [SimplyConnectedSpace K] {κ : C(K, X)}
    {s : K} {y z : X} (hy : κ s = y) (hz : κ s = z) (T : Path x y) :
    (Path.Homotopic.Quotient.mk T).trans (along κ hy hz) = .mk (T.cast rfl (hz.symm.trans hy)) := by
  obtain rfl : y = z := hy.symm.trans hz
  rw [along_self, Path.Homotopic.Quotient.trans_refl, Path.cast_rfl_rfl]

/-- The path at the top or the bottom of a coupon. -/
theorem homotopic_cornerPath_coupon (c : Fin h.erase.coupons)
    (hc : .mk (u₁.couponTrack c) = h.couponTrack hg' (fun c => .mk (u.couponTrack c)) c)
    (b : Bool) : (u₁.cornerPath (.inl (c, b))).Homotopic
      ((u.cornerPath (.inl ((Γ.keep D c).1, b))).cast ((congrArg g₁
        (Subtype.ext (h.corner_oldCorner (.inl (c, b))).symm)).trans (hg _).symm) rfl) := by
  have hb : g₁ (h.erase.couponBase c) = g (Γ.couponBase (Γ.keep D c)) :=
    (hg (Γ.couponBase (Γ.keep D c))).symm
  have hT : (u₁.couponTrack c).Homotopic ((u.couponTrack (Γ.keep D c)).cast rfl hb) := by
    refine Path.Homotopic.Quotient.eq.1 (hc.trans ?_)
    exact trans_along_self _ _ _
  refine homotopic_trans_symm_of_eq _ hb ?_ hT
  cases b
  · have e : (h.erase.cornerCurve (.inl (c, false))).map g₁.continuous =
        ((Γ.cornerCurve (.inl ((Γ.keep D c).1, false))).map g.continuous).cast hb hb :=
      Path.ext (funext fun _ => hb)
    exact e ▸ .refl _
  obtain ⟨m₀, m₁, p, q, r, e, hp, hr, hq⟩ := h.erase.exists_topCurve_eq c
  obtain ⟨m₀', m₁', p', q', r', e', hp', hr', hq'⟩ := Γ.exists_topCurve_eq (Γ.keep D c)
  have harc : ∀ z ∈ Icc (-1 : ℝ) 1, h.erase.arc (h.erase.firstArc c) false (0, 1, z) =
      Γ.arc (Γ.firstArc (Γ.keep D c)) false (0, 1, z) := fun z hz =>
    (h.erase.arc_firstPort c hz).trans (Γ.arc_firstPort (Γ.keep D c) hz).symm
  have key : (h.erase.topCurve c).Homotopic
      (((Γ.topCurve (Γ.keep D c)).map h.offErase.continuous).cast
        (Subtype.ext (h.corner_oldCorner (.inl (c, true))).symm) rfl) := by
    rw [e, e', Path.map_trans, Path.map_trans]
    refine homotopic_trans_trans _ (Subtype.ext (harc _ (by norm_num)))
      (Subtype.ext (harc _ (by norm_num))) _ (fun t => Subtype.ext ((hp t).trans (hp' t).symm)) ?_
      fun t => Subtype.ext ((hr t).trans (hr' t).symm)
    obtain ⟨θ, hθ, -, hθ₁, H⟩ := h.exists_place (b := h.erase.firstArc c) (i := false) (j := false)
      (.inr rfl)
    refine homotopic_of_mem_image (h.erase.continuousOn_arc (h.erase.firstArc c) false)
      (h.erase.injOn_arc (h.erase.firstArc c) false) (starConvex_sidedBox
        ((convex_Ioo (0 : ℝ) 1).starConvex (by norm_num)) (by norm_num) false) (fun _ hp => hp.1)
      (fun p hp => ?_) _ _ (fun t => ?_) fun t => ?_
    · by_cases hz : p.2.2 = 0
      · obtain ⟨hs, h₀, h₁⟩ := hp.2.resolve_left (not_not_intro hz)
        exact h.erase.arc_notMem_beside _ _ hp.1 hs.ne (fun h => (h₀.ne' h).elim)
          fun h => (h₁.ne h).elim
      · exact h.erase.arc_notMem _ _ hp.1 hz
    · obtain ⟨τ, hτ, z, hz, h₀, e⟩ := hq t
      refine ⟨_, ⟨⟨⟨le_rfl, zero_le_one⟩, hτ, hz⟩, ?_⟩, e.symm⟩
      by_cases hz₀ : z = 0
      · exact .inr ⟨by norm_num, by rw [h₀ hz₀]; norm_num⟩
      · exact .inl hz₀
    · obtain ⟨τ, hτ, z, hz, h₀, e⟩ := hq' t
      refine ⟨(0, θ ⟨τ, hτ⟩, z), ⟨⟨⟨le_rfl, zero_le_one⟩, (θ _).2, hz⟩, ?_⟩,
        (H 0 ⟨le_rfl, zero_le_one⟩ z hz ⟨τ, hτ⟩).symm.trans e.symm⟩
      by_cases hz₀ : z = 0
      · have h0 : (0 : I) < ⟨τ, hτ⟩ := Subtype.coe_lt_coe.1 (by norm_num [h₀ hz₀])
        have h1 : (⟨τ, hτ⟩ : I) < 1 := Subtype.coe_lt_coe.1 (by norm_num [h₀ hz₀])
        exact .inr ⟨by norm_num, (θ 0).2.1.trans_lt (Subtype.coe_lt_coe.2 (hθ h0)),
          (Subtype.coe_lt_coe.2 (hθ h1)).trans_le (θ 1).2.2⟩
      · exact .inl hz₀
  refine (key.map g₁).trans ?_
  have e : ∀ P Q : Path (g₁ ⟨h.erase.corner (.inl (c, true)), h.erase.corner_mem _⟩)
      (g₁ (h.erase.couponBase c)), (∀ t, P t = Q t) → P.Homotopic Q := fun P Q hPQ =>
    (Path.ext (funext hPQ) : P = Q) ▸ .refl _
  exact e _ _ fun t => (hg _).symm

/-- **The paths from the corners to the base point stay** when a coupon is erased, if the tracks of
the new graph are those which the old one gives. -/
theorem homotopic_cornerPath
    (hs : ∀ r, .mk (u₁.strandTrack r) = h.track hg' (fun r => .mk (u.strandTrack r)) r)
    (hc : ∀ c, .mk (u₁.couponTrack c) = h.couponTrack hg' (fun c => .mk (u.couponTrack c)) c)
    (v : h.erase.Corner) : (u₁.cornerPath v).Homotopic ((u.cornerPath (h.oldCorner v)).cast
      ((congrArg g₁ (Subtype.ext (h.corner_oldCorner v).symm)).trans (hg _).symm) rfl) := by
  rcases v with ⟨c, b⟩ | ⟨r, b⟩
  exacts [h.homotopic_cornerPath_coupon hg hg' u u₁ c (hc c) b,
    h.homotopic_cornerPath_strand hg hg' u u₁ r (hs r) b]

end Paths

end IsErasable

end FurtherTheorems.GraphHQFT.CutGraph
