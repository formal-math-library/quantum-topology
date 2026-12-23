/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Insertion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.CopyPath
import Canon.Lemmas.Topology.SimplyConnectedCover

/-!
# Tracks in a stabilised `G`-graph

A small coupon is inserted in an arc of a `G`-graph.  Every track of a piece of an arc gives a track
of the arc, with the same degree, and the tracks of the two pieces that a track of the new coupon
determines give the same track of the arc.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.degree_arcTrack`: the degree of a piece is that of the arc.
* `FurtherTheory.GraphHQFT.GGraph.arcTrack_leg`, `arcTrack_new`: the tracks around a coupon.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB Topology
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

section Path

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

theorem map_trans_class (f : C(Y, Z)) {a b c : Y} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) : (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p with | _ p =>
  induction q with | _ q =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q f.continuous)

theorem map_symm_class (f : C(Y, Z)) {a b : Y} (p : Path.Homotopic.Quotient a b) :
    p.symm.map f = (p.map f).symm := by
  induction p with | _ p =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_symm p f.continuous)

/-- The two ways round a square are homotopic. -/
theorem mk_trans_eq_of_square (H : C(I × I, Y)) {a b c d : Y} (p : Path a b) (q : Path b d)
    (p' : Path c d) (q' : Path a c) (hp : ∀ s, p s = H (s, 0)) (hq : ∀ t, q t = H (1, t))
    (hp' : ∀ s, p' s = H (s, 1)) (hq' : ∀ t, q' t = H (0, t)) :
    (Path.Homotopic.Quotient.mk p).trans (.mk q) =
      (Path.Homotopic.Quotient.mk q').trans (.mk p') := by
  obtain rfl : H (0, 0) = a := (hp 0).symm.trans p.source
  obtain rfl : H (1, 0) = b := (hp 1).symm.trans p.target
  obtain rfl : H (0, 1) = c := (hp' 0).symm.trans p'.source
  obtain rfl : H (1, 1) = d := (hp' 1).symm.trans p'.target
  let e : ∀ t : I, Path ((0, t) : I × I) (1, t) := fun t =>
    ⟨⟨fun s => (s, t), by fun_prop⟩, rfl, rfl⟩
  let f : ∀ s : I, Path ((s, 0) : I × I) (s, 1) := fun s =>
    ⟨⟨fun t => (s, t), by fun_prop⟩, rfl, rfl⟩
  obtain rfl : p = (e 0).map H.continuous := Path.ext (funext hp)
  obtain rfl : p' = (e 1).map H.continuous := Path.ext (funext hp')
  obtain rfl : q = (f 1).map H.continuous := Path.ext (funext hq)
  obtain rfl : q' = (f 0).map H.continuous := Path.ext (funext hq')
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have h := (SimplyConnectedSpace.paths_homotopic ((e 0).trans (f 1)) ((f 0).trans (e 1))).map H
  rw [Path.map_trans, Path.map_trans] at h
  exact Path.Homotopic.Quotient.eq.2 h

theorem conj_of_trans_eq {a w w' v : Y} {γ : Path.Homotopic.Quotient a w} (h : w' = w)
    {m : Path.Homotopic.Quotient w w} {κ : Path.Homotopic.Quotient w' v}
    {m' : Path.Homotopic.Quotient v v} (hm : (m.cast h h).trans κ = κ.trans m') :
    ((((γ.cast rfl h).trans κ).trans m').trans ((γ.cast rfl h).trans κ).symm) =
      (γ.trans m).trans γ.symm := by
  subst h
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hm ⊢
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans_rev, ← Path.Homotopic.Quotient.trans_assoc κ, ← hm,
    Path.Homotopic.Quotient.trans_assoc m, ← Path.Homotopic.Quotient.trans_assoc κ,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_assoc]

theorem cast_trans_heq {y₀ y₁ y₁' z y₃ y₃' y₄ y₄' : Y}
    {α : Path.Homotopic.Quotient y₀ y₁} {L : Path.Homotopic.Quotient y₁ y₃}
    {κ : Path.Homotopic.Quotient y₃' y₄} {C : Path.Homotopic.Quotient y₁' y₄'}
    {β : Path.Homotopic.Quotient z y₃'} (h₁ : y₁' = y₁) (h₃ : y₃' = y₃) (h₄ : y₄ = y₄')
    (hz : z = y₁) (hβ : L.cast hz h₃ = β) (hC : β.trans κ ≍ C) :
    ((α.trans L).cast rfl h₃).trans κ ≍ (α.cast rfl h₁).trans C := by
  subst h₁ h₃ h₄ hz hβ
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hC ⊢
  rw [← eq_of_heq hC, Path.Homotopic.Quotient.trans_assoc]

theorem cast_trans_trans_heq {y₀ y₁ y₁' y₂ y₂' z y₃ y₃' y₄ y₄' : Y}
    {α : Path.Homotopic.Quotient y₀ y₁} {A : Path.Homotopic.Quotient y₁ y₂}
    {B : Path.Homotopic.Quotient y₂ y₃} {κ : Path.Homotopic.Quotient y₃' y₄}
    {A' : Path.Homotopic.Quotient y₁' y₂'} {C : Path.Homotopic.Quotient y₂' y₄'}
    {β : Path.Homotopic.Quotient z y₃'} (h₁ : y₁' = y₁) (h₂ : y₂ = y₂') (h₃ : y₃' = y₃)
    (h₄ : y₄ = y₄') (hz : z = y₂) (hA : A ≍ A') (hβ : B.cast hz h₃ = β) (hC : β.trans κ ≍ C) :
    ((α.trans (A.trans B)).cast rfl h₃).trans κ ≍ (α.cast rfl h₁).trans (A'.trans C) := by
  subst h₁ h₂ h₃ h₄ hz hβ
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hC ⊢
  rw [← eq_of_heq hA, ← eq_of_heq hC, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc]

theorem trans_cast_eq {a b c d : Y} (α : Path.Homotopic.Quotient a b)
    (δ : Path.Homotopic.Quotient b c) (hd : d = c) :
    (α.trans δ).cast rfl hd = α.trans (δ.cast rfl hd) := by
  subst hd
  simp

end Path

namespace RibbonGraph.Insertion

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')

/-- A path off the new graph in the parallel copy of an arc of the old one. -/
theorem mk_map_incl (e : Γ.Stratum) {a b : unitSquare} {w v : ↥Γ'.supportᶜ} (δ : Path w v)
    (hδ : ∀ s, ∃ c, (δ s : W.W) = Γ.copyPoint e c) (hw : J.incl w = Γ.copyPoint e a)
    (hv : J.incl v = Γ.copyPoint e b) :
    ((Path.Homotopic.Quotient.mk δ).map J.incl).cast hw.symm hv.symm = .mk (Γ.copyPath e a b) := by
  obtain ⟨δ', h, h'⟩ := exists_path_eq_copyPath (V := W) (W := W) (j := id) continuous_id
    Function.injective_id e δ hδ (congrArg Subtype.val hw) (congrArg Subtype.val hv)
  rw [← h]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => Subtype.ext ?_))
  exact h' s

/-- The place in the box of an arc of a point of a piece depends continuously on the point. -/
theorem exists_place (r : Fin Γ'.arcs) {f : I → ℝ × ℝ × ℝ} (hf : Continuous f)
    (hb : ∀ s, f s ∈ box) : ∃ g : I → ℝ × ℝ × ℝ, Continuous g ∧ (∀ s, g s ∈ box) ∧
      (∀ s, Γ'.arc r (f s) = Γ.arc (J.arc r) (g s)) ∧ (∀ s, (g s).2.2 = (f s).2.2) ∧
        ∀ s, ∃ w ∈ Ioc (0 : ℝ) 1, (g s).1 = 1 / 2 + w * ((f s).1 - 1 / 2) := by
  choose w hw θ hθ h using fun s => J.exists_arc r (hb s)
  have hb' : ∀ s, ((1 / 2 + w s * ((f s).1 - 1 / 2), θ s, (f s).2.2) : ℝ × ℝ × ℝ) ∈ box :=
    fun s => by
      have h₁ := (hb s).1
      have h₂ := hw s
      exact ⟨⟨by nlinarith [h₁.1, h₂.1, h₂.2], by nlinarith [h₁.2, h₂.1, h₂.2]⟩, hθ s, (hb s).2.2⟩
  refine ⟨_, ?_, hb', h, fun _ => rfl, fun s => ⟨w s, hw s, rfl⟩⟩
  have hc : CompactSpace box :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have he : IsClosedEmbedding fun p : box => Γ.arc (J.arc r) p :=
    Continuous.isClosedEmbedding
      (continuousOn_iff_continuous_domRestrict.1 (Γ.continuousOn_thick (.inl (J.arc r))))
      (injOn_iff_injective.1 (Γ.injOn_thick (.inl (J.arc r))))
  let u : I → box := fun s => ⟨_, hb' s⟩
  have hu : Continuous u := he.isInducing.continuous_iff.2 (by
    rw [show (fun p : box => Γ.arc (J.arc r) p) ∘ u = fun s => Γ'.arc r (f s) from
      funext fun s => (h s).symm]
    exact (Γ'.continuousOn_thick (.inl r)).comp_continuous hf hb)
  exact continuous_subtype_val.comp hu

/-- The meridian of a piece is one of the arc. -/
theorem mk_map_meridian (r : Fin Γ'.arcs) :
    (((Path.Homotopic.Quotient.mk (Γ'.meridian r)).map J.incl).cast (J.incl_copy r).symm
      (J.incl_copy r).symm).trans (.mk (Γ.copyPath (.inl (J.arc r)) (J.place r) centre)) =
        (Path.Homotopic.Quotient.mk (Γ.copyPath (.inl (J.arc r)) (J.place r) centre)).trans
          (.mk (Γ.meridian (J.arc r))) := by
  let f : I → ℝ × ℝ × ℝ := fun s =>
    (1 / 2 - Real.sin (2 * Real.pi * s) / 2, 1 / 2, Real.cos (2 * Real.pi * s))
  have hf : Continuous f := by fun_prop
  obtain ⟨g, hg, hgb, h, hgz, hgs⟩ := J.exists_place r hf fun s => meridian_mem_box s
  let F : I × I → ℝ × ℝ × ℝ := fun a => AffineMap.lineMap (g a.1) (f a.1) (a.2 : ℝ)
  have hF : Continuous F := by fun_prop
  have hb : ∀ a, F a ∈ box := fun a => ((convex_Icc (0 : ℝ) 1).prod
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))).lineMap_mem (hgb a.1)
      (meridian_mem_box a.1) a.2.2
  have hH : ∀ a, Γ.arc (J.arc r) (F a) ∈ Γ.supportᶜ := by
    rintro ⟨s, τ⟩
    by_cases hτ : (τ : ℝ) = 0
    · have h' := (J.incl (Γ'.meridian r s)).2
      simp only [F, hτ, AffineMap.lineMap_apply_zero]
      exact (h s) ▸ h'
    have h₀ : 0 < (τ : ℝ) := lt_of_le_of_ne τ.2.1 (Ne.symm hτ)
    refine Γ.arc_notMem _ (hb (s, τ)) ?_ fun h' => ?_
    · have h₁ := (hgb s).2.1
      have h₂ := τ.2.2
      simp only [F, f, AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul, vadd_eq_add,
        Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub, Prod.fst_sub]
      constructor <;> nlinarith [h₁.1, h₁.2]
    · obtain ⟨w, hw, hs⟩ := hgs s
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
      simp only [F, AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul, vadd_eq_add, Prod.snd_add,
        Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, hs, hgz, f]
        at h₁ h₂
      have h₂ : Real.cos (2 * Real.pi * s) = 0 := by simpa using h₂
      have h₁ : Real.sin (2 * Real.pi * s) * (w * (1 - τ) + τ) = 0 := by linarith
      have h₃ : 0 < w * (1 - τ) + (τ : ℝ) := by
        have := mul_nonneg hw.1.le (sub_nonneg.2 τ.2.2)
        linarith
      have h₁ := (mul_eq_zero.1 h₁).resolve_right h₃.ne'
      simpa [h₁, h₂] using Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  let H : C(I × I, ↥Γ.supportᶜ) := ⟨fun a => ⟨_, hH a⟩,
    ((Γ.continuousOn_thick (.inl (J.arc r))).comp_continuous hF hb).subtype_mk _⟩
  have hc : ∀ s : I, Real.sin (2 * Real.pi * s) = 0 → Real.cos (2 * Real.pi * s) = 1 →
      ∀ τ, Γ.copyPath (.inl (J.arc r)) (J.place r) centre τ = H (s, τ) := fun s h₁ h₂ τ => by
    have hfs : f s = (1 / 2, 1 / 2, 1) := by simp [f, h₁, h₂]
    have hgs : g s = (1 / 2, (J.place r).1.2, 1) := by
      refine Γ.injOn_thick (.inl (J.arc r)) (hgb s)
        (⟨by norm_num, (J.place r).2.2, by norm_num⟩ : _ ∈ box) ?_
      exact (h s).symm.trans ((congrArg (Γ'.arc r) hfs).trans
        (congrArg Subtype.val (J.incl_copy r)))
    refine Subtype.ext (congrArg (Γ.arc (J.arc r)) ?_)
    simp [F, hfs, hgs, AffineMap.lineMap_apply, centre, place]
  exact mk_trans_eq_of_square H (((Γ'.meridian r).map J.incl.continuous).cast (J.incl_copy r).symm
    (J.incl_copy r).symm) _ _ _ (fun s => Subtype.ext ((h s).trans
      (congrArg (Γ.arc (J.arc r)) (AffineMap.lineMap_apply_zero _ _).symm)))
    (hc 1 (by simp) (by simp)) (fun s => Subtype.ext (by simp [H, F, f, meridian]))
    (hc 0 (by simp) (by simp))

end RibbonGraph.Insertion

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

namespace GGraph

variable {P : GGraph X x} {Γ' : RibbonGraph P.space} (J : P.graph.Insertion Γ')
  (h : Disjoint P.points Γ'.support)

/-- A detour off the new graph has the same element in both graphs. -/
theorem elem_stabilise {p q : (P.stabilise J h).Point} (β : (P.stabilise J h).Detour p q) :
    elem φ (p := oldPoint J h p) (q := oldPoint J h q) (β.map J.incl) = elem φ β := by
  obtain ⟨g, hg⟩ : ∃ g, HQFT.BasedMap.HomotopyClass.mk g = P.mapClass := Quotient.exists_rep _
  have h' : (P.stabilise J h).mapClass = .mk (g.comap J.incl fun _ hp => hp) :=
    congrArg (HQFT.BasedMap.HomotopyClass.comap J.incl fun _ hp => hp) hg.symm
  unfold elem
  rw [h', ← hg]
  obtain ⟨β, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
  rfl

/-- The degree of a piece of an arc is that of the arc. -/
theorem degree_arcTrack {p : (P.stabilise J h).Point} {r : Fin Γ'.arcs}
    (γ : (P.stabilise J h).Track p (.inl r)) : degree φ (arcTrack J h γ) = degree φ γ := by
  refine Eq.trans ?_ (elem_stabilise φ J h (p := p) (q := p) _)
  refine congrArg (elem φ (p := oldPoint J h p) (q := oldPoint J h p)) ?_
  exact (conj_of_trans_eq _ (J.mk_map_meridian r)).trans
    ((map_trans_class J.incl _ _).trans (congrArg₂ _ (map_trans_class J.incl _ _)
      (map_symm_class J.incl _))).symm

theorem trans_arcTrack {p q : (P.stabilise J h).Point} {r : Fin Γ'.arcs}
    (β : (P.stabilise J h).Detour p q) (γ : (P.stabilise J h).Track q (.inl r)) :
    Path.Homotopic.Quotient.trans (β.map J.incl) (arcTrack J h γ) =
      arcTrack (p := p) J h (β.trans γ) :=
  (Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans
    (congrArg (Path.Homotopic.Quotient.trans · _) ((trans_cast_eq _ _ _).symm.trans
      (congrArg (Path.Homotopic.Quotient.cast · rfl _) (map_trans_class J.incl β γ).symm)))

theorem trans_couponTrack {p q : (P.stabilise J h).Point} {c : Fin P.graph.coupons}
    (β : (P.stabilise J h).Detour p q) (γ : (P.stabilise J h).Track q (.inr (J.coupon (some c)))) :
    Path.Homotopic.Quotient.trans (β.map J.incl) (couponTrack J h γ) =
      couponTrack (p := p) J h (β.trans γ) :=
  (trans_cast_eq _ _ _).symm.trans
    (congrArg (Path.Homotopic.Quotient.cast · rfl _) (map_trans_class J.incl β γ).symm)

omit h in
theorem length_legs (c : Fin P.graph.coupons) (top : Bool) :
    (Γ'.legs (J.coupon (some c)) top).length = (P.graph.legs c top).length := by
  rw [J.legs_eq, List.length_map]

omit h in
theorem get_legs (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (Γ'.legs (J.coupon (some c)) top).length) :
    (P.graph.legs c top).get (i.cast (length_legs J c top)) =
      Prod.map J.arc id ((Γ'.legs (J.coupon (some c)) top).get i) := by
  simp [J.legs_eq]

omit h in
theorem exists_copyPoint (r : Fin Γ'.arcs) (a : unitSquare) : ∃ b,
    (Γ'.copyPoint (.inl r) a : P.space.W) = P.graph.copyPoint (.inl (J.arc r)) b := by
  obtain ⟨w, hw, t, ht, h⟩ := J.exists_arc r (p := (a.1.1, a.1.2, 1)) ⟨a.2.1, a.2.2, by norm_num⟩
  have h₁ := a.2.1
  exact ⟨⟨(_, t), ⟨by nlinarith [h₁.1, hw.1, hw.2], by nlinarith [h₁.2, hw.1, hw.2]⟩, ht⟩, h⟩

/-- A track of an old coupon gives the same tracks of arcs in both graphs. -/
theorem arcTrack_leg {p : (P.stabilise J h).Point} {c : Fin P.graph.coupons}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon (some c)))) (top : Bool)
    (i : Fin (Γ'.legs (J.coupon (some c)) top).length) :
    arcTrack J h (leg γ top i) ≍ leg (couponTrack J h γ) top (i.cast (length_legs J c top)) := by
  have hi := get_legs J c top i
  have hp : RibbonGraph.legPlace i top = RibbonGraph.legPlace (i.cast (length_legs J c top)) top :=
    Subtype.ext (by simp only [RibbonGraph.legPlace, length_legs, Fin.val_cast])
  let r := (Γ'.legs (J.coupon (some c)) top).get i
  let A := Γ'.copyPath (.inr (J.coupon (some c))) RibbonGraph.centre (RibbonGraph.legPlace i top)
  let B := (Γ'.copyPath (.inl r.1) (RibbonGraph.endPlace r.2) RibbonGraph.centre).cast
    (Γ'.copyPoint_endPlace (J.coupon (some c)) top i) rfl
  have hA : ∀ a, J.incl (Γ'.copyPoint (.inr (J.coupon (some c))) a) =
      P.graph.copyPoint (.inr c) a := fun a =>
    Subtype.ext (J.coupon_eq c ⟨a.2.1, a.2.2, by norm_num⟩)
  have he := P.graph.copyPoint_endPlace c top (i.cast (length_legs J c top))
  have hw : J.incl (Γ'.copyPoint (.inr (J.coupon (some c))) (RibbonGraph.legPlace i top)) =
      P.graph.copyPoint (.inl (J.arc r.1)) (RibbonGraph.endPlace r.2) := by
    rw [hA, hp, he, hi]
    rfl
  have hm : Path.Homotopic.Quotient.map (leg γ top i) J.incl =
      (Path.Homotopic.Quotient.map γ J.incl).trans
        (((Path.Homotopic.Quotient.mk A).map J.incl).trans
          ((Path.Homotopic.Quotient.mk B).map J.incl)) :=
    (map_trans_class J.incl γ _).trans (congrArg (Path.Homotopic.Quotient.trans _)
      (map_trans_class J.incl (.mk A) (.mk B)))
  have hα : (Path.Homotopic.Quotient.mk A).map J.incl ≍ Path.Homotopic.Quotient.mk
      (P.graph.copyPath (.inr c) RibbonGraph.centre
        (RibbonGraph.legPlace (i.cast (length_legs J c top)) top)) :=
    Path.Homotopic.hpath_hext fun s => (hA _).trans (by rw [← hp]; rfl)
  have hC : Path.Homotopic.Quotient.mk (P.graph.copyPath (.inl (J.arc r.1))
      (RibbonGraph.endPlace r.2) RibbonGraph.centre) ≍ Path.Homotopic.Quotient.mk
        ((P.graph.copyPath (.inl ((P.graph.legs c top).get (i.cast (length_legs J c top))).1)
          (RibbonGraph.endPlace ((P.graph.legs c top).get (i.cast (length_legs J c top))).2)
            RibbonGraph.centre).cast he rfl) :=
    Path.Homotopic.hpath_hext fun s => congrArg (fun a : Fin P.graph.arcs × Bool =>
      P.graph.copyPath (.inl a.1) (RibbonGraph.endPlace a.2) RibbonGraph.centre s) hi.symm
  exact (heq_of_eq (congrArg (fun q => (Path.Homotopic.Quotient.cast q rfl
    (J.incl_copy r.1).symm).trans (.mk (P.graph.copyPath _ _ RibbonGraph.centre))) hm)).trans
      (cast_trans_trans_heq (J.incl_coupon c).symm (by rw [hA, hp]) (J.incl_copy r.1).symm
        (congrArg (fun a : Fin P.graph.arcs × Bool => P.graph.copy (.inl a.1)) hi.symm) hw.symm hα
        (J.mk_map_incl _ B (fun s => exists_copyPoint J _ _) hw (J.incl_copy _))
        ((heq_of_eq (P.graph.copyPath_trans _ _ _ _)).trans hC))

omit h in
theorem length_new (top : Bool) : (Γ'.legs (J.coupon none) top).length = 1 := by
  cases top
  exacts [by rw [J.legs_false]; rfl, by rw [J.legs_true]; rfl]

omit h in
theorem get_new (top : Bool) (i : Fin (Γ'.legs (J.coupon none) top).length) :
    J.arc ((Γ'.legs (J.coupon none) top).get i).1 = J.arc J.below.1 ∧
      (((Γ'.legs (J.coupon none) top).get i).2 != top) = J.below.2 := by
  have hm := List.get_mem (Γ'.legs (J.coupon none) top) i
  cases top
  · rw [List.mem_singleton.1 ((congrArg (_ ∈ ·) J.legs_false).mp hm)]
    exact ⟨rfl, by simp⟩
  · rw [List.mem_singleton.1 ((congrArg (_ ∈ ·) J.legs_true).mp hm)]
    exact ⟨J.arc_above, by simp⟩

/-- The tracks of the pieces given by a track of the new coupon give one track of the arc. -/
theorem arcTrack_new {p : (P.stabilise J h).Point}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon none))) (top : Bool)
    (i : Fin (Γ'.legs (J.coupon none) top).length) :
    arcTrack J h (leg γ top i) ≍ newTrack J h γ := by
  have hn := length_new J top
  have hr := (get_new J top i).1
  let r := (Γ'.legs (J.coupon none) top).get i
  let L := Γ'.legPath (J.coupon none) top i
  have hp : RibbonGraph.legPlace i top = RibbonGraph.endPlace top := Subtype.ext (by
    have h₀ : (i : ℕ) = 0 := by have := i.2; omega
    simp [RibbonGraph.legPlace, RibbonGraph.endPlace, FieldTheoryResults.SurgeryHQFT.portPlace, hn, h₀]
    norm_num)
  have h₁ : ∀ s, ∃ b, (Γ'.copyPath (.inr (J.coupon none)) RibbonGraph.centre
      (RibbonGraph.legPlace i top) s : P.space.W) =
        P.graph.copyPoint (.inl (J.arc r.1)) b := fun s => by
    have hs := (convex_Icc (0 : ℝ) 1).lineMap_mem (x := 1 / 2) (by norm_num)
      (RibbonGraph.level_mem top) s.2
    obtain ⟨t, ht, h⟩ := J.inserted _ hs 1 (by norm_num)
    refine ⟨⟨(1 / 2, t), by norm_num, ht⟩, Eq.trans ?_ (h.trans (by rw [← hr]; rfl))⟩
    exact congrArg (Γ'.coupon (J.coupon none)) (by
      simp [hp, RibbonGraph.endPlace, RibbonGraph.centre, AffineMap.lineMap_apply])
  have hL : ∀ s, ∃ b, (L s : P.space.W) = P.graph.copyPoint (.inl (J.arc r.1)) b := fun s => by
    simp only [L, RibbonGraph.legPath, Path.trans_apply]
    split_ifs
    exacts [h₁ _, exists_copyPoint J _ _]
  have hw : J.incl (Γ'.copy (.inr (J.coupon none))) =
      P.graph.copyPoint (.inl (J.arc r.1)) J.newPlace := by
    rw [J.incl_new, hr]
  have hC : Path.Homotopic.Quotient.mk (P.graph.copyPath (.inl (J.arc r.1)) J.newPlace
      RibbonGraph.centre) ≍ Path.Homotopic.Quotient.mk (P.graph.copyPath
        (.inl (J.arc J.below.1)) J.newPlace RibbonGraph.centre) := by
    rw [hr]
  have hm : Path.Homotopic.Quotient.map (leg γ top i) J.incl =
      (Path.Homotopic.Quotient.map γ J.incl).trans ((Path.Homotopic.Quotient.mk L).map J.incl) :=
    map_trans_class J.incl γ _
  exact (heq_of_eq (congrArg (fun q => (Path.Homotopic.Quotient.cast q rfl
    (J.incl_copy r.1).symm).trans (.mk (P.graph.copyPath _ _ RibbonGraph.centre))) hm)).trans
      (cast_trans_heq J.incl_new.symm (J.incl_copy r.1).symm
        (congrArg (fun r => P.graph.copy (.inl r)) hr) hw.symm
        (J.mk_map_incl _ L hL hw (J.incl_copy _))
        ((heq_of_eq (P.graph.copyPath_trans _ _ _ _)).trans hC))

end GGraph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Tensor

variable [MonoidalCategory C]

theorem tensorObj_congr {m n : ℕ} (h : m = n) {X : Fin m → C} {Y : Fin n → C}
    (hXY : ∀ i, X i = Y (i.cast h)) : tensorObj X = tensorObj Y := by
  subst h
  exact congrArg tensorObj (funext hXY)

theorem tensorIso_congr (F : C ⥤ C) [F.Monoidal] {m n : ℕ} (h : m = n) {X Y : Fin m → C}
    {X' Y' : Fin n → C} {f : ∀ i, X i ≅ F.obj (Y i)} {f' : ∀ i, X' i ≅ F.obj (Y' i)}
    (hX : ∀ i, X i = X' (i.cast h)) (hY : ∀ i, Y i = Y' (i.cast h))
    (hf : ∀ i, f i ≍ f' (i.cast h)) :
    (tensorIso F rfl f).hom ≫ F.map (eqToHom (tensorObj_congr h hY)) =
      eqToHom (tensorObj_congr h hX) ≫ (tensorIso F rfl f').hom := by
  subst h
  obtain rfl : X = X' := funext hX
  obtain rfl : Y = Y' := funext hY
  obtain rfl : f = f' := funext fun i => eq_of_heq (hf i)
  simp

end Tensor

theorem comp_eq_comp_of_eqToHom {F : C ⥤ C} {A₀ A₁ A₀' A₁' B₀ B₁ B₀' B₁' : C} {f : A₀ ⟶ A₁}
    {f' : A₀' ⟶ A₁'} {a₀ : A₀' ⟶ F.obj A₀} {a₁ : A₁' ⟶ F.obj A₁} {b₀ : B₀' ⟶ F.obj B₀}
    {b₁ : B₁' ⟶ F.obj B₁} (e₀ : B₀ = A₀) (e₁ : B₁ = A₁) (e₀' : B₀' = A₀') (e₁' : B₁' = A₁')
    (h₀ : b₀ ≫ F.map (eqToHom e₀) = eqToHom e₀' ≫ a₀)
    (h₁ : b₁ ≫ F.map (eqToHom e₁) = eqToHom e₁' ≫ a₁) (h : f' ≫ a₁ = a₀ ≫ F.map f) :
    (eqToHom e₀' ≫ f' ≫ eqToHom e₁'.symm) ≫ b₁ =
      b₀ ≫ F.map (eqToHom e₀ ≫ f ≫ eqToHom e₁.symm) := by
  subst e₀ e₁ e₀' e₁'
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    at h₀ h₁ ⊢
  rw [h₀, h₁, h]

namespace Precolouring

variable [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ}
  {P : GGraph X x} (u : Precolouring S φ P)

theorem iso_trans' {p q q' : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q)
    (δ : P.Detour q q') (ε : P.Detour p q') (hε : ε = β.trans δ) (γ : P.Track q' (.inl r))
    (γ' : P.Track q (.inl r)) (γ'' : P.Track p (.inl r)) (a b : G) (hβ hδ hεγ ha hb hab) :
    u.iso ε γ γ'' hεγ (a * b) hab =
      u.iso β γ' γ'' hβ a ha ≪≫ (S.action.F a).mapIso (u.iso δ γ γ' hδ b hb) ≪≫
        (S.action.γ a b).app (u.colour γ) := by
  subst hε
  exact u.iso_trans ..

variable [RightRigidCategory C]

theorem signed_colour_congr {p : P.Point} {r r' : Fin P.graph.arcs} (hr : r = r')
    {γ : P.Track p (.inl r)} {ρ : P.Track p (.inl r')} (h : γ ≍ ρ) {e e' : Bool} (he : e = e') :
    signed e (u.colour γ) = signed e' (u.colour ρ) := by
  subst hr he
  rw [eq_of_heq h]

theorem signedIso_congr {p q : P.Point} (β : P.Detour p q) (a : G) (ha : GGraph.elem φ β = a)
    {r r' : Fin P.graph.arcs} (hr : r = r') {γ : P.Track q (.inl r)} {γ' : P.Track p (.inl r)}
    {ρ : P.Track q (.inl r')} {ρ' : P.Track p (.inl r')} (h : γ ≍ ρ) (h' : γ' ≍ ρ')
    {e e' : Bool} (he : e = e') (hγ hρ) :
    signedIso (S.action.F a) (u.iso β γ γ' hγ a ha) (rfl : e = e) ≍
      signedIso (S.action.F a) (u.iso β ρ ρ' hρ a ha) (rfl : e' = e') := by
  subst hr he
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq h'
  rfl

end Precolouring

end FurtherTheory.GraphHQFT
