/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Curves
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.GraphWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Sides

/-!
# The degrees of the sides of the sheets

In the exterior of a coloured graph with cut arcs the sides of the triangles on the sheets have the
degrees that the colouring gives: the inverse of the element at an end of a coupon from the bottom
to the slit there, one under a slit and the inverse of the degree of the strand over it.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.isSideDegree_leg`, `isSideDegree_cut`: from the bottom to
  the left and to the right end of a slit.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.isSideDegree_lowerSlit`, `isSideDegree_upperSlit`: the
  halves of a slit.
-/

open Set CategoryTheory TensorCat HQFT.StateSum FieldTheoryResults.SurgeryHQFT FieldTheoryResults.RimSystem
open FurtherProofs.HQFTComparison
open DefectTQFT DefectTQFT.SurgeryHQFT
open DefectTQFT.TetraSystem (edgeCurve)
open FieldTheoryResults.CutExterior (im_stdFace_leg)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint sideMiddlePoint_apply)
open FieldTheoryResults.Orbifold (faceMapping)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

section Tracks

variable (φ : FundamentalGroup.Concat X x ≃* G) {M : Type} [TopologicalSpace M] (g : C(M, X))

/-- A holonomy with another path to the base point on the way. -/
theorem holonomy_eq_mul {u v : M} (a b : Path (g u) x) (c : Path (g v) x) (q : Path u v) :
    holonomy φ g a c q = holonomy φ g a b (Path.refl u) * holonomy φ g b c q := by
  rw [← holonomy_trans]
  exact holonomy_congr φ g (.refl _) (.refl _) (Path.Homotopic.refl_trans q).symm

/-- A path to the base point may start along the path whose holonomy it closes up. -/
theorem holonomy_map_trans {u v : M} (q : Path u v) (t b : Path (g v) x) :
    holonomy φ g ((q.map g.continuous).trans t) b q = holonomy φ g t b (Path.refl v) := by
  refine congrArg φ (concatMk_congr (Path.Homotopic.Quotient.eq.1 ?_))
  rw [Path.trans_symm, show (Path.refl v).map g.continuous = Path.refl (g v) from rfl]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm (.mk (q.map _))),
    Path.Homotopic.Quotient.symm_trans]

/-- **The class of a loop** out along a track, along the image of a path and back along another
track, by the degree of the path. -/
theorem mk_eq_deg (η : ∀ q, Path (g q) x) {u v : M} (A : Path x (g u)) (B : Path x (g v))
    (p : Path (g u) (g v)) (q : Path u v) (h : ∀ t, p t = g (q t)) :
    φ (.mk ((A.trans p).trans B.symm)) = holonomy φ g A.symm (η u) (Path.refl u) *
      (pathsDegree φ g η).deg q * (holonomy φ g B.symm (η v) (Path.refl v))⁻¹ := by
  obtain rfl : p = q.map g.continuous := Path.ext (funext h)
  have e : holonomy φ g A.symm B.symm q =
      φ (.mk ((A.trans (q.map g.continuous)).trans B.symm)) := by
    rw [holonomy, Path.symm_symm]
  rw [← e, holonomy_eq_mul φ g _ (η u), eq_mul_inv_iff_mul_eq, mul_assoc]
  refine congrArg _ ?_
  rw [← holonomy_trans]
  exact holonomy_congr φ g (.refl _) (.refl _) (Path.Homotopic.trans_refl q)

/-- A path in the target along a curve is the image of a path. -/
theorem exists_path_of_liesAlong {W : Type} [TopologicalSpace W] {Ω : Set W} {g : C(↥Ωᶜ, X)}
    {c : ℝ → W} {a b : X} {p : Path a b} (hp : LiesAlong g c p) (hc : Continuous fun s : I => c s)
    {u v : ↥Ωᶜ} (hu : (u : W) = c 0) (hv : (v : W) = c 1) :
    ∃ q : Path u v, (∀ s : I, (q s : W) = c s) ∧ ∀ s, p s = g (q s) := by
  choose h hg using hp
  exact ⟨⟨⟨fun s => ⟨c s, h s⟩, hc.subtype_mk _⟩, Subtype.ext hu.symm, Subtype.ext hv.symm⟩,
    fun _ => rfl, hg⟩

end Tracks

namespace CutGraph.Colouring

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {g : C(↥Γ.supportᶜ, X)} (u : Γ.Colouring S φ g)
  {η : ∀ q, Path (g q) x}

/-- The class of the track of a strand and a path to the base point at its start. -/
def strandClass (η : ∀ q, Path (g q) x) (r : Γ.Strand) : G :=
  holonomy φ g (u.strandTrack r).symm (η _) (Path.refl (Γ.strandBase r))

/-- The class of the track of a coupon and a path to the base point at its middle. -/
def couponClass (η : ∀ q, Path (g q) x) (c : Fin Γ.coupons) : G :=
  holonomy φ g (u.couponTrack c).symm (η _) (Path.refl (Γ.couponBase c))

/-- **The curve from a corner to the base point of a track** has the class of the track. -/
theorem deg_cornerCurve {v : Γ.Corner}
    (h : (η ⟨Γ.corner v, Γ.corner_mem v⟩).Homotopic (u.cornerPath v)) :
    (pathsDegree φ g η).deg (Γ.cornerCurve v) =
      holonomy φ g (u.cornerTrack v) (η (Γ.cornerBase v)) (Path.refl _) :=
  (holonomy_congr φ g h (.refl _) (.refl _)).trans (holonomy_map_trans φ g _ _ _)

/-- **The degree of a strand** is that of the meridian, seen from the end of a slit. -/
theorem exists_degree_eq_mul (η : ∀ q, Path (g q) x) (r : Γ.Strand) :
    ∃ (m : ↥Γ.supportᶜ) (p : Path (Γ.strandBase r) m) (l : Path m m),
      (∀ s : I, (p s : W.W) = Γ.thick r (1 / 2, 1 - s / 2, 1)) ∧
      (∀ s : I, (l s : W.W) = Γ.thick r (meridianLoop s)) ∧
      u.degree r = u.strandClass η r * ((pathsDegree φ g η).deg p * (pathsDegree φ g η).deg l *
        ((pathsDegree φ g η).deg p)⁻¹) * (u.strandClass η r)⁻¹ := by
  obtain ⟨y, p₀, l₀, hp₀, hl₀, hd⟩ := u.degree_eq r
  have hA := Γ.continuousOn_arc r.1.1 r.1.2
  have hmid : ∀ s : ℝ, meridianLoop s = (1 / 2 - Real.sin (2 * Real.pi * s) / 2, 1 / 2,
    Real.cos (2 * Real.pi * s)) := fun _ => rfl
  have hlb : ∀ s : I, meridianLoop s ∈ box := fun s => by
    have := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * (s : ℝ)))
    have := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * (s : ℝ)))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [meridianLoop] <;> linarith
  have hb : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  let m : ↥Γ.supportᶜ := ⟨Γ.thick r (1 / 2, 1 / 2, 1), Γ.arc_notMem _ _ hb one_ne_zero⟩
  obtain ⟨p, hp, hp'⟩ := exists_path_of_liesAlong hp₀ (u := Γ.strandBase r) (v := m)
    (hA.comp_continuous (by fun_prop) fun s => ⟨by norm_num, ⟨by linarith [s.2.2],
      by linarith [s.2.1]⟩, by norm_num⟩) (by norm_num [strandBase]) (by norm_num [m])
  obtain ⟨l, hl, hl'⟩ := exists_path_of_liesAlong hl₀ (u := m) (v := m)
    (hA.comp_continuous (by unfold meridianLoop; fun_prop) hlb) (by norm_num [m, hmid])
    (by norm_num [m, hmid])
  have h : ∀ t, ((p₀.trans l₀).trans p₀.symm) t = g (((p.trans l).trans p.symm) t) := fun t => by
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      exacts [hp' _, hl' _]
    · exact hp' _
  have key := mk_eq_deg φ g η (u.strandTrack r) (u.strandTrack r) _ _ h
  rw [PathDegree.deg_trans, PathDegree.deg_trans, PathDegree.deg_symm] at key
  exact ⟨m, p, l, hp, hl, hd.symm.trans key⟩

/-- **The element at an end of a coupon** is the class of the tracks and of curves in the upper
halves of the boxes to the port and on to the base point of the strand. -/
theorem exists_elem_eq (η : ∀ q, Path (g q) x) (c : Fin Γ.coupons) (b : Bool)
    (j : Fin (Γ.size c)) :
    ∃ (i : ↥Γ.supportᶜ) (l : Path (Γ.couponBase c) i)
      (m : Path i (Γ.strandBase (Γ.strand (Γ.sideArc c b j) b))),
      (i : W.W) = Γ.arc (Γ.sideArc c b j) b (1 / 2, cond b 0 1, 1) ∧
      (∀ t, (l t : W.W) ∈ Γ.coupon c '' upperBox) ∧
      (∀ t, (m t : W.W) ∈ Γ.arc (Γ.sideArc c b j) b '' upperBox) ∧
      cond b (u.outElem c j) (u.inElem c j) = u.couponClass η c *
        ((pathsDegree φ g η).deg l * (pathsDegree φ g η).deg m) *
          (u.strandClass η (Γ.strand (Γ.sideArc c b j) b))⁻¹ := by
  have hport := Ioo_subset_Icc_self
    (HQFTExterior.portPlace_mem_Ioo j (s := (1 / 2 : ℝ)) (by norm_num))
  have hmix : ∀ s : I, (1 - s : ℝ) / 2 + s * portPlace (Γ.size c) j (1 / 2) ∈ Icc (0 : ℝ) 1 :=
    fun s => by
      obtain ⟨h₀, h₁⟩ := s.2
      constructor <;> nlinarith [hport.1, hport.2]
  have hi : Γ.arc (Γ.sideArc c b j) b (1 / 2, cond b 0 1, 1) =
      Γ.coupon c (portPlace (Γ.size c) j (1 / 2), cond b 1 0, 1) := by
    rw [← Γ.half_port]
    exact Γ.isJoined_half c b j _ (by norm_num) _ (by norm_num)
  have hn : ((1 / 2 : ℝ), (cond b 0 1 : ℝ), (1 : ℝ)) ∈ upperBox :=
    ⟨⟨by norm_num, by cases b <;> norm_num, by norm_num⟩, one_pos⟩
  cases b
  · obtain ⟨p₀, hp₀, he⟩ := u.inElem_eq c j
    have hb : ∀ s : I, ((1 - s : ℝ) / 2 + s * portPlace (Γ.size c) j (1 / 2), (1 - s : ℝ) / 2,
        (1 : ℝ)) ∈ upperBox := fun s => ⟨⟨hmix s, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩,
      by norm_num⟩, one_pos⟩
    have hv : (Γ.strandBase (Γ.strand (Γ.sideArc c false j) false) : W.W) =
        Γ.arc (Γ.sideArc c false j) false (1 / 2, 1, 1) := by
      rw [← Γ.thick_strand]
      rfl
    obtain ⟨l, hl, hl'⟩ := exists_path_of_liesAlong hp₀ (u := Γ.couponBase c)
      (v := Γ.strandBase (Γ.strand (Γ.sideArc c false j) false))
      ((Γ.continuousOn_coupon c).comp_continuous (by fun_prop) fun s => (hb s).1)
      (by norm_num [couponBase]) (hv.trans (hi.trans (by simp)))
    refine ⟨_, l, Path.refl _, hv, fun t => ⟨_, hb t, (hl t).symm⟩, fun t => ⟨_, hn, hv.symm⟩, ?_⟩
    rw [PathDegree.deg_refl, mul_one]
    exact he.symm.trans (mk_eq_deg φ g η _ _ _ l hl')
  · obtain ⟨y, p₀, q₀, hp₀, hq₀, he⟩ := u.outElem_eq c j
    have hb : ∀ s : I, ((1 - s : ℝ) / 2 + s * portPlace (Γ.size c) j (1 / 2), (1 + s : ℝ) / 2,
        (1 : ℝ)) ∈ upperBox := fun s => ⟨⟨hmix s, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩,
      by norm_num⟩, one_pos⟩
    have hb' : ∀ s : I, ((1 / 2 : ℝ), (s : ℝ), (1 : ℝ)) ∈ upperBox := fun s =>
      ⟨⟨by norm_num, s.2, by norm_num⟩, one_pos⟩
    obtain ⟨l, hl, hl'⟩ := exists_path_of_liesAlong hp₀ (u := Γ.couponBase c)
      (v := ⟨Γ.arc (Γ.sideArc c true j) true (1 / 2, 0, 1), Γ.arc_notMem _ _ hn.1 one_ne_zero⟩)
      ((Γ.continuousOn_coupon c).comp_continuous (by fun_prop) fun s => (hb s).1)
      (by norm_num [couponBase]) (hi.trans (by simp))
    obtain ⟨m, hm, hm'⟩ := exists_path_of_liesAlong hq₀
      (u := ⟨Γ.arc (Γ.sideArc c true j) true (1 / 2, 0, 1), Γ.arc_notMem _ _ hn.1 one_ne_zero⟩)
      (v := Γ.strandBase (Γ.strand (Γ.sideArc c true j) true))
      ((Γ.continuousOn_arc _ _).comp_continuous (by fun_prop) fun s => (hb' s).1)
      (by rw [Γ.thick_strand]; rfl) rfl
    refine ⟨_, l, m, rfl, fun t => ⟨_, hb t, (hl t).symm⟩, fun t => ⟨_, hb' t, ?_⟩, ?_⟩
    · rw [hm, Γ.thick_strand]
      rfl
    · have h : ∀ t, (p₀.trans q₀) t = g ((l.trans m) t) := fun t => by
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs
        exacts [hl' _, hm' _]
      rw [← PathDegree.deg_trans]
      exact he.symm.trans (mk_eq_deg φ g η _ _ _ (l.trans m) h)

end CutGraph.Colouring

/-! ### Sides off the graph -/

namespace Region

variable {P : Region X x} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The degree of a side off the graph, from the way along it in the order of the corners. -/
theorem IsProper.isSideDegree_inv (hP : P.IsProper) {i : P.Index} {m : Fin 3} {a b : ↥P.graphᶜ}
    (q : Path a b) (hq : ∀ s, (q s : P.around.W) =
      P.face i (edgeCurve (m.succAbove 0) (m.succAbove 1) s)) :
    P.IsSideDegree φ i m ((pathsDegree φ P.map P.path).deg q)⁻¹ := by
  rw [← PathDegree.deg_symm]
  refine hP.isSideDegree_deg q.symm fun s => (hq _).trans (congrArg _ (stdSimplex.ext ?_))
  funext l
  rw [edgeCurve_apply, edgeCurve_apply, unitInterval.coe_symm_eq]
  ring

/-- **The degree of a side is the product of those of the other two.** -/
theorem IsProper.isSideDegree_mul (hP : P.IsProper) {i : P.Index} {a b : G}
    (ha : P.IsSideDegree φ i 0 a) (hb : P.IsSideDegree φ i 2 b) :
    P.IsSideDegree φ i 1 (a * b) := fun S z hz => by
  obtain ⟨f, hf, hfi⟩ := S.exists_faceMapping_eq hP i
  have key : ∀ m, colourDeg S.degree S.system (faceMapping S.system f (sideMiddlePoint m)) =
      S.degree.deg (S.system.edge f.1 (f.2.succAbove (m.succAbove 1))
        (f.2.succAbove (m.succAbove 0))) := fun m => by
    rw [← edgeCentre_succAbove, colourDeg_edgeCentre _ _ S.isGlued (Fin.strictMono_succAbove f.2
      (Fin.strictMono_succAbove m (by decide)))]
  obtain rfl : z = faceMapping S.system f (sideMiddlePoint 1) :=
    S.isEmbedding.injective (hz.trans (hfi _).symm)
  rw [← ha S _ (hfi _), ← hb S _ (hfi _), key, key, key]
  exact PathDegree.deg_edge_trans _ _ _ _ _ _

end Region

namespace ColouredCutGraph

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} (P : ColouredCutGraph S φ)
  {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)} {η : ∀ q, Path (P.map q) x}
  (hP : (P.region f η).IsProper)
  (hη : ∀ v, (η ⟨P.graph.corner v, P.graph.corner_mem v⟩).Homotopic (P.colouring.cornerPath v))
  (c : Fin P.graph.coupons) (b : Bool) (j : Fin (P.graph.size c))

include hη

/-- The curve from an end of a slit has the class of the track of the strand. -/
theorem deg_slitCurve (r : P.graph.Strand) (d : Bool) :
    (pathsDegree φ P.map η).deg (P.graph.cornerCurve (.inr (r, d))) = P.colouring.strandClass η r :=
  P.colouring.deg_cornerCurve (hη _)

/-- The path at the bottom of a coupon is its track. -/
theorem couponClass_eq_one : P.colouring.couponClass η c = 1 :=
  (P.colouring.deg_cornerCurve (hη (.inl (c, false)))).symm.trans
    ((PathDegree.deg_eq_of_apply_eq _ _ (Path.refl (P.graph.couponBase c)) fun _ => rfl).trans
      (PathDegree.deg_refl _ _))

/-- The lower half of a slit from its left end to its right end. -/
theorem exists_lowerSlit : ∃ q : Path
      (⟨_, P.graph.corner_mem (.inr (P.graph.strand (P.graph.sideArc c b j) b, false))⟩ :
        ↥P.graph.supportᶜ)
      (⟨_, P.graph.corner_mem (.inr (P.graph.strand (P.graph.sideArc c b j) b, true))⟩ :
        ↥P.graph.supportᶜ),
    (∀ s, (q s : P.space.W) = P.graph.cellFace ⟨c, b, j, 2⟩ (edgeCurve 1 2 s)) ∧
      (pathsDegree φ P.map η).deg q = 1 := by
  have hm := P.graph.cellFace_slit_mem c b j false
  obtain ⟨q, hq⟩ := P.graph.exists_sidePath ⟨c, b, j, 2⟩ 1 2 (fun s => by
    obtain ⟨p, hp, e⟩ := hm s
    exact e ▸ P.graph.thick_notMem_of_mem_sidedBox _ hp)
    (u := ⟨_, P.graph.corner_mem (.inr (_, false))⟩)
    (v := ⟨_, P.graph.corner_mem (.inr (_, true))⟩) rfl rfl
  refine ⟨q, hq, ?_⟩
  have key := P.graph.deg_lowerSlit _ (pathsDegree φ P.map η) q rfl rfl fun t => hq t ▸ hm t
  rwa [P.deg_slitCurve hη, P.deg_slitCurve hη, mul_eq_right] at key

include hP

/-- **The side from the bottom to the left end of a slit** has the inverse of the element there. -/
theorem isSideDegree_leg : (P.region f η).IsSideDegree φ (.inl ⟨c, b, j, 2⟩) 2
    (cond b (P.colouring.outElem c j) (P.colouring.inElem c j))⁻¹ := by
  obtain ⟨i, l, m, hi, hl, hm, he⟩ := P.colouring.exists_elem_eq η c b j
  obtain ⟨q, hq⟩ := P.graph.exists_sidePath ⟨c, b, j, 2⟩ 0 1
    (fun s => P.graph.sheet_notMem c b (im_stdFace_leg (P.graph.size_pos c) j s))
    (u := P.graph.couponBase c) (v := ⟨_, P.graph.corner_mem (.inr (_, false))⟩) rfl rfl
  have key := P.graph.deg_leg (pathsDegree φ P.map η) c b j q rfl hq hi l hl m hm
  rw [he, P.couponClass_eq_one hη, ← key, P.deg_slitCurve hη, one_mul, mul_inv_cancel_right]
  exact hP.isSideDegree_inv (i := .inl ⟨c, b, j, 2⟩) (m := 2) q hq

/-- **The lower half of a slit** has degree one. -/
theorem isSideDegree_lowerSlit :
    (P.region f η).IsSideDegree φ (.inl ⟨c, b, j, 2⟩) 0 1 := by
  obtain ⟨q, hq, h⟩ := P.exists_lowerSlit hη c b j
  rw [← inv_one, ← h]
  exact hP.isSideDegree_inv (i := .inl ⟨c, b, j, 2⟩) (m := 0) q hq

/-- **The upper half of a slit** has the inverse of the degree of the strand. -/
theorem isSideDegree_upperSlit : (P.region f η).IsSideDegree φ (.inl ⟨c, b, j, 1⟩) 2
    (P.colouring.degree (P.graph.strand (P.graph.sideArc c b j) b))⁻¹ := by
  have hm := P.graph.cellFace_slit_mem c b j
  obtain ⟨q', hq', h⟩ := P.exists_lowerSlit hη c b j
  obtain ⟨q, hq⟩ := P.graph.exists_sidePath ⟨c, b, j, 1⟩ 0 1 (fun s => by
    obtain ⟨p, hp, e⟩ := hm true s
    exact e ▸ P.graph.thick_notMem_of_mem_sidedBox _ hp)
    (u := ⟨_, P.graph.corner_mem (.inr (_, false))⟩)
    (v := ⟨_, P.graph.corner_mem (.inr (_, true))⟩) rfl rfl
  obtain ⟨m, p, l, hp, hl, hd⟩ := P.colouring.exists_degree_eq_mul η
    (P.graph.strand (P.graph.sideArc c b j) b)
  have key := P.graph.deg_upperSlit _ (pathsDegree φ P.map η) q q' rfl rfl
    (fun t => hq t ▸ hm true t) (fun t => hq' t ▸ hm false t) p hp l hl
  rw [h, mul_one, P.deg_slitCurve hη, ← hd] at key
  rw [← key]
  exact hP.isSideDegree_inv (i := .inl ⟨c, b, j, 1⟩) (m := 2) q hq

/-- **The side from the bottom to the right end of a slit** has the inverse of the element there. -/
theorem isSideDegree_cut : (P.region f η).IsSideDegree φ (.inl ⟨c, b, j, 3⟩) 2
    (cond b (P.colouring.outElem c j) (P.colouring.inElem c j))⁻¹ := fun S z hz => by
  have key := hP.isSideDegree_mul (P.isSideDegree_lowerSlit hP hη c b j)
    (P.isSideDegree_leg hP hη c b j)
  rw [one_mul] at key
  have e : ring 3 (sideMiddlePoint 2) = ring 2 (sideMiddlePoint 1) :=
    ring_eq_ring_iff_weight.2 ⟨funext fun i => by
      fin_cases i <;> simp [ringWeight, sideMiddlePoint_apply], fun h => absurd h (by decide)⟩
  exact key S z (hz.trans (congrArg (P.graph.sheet c b) (stdFace_eq_stdFace_iff.2 e)))

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
