/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SideCone
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SlotGerm
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponOrientation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Local
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Meet
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.GraphWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Orientation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Part

/-!
# The signs of a system outside a cut graph at the sheets

A system of tetrahedra in the exterior of a cut graph lies on the outer side of the boxes of the
graph, which keep the standard orientation of space.  So it leaves the sheet of a coupon towards the
inputs by the triangles that turn with the page, left of and above the slits, and the sheet towards
the outputs by the others.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.isRegularAt_half`: halves of arcs are regular off the boundary.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.outgoing_cellFace`: the signs.
-/

open Set Function Filter CategoryTheory TensorCat
open RibbonGraphB (spaceOrientation)
open FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- The halves of an arc are its boxes, with the levels stretched if it is cut. -/
theorem exists_half_eq_comp (a : Γ.Arc) (e : Bool) : ∃ α > 0, ∃ β : ℝ,
    (∀ p, Γ.half a e p = Γ.arc a e (p.1, α * p.2.1 + β, p.2.2)) ∧
      ∀ t ∈ Ioo (cond e (0 : ℝ) (1 / 2)) (cond e (1 / 2) 1), α * t + β ∈ Ioo (0 : ℝ) 1 := by
  by_cases ha : a ∈ Γ.cut
  · refine ⟨2, two_pos, cond e 0 (-1), fun p => ?_, fun t ht => ?_⟩
    · rw [Γ.half_of_mem ha]
      cases e <;> simp [sub_eq_add_neg]
    · cases e <;> simp only [cond_true, cond_false, mem_Ioo] at ht ⊢ <;> constructor <;> linarith
  · refine ⟨1, one_pos, 0, fun p => by rw [Γ.half_of_notMem ha]; simp, fun t ht => ?_⟩
    cases e <;> simp only [cond_true, cond_false, mem_Ioo] at ht ⊢ <;> constructor <;> linarith

/-- **A half of an arc is regular** between its levels, those on the boundary left out. -/
theorem isRegularAt_half (a : Γ.Arc) {e : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (ht : p.2.1 ∈ Ioo (cond e (0 : ℝ) (1 / 2)) (cond e (1 / 2) 1)) :
    IsRegularAt (Γ.half a e) p := by
  obtain ⟨α, hα, β, h, hαβ⟩ := Γ.exists_half_eq_comp a e
  obtain ⟨η, hη, -, hreg⟩ := exists_isRegularAt (Γ.isThick_arc a e)
  obtain ⟨h₀, h₁⟩ := hαβ _ ht
  let A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, α * p.2.1 + β, p.2.2)
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((α • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))))
  have hA : HasFDerivAt A L p := by
    refine (L.hasFDerivAt.add_const (0, β, 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun v => ?_)
    simp [A, L]
  rw [show Γ.half a e = Γ.arc a e ∘ A from funext h]
  refine (hreg (A p) ⟨⟨hp.1, trivial, hp.2.2⟩, ⟨by linarith, by linarith⟩, fun _ => h₀,
    fun _ => h₁⟩).comp (by fun_prop) ?_
  rw [hA.fderiv, ContinuousLinearMap.det, FieldTheoryResults.CutOrientation.det_eq_det3]
  simpa [L, RibbonGraphB.det3] using hα

/-- **The body near a half of an arc**, off the boundary of the manifold, the coupons and the front
and the back. -/
theorem eventually_half_mem_body_iff (a : Γ.Arc) {e : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e)
    (ht : p.2.1 ∈ Ioo (cond e (0 : ℝ) (1 / 2)) (cond e (1 / 2) 1)) (hz : p.2.2 ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ y in 𝓝 p, Γ.half a e y ∈ Γ.body ↔ y.1 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨α, hα, β, h, hαβ⟩ := Γ.exists_half_eq_comp a e
  obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc a e)
  have hc : ∀ c, Γ.arc a e (p.1, α * p.2.1 + β, p.2.2) ∉ Γ.coupon c '' box := by
    rintro c ⟨q, hq, hqp⟩
    have := Γ.eq_of_half_eq_coupon hp hq ((h p).trans hqp.symm)
    cases e <;> simp only [cond_true, cond_false, mem_Ioo] at this ht <;> linarith
  obtain ⟨N, hN, -, hpN, hbody⟩ := Γ.exists_body_eq_arc a e rfl D
    (y₀ := (p.1, α * p.2.1 + β, p.2.2)) ⟨hp.1.1, Ioo_subset_Icc_self (hαβ _ ht), hp.1.2.2⟩ hc
  have hA : Continuous fun y : ℝ × ℝ × ℝ => (y.1, α * y.2.1 + β, y.2.2) := by fun_prop
  filter_upwards [hA.continuousAt.eventually_mem (hN.mem_nhds hpN),
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ => α * y.2.1 + β)).mem_nhds
      (hαβ _ ht),
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ => y.2.2)).mem_nhds hz]
    with y hyN hyt hyz
  rw [h, hbody _ ⟨hyN, fun _ => hyt.1.le, fun _ => hyt.2.le⟩]
  exact ⟨fun h => h.1, fun h => ⟨h, trivial, Ioo_subset_Icc_self hyz⟩⟩

theorem half_mem_body (a : Γ.Arc) {e : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e) :
    Γ.half a e p ∈ Γ.body := by
  obtain ⟨t, ht, h, -⟩ := Γ.exists_half_eq a e hp
  exact h ▸ Or.inr (mem_iUnion₂.2 ⟨a, e, mem_image_of_mem _ ⟨hp.1.1, ht, hp.1.2.2⟩⟩)

end CutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The sign of a free face on a sheet of a coupon.** -/
theorem ColouredCutGraph.outgoing_cellFace (P : ColouredCutGraph S φ) {ι : Type}
    {f : ι → C(stdSimplex ℝ (Fin 3), P.space.W)} {η : ∀ q, Path (P.map q) x}
    (T : (P.region f η).System φ) (c : Fin P.graph.coupons) (b : Bool)
    (j : Fin (P.graph.size c)) (m : Fin 4) {a : Fin T.system.card × Fin 4}
    (ha : T.system.mate a = none)
    (he : ∀ q, T.place (FieldTheoryResults.Orbifold.faceMapping T.system a q) =
      P.graph.cellFace ⟨c, b, j, m⟩ q) :
    T.system.outgoing a = (decide ((m : ℕ) < 2) != b) := by
  obtain ⟨q₀, F, hq₀, hev, hd, hdet, h₁, h₂, h₃⟩ := exists_stdFace_germ (P.graph.size_pos c) j m
  let o : C(stdSimplex ℝ (Fin 3), ℂ) :=
    ⟨fun q => (stdFace (P.graph.size_pos c) (cellTriangle j m) q : ℂ) - (j : ℕ),
      (continuous_subtype_val.comp (stdFace _ _).continuous).sub continuous_const⟩
  have hF : ∀ᶠ q in 𝓝 q₀, o q = F ⟨q 1, q 2⟩ := hev.mono fun q hq => by
    simp only [o, ContinuousMap.coe_mk, hq, add_sub_cancel_left]
  set u₀ : ℂ := ⟨q₀ 1, q₀ 2⟩
  have hre : (F u₀).re ≠ 0 := fun e => by
    rw [e, abs_zero] at h₃
    exact h₃.not_ge (abs_nonneg _)
  obtain ⟨σ, hσ, hσre⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (F u₀).re := by
    rcases hre.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have ho : F u₀ ∈ besideAxis σ := ⟨h₁, h₂, h₃, hσre⟩
  have hnear : ∀ᶠ q in 𝓝 q₀, o q ∈ besideAxis σ :=
    o.continuous.continuousAt.eventually_mem
      (hF.self_of_nhds.symm ▸ (isOpen_besideAxis σ).mem_nhds ho)
  have hdet₀ : (fderiv ℝ F u₀).det ≠ 0 := fun e => by simp [e] at hdet
  have hH : ∀ u ∈ besideAxis σ, sideBox σ b u ∈ halfBox b := fun u hu =>
    tubeBox_eq_sideBox hσ b hu ▸ tubeBox_mem_halfBox b hu.1.le hu.2.1.le
  have ht : (sideBox σ b (F u₀)).2.1 ∈ Ioo (cond b (0 : ℝ) (1 / 2)) (cond b (1 / 2) 1) := by
    have h := (sideBox_mem_Ioo hσ b ho).1
    have hw : (0 : ℝ) < stripWidth := by norm_num [stripWidth]
    have hn : 0 < (‖F u₀‖ - 1 / 20) / stripWidth := div_pos (by linarith) hw
    cases b <;> simp only [sideBox, sheetSign, cond_true, cond_false, mem_Ioo] at h ⊢ <;>
      constructor <;> linarith
  have hreg := P.graph.isRegularAt_half (P.graph.sideArc c b j) (hH _ ho).1 ht
  rw [outgoing_eq_of_sideBox (O := P.space.orientation.toOrientation) (f := T.place)
    (body := P.graph.body) (e := P.graph.half (P.graph.sideArc c b j) b) (σ := σ) (b := b)
    (H := halfBox b) (F := F) T.isEmbedding.injective ?_ (fun U hU hUo hne => ?_) ha (fun q => ?_)
    hσ (fun u hu t ⟨ht₀, ht₁⟩ => ?_) (P.graph.continuousOn_half _ b)
    (fun p hp p' hp' e => ((P.graph.half_eq_half_iff hp hp').1 e).2.1)
    (fun p hp => P.graph.half_mem_body _ hp) hq₀ o (hnear.mono fun q hq => ?_) hF hd ho hdet₀
    hreg.1 (FurtherTheory.GraphHQFT.preservesAt_swap_iff.1 hreg.2)
    (P.graph.eventually_half_mem_body_iff _ (hH _ ho) ht (sideBox_mem_Ioo hσ b ho).2)]
  · show decide (0 < sheetSign b * (fderiv ℝ F u₀).det) = _
    by_cases hm : (m : ℕ) < 2
    · rw [if_pos hm, one_mul] at hdet
      cases b <;> simp [sheetSign, hm, hdet, hdet.le]
    · rw [if_neg hm, neg_one_mul, neg_pos] at hdet
      cases b <;> simp [sheetSign, hm, hdet, hdet.le]
  · exact disjoint_left.2 fun z hz => T.range_place.subset hz
  · obtain ⟨x', hx'⟩ := hne
    obtain ⟨z, rfl⟩ := T.range_place.superset
      (show x' ∈ P.graph.exterior from fun h => (hU hx').1 (interior_subset h))
    obtain ⟨t, y, hy, hyU⟩ := exists_inner_mem T.system T.place hUo hx'
    exact ⟨_, hyU, T.isLocalCycleAt _ (T.place_cell_notMem hy)⟩
  · exact (he q).symm ▸
      (P.graph.iUnion_range_sheet.subset (mem_iUnion₂.2 ⟨c, b, mem_range_self _⟩)).1
  · obtain ⟨⟨-, h₂, h₃⟩, h⟩ := hH u hu
    refine ⟨⟨?_, by simpa using h₂, by simpa using h₃⟩, by simpa using h⟩
    show 1 / 2 + σ / 2 + -(σ / 2) * t ∈ Icc (0 : ℝ) 1
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  · refine (he q).trans ?_
    rw [← tubeBox_eq_sideBox hσ b hq]
    exact P.graph.sheet_of_le c b hq.2.1.le

end FurtherTheorems.GraphHQFT

end
