/-
Isotopies of simple arcs, from ambient isotopies of their points.
-/
import Canon.Bridge.Proofs.MarkedSkein.LoopIsotopy
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Arc
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArc

/-!
# Isotopies of simple arcs

An isotopy of simple arcs moves one arc to another one through continuous arcs which keep their ends
and do not meet themselves.  When the points of two simple arcs are ambient isotopic, an isotopy
leads from one of them to the other one or to the other one run backwards.

If, moreover, the two arcs agree near their ends and the paths of a point near the first end and of
a point near the second end are null-homotopic, then the two arcs have the same class in the skein
algebra.

## Main definitions and results

* `Published2.Links.ArcIsotopy.ArcHomotopy`: isotopies of simple arcs.
* `Published2.Links.ArcIsotopy.exists_arcHomotopy`: they come from ambient isotopies.
* `Published2.Links.ArcIsotopy.ArcHomotopy.mk_eq`: the classes of the two arcs.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Published2.Links.ArcIsotopy

open Canon Canon.MarkedSurface
open _root_.MarkedSurface (AmbientIsotopic)

variable {S : Canon.MarkedSurface}

/-- An **isotopy of simple arcs**: it moves the arc `A` to the arc `B` through continuous arcs with
the same ends which do not meet themselves. -/
structure ArcHomotopy (A B : SimpleArc S) where
  /-- The point with parameter `t` at the time `u`. -/
  toFun : ℝ → ℝ → S.carrier
  continuous : Continuous fun p : ℝ × ℝ => toFun p.1 p.2
  mem_freePoints : ∀ u, ∀ t ∈ Ioo (0 : ℝ) 1, toFun u t ∈ S.freePoints
  injOn : ∀ u, InjOn (toFun u) (Ioo 0 1)
  start : ∀ u, toFun u 0 = A.curve 0
  finish : ∀ u, toFun u 1 = A.curve 1
  zero : EqOn (toFun 0) A.curve (Icc 0 1)
  one : EqOn (toFun 1) B.curve (Icc 0 1)

namespace ArcHomotopy

variable {A B : SimpleArc S} (K : ArcHomotopy A B)

include K in
/-- Isotopic simple arcs have the same ends. -/
theorem ends : B.curve 0 = A.curve 0 ∧ B.curve 1 = A.curve 1 :=
  ⟨(K.one (left_mem_Icc.2 zero_le_one)).symm.trans (K.start 1),
    (K.one (right_mem_Icc.2 zero_le_one)).symm.trans (K.finish 1)⟩

/-- An isotopy of simple arcs run backwards. -/
def reverse : ArcHomotopy A.reverse B.reverse where
  toFun u t := K.toFun u (1 - t)
  continuous := K.continuous.comp (f := fun p : ℝ × ℝ => (p.1, 1 - p.2)) (by fun_prop)
  mem_freePoints u t ht := K.mem_freePoints u _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  injOn u s hs t ht e := by
    have := K.injOn u ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ e
    linarith
  start u := by simp [K.finish]
  finish u := by simp [K.start]
  zero t ht := K.zero ⟨by linarith [ht.2], by linarith [ht.1]⟩
  one t ht := K.one ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The second arc carried along by a motion. -/
def move {Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier} (hΞ : IsMotion Ξ) :
    ArcHomotopy A (B.move hΞ) where
  toFun u t := Ξ u (K.toFun u t)
  continuous := hΞ.contMDiff.continuous.comp (continuous_fst.prodMk K.continuous)
  mem_freePoints u t ht := by
    obtain ⟨h1, h2⟩ := K.mem_freePoints u t ht
    refine ⟨isInteriorPoint_homeomorph (Ξ u).toHomeomorph h1, fun h => h2 ?_⟩
    have e : Ξ u (K.toFun u t) = K.toFun u t := (Ξ u).injective (hΞ.fix u _ h)
    rwa [e] at h
  injOn u := (Ξ u).injective.comp_injOn (K.injOn u)
  start u := by rw [K.start, hΞ.fix u _ A.curve_zero_mem]
  finish u := by rw [K.finish, hΞ.fix u _ A.curve_one_mem]
  zero t ht := (hΞ.zero _).trans (K.zero ht)
  one t ht := congrArg (Ξ 1) (K.one ht)

/-- **Isotopic simple arcs have the same class** when they agree near their ends and the paths of a
point near either end are null-homotopic. -/
theorem mk_eq {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2)
    (hAB : EqOn B.curve A.curve (Icc 0 d ∪ Icc (1 - d) 1))
    (h₀ : IsNullSegment S.freePoints (fun u => K.toFun u d) 0 1)
    (h₁ : IsNullSegment S.freePoints (fun u => K.toFun u (1 - d)) 0 1) :
    ClassicalSkeinAlgebra.mk A.diagram = ClassicalSkeinAlgebra.mk B.diagram := by
  have hin : uIcc d (1 - d) ⊆ Ioo 0 1 := by
    rw [uIcc_of_le (by linarith)]
    exact fun t ht => ⟨hd.trans_le ht.1, by linarith [ht.2]⟩
  have hI : uIcc d (1 - d) = Icc d (1 - d) := uIcc_of_le (by linarith)
  let x₀ : S.freePoints := ⟨A.curve d, A.mem_freePoints (hin left_mem_uIcc)⟩
  have hrA : RunsIn x₀ A.curve (uIcc d (1 - d)) :=
    RunsIn.of_joined (A.continuousOn.mono (hin.trans Ioo_subset_Icc_self)) isPreconnected_uIcc
      (fun t ht => A.mem_freePoints (hin ht)) left_mem_uIcc (Joined.refl _)
  have hr0 : RunsIn x₀ (K.toFun 0) (uIcc d (1 - d)) :=
    ⟨hrA.1.congr fun t ht => K.zero (Ioo_subset_Icc_self (hin ht)), fun t ht => by
      rw [K.zero (Ioo_subset_Icc_self (hin ht))]
      exact hrA.2 t ht⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => K.toFun p.1 p.2) (Icc 0 1 ×ˢ uIcc d (1 - d)) :=
    K.continuous.continuousOn
  have hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ uIcc d (1 - d), K.toFun u t ∈ S.freePoints :=
    fun u _ t ht => K.mem_freePoints u t (hin ht)
  have hr1 : RunsIn x₀ (K.toFun 1) (uIcc d (1 - d)) :=
    RunsIn.of_family hcont hU hr0 (right_mem_Icc.2 zero_le_one)
  have hrB : RunsIn x₀ B.curve (uIcc d (1 - d)) :=
    ⟨hr1.1.congr fun t ht => (K.one (Ioo_subset_Icc_self (hin ht))).symm, fun t ht => by
      rw [← K.one (Ioo_subset_Icc_self (hin ht))]
      exact hr1.2 t ht⟩
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hv : segmentValue x₀ A.curve d (1 - d) = segmentValue x₀ B.curve d (1 - d) := by
    have e := segmentValue_homotopy hcont hU hr0
    rw [h₀.segmentValue_eq_one (h01 ▸ RunsIn.track hcont hU hr0 left_mem_uIcc),
      h₁.segmentValue_eq_one (h01 ▸ RunsIn.track hcont hU hr0 right_mem_uIcc), mul_one,
      one_mul] at e
    rw [segmentValue_congr hr0 fun t ht => K.zero (Ioo_subset_Icc_self (hin ht)), e,
      segmentValue_congr hr1 fun t ht => K.one (Ioo_subset_Icc_self (hin ht))]
  have hdef : A.diagram.Deforms B.diagram := CurveDiagram.Deforms.of_segmentValue (Equiv.refl _)
    (fun _ => rfl) (fun _ h => by simp [SimpleArc.diagram] at h)
    fun _ _ => ⟨d, hd, hd', hAB, x₀, hI ▸ hrA, hI ▸ hrB, hv⟩
  have hsigned : ∀ C : SimpleArc S, C.diagram.signedClass = ClassicalSkeinAlgebra.mk C.diagram :=
    fun C => C.diagram.signedClass_eq_mk (subset_empty_iff.1 (C.diagram.nullCrossings_subset.trans
      (CurveDiagram.crossingPoints_eq_empty_iff.2 C.isCrossingless_diagram).le))
  rw [← hsigned A, ← hsigned B, hdef.signedClass_eq]

end ArcHomotopy

/-- The isotopy from a homeomorphic image of an arc with a change of parameter. -/
private theorem nonempty_arcHomotopy {A B : SimpleArc S} {h : unitInterval → S.carrier ≃ₜ S.carrier}
    (hh : Continuous fun p : unitInterval × S.carrier => h p.1 p.2) (h0 : ∀ x, h 0 x = x)
    (hfix : ∀ t, ∀ x ∈ (S.marked : Set S.carrier), h t x = x) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hgm : StrictMonoOn g (Icc 0 1)) (hg0 : g 0 = 0)
    (hg1 : g 1 = 1) (hgB : ∀ t ∈ Icc (0 : ℝ) 1, h 1 (A.curve (g t)) = B.curve t) :
    Nonempty (ArcHomotopy A B) := by
  let c : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hc : Continuous c := continuous_projIcc
  have hcm : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), c t = ⟨t, ht⟩ := fun t ht => projIcc_of_mem _ ht
  let m : ℝ → ℝ → ℝ := fun u t => (1 - (c u : ℝ)) * t + c u * g t
  have hmono : ∀ u, StrictMonoOn (m u) (Icc 0 1) := fun u s hs t ht hst => by
    have h1 := hgm hs ht hst
    have h2 := (c u).2
    show (1 - (c u : ℝ)) * s + c u * g s < (1 - (c u : ℝ)) * t + c u * g t
    rcases h2.1.eq_or_lt with h3 | h3
    · rw [← h3]; linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 h3, mul_le_mul_of_nonneg_left hst.le
        (sub_nonneg.2 h2.2)]
  have hm0 : ∀ u, m u 0 = 0 := fun u => by simp [m, hg0]
  have hm1 : ∀ u, m u 1 = 1 := fun u => by simp [m, hg1]
  have hmI : ∀ u, ∀ t ∈ Ioo (0 : ℝ) 1, m u t ∈ Ioo (0 : ℝ) 1 := fun u t ht =>
    ⟨(hm0 u).symm.trans_lt (hmono u (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1),
      (hmono u (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2).trans_eq (hm1 u)⟩
  have hmI' : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, m u t ∈ Icc (0 : ℝ) 1 := fun u t ht =>
    ⟨(hm0 u).symm.trans_le ((hmono u).monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1),
      ((hmono u).monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2).trans_eq (hm1 u)⟩
  let F : ℝ → ℝ → S.carrier := fun u t => h (c u) (A.curve (m u (c t)))
  have hin : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, F u t = h (c u) (A.curve (m u t)) := fun u t ht => by
    simp only [F, hcm t ht]
  refine ⟨⟨F, ?_, fun u t ht => ?_, fun u s hs t ht e => ?_, fun u => ?_, fun u => ?_,
    fun t ht => ?_, fun t ht => ?_⟩⟩
  · refine hh.comp ((hc.comp continuous_fst).prodMk (A.continuousOn.comp_continuous ?_
      fun p => hmI' _ _ (c p.2).2))
    have h1 : Continuous fun p : ℝ × ℝ => (c p.1 : ℝ) :=
      continuous_subtype_val.comp (hc.comp continuous_fst)
    have h2 : Continuous fun p : ℝ × ℝ => (c p.2 : ℝ) :=
      continuous_subtype_val.comp (hc.comp continuous_snd)
    exact ((continuous_const.sub h1).mul h2).add
      (h1.mul (hg.comp_continuous h2 fun p => (c p.2).2))
  · rw [hin u t (Ioo_subset_Icc_self ht)]
    obtain ⟨h1, h2⟩ := A.mem_freePoints (hmI u t ht)
    refine ⟨isInteriorPoint_homeomorph _ h1, fun h' => h2 ?_⟩
    have e : h (c u) (A.curve (m u t)) = A.curve (m u t) := (h _).injective (hfix _ _ h')
    rwa [e] at h'
  · rw [hin u s (Ioo_subset_Icc_self hs), hin u t (Ioo_subset_Icc_self ht)] at e
    exact (hmono u).injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
      (A.injOn (hmI u s hs) (hmI u t ht) ((h _).injective e))
  · rw [hin u 0 (left_mem_Icc.2 zero_le_one), hm0, hfix _ _ A.curve_zero_mem]
  · rw [hin u 1 (right_mem_Icc.2 zero_le_one), hm1, hfix _ _ A.curve_one_mem]
  · rw [hin 0 t ht, hcm 0 (left_mem_Icc.2 zero_le_one)]
    simp only [m, hcm 0 (left_mem_Icc.2 zero_le_one)]
    exact (h0 _).trans (by simp)
  · rw [hin 1 t ht, hcm 1 (right_mem_Icc.2 zero_le_one)]
    simp only [m, hcm 1 (right_mem_Icc.2 zero_le_one)]
    exact (by simp : h 1 (A.curve ((1 - 1) * t + 1 * g t)) = _).trans (hgB t ht)

/-- **Ambient isotopic simple arcs are isotopic**, perhaps with one of them run backwards. -/
theorem exists_arcHomotopy {A B : SimpleArc S}
    (h : AmbientIsotopic (S.marked : Set S.carrier) (A.curve '' Icc 0 1) (B.curve '' Icc 0 1)) :
    Nonempty (ArcHomotopy A B) ∨ Nonempty (ArcHomotopy A B.reverse) := by
  obtain ⟨h, hh, h0', hfix, h1⟩ := h
  have h0 : ∀ x, h 0 x = x := fun x => by rw [h0']; rfl
  have hfree : ∀ C : SimpleArc S, C.curve '' Ioo 0 1 = C.curve '' Icc 0 1 \ S.marked := fun C => by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, (C.mem_freePoints ht).2⟩
    · rintro ⟨⟨t, ht, rfl⟩, hx⟩
      refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, rfl⟩
      · rintro rfl
        exact hx C.curve_zero_mem
      · rintro rfl
        exact hx C.curve_one_mem
  have hM : ∀ x, h 1 x ∈ S.marked ↔ x ∈ S.marked := fun x =>
    ⟨fun hx => by
      have e : h 1 x = x := (h 1).injective (hfix 1 _ hx)
      rwa [e] at hx, fun hx => by rwa [hfix 1 x hx]⟩
  have hI : (fun t => h 1 (A.curve t)) '' Ioo 0 1 = B.curve '' Ioo 0 1 := by
    rw [← image_image (h 1) A.curve, hfree A, hfree B, ← h1, image_sdiff (h 1).injective]
    congr 1
    rw [image_congr (hfix 1), image_id']
  obtain ⟨g, hg, hgm, hgI, hgi, hend, hgq⟩ := IdealArc.exists_reparam (M := (S.marked : Set _))
    ((h 1).continuous.comp_continuousOn A.continuousOn) ((h 1).injective.comp_injOn A.injOn)
    ((hM _).2 A.curve_zero_mem) ((hM _).2 A.curve_one_mem) B.continuousOn B.injOn
    (fun t ht hx => (A.mem_freePoints ht).2 ((hM _).1 hx)) hI
  have hmono : ∀ k : ℝ → ℝ, ContinuousOn k (Icc 0 1) → k '' Ioo 0 1 = Ioo 0 1 →
      InjOn k (Ioo 0 1) → k 0 = 0 → k 1 = 1 → StrictMonoOn k (Icc 0 1) :=
    fun k hk hkI hki k0 k1 => by
    have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, k t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
      hkI.subset (mem_image_of_mem k ht)
    have hcases : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
      rcases ht.1.eq_or_lt with h | h
      · exact .inl h.symm
      · rcases ht.2.eq_or_lt with h' | h'
        exacts [.inr (.inl h'), .inr (.inr ⟨h, h'⟩)]
    refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by rw [k0, k1]; exact zero_le_one)
      hk fun s hs t ht e => ?_
    rcases hcases s hs with rfl | rfl | hs' <;> rcases hcases t ht with rfl | rfl | ht'
    · rfl
    · rw [k0, k1] at e; exact absurd e zero_ne_one
    · exact absurd (hmem t ht').1 (by rw [← e, k0]; exact lt_irrefl _)
    · rw [k0, k1] at e; exact absurd e.symm zero_ne_one
    · rfl
    · exact absurd (hmem t ht').2 (by rw [← e, k1]; exact lt_irrefl _)
    · exact absurd (hmem s hs').1 (by rw [e, k0]; exact lt_irrefl _)
    · exact absurd (hmem s hs').2 (by rw [e, k1]; exact lt_irrefl _)
    · exact hki hs' ht' e
  rcases hend with ⟨g0, g1⟩ | ⟨g0, g1⟩
  · exact .inl (nonempty_arcHomotopy hh h0 hfix hg (hmono g hg hgI hgi g0 g1) g0 g1 hgq)
  · have hr : ContinuousOn (fun t => g (1 - t)) (Icc 0 1) :=
      hg.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hrI : (fun t : ℝ => 1 - t) '' Ioo 0 1 = Ioo 0 1 := by simp
    refine .inr (nonempty_arcHomotopy hh h0 hfix hr (hmono _ hr ?_ ?_ (by simpa using g1)
      (by simpa using g0)) (by simpa using g1) (by simpa using g0) fun t ht =>
        hgq (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · rw [← image_image g fun t : ℝ => 1 - t, hrI, hgI]
    · intro s hs t ht e
      have := hgi ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ e
      linarith

/-- Ambient isotopic simple arcs with both ends at one point have the same ends. -/
theorem ends_of_ambientIsotopic {A B : SimpleArc S} (h01 : A.curve 1 = A.curve 0)
    (h : AmbientIsotopic (S.marked : Set S.carrier) (A.curve '' Icc 0 1) (B.curve '' Icc 0 1)) :
    B.curve 0 = A.curve 0 ∧ B.curve 1 = A.curve 0 := by
  rcases exists_arcHomotopy h with ⟨⟨K⟩⟩ | ⟨⟨K⟩⟩
  · exact ⟨K.ends.1, K.ends.2.trans h01⟩
  · have := K.ends
    simp only [SimpleArc.reverse_curve, sub_zero, sub_self] at this
    exact ⟨this.2.trans h01, this.1⟩

end Published2.Links.ArcIsotopy

end
