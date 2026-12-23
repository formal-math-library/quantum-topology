/-
The complement of the edge of the knot in the H-triangulation of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheory.FiveTwoCollapse.Collapse
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Tetrahedra

/-!
# The complement of the edge of the figure-eight knot

In the space glued from the three tetrahedra of the H-triangulation of the figure-eight knot, the
complement of the edge of the knot is homeomorphic to the orbit space of the group of the
figure-eight knot.

## Main results

* `FurtherTheorems.FigureEight.exists_collapse`: the collapse of the edge to the point at infinity.
* `FurtherTheorems.FigureEight.exists_homeomorph_compl`
-/

noncomputable section

open Topology FurtherTheory
open FurtherTheory.FiveTwoCollapse (Bary toSimplex onReals coe_toSimplex eq_of_side insertNth_zero
  insertNth_one insertNth_two insertNth_three bary toSimplex_self continuous_toSimplex)
open scoped OnePoint

namespace FurtherTheorems.FigureEight

variable {A : Type*}

/-- The two tetrahedra as functions of the barycentric coordinates. -/
def ideal (t : Bool) (a b c d : ℝ) : OnePoint Orbits := place t (toSimplex ![a, b, c, d]).1

theorem ideal_eq (t : Bool) {a b c d : ℝ} (h : Bary a b c d) :
    ideal t a b c d = place t ![a, b, c, d] :=
  congrArg (place t) (coe_toSimplex h)

theorem mem_stdSimplex {a b c d : ℝ} (h : Bary a b c d) : ![a, b, c, d] ∈ stdSimplex ℝ (Fin 4) :=
  ⟨fun j => by fin_cases j; exacts [h.h0, h.h1, h.h2, h.h3],
    by rw [Fin.sum_univ_four]; exact h.sum⟩

theorem idealGlued_ideal : IdealGlued ideal := by
  have key : ∀ (i : Fin 4) {a b c d a' b' c' d' : ℝ}, Bary a b c d → ![a, b, c, d] i = 0 →
      ![a, b, c, d] ∘ slide i = ![a', b', c', d'] →
      ideal false a b c d = ideal true a' b' c' d' := fun i {a b c d a' b' c' d'} hy hi h => by
    have h' : Bary a' b' c' d' := by
      have hj := fun j => congrFun h j
      have hm := (mem_stdSimplex hy).1
      refine ⟨(hm _).trans_eq (hj 0), (hm _).trans_eq (hj 1), (hm _).trans_eq (hj 2),
        (hm _).trans_eq (hj 3), ?_⟩
      have := sum_slide hi
      rw [h, (mem_stdSimplex hy).2, Fin.sum_univ_four] at this
      exact this
    rw [ideal_eq _ hy, ideal_eq _ h', ← h]
    exact (place_slide false hi (by rw [(mem_stdSimplex hy).2]; exact one_pos)).symm
  constructor <;> intro a b c h
  · exact key 0 h rfl (by ext j; fin_cases j <;> rfl)
  · exact key 1 ⟨h.h1, le_rfl, h.h2, h.h3, by linarith [h.sum]⟩ rfl (by ext j; fin_cases j <;> rfl)
  · exact key 2 ⟨h.h1, h.h2, le_rfl, h.h3, by linarith [h.sum]⟩ rfl (by ext j; fin_cases j <;> rfl)
  · exact key 3 ⟨h.h1, h.h2, h.h3, le_rfl, by linarith [h.sum]⟩ rfl (by ext j; fin_cases j <;> rfl)

theorem continuous_ideal (t : Bool) {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => ideal t (a x) (b x) (c x) (d x) := by
  refine continuous_place t (continuous_subtype_val.comp (continuous_toSimplex.comp
    (continuous_pi fun i => ?_))) fun x => (toSimplex ![a x, b x, c x, d x]).2
  fin_cases i <;> assumption

/-- The gluings of the H-triangulation. -/
def hPartner : Fin 3 → Fin 4 → Fin 3 × Fin 4 :=
  ![![(0, 1), (0, 0), (1, 1), (2, 3)], ![(2, 2), (0, 2), (2, 0), (2, 1)],
    ![(1, 2), (1, 3), (1, 0), (0, 3)]]

theorem HGlued.eq_of_side {q : Fin 3 → ℝ → ℝ → ℝ → ℝ → A} (h : HGlued q) (k : Fin 3) (i : Fin 4)
    {a b c : ℝ} (hx : Bary 0 a b c) :
    (fun v : Fin 4 → ℝ => q k (v 0) (v 1) (v 2) (v 3)) (i.insertNth 0 ![a, b, c]) =
      (fun v : Fin 4 → ℝ => q (hPartner k i).1 (v 0) (v 1) (v 2) (v 3))
        ((hPartner k i).2.insertNth 0 ![a, b, c]) := by
  fin_cases k <;> fin_cases i
  · exact h.f00 hx
  · exact (h.f00 hx).symm
  · exact h.f02 hx
  · exact h.f03 hx
  · exact h.f10 hx
  · exact (h.f02 hx).symm
  · exact h.f12 hx
  · exact h.f13 hx
  · exact (h.f12 hx).symm
  · exact (h.f13 hx).symm
  · exact (h.f10 hx).symm
  · exact (h.f03 hx).symm

theorem map_down {B C : Type*} (f : B → C) (r : Bool → ℝ → ℝ → ℝ → ℝ → B) (k : Fin 3)
    (a b c d : ℝ) :
    f (down r k a b c d) = down (fun k a b c d => f (r k a b c d)) k a b c d := by
  fin_cases k <;> simp only [down] <;> split_ifs <;> rfl

theorem map_up {B C : Type*} (f : B → C) (q : Fin 3 → ℝ → ℝ → ℝ → ℝ → B) (k : Bool)
    (a b c d : ℝ) :
    f (up q k a b c d) = up (fun k a b c d => f (q k a b c d)) k a b c d := by
  cases k <;> simp only [up] <;> split_ifs <;> rfl

variable [TopologicalSpace A] {π : Fin 3 × stdSimplex ℝ (Fin 4) → A}

theorem hGlued_onReals (h : TableGluing hPartner π) : HGlued (onReals π) where
  f00 hx := by
    simpa [onReals, hPartner, insertNth_zero, insertNth_one] using eq_of_side h 0 0 hx
  f02 hx := by
    simpa [onReals, hPartner, insertNth_one, insertNth_two] using eq_of_side h 0 2 hx
  f03 hx := by simpa [onReals, hPartner, insertNth_three] using eq_of_side h 0 3 hx
  f10 hx := by
    simpa [onReals, hPartner, insertNth_zero, insertNth_two] using eq_of_side h 1 0 hx
  f12 hx := by
    simpa [onReals, hPartner, insertNth_zero, insertNth_two] using eq_of_side h 1 2 hx
  f13 hx := by
    simpa [onReals, hPartner, insertNth_one, insertNth_three] using eq_of_side h 1 3 hx

theorem continuous_down (k : Fin 3) {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hx : ∀ x, Bary (a x) (b x) (c x) (d x)) :
    Continuous fun x => down ideal k (a x) (b x) (c x) (d x) := by
  fin_cases k
  · refine Continuous.if_le (continuous_ideal _ ?_ ?_ ?_ ?_) (continuous_ideal _ ?_ ?_ ?_ ?_) ?_ ?_
      fun x h => ?_
    any_goals fun_prop
    have := down_zero_of_ge idealGlued_ideal (hx x) h.ge
    rwa [down, if_pos h.le] at this
  · refine continuous_ideal _ ?_ ?_ ?_ ?_ <;> fun_prop
  · refine Continuous.if_le (continuous_ideal _ ?_ ?_ ?_ ?_) (continuous_ideal _ ?_ ?_ ?_ ?_) ?_ ?_
      fun x h => ?_
    any_goals fun_prop
    have := down_two_of_ge idealGlued_ideal (hx x) h.ge
    rwa [down, if_pos h.le] at this

/-- The edge of the knot. -/
def edge (π : Fin 3 × stdSimplex ℝ (Fin 4) → A) : Set A :=
  {s | ∃ x : stdSimplex ℝ (Fin 4), x 0 = 0 ∧ x 1 = 0 ∧ π (0, x) = s}

theorem ideal_vertex : ideal true 0 0 1 0 = ∞ := by
  rw [ideal_eq _ ⟨le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num⟩]
  exact if_neg (by simp [form, Fin.sum_univ_four])

/-- **The collapse** of the edge of the figure-eight knot to the point at infinity of the orbit
space. -/
theorem exists_collapse (hπ : TableGluing hPartner π) :
    ∃ c : A → OnePoint Orbits, Continuous c ∧ Function.Surjective c ∧
      (∀ s, c s = ∞ ↔ s ∈ edge π) ∧ Set.InjOn c (edge π)ᶜ := by
  have hr := idealGlued_ideal
  have hq := hGlued_onReals hπ
  obtain ⟨c, hc⟩ := FiveTwoCollapse.exists_lift hπ (q := down ideal) (down_glued hr).eq_of_side
  obtain ⟨e, he⟩ := (up_glued hq).exists_lift
  have hc' : ∀ {k a b c' d}, Bary a b c' d →
      c (onReals π k a b c' d) = down ideal k a b c' d := fun {k a b c' d} hx => by
    have := hc (k, toSimplex ![a, b, c', d])
    rw [coe_toSimplex hx] at this
    exact this
  have he' : ∀ {k a b c' d}, Bary a b c' d →
      e (ideal k a b c' d) = up (onReals π) k a b c' d := fun {k a b c' d} hx => by
    rw [ideal_eq k hx]
    exact he k _ (mem_stdSimplex hx)
  have hce : ∀ s, c (e s) = s := fun s => by
    obtain ⟨t, y, hy, rfl⟩ := exists_place_eq s
    rw [he t y hy, map_up c]
    refine (up_down hr hc' (bary ⟨y, hy⟩)).trans ?_
    rw [ideal, toSimplex_self]
  have hec : ∀ s, s ∉ edge π → e (c s) = s := fun s hs => by
    obtain ⟨⟨k, x⟩, rfl⟩ := hπ.isQuotientMap.surjective s
    rw [hc, map_down e, down_up hq he' (bary x), onReals, toSimplex_self]
    rintro rfl
    have h0 := (bary x).h0
    have h1 := (bary x).h1
    refine lt_of_le_of_ne (by linarith) fun h => hs ⟨x, by linarith, by linarith, rfl⟩
  have hv : Bary 0 0 1 0 := ⟨le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num⟩
  refine ⟨c, ?_, fun s => ⟨e s, hce s⟩, fun s => ⟨fun hs => ?_, ?_⟩, fun s hs s' hs' h => ?_⟩
  · rw [hπ.isQuotientMap.continuous_iff, show c ∘ π = _ from funext hc,
      continuous_prod_of_discrete_left]
    have hx : ∀ i, Continuous fun x : stdSimplex ℝ (Fin 4) => x i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    exact fun k => continuous_down k (hx 0) (hx 1) (hx 2) (hx 3) bary
  · by_contra hs'
    have h1 := hec s hs'
    rw [hs, ← ideal_vertex, he' hv, up, if_pos (by norm_num)] at h1
    refine hs' ⟨toSimplex ![0, 0, 1, 0], ?_, ?_, ?_⟩
    · rw [coe_toSimplex hv]; rfl
    · rw [coe_toSimplex hv]; rfl
    · rw [← h1]
      refine (hq.f03 ⟨le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num⟩).trans ?_
      congr 1 <;> norm_num
  · rintro ⟨x, h0, h1, rfl⟩
    have hs := (bary x).sum
    rw [hc, h0, h1, down, if_pos (by norm_num), ← ideal_vertex]
    rw [h0, h1] at hs
    congr 1
    · norm_num
    · linarith
    · norm_num
  · rw [← hec s hs, h, hec s' hs']

/-- **The complement of the edge** of the figure-eight knot is the orbit space. -/
theorem exists_homeomorph_compl (hπ : TableGluing hPartner π) :
    Nonempty (↥(edge π)ᶜ ≃ₜ Orbits) := by
  obtain ⟨c, hc, hsurj, hv, hinj⟩ := exists_collapse hπ
  have := hπ.compactSpace
  have := model.weaklyLocallyCompactSpace
  have := model.t2Space_and_secondCountableTopology.1
  let U : Set (OnePoint Orbits) := {∞}ᶜ
  let c' : c ⁻¹' U → U := U.restrictPreimage c
  have hbij : Function.Bijective c' := by
    refine ⟨fun s s' h => Subtype.ext (hinj ?_ ?_ (congrArg Subtype.val h)), fun s => ?_⟩
    · exact fun hs => s.2 ((hv _).2 hs)
    · exact fun hs => s'.2 ((hv _).2 hs)
    · obtain ⟨t, ht⟩ := hsurj s
      exact ⟨⟨t, by rw [Set.mem_preimage, ht]; exact s.2⟩, Subtype.ext ht⟩
  let E : c ⁻¹' U ≃ₜ U := (Equiv.ofBijective c' hbij).toHomeomorphOfContinuousClosed
    hc.restrictPreimage (hc.isClosedMap.restrictPreimage U)
  have h1 : (edge π)ᶜ = c ⁻¹' U := Set.ext fun s => (hv s).not.symm
  exact ⟨(Homeomorph.setCongr h1).trans (E.trans ((Homeomorph.setCongr OnePoint.compl_infty).trans
    OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm))⟩

end FurtherTheorems.FigureEight

end
