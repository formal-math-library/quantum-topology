/-
Homeomorphisms of the plane that carry one drawn web onto another.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamPieces

/-!
# Carrying one drawn web onto another

A web is drawn with directed segments that have thicknesses.  A homeomorphism of the plane carries
it onto another one if it keeps thicknesses and directions; how the edges are divided into segments
does not matter.

* `FoamCat.Sl2.ThickSegments`: directed segments with thicknesses.
* `FoamCat.Sl2.ThickSegments.Leads`: in a part of the plane they lead from one point to another.
* `FoamCat.Sl2.IsCarried`: **a homeomorphism carries segments onto others.**
* `FoamCat.Sl2.isCarried_of_point`: homeomorphisms that are affine on every segment.
* `FoamCat.Sl2.isCarried_of_parent`, `GlFoam.IsSubdivision.isCarried`: subdivisions.
-/

namespace FoamCat.Sl2

/-- Directed segments in the plane with thicknesses. -/
structure ThickSegments where
  /-- The numbers of the segments. -/
  Index : Type
  /-- The point at which a segment starts. -/
  tail : Index → ℝ × ℝ
  /-- The point at which a segment ends. -/
  head : Index → ℝ × ℝ
  /-- The thickness of a segment. -/
  thickness : Index → ℕ

/-- The segments of a closed web. -/
def _root_.GlFoam.PlaneWeb.thickSegments (Γ : GlFoam.PlaneWeb) : ThickSegments :=
  ⟨Fin Γ.numEdges, Γ.tail, Γ.head, Γ.thickness⟩

namespace ThickSegments

variable (S : ThickSegments)

/-- The point of a segment that divides it in a given ratio. -/
def point (e : S.Index) (s : ℝ) : ℝ × ℝ := AffineMap.lineMap (S.tail e) (S.head e) s

/-- A segment of thickness `k` runs inside `U` from `p` to `q`. -/
def Runs (k : ℕ) (U : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  ∃ (e : S.Index) (s t : ℝ), S.thickness e = k ∧ 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ S.point e s = p ∧
    S.point e t = q ∧ ∀ u ∈ Set.Icc s t, S.point e u ∈ U

/-- Inside `U` the segments of thickness `k` lead from `p` to `q`. -/
def Leads (k : ℕ) (U : Set (ℝ × ℝ)) : ℝ × ℝ → ℝ × ℝ → Prop := Relation.TransGen (S.Runs k U)

end ThickSegments

variable {S S' S'' : ThickSegments} {φ ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- **The homeomorphism carries the segments onto the others**, with their thicknesses and
directions: in every part of the plane they lead from one point to another exactly if the others do
so for the images. -/
def IsCarried (φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (S S' : ThickSegments) : Prop :=
  ∀ k U p q, S.Leads k U p q ↔ S'.Leads k (φ '' U) (φ p) (φ q)

/-- One homeomorphism after the other. -/
theorem IsCarried.trans (h : IsCarried φ S S') (h' : IsCarried ψ S' S'') :
    IsCarried (φ.trans ψ) S S'' := fun k U p q => by
  rw [h, h', Set.image_image]
  rfl

/-- The inverse homeomorphism. -/
theorem IsCarried.symm (h : IsCarried φ S S') : IsCarried φ.symm S' S := fun k U p q => by
  rw [h, φ.apply_symm_apply, φ.apply_symm_apply, Set.image_image]
  simp

/-- A homeomorphism that is affine on every segment carries the segments onto their images. -/
theorem isCarried_of_point (σ : S.Index ≃ S'.Index) (hσ : ∀ e, S'.thickness (σ e) = S.thickness e)
    (hφ : ∀ e, ∀ s ∈ Set.Icc (0 : ℝ) 1, φ (S.point e s) = S'.point (σ e) s) :
    IsCarried φ S S' := fun k U p q => by
  refine ⟨fun h => Relation.TransGen.lift φ ?_ _ _ h, fun h => ?_⟩
  · rintro _ _ ⟨e, s, t, rfl, hs, hst, ht, rfl, rfl, hU⟩
    exact ⟨σ e, s, t, hσ e, hs, hst, ht, (hφ e s ⟨hs, hst.trans ht⟩).symm,
      (hφ e t ⟨hs.trans hst, ht⟩).symm, fun u hu =>
        ⟨_, hU u hu, hφ e u ⟨hs.trans hu.1, hu.2.trans ht⟩⟩⟩
  · have : Relation.TransGen (S.Runs k U) (φ.symm (φ p)) (φ.symm (φ q)) :=
      Relation.TransGen.lift φ.symm ?_ _ _ h
    · rwa [φ.symm_apply_apply, φ.symm_apply_apply] at this
    rintro _ _ ⟨e, s, t, rfl, hs, hst, ht, rfl, rfl, hU⟩
    obtain ⟨e, rfl⟩ := σ.surjective e
    refine ⟨e, s, t, (hσ e).symm, hs, hst, ht, ?_, ?_, fun u hu => ?_⟩
    · rw [← hφ e s ⟨hs, hst.trans ht⟩, φ.symm_apply_apply]
    · rw [← hφ e t ⟨hs.trans hst, ht⟩, φ.symm_apply_apply]
    · have := hU u hu
      rwa [← hφ e u ⟨hs.trans hu.1, hu.2.trans ht⟩, φ.injective.mem_set_image] at this

/-- **Dividing segments into pieces does not matter.** -/
theorem isCarried_of_parent [Finite S'.Index] (parent : S'.Index → S.Index) (a b : S'.Index → ℝ)
    (hab : ∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ 1)
    (hk : ∀ e, S'.thickness e = S.thickness (parent e))
    (ha : ∀ e, S'.tail e = S.point (parent e) (a e))
    (hb : ∀ e, S'.head e = S.point (parent e) (b e))
    (hcover : ∀ e, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ e', parent e' = e ∧ s ∈ Set.Icc (a e') (b e')) :
    IsCarried (Homeomorph.refl (ℝ × ℝ)) S S' := fun k U p q => by
  have hpt (e : S'.Index) (u : ℝ) :
      S'.point e u = S.point (parent e) (AffineMap.lineMap (a e) (b e) u) := by
    rw [ThickSegments.point, ha, hb]
    exact (AffineMap.apply_lineMap (AffineMap.lineMap _ _) _ _ _).symm
  have hmono (e : S'.Index) : Monotone (AffineMap.lineMap (a e) (b e) : ℝ → ℝ) := fun u v h => by
    simp only [AffineMap.lineMap_apply_ring']
    have := mul_le_mul_of_nonneg_right h (sub_nonneg.2 (hab e).2.1.le)
    linarith
  have hl (e : S'.Index) (u : ℝ) :
      AffineMap.lineMap (a e) (b e) ((u - a e) / (b e - a e)) = u := by
    rw [AffineMap.lineMap_apply_ring', div_mul_cancel₀ _ (sub_pos.2 (hab e).2.1).ne',
      sub_add_cancel]
  change S.Leads k U p q ↔ S'.Leads k (id '' U) p q
  rw [Set.image_id]
  constructor
  · refine Relation.TransGen.closed ?_ p q
    rintro _ _ ⟨e, s, t, rfl, hs, hst, ht, rfl, rfl, hU⟩
    -- a part of a piece
    have hrun (e' : S'.Index) (he : parent e' = e) (s r : ℝ) (hs : a e' ≤ s) (hsr : s ≤ r)
        (hr : r ≤ b e') (hU : ∀ u ∈ Set.Icc s r, S.point e u ∈ U) :
        S'.Runs (S.thickness e) U (S.point e s) (S.point e r) := by
      subst he
      have h0 : 0 < b e' - a e' := sub_pos.2 (hab e').2.1
      refine ⟨e', (s - a e') / (b e' - a e'), (r - a e') / (b e' - a e'), hk e',
        div_nonneg (sub_nonneg.2 hs) h0.le, by gcongr,
        (div_le_one h0).2 (sub_le_sub_right hr _), by rw [hpt, hl], by rw [hpt, hl], fun u hu => ?_⟩
      rw [hpt]
      exact hU _ ⟨(hl e' s).symm.trans_le (hmono e' hu.1), (hmono e' hu.2).trans_eq (hl e' r)⟩
    obtain ⟨n, hn⟩ : ∃ n, {e' | parent e' = e ∧ s < b e'}.ncard = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing s with
    | h n ih =>
      rcases hst.eq_or_lt with rfl | hlt
      · obtain ⟨e', he, h⟩ := hcover e s ⟨hs, ht⟩
        exact .single (hrun e' he s s h.1 le_rfl h.2 hU)
      -- the piece that begins at `s` or before and goes on after it
      obtain ⟨x, ⟨hx, hx1⟩, hsx⟩ : ∃ x, ((∀ e', s < a e' → x < a e') ∧ x < 1) ∧ s < x := by
        have h1 : ∀ᶠ x in nhdsWithin s (Set.Ioi s), (∀ e', s < a e' → x < a e') ∧ x < 1 :=
          ((Filter.eventually_all.2 fun e' => by
            by_cases h : s < a e'
            · exact (eventually_lt_nhds h).mono fun x hx _ => hx
            · exact .of_forall fun x h' => (h h').elim).and
              (eventually_lt_nhds (hlt.trans_le ht))).filter_mono nhdsWithin_le_nhds
        exact (h1.and self_mem_nhdsWithin).exists
      obtain ⟨e', he, h⟩ := hcover e x ⟨hs.trans hsx.le, hx1.le⟩
      have h1 : a e' ≤ s := not_lt.1 fun h' => (hx e' h').not_ge h.1
      have h2 : s < b e' := hsx.trans_le h.2
      rcases le_or_gt t (b e') with h3 | h3
      · exact .single (hrun e' he s t h1 hlt.le h3 hU)
      refine (Relation.TransGen.single (hrun e' he s (b e') h1 h2.le le_rfl fun u hu =>
        hU u ⟨hu.1, hu.2.trans h3.le⟩)).trans (ih _ ?_ (b e') (hs.trans h2.le) h3.le (fun u hu =>
          hU u ⟨h2.le.trans hu.1, hu.2⟩) rfl)
      rw [← hn]
      exact Set.ncard_lt_ncard ⟨fun e'' h4 => ⟨h4.1, h2.trans h4.2⟩, fun h4 =>
        lt_irrefl _ (h4 (show e' ∈ _ from ⟨he, h2⟩)).2⟩ (Set.toFinite _)
  · refine Relation.TransGen.mono ?_ p q
    rintro _ _ ⟨e, s, t, rfl, hs, hst, ht, rfl, rfl, hU⟩
    have h0 : 0 < b e - a e := sub_pos.2 (hab e).2.1
    refine ⟨parent e, _, _, (hk e).symm, ?_, hmono e hst, ?_, (hpt e s).symm, (hpt e t).symm,
      fun u hu => ?_⟩
    · rw [AffineMap.lineMap_apply_ring']
      exact add_nonneg (mul_nonneg hs h0.le) (hab e).1
    · refine (hmono e ht).trans ?_
      rw [AffineMap.lineMap_apply_one]
      exact (hab e).2.2
    · have := hU ((u - a e) / (b e - a e)) ?_
      · rwa [hpt, hl] at this
      rw [AffineMap.lineMap_apply_ring', AffineMap.lineMap_apply_ring'] at hu
      exact ⟨(le_div_iff₀ h0).2 (by linarith [hu.1]), (div_le_iff₀ h0).2 (by linarith [hu.2])⟩

open GlFoam in
/-- A closed web is carried onto its subdivisions. -/
theorem _root_.GlFoam.IsSubdivision.isCarried {Γ Γ' : PlaneWeb}
    {parent : Fin Γ'.numEdges → Fin Γ.numEdges} (h : IsSubdivision Γ Γ' parent) :
    IsCarried (Homeomorph.refl (ℝ × ℝ)) Γ.thickSegments Γ'.thickSegments := by
  have hpt {e : Fin Γ.numEdges} {x : ℝ × ℝ} (hx : x ∈ segment ℝ (Γ.tail e) (Γ.head e)) :
      x = Γ.thickSegments.point e (Γ.along e x) := by
    refine (Γ.eq_along hx).1.trans ?_
    change _ = AffineMap.lineMap (Γ.tail e) (Γ.head e) _
    rw [AffineMap.lineMap_apply_module', add_comm]
  have : Finite Γ'.thickSegments.Index := inferInstanceAs (Finite (Fin _))
  refine isCarried_of_parent parent (fun e => Γ.along (parent e) (Γ'.tail e))
    (fun e => Γ.along (parent e) (Γ'.head e)) h.along_lt h.thickness_eq
    (fun e => hpt (h.tail_mem e)) (fun e => hpt (h.head_mem e)) fun e s hs => ?_
  obtain ⟨f, rfl, hf⟩ := h.exists_last e
  -- the pieces up to a piece cover the segment up to its end
  have key (f : Fin Γ'.numEdges) : ∀ s, 0 ≤ s → s ≤ Γ.along (parent f) (Γ'.head f) →
      ∃ e', parent e' = parent f ∧
        s ∈ Set.Icc (Γ.along (parent e') (Γ'.tail e')) (Γ.along (parent e') (Γ'.head e')) := by
    induction f using h.induction with
    | first f hf => exact fun s hs hs' => ⟨f, rfl, by rwa [hf, (Γ.along_ends _).1], hs'⟩
    | step f' f hp hf ih =>
      intro s hs hs'
      rcases le_total s (Γ.along (parent f) (Γ'.tail f)) with h' | h'
      · obtain ⟨e', h1, h2⟩ := ih s hs (by rwa [hp, hf])
        exact ⟨e', h1.trans hp, h2⟩
      · exact ⟨f, rfl, h', hs'⟩
  exact key f s hs.1 (by rw [hf, (Γ.along_ends _).2]; exact hs.2)

end FoamCat.Sl2
