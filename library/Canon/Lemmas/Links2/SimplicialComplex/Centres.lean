/-
The centres of a chain of simplices span simplices that meet in common faces.
-/
import Canon.Lemmas.Links2.Arrangement.Chain
import Canon.Published2.OpenStar
import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Centres of chains of simplices

Let a point be chosen in the interior of every simplex of a simplicial complex. The chosen points of
a chain `s₀ ⊂ … ⊂ sₙ` of simplices are affinely independent, and two simplices of this kind meet in
the simplex on their common vertices. In one simplex this is a statement on the cells of the
arrangement of its barycentric coordinates.

## Main results

* `Published2.DerivedSubdivision.affineIndependent_of_chain`
* `Published2.DerivedSubdivision.convexHull_inter_subset_of_chain`
* `Published2.DerivedSubdivision.exists_chain_mem_convexHull`: the new simplices cover the old ones.
-/

namespace Published2.DerivedSubdivision

open Arrangement Geometry OpenStar

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s t : Finset E}

/-- An affine function of a weighted mean. -/
theorem apply_sum (g : E →ᵃ[ℝ] ℝ) {w : E → ℝ} (hw : ∑ y ∈ s, w y = 1) :
    g (∑ y ∈ s, w y • y) = ∑ y ∈ s, w y * g y := by
  rw [sum_mul_apply, hw, one_mul]
  exact congrFun g.decomp _

open Classical in
/-- The affine functions `f` are the barycentric coordinates on the simplex with the vertices
`t`. -/
def IsCoord (f : t → E →ᵃ[ℝ] ℝ) : Prop :=
  ∀ s ⊆ t, ∀ w : E → ℝ, ∑ y ∈ s, w y = 1 →
    ∀ x : t, f x (∑ y ∈ s, w y • y) = if (x : E) ∈ s then w x else 0

/-- Barycentric coordinates extend to affine functions on the whole space. -/
theorem exists_isCoord (ht : AffineIndependent ℝ ((↑) : t → E)) :
    ∃ f : t → E →ᵃ[ℝ] ℝ, IsCoord f := by
  classical
  obtain ⟨u, hu, hind, htop⟩ :=
    exists_subset_affineIndependent_affineSpan_eq_top (k := ℝ) (s := (t : Set E)) ht
  let b : AffineBasis u ℝ E := ⟨Subtype.val, hind, by simpa using htop⟩
  refine ⟨fun x => b.coord ⟨x, hu x.2⟩, fun s hs w hw x => ?_⟩
  have h : ∀ y ∈ s, b.coord ⟨x, hu x.2⟩ y = if y = x then 1 else 0 := fun y hy => by
    rw [show b.coord ⟨x, hu x.2⟩ y = b.coord ⟨x, hu x.2⟩ (b ⟨y, hu (hs hy)⟩) from rfl,
      b.coord_apply]
    simp [eq_comm]
  rw [apply_sum _ hw, Finset.sum_congr rfl fun y hy => by rw [h y hy]]
  simp

variable {f : t → E →ᵃ[ℝ] ℝ}

/-- The faces of a simplex in terms of barycentric coordinates. -/
theorem IsCoord.mem_convexHull_iff (hf : IsCoord f) (hs : s ⊆ t) {p : E}
    (hp : p ∈ convexHull ℝ (t : Set E)) :
    p ∈ convexHull ℝ (s : Set E) ↔ ∀ x : t, (x : E) ∉ s → f x p = 0 := by
  classical
  constructor
  · intro h x hx
    obtain ⟨w, -, hw, rfl⟩ := Finset.mem_convexHull'.1 h
    rw [hf s hs w hw, if_neg hx]
  · intro h
    obtain ⟨w, hw0, hw, rfl⟩ := Finset.mem_convexHull'.1 hp
    have h0 : ∀ x ∈ t, x ∉ s → w x = 0 := fun x hx hxs => by
      simpa [hf t subset_rfl w hw, hx] using h ⟨x, hx⟩ hxs
    refine Finset.mem_convexHull'.2 ⟨w, fun x hx => hw0 x (hs hx), ?_, ?_⟩
    · rw [← hw]
      exact Finset.sum_subset hs h0
    · exact Finset.sum_subset hs fun x hx hxs => by rw [h0 x hx hxs, zero_smul]

theorem IsCoord.nonneg (hf : IsCoord f) {p : E} (hp : p ∈ convexHull ℝ (t : Set E)) (x : t) :
    0 ≤ f x p := by
  obtain ⟨w, hw0, hw, rfl⟩ := Finset.mem_convexHull'.1 hp
  rw [hf t subset_rfl w hw, if_pos x.2]
  exact hw0 x x.2

/-- The signs of the barycentric coordinates of a point in the interior of a face. -/
theorem IsCoord.signVector_eq (hf : IsCoord f) (hs : s ⊆ t) {p : E} (hp : p ∈ simplexInterior s)
    (x : t) : signVector f p x = open Classical in if (x : E) ∈ s then 1 else 0 := by
  classical
  have hpt := convexHull_mono (Finset.coe_subset.2 hs) hp.1
  have h := (hf.mem_convexHull_iff hs hpt).1 hp.1
  split_ifs with hx
  · refine sign_pos ((hf.nonneg hpt x).lt_of_ne' fun h0 => hp.2 (Set.mem_iUnion₂.2
      ⟨s.erase x, Finset.erase_ssubset hx, ?_⟩))
    refine (hf.mem_convexHull_iff ((Finset.erase_subset _ _).trans hs) hpt).2 fun y hy => ?_
    by_cases hyx : y = x
    · rw [hyx, h0]
    · exact h y fun hys => hy (Finset.mem_erase.2 ⟨fun e => hyx (Subtype.ext e), hys⟩)
  · exact sign_eq_zero_iff.2 (h x hx)

variable {K : SimplicialComplex ℝ E} {c : Finset E → E}

section Chain

variable (hf : IsCoord f) {C : Set (Finset E)} (hC : ∀ s ∈ C, s ⊆ t ∧ c s ∈ simplexInterior s)

include hf hC

theorem IsCoord.injOn_signVector : Set.InjOn (signVector f) (c '' C) := by
  classical
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ h
  refine congrArg c (Finset.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
  · have := congrFun h ⟨x, (hC s hs).1 hx⟩
    rw [hf.signVector_eq (hC s hs).1 (hC s hs).2, hf.signVector_eq (hC s' hs').1 (hC s' hs').2,
      if_pos hx] at this
    by_contra hx'
    simp [hx'] at this
  · have := congrFun h ⟨x, (hC s' hs').1 hx⟩
    rw [hf.signVector_eq (hC s hs).1 (hC s hs).2, hf.signVector_eq (hC s' hs').1 (hC s' hs').2,
      if_pos hx] at this
    by_contra hx'
    simp [hx'] at this

theorem IsCoord.isChain_isFace (h : IsChain (· ⊆ ·) C) :
    IsChain (fun x y => IsFace (signVector f x) (signVector f y)) (c '' C) := by
  classical
  have key : ∀ s ∈ C, ∀ s' ∈ C, s ⊆ s' → IsFace (signVector f (c s)) (signVector f (c s')) := by
    intro s hs s' hs' hss x
    rw [hf.signVector_eq (hC s hs).1 (hC s hs).2, hf.signVector_eq (hC s' hs').1 (hC s' hs').2]
    by_cases hx : (x : E) ∈ s
    · simp [hx, hss hx]
    · simp [hx]
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ hne
  exact (h hs hs' fun e => hne (e ▸ rfl)).imp (key s hs s' hs') (key s' hs' s hs)

/-- If a point of a simplex lies in a face `s₀` and is a combination of centres of faces, then it is
a combination of centres of faces of `s₀`. -/
theorem IsCoord.mem_convexHull_centres {s₀ : Finset E} (hs₀ : s₀ ⊆ t) {x : Finset E}
    (hx : (x : Set E) = c '' C) {p : E} (hp : p ∈ convexHull ℝ (x : Set E))
    (hp₀ : p ∈ convexHull ℝ (s₀ : Set E)) :
    p ∈ convexHull ℝ (c '' {s | s ∈ C ∧ s ⊆ s₀}) := by
  classical
  have hp₁ := convexHull_mono (Finset.coe_subset.2 hs₀) hp₀
  obtain ⟨w, hw0, hw, rfl⟩ := Finset.mem_convexHull'.1 hp
  have key : ∀ z ∈ x, w z = 0 ∨ z ∈ c '' {s | s ∈ C ∧ s ⊆ s₀} := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ : z ∈ c '' C := hx ▸ hz
    refine or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨u, hu, hu₀⟩ := Finset.not_subset.1 fun h' => h ⟨s, ⟨hs, h'⟩, rfl⟩
    have hut := (hC s hs).1 hu
    have h0 := (hf.mem_convexHull_iff hs₀ hp₁).1 hp₀ ⟨u, hut⟩ hu₀
    have hpos : ∀ y ∈ x, 0 ≤ f ⟨u, hut⟩ y := fun y hy => by
      obtain ⟨r, hr, rfl⟩ : y ∈ c '' C := hx ▸ hy
      exact hf.nonneg (convexHull_mono (Finset.coe_subset.2 (hC r hr).1) (hC r hr).2.1) _
    rw [apply_sum _ hw, Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (hw0 y hy)
      (hpos y hy)] at h0
    refine (mul_eq_zero.1 (h0 _ hz)).resolve_right fun h1 => ?_
    have := hf.signVector_eq (hC s hs).1 (hC s hs).2 ⟨u, hut⟩
    simp [signVector, h1, hu] at this
  have h0 : ∀ z ∈ x, z ∉ x.filter (· ∈ c '' {s | s ∈ C ∧ s ⊆ s₀}) → w z = 0 := fun z hz h =>
    (key z hz).resolve_right fun h' => h (Finset.mem_filter.2 ⟨hz, h'⟩)
  refine convexHull_mono (s := (x.filter (· ∈ c '' {s | s ∈ C ∧ s ⊆ s₀}) : Set E))
    (fun z hz => (Finset.mem_filter.1 hz).2) (Finset.mem_convexHull'.2
      ⟨w, fun z hz => hw0 z (Finset.mem_filter.1 hz).1, ?_, ?_⟩)
  · rw [← hw]
    exact Finset.sum_subset (Finset.filter_subset _ _) h0
  · exact Finset.sum_subset (Finset.filter_subset _ _) fun z hz h => by rw [h0 z hz h, zero_smul]

end Chain

omit [AddCommGroup E] [Module ℝ E] in
/-- A finite chain of simplices lies in one of them. -/
theorem exists_top {C : Finset (Finset E)} (hne : C.Nonempty)
    (h : IsChain (· ⊆ ·) (C : Set (Finset E))) : ∃ t ∈ C, ∀ s ∈ C, s ⊆ t := by
  obtain ⟨t, ht, hmax⟩ := C.exists_max_image Finset.card hne
  exact ⟨t, ht, fun s hs => (h.total hs ht).elim id fun hts =>
    (Finset.eq_of_subset_of_card_le hts (hmax s hs)).ge⟩

variable (hc : ∀ s ∈ K.faces, c s ∈ simplexInterior s)

include hc

/-- The centres of a chain of simplices are affinely independent. -/
theorem affineIndependent_of_chain {C : Finset (Finset E)} (hne : C.Nonempty)
    (hC : (C : Set (Finset E)) ⊆ K.faces) (h : IsChain (· ⊆ ·) (C : Set (Finset E)))
    {x : Finset E} (hx : (x : Set E) = c '' C) : AffineIndependent ℝ ((↑) : x → E) := by
  obtain ⟨t, ht, hle⟩ := exists_top hne h
  obtain ⟨f, hf⟩ := exists_isCoord (K.indep (hC ht))
  have hC' : ∀ s ∈ (C : Set (Finset E)), s ⊆ t ∧ c s ∈ simplexInterior s := fun s hs =>
    ⟨hle s hs, hc s (hC hs)⟩
  exact affineIndependent_of_isChain (f := f) (hx ▸ IsCoord.injOn_signVector hf hC')
    (hx ▸ IsCoord.isChain_isFace hf hC' h)

/-- Two simplices that are spanned by the centres of chains of simplices meet in the simplex on
their common vertices. -/
theorem convexHull_inter_subset_of_chain {C D : Finset (Finset E)} (hneC : C.Nonempty)
    (hneD : D.Nonempty) (hC : (C : Set (Finset E)) ⊆ K.faces) (hD : (D : Set (Finset E)) ⊆ K.faces)
    (hCc : IsChain (· ⊆ ·) (C : Set (Finset E))) (hDc : IsChain (· ⊆ ·) (D : Set (Finset E)))
    {x y : Finset E} (hx : (x : Set E) = c '' C) (hy : (y : Set E) = c '' D) :
    convexHull ℝ (x : Set E) ∩ convexHull ℝ (y : Set E) ⊆ convexHull ℝ (x ∩ y : Set E) := by
  classical
  rintro p ⟨hpx, hpy⟩
  obtain ⟨t, ht, hle⟩ := exists_top hneC hCc
  obtain ⟨t', ht', hle'⟩ := exists_top hneD hDc
  have hull {C : Finset (Finset E)} (hC : (C : Set (Finset E)) ⊆ K.faces) {x : Finset E}
      (hx : (x : Set E) = c '' C) {t : Finset E} (hle : ∀ s ∈ C, s ⊆ t) :
      convexHull ℝ (x : Set E) ⊆ convexHull ℝ (t : Set E) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rw [hx]
    rintro _ ⟨s, hs, rfl⟩
    exact convexHull_mono (Finset.coe_subset.2 (hle s hs)) (hc s (hC hs)).1
  have hp₀ : p ∈ convexHull ℝ ((t ∩ t' : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull (hC ht) (hD ht') ⟨hull hC hx hle hpx, hull hD hy hle' hpy⟩
  have ht₀ : t ∩ t' ∈ K.faces := K.down_closed (hC ht) Finset.inter_subset_left
    (Finset.nonempty_iff_ne_empty.2 fun h => by simp [h] at hp₀)
  obtain ⟨f, hf⟩ := exists_isCoord (K.indep (hC ht))
  obtain ⟨f', hf'⟩ := exists_isCoord (K.indep (hD ht'))
  obtain ⟨f₀, hf₀⟩ := exists_isCoord (K.indep ht₀)
  have h₁ := IsCoord.mem_convexHull_centres hf (C := C) (fun s hs => ⟨hle s hs, hc s (hC hs)⟩)
    Finset.inter_subset_left hx hpx hp₀
  have h₂ := IsCoord.mem_convexHull_centres hf' (C := D) (fun s hs => ⟨hle' s hs, hc s (hD hs)⟩)
    Finset.inter_subset_right hy hpy hp₀
  set A : Set (Finset E) := {s | s ∈ C ∧ s ⊆ t ∩ t'}
  set B : Set (Finset E) := {s | s ∈ D ∧ s ⊆ t ∩ t'}
  have filter {C : Finset (Finset E)} {A : Set (Finset E)} (hAC : A ⊆ C) {x : Finset E}
      (hx : (x : Set E) = c '' C) : ((x.filter (· ∈ c '' A) : Finset E) : Set E) = c '' A := by
    ext z
    rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, hx]
    exact and_iff_right_of_imp fun h => Set.image_mono hAC h
  have hA := filter (A := A) (fun s hs => hs.1) hx
  have hB := filter (A := B) (fun s hs => hs.1) hy
  have hAB : ∀ s ∈ A ∪ B, s ⊆ t ∩ t' ∧ c s ∈ simplexInterior s := by
    rintro s (hs | hs)
    exacts [⟨hs.2, hc s (hC hs.1)⟩, ⟨hs.2, hc s (hD hs.1)⟩]
  have h := convexHull_inter_subset_of_isChain (f := f₀) (s := x.filter (· ∈ c '' A))
    (t := y.filter (· ∈ c '' B)) ?_ ?_ ?_ ⟨by rwa [hA], by rwa [hB]⟩
  · refine convexHull_mono (Set.inter_subset_inter ?_ ?_) h
    · exact Finset.coe_subset.2 (Finset.filter_subset _ _)
    · exact Finset.coe_subset.2 (Finset.filter_subset _ _)
  · rw [Finset.coe_union, hA, hB, ← Set.image_union]
    exact IsCoord.injOn_signVector hf₀ hAB
  · rw [hA]
    exact IsCoord.isChain_isFace hf₀ (fun s hs => hAB s (.inl hs)) (hCc.mono fun s hs => hs.1)
  · rw [hB]
    exact IsCoord.isChain_isFace hf₀ (fun s hs => hAB s (.inr hs)) (hDc.mono fun s hs => hs.1)

/-- Every point of a simplex is a combination of the centres of a chain of its faces. -/
theorem exists_chain_mem_convexHull {t : Finset E} (ht : t ∈ K.faces) {p : E}
    (hp : p ∈ convexHull ℝ (t : Set E)) :
    ∃ C : Finset (Finset E), C.Nonempty ∧ (C : Set (Finset E)) ⊆ K.faces ∧
      IsChain (· ⊆ ·) (C : Set (Finset E)) ∧ (∀ s ∈ C, s ⊆ t) ∧ p ∈ convexHull ℝ (c '' C) := by
  classical
  induction t using Finset.strongInduction generalizing p with
  | H t ih =>
    obtain ⟨w, hw0, hw, rfl⟩ := Finset.mem_convexHull'.1 hp
    obtain ⟨v, hv0, hv, hvc⟩ := Finset.mem_convexHull'.1 (hc t ht).1
    have hvpos : ∀ x ∈ t, 0 < v x := fun x hx => (hv0 x hx).lt_of_ne' fun h => (hc t ht).2 <|
      Set.mem_iUnion₂.2 ⟨t.erase x, Finset.erase_ssubset hx, Finset.mem_convexHull'.2
        ⟨v, fun y hy => hv0 y (Finset.mem_of_mem_erase hy), by rw [← hv, Finset.sum_erase _ h], by
          rw [← hvc, Finset.sum_erase _ (by rw [h, zero_smul])]⟩⟩
    obtain ⟨x₀, hx₀, hmin⟩ := t.exists_min_image (fun x => w x / v x) (K.nonempty_of_mem_faces ht)
    set r := w x₀ / v x₀
    have hr0 : 0 ≤ r := div_nonneg (hw0 x₀ hx₀) (hvpos x₀ hx₀).le
    have hu0 : ∀ x ∈ t, 0 ≤ w x - r * v x := fun x hx => by
      have := (le_div_iff₀ (hvpos x hx)).1 (hmin x hx)
      linarith
    have hu : ∑ x ∈ t, (w x - r * v x) = 1 - r := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hv, mul_one]
    have hux₀ : w x₀ - r * v x₀ = 0 := by
      rw [div_mul_cancel₀ _ (hvpos x₀ hx₀).ne', sub_self]
    have hp' : ∑ x ∈ t, w x • x = r • c t + ∑ x ∈ t, (w x - r * v x) • x := by
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hvc]
      abel
    have hr1 : 0 ≤ 1 - r := hu ▸ Finset.sum_nonneg hu0
    rcases hr1.eq_or_lt with hr1 | hr1
    · refine ⟨{t}, Finset.singleton_nonempty t, by simpa using ht, by simp, by simp, ?_⟩
      rw [hp', Finset.sum_eq_zero fun x hx => by
        rw [(Finset.sum_eq_zero_iff_of_nonneg hu0).1 (hu.trans hr1.symm) x hx, zero_smul],
        ← sub_eq_zero.1 hr1.symm]
      simp
    · set q := ∑ x ∈ t.erase x₀, ((1 - r)⁻¹ * (w x - r * v x)) • x with hq
      have hq' : q ∈ convexHull ℝ ((t.erase x₀ : Finset E) : Set E) := by
        refine Finset.mem_convexHull'.2 ⟨_, fun x hx => mul_nonneg (inv_nonneg.2 hr1.le)
          (hu0 x (Finset.mem_of_mem_erase hx)), ?_, rfl⟩
        rw [← Finset.mul_sum, Finset.sum_erase (f := fun x => w x - r * v x) t hux₀, hu,
          inv_mul_cancel₀ hr1.ne']
      have hne : (t.erase x₀).Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by
        simp [h] at hq'
      obtain ⟨C, -, hC, h, hCt, hqC⟩ := ih _ (Finset.erase_ssubset hx₀)
        (K.down_closed ht (Finset.erase_subset _ _) hne) hq'
      have hCt' : ∀ s ∈ C, s ⊆ t := fun s hs => (hCt s hs).trans (Finset.erase_subset _ _)
      refine ⟨insert t C, Finset.insert_nonempty t C, ?_, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset ht hC
      · rw [Finset.coe_insert]
        exact h.insert fun s hs _ => .inr (hCt' s hs)
      · exact (Finset.forall_mem_insert _ _ _).2 ⟨subset_rfl, hCt'⟩
      · have hp'' : ∑ x ∈ t, w x • x = r • c t + (1 - r) • q := by
          rw [hp', hq, Finset.smul_sum, ← Finset.sum_erase (a := x₀)
            (f := fun x => (w x - r * v x) • x) t (by rw [hux₀, zero_smul])]
          refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
          rw [smul_smul, mul_inv_cancel_left₀ hr1.ne']
        rw [hp'', Finset.coe_insert, Set.image_insert_eq]
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_insert _ _))
          (convexHull_mono (Set.subset_insert _ _) hqC) hr0 hr1.le (by ring)

end Published2.DerivedSubdivision
