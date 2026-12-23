import Canon.Lemmas.Jordan.ArcFamilyStraightening

/-!
# Systems of arcs in the plane and their contraction

A system of arcs consists of curves in the plane that are disjoint and without double points,
except that they may have end points in common (`FurtherNotions.IsArcSystem`). It is the picture of a
graph: the end points are the vertices and the curves are the edges.

An arc of the plane can be collapsed to a point by a continuous map of the plane that is
injective elsewhere, because a homeomorphism of the plane takes the arc to a segment. So one of
the curves can be contracted, and by induction finitely many of them.

## Main results

* `FurtherNotions.exists_collapse`: the map that collapses an arc.
* `FurtherNotions.IsArcSystem.exists_contract`: the contraction of finitely many curves.
-/

open Set Jordan

noncomputable section

namespace FurtherNotions

/-! ### Collapsing an arc -/

/-- The horizontal coordinate of the map that collapses the segment from `u` to `v` of the real
axis to a point. -/
def collapseRe (u v x y : ℝ) : ℝ := x - (1 - min |y| 1) * max u (min x v)

/-- The nearest point of an interval moves at most as fast as the point. -/
theorem clamp_sub_le {u v x x' : ℝ} (h : x ≤ x') :
    0 ≤ max u (min x' v) - max u (min x v) ∧
      max u (min x' v) - max u (min x v) ≤ x' - x := by
  constructor
  · exact sub_nonneg.2 (max_le_max le_rfl (min_le_min_right v h))
  · rcases le_total x v with h1 | h1 <;> rcases le_total x' v with h2 | h2 <;>
      simp only [h1, h2, min_eq_left, min_eq_right] <;>
      rcases le_total u v with h3 | h3 <;> rcases le_total u x with h4 | h4 <;>
      rcases le_total u x' with h5 | h5 <;>
      simp only [h3, h4, h5, max_eq_left, max_eq_right] <;> linarith

/-- Off the real axis the collapsing map is injective on horizontal lines. -/
theorem collapseRe_lt_of_ne {u v x x' y : ℝ} (hy : y ≠ 0) (h : x < x') :
    collapseRe u v x y < collapseRe u v x' y := by
  obtain ⟨h1, h2⟩ := clamp_sub_le (u := u) (v := v) h.le
  have hm : 0 < min |y| 1 := lt_min (abs_pos.2 hy) one_pos
  have hm1 : min |y| 1 ≤ 1 := min_le_right _ _
  unfold collapseRe
  nlinarith

/-- On the real axis two points have the same image exactly when they both lie on the segment. -/
theorem collapseRe_zero_eq_iff {u v x x' : ℝ} (huv : u < v) (h : x < x') :
    collapseRe u v x 0 = collapseRe u v x' 0 ↔ u ≤ x ∧ x' ≤ v := by
  have h0 : ∀ z, collapseRe u v z 0 = z - max u (min z v) := fun z => by
    simp [collapseRe]
  rw [h0, h0]
  constructor
  · intro he
    constructor
    · by_contra hx
      rw [not_le] at hx
      rw [min_eq_left (hx.trans huv).le, max_eq_left hx.le] at he
      rcases le_total u (min x' v) with h1 | h1
      · rw [max_eq_right h1] at he
        have := min_le_left x' v
        linarith
      · rw [max_eq_left h1] at he
        linarith
    · by_contra hx
      rw [not_le] at hx
      rw [min_eq_right hx.le, max_eq_right huv.le] at he
      rcases le_total x v with h1 | h1
      · rw [min_eq_left h1] at he
        rcases le_total u x with h2 | h2
        · rw [max_eq_right h2] at he
          linarith
        · rw [max_eq_left h2] at he
          linarith
      · rw [min_eq_right h1, max_eq_right huv.le] at he
        linarith
  · rintro ⟨h1, h2⟩
    rw [min_eq_left (h.le.trans h2), min_eq_left h2, max_eq_right h1,
      max_eq_right (h1.trans h.le), sub_self, sub_self]

/-- **Collapsing an arc.** For every arc of the plane there is a continuous map of the plane that
takes the arc to a point and identifies no other points. -/
theorem exists_collapse {A : Set ℂ} {p q : ℂ} (hA : IsArc A p q) :
    ∃ f : ℂ → ℂ, Continuous f ∧ ∀ x y, f x = f y ↔ x = y ∨ x ∈ A ∧ y ∈ A := by
  obtain ⟨Φ, -, u, v, -, huv, -, -, -, hΦ⟩ := exists_homeomorph_straighten_arcs
    (fun _ : Fin 1 => A) (fun _ => p) (fun _ => q) (fun _ => hA)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  replace huv := huv 0
  replace hΦ := hΦ 0
  set u := u 0
  set v := v 0
  have hmem : ∀ z, z ∈ A ↔ (Φ z).im = 0 ∧ u ≤ (Φ z).re ∧ (Φ z).re ≤ v := by
    intro z
    rw [← Φ.injective.mem_set_image, hΦ]
    constructor
    · rintro ⟨r, hr, h⟩
      rw [← h]
      exact ⟨Complex.ofReal_im r, hr⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(Φ z).re, h2, Complex.ext rfl h1.symm⟩
  refine ⟨fun z => ⟨collapseRe u v (Φ z).re (Φ z).im, (Φ z).im⟩, ?_, fun x y => ?_⟩
  · have h1 : Continuous fun z : ℂ => (Φ z).re := Complex.continuous_re.comp Φ.continuous
    have h2 : Continuous fun z : ℂ => (Φ z).im := Complex.continuous_im.comp Φ.continuous
    have h3 : Continuous fun z : ℂ => collapseRe u v (Φ z).re (Φ z).im := by
      unfold collapseRe
      fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (h3.prodMk h2)
  · rw [hmem, hmem, Complex.ext_iff]
    simp only
    constructor
    · rintro ⟨h1, h2⟩
      rw [← h2] at h1
      by_cases him : (Φ x).im = 0
      · rw [him] at h1
        rw [← h2, him]
        rcases lt_trichotomy (Φ x).re (Φ y).re with h | h | h
        · obtain ⟨h3, h4⟩ := (collapseRe_zero_eq_iff huv h).1 h1
          exact Or.inr ⟨⟨rfl, h3, h.le.trans h4⟩, rfl, h3.trans h.le, h4⟩
        · exact Or.inl (Φ.injective (Complex.ext h h2))
        · obtain ⟨h3, h4⟩ := (collapseRe_zero_eq_iff huv h).1 h1.symm
          exact Or.inr ⟨⟨rfl, h3.trans h.le, h4⟩, rfl, h3, h.le.trans h4⟩
      · refine Or.inl (Φ.injective (Complex.ext ?_ h2))
        rcases lt_trichotomy (Φ x).re (Φ y).re with h | h | h
        · exact absurd h1 (collapseRe_lt_of_ne him h).ne
        · exact h
        · exact absurd h1 (collapseRe_lt_of_ne him h).ne'
    · rintro (rfl | ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩)
      · exact ⟨rfl, rfl⟩
      · rw [h1, h4]
        refine ⟨?_, rfl⟩
        rcases lt_trichotomy (Φ x).re (Φ y).re with h | h | h
        · exact (collapseRe_zero_eq_iff huv h).2 ⟨h2, h6⟩
        · rw [h]
        · exact ((collapseRe_zero_eq_iff huv h).2 ⟨h5, h3⟩).symm

/-! ### Systems of arcs -/

variable {ι : Type*} {S : Set ι} {γ : ι → ℝ → ℂ}

/-- The parameter `0` or `1` of an end of a curve. -/
def endParam (b : Bool) : ℝ := if b then 1 else 0

/-- The end parameters lie in the unit interval. -/
theorem endParam_mem (b : Bool) : endParam b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endParam]

/-- A parameter in the unit interval is an inner one or that of an end. -/
theorem eq_endParam_or_mem_Ioo {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ Ioo (0 : ℝ) 1 ∨ ∃ b, t = endParam b := by
  rcases ht.1.eq_or_lt with h | h
  · exact Or.inr ⟨false, h.symm⟩
  · rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr ⟨true, h'⟩
    · exact Or.inl ⟨h, h'⟩

/-- The curves `γ i` with `i ∈ S`, parametrised by the unit interval, are a system of arcs in the
plane: an inner point of one of them lies on no other curve and is passed only once. The end
points may coincide. -/
structure IsArcSystem (S : Set ι) (γ : ι → ℝ → ℂ) : Prop where
  /-- The curves are continuous. -/
  continuousOn : ∀ i ∈ S, ContinuousOn (γ i) (Icc 0 1)
  /-- Inner points are passed once. -/
  inj : ∀ i ∈ S, ∀ j ∈ S, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ j t → i = j ∧ s = t

namespace IsArcSystem

/-- A part of a system of arcs. -/
theorem mono (h : IsArcSystem S γ) {T : Set ι} (hT : T ⊆ S) : IsArcSystem T γ where
  continuousOn i hi := h.continuousOn i (hT hi)
  inj i hi j hj := h.inj i (hT hi) j (hT hj)

/-- A curve with different end points is an arc. -/
theorem isArc (h : IsArcSystem S γ) {k : ι} (hk : k ∈ S) (hne : γ k 0 ≠ γ k 1) :
    IsArc (γ k '' Icc 0 1) (γ k 0) (γ k 1) := by
  refine ⟨γ k, h.continuousOn k hk, fun s hs t ht hst => ?_, rfl, rfl, rfl⟩
  rcases eq_endParam_or_mem_Ioo hs with hs' | ⟨b, rfl⟩
  · exact (h.inj k hk k hk s hs' t ht hst).2
  · rcases eq_endParam_or_mem_Ioo ht with ht' | ⟨c, rfl⟩
    · exact (h.inj k hk k hk t ht' _ hs hst.symm).2.symm
    · cases b <;> cases c
      · rfl
      · exact absurd hst hne
      · exact absurd hst.symm hne
      · rfl

/-- **Contracting a curve.** A curve with different end points can be contracted: the other curves
of the system are moved so that these two end points become one. -/
theorem exists_contract_one (h : IsArcSystem S γ) {k : ι} (hk : k ∈ S) (hne : γ k 0 ≠ γ k 1) :
    ∃ γ' : ι → ℝ → ℂ, IsArcSystem (S \ {k}) γ' ∧
      ∀ i ∈ S \ {k}, ∀ j ∈ S \ {k}, ∀ b c : Bool,
        γ' i (endParam b) = γ' j (endParam c) ↔ γ i (endParam b) = γ j (endParam c) ∨
          (γ i (endParam b) = γ k 0 ∨ γ i (endParam b) = γ k 1) ∧
            (γ j (endParam c) = γ k 0 ∨ γ j (endParam c) = γ k 1) := by
  obtain ⟨f, hf, hfeq⟩ := exists_collapse (h.isArc hk hne)
  have hin : ∀ i ∈ S \ {k}, ∀ s ∈ Ioo (0 : ℝ) 1, γ i s ∉ γ k '' Icc 0 1 := by
    rintro i hi s hs ⟨t, ht, hst⟩
    exact hi.2 (h.inj i hi.1 k hk s hs t ht hst.symm).1
  have hend : ∀ i ∈ S \ {k}, ∀ b : Bool, γ i (endParam b) ∈ γ k '' Icc 0 1 ↔
      γ i (endParam b) = γ k 0 ∨ γ i (endParam b) = γ k 1 := by
    intro i hi b
    constructor
    · rintro ⟨t, ht, hst⟩
      rcases eq_endParam_or_mem_Ioo ht with ht' | ⟨c, rfl⟩
      · exact absurd (h.inj k hk i hi.1 t ht' _ (endParam_mem b) hst).1.symm hi.2
      · cases c
        · exact Or.inl hst.symm
        · exact Or.inr hst.symm
    · rintro (h1 | h1)
      · exact ⟨0, left_mem_Icc.2 zero_le_one, h1.symm⟩
      · exact ⟨1, right_mem_Icc.2 zero_le_one, h1.symm⟩
  refine ⟨fun i t => f (γ i t), ⟨fun i hi => hf.comp_continuousOn (h.continuousOn i hi.1),
    fun i hi j hj s hs t ht hst => ?_⟩, fun i hi j hj b c => ?_⟩
  · rcases (hfeq _ _).1 hst with h1 | h1
    · exact h.inj i hi.1 j hj.1 s hs t ht h1
    · exact absurd h1.1 (hin i hi s hs)
  · rw [hfeq, hend i hi, hend j hj]

end IsArcSystem

/-- The points that are joined by the curves of a finite set: the relation generated by the two
end points of each of them. -/
def JoinedBy (F : Set ι) (γ : ι → ℝ → ℂ) : ℂ → ℂ → Prop :=
  Relation.EqvGen fun x y => ∃ k ∈ F, x = γ k 0 ∧ y = γ k 1

/-- One more curve joins the classes of its end points. -/
theorem joinedBy_insert_iff {F : Set ι} {k : ι} {x y : ℂ} :
    JoinedBy (insert k F) γ x y ↔ JoinedBy F γ x y ∨
      (JoinedBy F γ x (γ k 0) ∨ JoinedBy F γ x (γ k 1)) ∧
        (JoinedBy F γ y (γ k 0) ∨ JoinedBy F γ y (γ k 1)) := by
  have hmono : ∀ {a b}, JoinedBy F γ a b → JoinedBy (insert k F) γ a b := fun hab =>
    hab.mono fun a b ⟨i, hi, h⟩ => ⟨i, mem_insert_of_mem k hi, h⟩
  have hk : JoinedBy (insert k F) γ (γ k 0) (γ k 1) :=
    Relation.EqvGen.rel _ _ ⟨k, mem_insert k F, rfl, rfl⟩
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨i, hi, rfl, rfl⟩ := hab
      rcases hi with rfl | hi
      · exact Or.inr ⟨Or.inl (Relation.EqvGen.refl _), Or.inr (Relation.EqvGen.refl _)⟩
      · exact Or.inl (Relation.EqvGen.rel _ _ ⟨i, hi, rfl, rfl⟩)
    | refl a => exact Or.inl (Relation.EqvGen.refl a)
    | symm a b _ ih =>
      rcases ih with ih | ih
      · exact Or.inl (ih.symm _ _)
      · exact Or.inr ih.symm
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with h1 | h1
      · rcases ih₂ with h2 | h2
        · exact Or.inl (h1.trans _ _ _ h2)
        · exact Or.inr ⟨h2.1.imp (fun e => h1.trans _ _ _ e) (fun e => h1.trans _ _ _ e), h2.2⟩
      · rcases ih₂ with h2 | h2
        · have h2' := h2.symm _ _
          exact Or.inr ⟨h1.1, h1.2.imp (fun e => h2'.trans _ _ _ e) (fun e => h2'.trans _ _ _ e)⟩
        · exact Or.inr ⟨h1.1, h2.2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact hmono h
    · have key : ∀ {z}, (JoinedBy F γ z (γ k 0) ∨ JoinedBy F γ z (γ k 1)) →
          JoinedBy (insert k F) γ z (γ k 0) := by
        rintro z (h | h)
        · exact hmono h
        · exact (hmono h).trans _ _ _ (hk.symm _ _)
      exact (key h1).trans _ _ _ ((key h2).symm _ _)

namespace IsArcSystem

/-- **Contracting finitely many curves.** In a system of arcs the curves of a finite set can be
contracted: the other curves are moved so that two of their end points become equal exactly when
the contracted curves joined them. -/
theorem exists_contract (h : IsArcSystem S γ) {F : Set ι} (hF : F.Finite) (hFS : F ⊆ S) :
    ∃ γ' : ι → ℝ → ℂ, IsArcSystem (S \ F) γ' ∧
      ∀ i ∈ S \ F, ∀ j ∈ S \ F, ∀ b c : Bool,
        γ' i (endParam b) = γ' j (endParam c) ↔
          JoinedBy F γ (γ i (endParam b)) (γ j (endParam c)) := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    refine ⟨γ, by rwa [sdiff_empty], fun i _ j _ b c => ⟨fun e => ?_, fun e => ?_⟩⟩
    · rw [e]
      exact Relation.EqvGen.refl _
    · have h0 : ∀ {x y : ℂ}, JoinedBy (∅ : Set ι) γ x y → x = y := by
        intro x y hxy
        induction hxy with
        | rel _ _ h => exact h.elim fun i hi => hi.1.elim
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact h0 e
  | @insert k F hk hF ih =>
    obtain ⟨γ₁, h₁, e₁⟩ := ih ((subset_insert k F).trans hFS)
    have hkS : k ∈ S \ F := ⟨hFS (mem_insert k F), hk⟩
    have hsub : S \ insert k F = (S \ F) \ {k} := by
      ext i
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
      tauto
    have hsub' : S \ insert k F ⊆ S \ F := sdiff_subset_sdiff_right (subset_insert k F)
    have ek0 : ∀ i ∈ S \ F, ∀ b, γ₁ i (endParam b) = γ₁ k 0 ↔
        JoinedBy F γ (γ i (endParam b)) (γ k 0) := fun i hi b => e₁ i hi k hkS b false
    have ek1 : ∀ i ∈ S \ F, ∀ b, γ₁ i (endParam b) = γ₁ k 1 ↔
        JoinedBy F γ (γ i (endParam b)) (γ k 1) := fun i hi b => e₁ i hi k hkS b true
    by_cases hne : γ₁ k 0 = γ₁ k 1
    · have hkk : JoinedBy F γ (γ k 0) (γ k 1) := (e₁ k hkS k hkS false true).1 hne
      refine ⟨γ₁, h₁.mono hsub', fun i hi j hj b c => ?_⟩
      rw [e₁ i (hsub' hi) j (hsub' hj), joinedBy_insert_iff]
      refine ⟨Or.inl, ?_⟩
      rintro (h2 | ⟨h2, h3⟩)
      · exact h2
      · have key : ∀ {z}, (JoinedBy F γ z (γ k 0) ∨ JoinedBy F γ z (γ k 1)) →
            JoinedBy F γ z (γ k 0) := by
          rintro z (h | h)
          · exact h
          · exact h.trans _ _ _ (hkk.symm _ _)
        exact (key h2).trans _ _ _ ((key h3).symm _ _)
    · obtain ⟨γ₂, h₂, e₂⟩ := h₁.exists_contract_one hkS hne
      rw [← hsub] at h₂ e₂
      refine ⟨γ₂, h₂, fun i hi j hj b c => ?_⟩
      rw [e₂ i hi j hj, e₁ i (hsub' hi) j (hsub' hj), joinedBy_insert_iff, ek0 i (hsub' hi),
        ek1 i (hsub' hi), ek0 j (hsub' hj), ek1 j (hsub' hj)]

end IsArcSystem

end FurtherNotions
