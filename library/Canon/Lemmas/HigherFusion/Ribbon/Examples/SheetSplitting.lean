import Canon.Lemmas.HigherFusion.Ribbon.Examples.Bisection

/-!
# Splitting flat pictures at separated points

Flat data near finitely many points of the gap, far apart in every coordinate in which they
differ, are cut by strips into the data near each point, so their element vanishes once those of
all these parts do.

## Main results

* `HigherFusion.GroupExample.IsNatural.squareValue_eq_zero_of_balls`: the splitting.
* `HigherFusion.exists_separation`: finitely many points are far apart for small radii.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

/-- Finitely many points are far apart, for small radii, in the coordinates in which they
differ. -/
theorem exists_separation {Z : Set (Fin 2 → ℝ)} (hZ : Z.Finite) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p ∈ Z, ∀ q ∈ Z, ∀ i, p i ≠ q i → 4 * ρ ≤ |p i - q i| := by
  refine (hZ.eventually_all).2 fun p _ => (hZ.eventually_all).2 fun q _ => eventually_all.2 fun i =>
      ?_
  by_cases hne : p i = q i
  · exact Eventually.of_forall fun _ h => absurd hne h
  · have h0 : 0 < |p i - q i| / 4 := div_pos (abs_pos.2 (sub_ne_zero.2 hne)) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h0)] with ρ hρ _
    linarith

/-- The distance of a coordinate is at most that of the points. -/
theorem abs_apply_sub_lt_of_mem_ball {x p : Fin 2 → ℝ} {ρ : ℝ} (hx : x ∈ Metric.ball p ρ)
    (i : Fin 2) : |x i - p i| < ρ :=
  lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist x p i) hx

namespace GroupExample

variable {A : Type} [AddCommGroup A] {K : Cell}

/-- Flat data near separated points have the element zero as soon as their parts near each
point have. -/
theorem IsNatural.squareValue_eq_zero_of_balls {δ : Family A K} (h : IsNatural δ)
    (Z : Finset (Fin 2 → ℝ)) {ρ : ℝ} (hρ : 0 < ρ) (hgap : ∀ p ∈ Z, p ∈ squareGap)
    (hsep : ∀ p ∈ Z, ∀ q ∈ Z, ∀ i, p i ≠ q i → 4 * ρ ≤ |p i - q i|) (D : FlatSheets K)
    (hD : D.U ⊆ ⋃ p ∈ Z, Metric.ball p ρ)
    (hpart : ∀ p ∈ Z, ∀ (V : Set (Fin 2 → ℝ)) (hV : IsOpen V) (hV' : IsOpen (D.U \ V)),
      D.U ∩ V = D.U ∩ Metric.ball p ρ → squareValue δ (D.restrict V hV hV') = 0) :
    squareValue δ D = 0 := by
  induction hn : Z.card using Nat.strong_induction_on generalizing Z D with
  | _ n ih =>
    subst hn
    by_cases hsub : ∀ p ∈ Z, ∀ q ∈ Z, p = q
    · rcases Z.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · exact h.squareValue_eq_zero_of_U_eq_empty D (subset_empty_iff.1 (by simpa using hD))
      · have hball : D.U ⊆ Metric.ball p ρ := fun x hx => by
          obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hD hx)
          rwa [hsub p hp q hq]
        refine Eq.trans ?_ (hpart p hp univ isOpen_univ (by simp)
          (by rw [inter_univ, inter_eq_left.2 hball]))
        exact squareValue_congr δ rfl (by simp [FlatSheets.restrict]) (fun _ _ => rfl)
          (fun _ _ => rfl) fun _ _ => rfl
    · push Not at hsub
      obtain ⟨p, hp, q, hq, hne⟩ := hsub
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      wlog hlt : p i < q i generalizing p q
      · exact this q hq p hp hne.symm hi.symm (lt_of_le_of_ne (not_lt.1 hlt) hi.symm)
      have hpq : 4 * ρ ≤ q i - p i := by
        have := hsep p hp q hq i hi
        rwa [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at this
      let S : Strip := ⟨i, p i + 2 * ρ, ρ / 2, by linarith,
        by linarith [(hgap p hp i).1], by linarith [(hgap q hq i).2]⟩
      have hfar : ∀ r ∈ Z, r i = p i ∨ 4 * ρ ≤ |p i - r i| := fun r hr =>
        or_iff_not_imp_left.2 fun hne' => hsep p hp r hr i (Ne.symm hne')
      -- coordinates near a point are on its side of the strip
      have hside : ∀ r ∈ Z, ∀ x ∈ Metric.ball r ρ,
          (x i < S.middle - S.width ∧ r i < S.middle) ∨
            (S.middle + S.width < x i ∧ S.middle < r i) := fun r hr x hx => by
        have hb := abs_lt.1 (abs_apply_sub_lt_of_mem_ball hx i)
        change (x i < p i + 2 * ρ - ρ / 2 ∧ r i < p i + 2 * ρ) ∨
          (p i + 2 * ρ + ρ / 2 < x i ∧ p i + 2 * ρ < r i)
        rcases hfar r hr with he | he
        · exact Or.inl ⟨by linarith, by linarith⟩
        · rcases le_abs.1 he with he | he
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
      have hcase : ∀ x ∈ D.U, x i < S.middle - S.width ∨ S.middle + S.width < x i := fun x hx => by
        obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (hD hx)
        rcases hside r hr x hxr with h' | h'
        · exact Or.inl h'.1
        · exact Or.inr h'.1
      have hw := S.width_pos
      have hopen : IsOpen (D.U \ {x | x i < S.middle}) ∧ IsOpen (D.U \ {x | S.middle < x i}) := by
        constructor
        · convert D.isOpen.inter (isOpen_lt continuous_const (continuous_apply i) :
            IsOpen {x : Fin 2 → ℝ | S.middle < x i}) using 1
          ext x
          refine and_congr_right fun hx => ?_
          rcases hcase x hx with h' | h' <;> simp only [mem_ofPred_eq] <;>
            constructor <;> intro _ <;> linarith
        · convert D.isOpen.inter (isOpen_lt (continuous_apply i) continuous_const :
            IsOpen {x : Fin 2 → ℝ | x i < S.middle}) using 1
          ext x
          refine and_congr_right fun hx => ?_
          rcases hcase x hx with h' | h' <;> simp only [mem_ofPred_eq] <;>
            constructor <;> intro _ <;> linarith
      rw [h.squareValue_eq_add D S (fun x hx => ?_) hopen.1 hopen.2]
      swap
      · rcases hcase x hx with h' | h'
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
        · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      have part : ∀ (P : ℝ → Prop) (hP : IsOpen {x : Fin 2 → ℝ | P (x i)})
          (hP' : IsOpen (D.U \ {x | P (x i)})) [DecidablePred fun r : Fin 2 → ℝ => P (r i)],
          (∀ r ∈ Z, ∀ x ∈ Metric.ball r ρ, P (x i) ↔ P (r i)) → (∃ r ∈ Z, ¬ P (r i)) →
          squareValue δ (D.restrict _ hP hP') = 0 := by
        intro P hP hP' _ hiff hout
        refine ih _ (Finset.card_lt_card (Finset.filter_ssubset.2 hout)) (Z.filter fun r => P (r i))
          (fun r hr => hgap r (Finset.mem_filter.1 hr).1)
          (fun r hr r' hr' => hsep r (Finset.mem_filter.1 hr).1 r' (Finset.mem_filter.1 hr').1)
          _ (fun x hx => ?_) (fun r hr V hV hV' he => ?_) rfl
        · obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (hD hx.1)
          exact mem_iUnion₂.2 ⟨r, Finset.mem_filter.2 ⟨hr, (hiff r hr x hxr).1 hx.2⟩, hxr⟩
        · obtain ⟨hr, hrP⟩ := Finset.mem_filter.1 hr
          have he' : D.U ∩ ({x | P (x i)} ∩ V) = D.U ∩ Metric.ball r ρ := by
            rw [← inter_assoc]
            refine he.trans (Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ?_⟩)
            exact ⟨⟨hx.1, (hiff r hr x hx.2).2 hrP⟩, hx.2⟩
          have hopen' : IsOpen (D.U \ ({x | P (x i)} ∩ V)) := by
            convert (hP'.union hV' : IsOpen ((D.U \ {x | P (x i)}) ∪
              ((D.U ∩ {x | P (x i)}) \ V))) using 1
            ext x
            simp only [mem_union, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq]
            tauto
          refine Eq.trans ?_ (hpart r hr _ (hP.inter hV) hopen' he')
          exact squareValue_congr δ rfl (inter_assoc _ _ _) (fun _ _ => rfl) (fun _ _ => rfl)
            fun _ _ => rfl
      classical
      have hl : ∀ r ∈ Z, ∀ x ∈ Metric.ball r ρ, x i < S.middle ↔ r i < S.middle := fun r hr x hx =>
          by
        rcases hside r hr x hx with h' | h' <;> constructor <;> intro <;> linarith
      have hr : ∀ r ∈ Z, ∀ x ∈ Metric.ball r ρ, S.middle < x i ↔ S.middle < r i := fun r hr x hx =>
          by
        rcases hside r hr x hx with h' | h' <;> constructor <;> intro <;> linarith
      have hql : ¬ q i < S.middle := by
        change ¬ q i < p i + 2 * ρ
        linarith
      have hpr : ¬ S.middle < p i := by
        change ¬ p i + 2 * ρ < p i
        linarith
      rw [part (fun z => z < S.middle) _ _ hl ⟨q, hq, hql⟩,
        part (fun z => S.middle < z) _ _ hr ⟨p, hp, hpr⟩, add_zero]

end GroupExample

end HigherFusion
