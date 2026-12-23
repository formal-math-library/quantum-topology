/-
The layers of the picture of a stack.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.StackedRow
import Canon.Lemmas.FurtherNotions.KirbyStack.PluggedRow
import Canon.Lemmas.FurtherNotions.KirbyStack.StackRows

/-!
# The layers of a stack

When the cores of the bands of two relative 2-handlebodies follow the legs of the standard form, the
picture of their stack consists of three rows of feet and of two tangles between them, the tangles
of the two pictures.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs.isStacked`: the layers of the value.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB Kirby
open FurtherNotions.KirbyPlug

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

/-- A picture without coupons in a slab may be raised. -/
theorem slabFigure_raise {C : Type*} [Category C] {a h c : ℝ} {P P' : Space → Space → Space → Prop}
    {X : C} (hP : ∀ p τ ν, p 2 ∈ Icc a (a + h) → (P (raise c p) τ ν ↔ P' p τ ν)) :
    slabFigure (a + c) h P X ∅ = slabFigure a h P' X ∅ := by
  have h1 : ∀ p, toSlab (a + c) h (raise c p) = toSlab a h p := fun p => by
    simp [toSlab]
  have h2 : ∀ p v, fderiv ℝ (toSlab (a + c) h) (raise c p) v = fderiv ℝ (toSlab a h) p v :=
    fun p v => by simp [fderiv_toSlab_apply]
  refine Prod.ext (ext fun z => ⟨?_, ?_⟩) (by simp [slabFigure])
  · rintro ⟨p, τ, ν, hp, hz, x, hx, y, hy, k, rfl⟩
    obtain ⟨p, rfl⟩ : ∃ q, p = raise c q := ⟨raise (-c) p, by
      rw [raise_raise, neg_add_cancel, raise_zero, id]⟩
    rw [raise_apply_two, add_right_comm, mem_Icc, add_le_add_iff_right, add_le_add_iff_right] at hz
    refine ⟨p, τ, ν, (hP p τ ν hz).1 hp, hz, x, hx, y, hy, k, ?_⟩
    rw [h1, h2, h2]
  · rintro ⟨p, τ, ν, hp, hz, x, hx, y, hy, k, rfl⟩
    refine ⟨raise c p, τ, ν, (hP p τ ν hz).2 hp, ?_, x, hx, y, hy, k, ?_⟩
    · rwa [raise_apply_two, add_right_comm, mem_Icc, add_le_add_iff_right, add_le_add_iff_right]
    · rw [h1, h2, h2]

namespace OneHandlebody

variable {s t r n n' N : ℕ} {V : OneHandlebody s t} {V' : OneHandlebody t r}
  {b : Fin n → ℝ × ℝ → V.region.Front} {b' : Fin n' → ℝ × ℝ → V'.region.Front}
  {ι : Fin N → AttachingMap} {u : AttachingMap → Bool → Arrow (KirbyFeet N)} {m m' : ℕ}
  {k k' : ℕ → ℕ} {w w' : ℝ}

/-- The feet of a stack stand in three rows. -/
theorem HasLegs.stack_feet (h : V.HasLegs m k w b) (h' : V'.HasLegs m' k' w' b') :
    (V.stack V').region.feet =
      rowFeet s m 0 ∪ rowFeet t m' V.height ∪ rowFeet r 0 (V.height + V'.height) := by
  have h1 : standardFeet t V.height ⊆ rowFeet t m' V.height := subset_union_left
  have h2 : rowFeet r 0 (V.height + V'.height) = standardFeet r (V.height + V'.height) := by
    simp [rowFeet]
  rw [stack_region_feet, h.region_feet, h'.region_feet, raiseFeet_union, ← rowFeet_add, zero_add,
    raiseFeet_standardFeet, add_comm V'.height, h2, union_assoc, ← union_assoc (standardFeet _ _),
    union_eq_self_of_subset_left h1, ← union_assoc]

/-- The value of the picture of a stack is stacked over the values of the two tangles between the
rows of feet. -/
theorem HasLegs.isStacked (h : V.HasLegs m k w b) (h' : V'.HasLegs m' k' w' b')
    (hu : (V.stack V').IsPlugged (cutRadius fun _ => 1) (stackBands b b') ι u)
    {D : FeetDiagram N s r} (hD : (V.stack V').IsDrawn (cutRadius fun _ => 1) (stackBands b b')
      (KirbyPlug.strands 1) u D) {A B A' B' : KirbyTangleCat} {f : A ⟶ B} {f' : A' ⟶ B'}
    (hf : ∀ {P Q : Boundary (KirbyFeet N)} (hP : P.IsCentred) (hQ : Q.IsCentred)
      (E : Diagram P Q), E.figure = slabFigure 1 (V.height - 2)
        (V.IsPicturePoint (cutRadius fun _ => 1) b) (KirbyPlug.strands 1) ∅ →
      Arrow.mk (E.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hP hQ) =
        Arrow.mk (Enlargement.incl f : (⟨A⟩ : KirbyFeet N) ⟶ ⟨B⟩))
    (hf' : ∀ {P Q : Boundary (KirbyFeet N)} (hP : P.IsCentred) (hQ : Q.IsCentred)
      (E : Diagram P Q), E.figure = slabFigure 1 (V'.height - 2)
        (V'.IsPicturePoint (cutRadius fun _ => 1) b') (KirbyPlug.strands 1) ∅ →
      Arrow.mk (E.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hP hQ) =
        Arrow.mk (Enlargement.incl f' : (⟨A'⟩ : KirbyFeet N) ⟶ ⟨B'⟩)) :
    IsStacked s (List.ofFn fun i : Fin m => k i) t (List.ofFn fun i : Fin m' => k' i) r f f'
      (eqToHom (evalObj_footBoundary s).symm ≫
        D.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist)
          (isCentred_footBoundary _ s) (isCentred_footBoundary _ r) ≫
        eqToHom (evalObj_footBoundary r)) := by
  have hfeet := h.stack_feet h'
  have hh := h.four_le_height
  have hh' := h'.four_le_height
  have hH : (V.stack V').height = V.height + V'.height := rfl
  rw [IsDrawn, picture_eq_slabFigure, hH] at hD
  obtain ⟨p₀, p₁, p₂⟩ := h.stack_followsRow h' k
  have hv := h.stack_isVerticalAt h'
  have hcp : ∀ x ∈ (V.stack V').couponMaps u, ∀ q ∈ unitSquare,
      x.1 q 2 ∈ Icc (-1 / 8 : ℝ) (5 / 8) ∨ x.1 q 2 ∈ Icc (V.height - 1 / 8) (V.height + 5 / 8) ∨
        x.1 q 2 ∈ Icc (V.height + V'.height - 1 / 8) (V.height + V'.height + 5 / 8) := by
    rintro _ ⟨φ, hφ, e, rfl⟩ q hq
    rw [hfeet] at hφ
    obtain (hφ | hφ) | hφ := hφ
    · have h1 := couponSquare_two_of_mem_rowFeet hφ e hq
      exact Or.inl ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · exact Or.inr (Or.inl (couponSquare_two_of_mem_rowFeet hφ e hq))
    · exact Or.inr (Or.inr (couponSquare_two_of_mem_rowFeet hφ e hq))
  obtain ⟨Y₁, hY₁, D₁, E₁, h₁, g₁, e₁⟩ := exists_slab_cut
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) D hD (c := 1)
    ⟨by norm_num, by linarith⟩ (hv _ (by simp)) (fun x hx q hq e => by
      rcases hcp x hx q hq with h1 | h1 | h1 <;> linarith [h1.1, h1.2])
    (isCentred_footBoundary _ s) (isCentred_footBoundary _ r)
  obtain ⟨Y₂, hY₂, D₂, E₂, h₂, g₂, e₂⟩ := exists_slab_cut
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) E₁ g₁ (c := V.height - 1)
    ⟨by linarith, by linarith⟩ (hv _ (by simp)) (fun x hx q hq e => by
      rcases hcp x hx q hq with h1 | h1 | h1 <;> linarith [h1.1, h1.2])
    hY₁ (isCentred_footBoundary _ r)
  obtain ⟨Y₃, hY₃, D₃, E₃, h₃, g₃, e₃⟩ := exists_slab_cut
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) E₂ g₂ (c := V.height + 1)
    ⟨by linarith, by linarith⟩ (hv _ (by simp)) (fun x hx q hq e => by
      rcases hcp x hx q hq with h1 | h1 | h1 <;> linarith [h1.1, h1.2])
    hY₂ (isCentred_footBoundary _ r)
  obtain ⟨Y₄, hY₄, D₄, D₅, h₄, h₅, e₄⟩ := exists_slab_cut
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) E₃ g₃
    (c := V.height + V'.height - 1)
    ⟨by linarith, by linarith⟩ (hv _ (by simp)) (fun x hx q hq e => by
      rcases hcp x hx q hq with h1 | h1 | h1 <;> linarith [h1.1, h1.2])
    hY₃ (isCentred_footBoundary _ r)
  have hsub₀ : rowFeet s m 0 ⊆ (V.stack V').region.feet :=
    hfeet ▸ subset_union_left.trans subset_union_left
  have hsub₁ : rowFeet t m' V.height ⊆ (V.stack V').region.feet :=
    hfeet ▸ subset_union_right.trans subset_union_left
  have hsub₂ : rowFeet r 0 (V.height + V'.height) ⊆ (V.stack V').region.feet :=
    hfeet ▸ subset_union_right
  obtain ⟨l₀, hl₀⟩ := hu.exists_map_eq (l := rowHandles s m 0) fun φ hφ =>
    hsub₀ (mem_rowHandles_iff.1 hφ)
  obtain ⟨l₁, hl₁⟩ := hu.exists_map_eq (l := rowHandles t m' V.height) fun φ hφ =>
    hsub₁ (mem_rowHandles_iff.1 hφ)
  obtain ⟨c', hc'⟩ := hu.exists_map_eq (l := rowHandles r 0 (V.height + V'.height)) fun φ hφ =>
    hsub₂ (mem_rowHandles_iff.1 hφ)
  obtain ⟨a, a', rfl, ha, ha'⟩ := List.map_eq_append_iff.1 hl₀
  obtain ⟨c, a'', rfl, hc, ha''⟩ := List.map_eq_append_iff.1 hl₁
  have hmap : (a ++ a' ++ c ++ a'' ++ c').map ι = rowHandles s m 0 ++ rowHandles t m' V.height ++
      rowHandles r 0 (V.height + V'.height) := by
    rw [← hl₀, ← hl₁, ← hc']
    simp
  have hoff : ∀ {q m : ℕ} {x z : ℝ} {φ : AttachingMap}, φ ∈ rowFeet q m x →
      (x + 5 / 8 < z - 1 ∨ z - 1 + 2 < x - 1 / 8) → ∀ e, ∀ q ∈ unitSquare,
        φ e (couponSquare 1 e q) 2 ∉ Icc (z - 1) (z - 1 + 2) := fun hφ hz e q hq h1 => by
    have h2 := couponSquare_two_of_mem_rowFeet hφ e hq
    rcases hz with hz | hz <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hk : ∀ (m : ℕ) (k : ℕ → ℕ), (List.ofFn fun i : Fin m => k i) = (List.range m).map k :=
    fun m k => List.ext_getElem (by simp) (by simp)
  rw [hk, hk]
  refine ⟨a, a', c, a'', c', by simpa using congrArg List.length ha,
    by simpa using congrArg List.length ha', by simpa using congrArg List.length hc,
    by simpa using congrArg List.length ha'', by simpa [rowHandles] using congrArg List.length hc',
    List.Nodup.of_map ι ?_, fun j => ?_, _, _, _, _, _, _,
    D₁.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist)
      (isCentred_footBoundary _ s) hY₁,
    D₂.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hY₁ hY₂,
    D₃.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hY₂ hY₃,
    D₄.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hY₃ hY₄,
    D₅.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hY₄
      (isCentred_footBoundary _ r), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmap]
    refine List.nodup_append'.2 ⟨List.nodup_append'.2 ⟨nodup_rowHandles _ _ _,
      nodup_rowHandles _ _ _, disjoint_rowHandles (by linarith)⟩, nodup_rowHandles _ _ _,
      List.disjoint_append_left.2 ⟨disjoint_rowHandles (by linarith),
        disjoint_rowHandles (by linarith)⟩⟩
  · have h1 : ι j ∈ (a ++ a' ++ c ++ a'' ++ c').map ι := by
      rw [hmap, List.mem_append, List.mem_append, mem_rowHandles_iff, mem_rowHandles_iff,
        mem_rowHandles_iff]
      exact hfeet.le (hu.range_eq.le (mem_range_self j))
    obtain ⟨j', hj', e⟩ := List.mem_map.1 h1
    rwa [← hu.injective e]
  · refine hu.arrow_presentedVal_row p₀ hsub₀ (fun φ hφ => ?_) _ hY₁ ?_ ha ha'
    · obtain (h1 | h1) | h1 := hfeet.le hφ
      exacts [Or.inl h1, Or.inr (hoff h1 (by right; linarith)),
        Or.inr (hoff h1 (by right; linarith))]
    · rw [h₁]
      norm_num
  · refine hf hY₁ hY₂ D₂ ?_
    rw [h₂, sub_sub, one_add_one_eq_two]
    refine (slabFigure_eq_empty fun x hx q hq h1 => ?_).trans ?_
    · rcases hcp x hx q hq with h2 | h2 | h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · refine Eq.trans (by rw [add_zero]) (slabFigure_raise (c := 0) fun p τ ν hp => ?_)
      rw [raise_zero, id]
      exact isPicturePoint_stack_iff_of_lt (by linarith [hp.2])
  · refine hu.arrow_presentedVal_row p₁ hsub₁ (fun φ hφ => ?_) hY₂ hY₃ ?_ hc ha''
    · obtain (h1 | h1) | h1 := hfeet.le hφ
      exacts [Or.inr (hoff h1 (by left; linarith)), Or.inl h1,
        Or.inr (hoff h1 (by right; linarith))]
    · rw [h₃]
      ring_nf
  · refine hf' hY₃ hY₄ D₄ ?_
    have h1 : V.height + V'.height - 1 - (V.height + 1) = V'.height - 2 := by ring
    rw [h₄, h1, add_comm V.height 1]
    refine (slabFigure_eq_empty fun x hx q hq h1 => ?_).trans
      (slabFigure_raise fun p τ ν hp => isPicturePoint_stack_raise_iff (by linarith [hp.1]))
    rcases hcp x hx q hq with h2 | h2 | h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := hu.arrow_presentedVal_row p₂ hsub₂ (fun φ hφ => ?_) hY₄
      (isCentred_footBoundary _ r) (T := D₅) ?_ (a := c') (a' := [])
      (by simpa [rowHandles] using hc') rfl
    · simpa using h1
    · obtain (h1 | h1) | h1 := hfeet.le hφ
      exacts [Or.inr (hoff h1 (by left; linarith)), Or.inr (hoff h1 (by left; linarith)),
        Or.inl h1]
    · rw [h₅]
      ring_nf
  · refine (Arrow.arrow_mk_eqToHom_comp _ _).trans ((Arrow.arrow_mk_comp_eqToHom _ _).trans ?_)
    rw [e₁, e₂, e₃, e₄]

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
