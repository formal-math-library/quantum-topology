/-
Connectivity of triangulations without self-folded faces, with boundary.
-/
import Canon.Lemmas.FareySet.NondegenerateFlips
import Canon.Lemmas.FareySet.CornerInduction

/-!
# Exchanges through triangulations without self-folded faces, with boundary

Two ideal triangulations without self-folded face on one Farey set are joined by diagonal
exchanges through such triangulations, up to re-indexing, boundary edges allowed. The outer edge
of a self-folded face fails to be inner only on the once-punctured monogon, which has two edges
and so no triangulation without self-folded face.

The proof lowers the highest number of self-folded faces along a chain: two exchanges that lower
this number from one triangulation are joined below it, by a square or a pentagon.

## Main results

* `GarsideBaxter.DonaldsonThomas.isInnerEdge_outer`: with more than two edges the outer edge of
  a self-folded face is inner.
* `GarsideBaxter.DonaldsonThomas.exists_reflTransGen_isFlip_nondegenerate`: the connectivity.
-/

open Relation FareySet FareySet.IdealTriangulation

namespace GarsideBaxter.DonaldsonThomas

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*} [Fintype ι]

omit [IsFareyAction G C] [Fintype ι] in
/-- As soon as there are three cusps, every edge is a side of a face. -/
theorem exists_isCorner (T : IdealTriangulation G p cusp ι) {a b v x y : C}
    (he : T.IsEdge s(a, b)) (hs : sbtw v x y) :
    ∃ c, IsCorner T.label a b c ∨ IsCorner T.label b a c := by
  obtain ⟨hne₁, hne₂, hne₃⟩ : v ≠ x ∧ x ≠ y ∧ y ≠ v :=
    ⟨by rintro rfl; exact sbtw_irrefl_left hs, by rintro rfl; exact sbtw_irrefl_right hs,
      by rintro rfl; exact sbtw_irrefl_left_right hs⟩
  obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
    by_contra! hall
    rcases eq_or_ne v a with e | e
    · subst e
      exact hne₂ ((hall x hne₁.symm).trans (hall y hne₃).symm)
    rcases eq_or_ne x a with e' | e'
    · exact hne₃ ((hall y (e' ▸ hne₂.symm)).trans (hall v e).symm)
    · exact hne₁ ((hall v e).trans (hall x e').symm)
  have hside : sbtw a c b ∨ sbtw b c a := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
    have := hbot c
    have := hbot b
    have := he.ne
    simp only [hL] at *
    grind
  rcases hside with hc | hc
  · obtain ⟨z, hz, h1, h2⟩ := T.exists_face he hc
    exact ⟨z, .inr ⟨hz.cyclic_right, T.isEdge_comm.mp he, h1, h2⟩⟩
  · obtain ⟨z, hz, h1, h2⟩ := T.exists_face (T.isEdge_comm.mp he) hc
    exact ⟨z, .inl ⟨hz.cyclic_right, he, h1, h2⟩⟩

omit [Fintype ι] in
/-- If the outer edge of a self-folded face is a boundary edge, it and the inner edge are the only
edges. -/
theorem eq_or_eq_of_not_isInnerEdge (T : IdealTriangulation G p cusp ι) {i l : ι} {v x y : C}
    (h : (v, x, y) ∈ T.cornerSet i i) (hl : T.label s(x, y) = some l) (hout : ¬T.IsInnerEdge l)
    (j : ι) : j = i ∨ j = l := by
  obtain ⟨hs, hvx, hvy, -⟩ := T.mem_cornerSet_iff.mp h
  simp only [IdealTriangulation.IsInnerEdge, not_forall, not_exists] at hout
  obtain ⟨a₀, b₀, hab₀, hempty⟩ := hout
  -- the outer edge has no face on one of its sides
  have hone : ∀ {a b c c' : C}, T.label s(a, b) = some l → sbtw a c b → sbtw b c' a → False := by
    intro a b c c' hab hc hc'
    obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hab₀ hab
    · refine hempty (g⁻¹ • c) ?_
      have := (sbtw_smul_iff g⁻¹).mpr hc
      rwa [← g1, ← g2, inv_smul_smul, inv_smul_smul] at this
    · refine hempty (g⁻¹ • c') ?_
      have := (sbtw_smul_iff g⁻¹).mpr hc'
      rwa [← g1, ← g2, inv_smul_smul, inv_smul_smul] at this
  let P : C → C → C → Prop := fun a b c =>
    (T.label s(a, b) = some i ∨ T.label s(a, b) = some l) ∧
      (T.label s(b, c) = some i ∨ T.label s(b, c) = some l) ∧
      (T.label s(c, a) = some i ∨ T.label s(c, a) = some l)
  have hyv : T.label s(y, v) = some i := by rwa [Sym2.eq_swap]
  have hA : IsCorner T.label v x y :=
    ⟨hs, T.isEdge_of_label_eq_some hvx, T.isEdge_of_label_eq_some hl,
      T.isEdge_of_label_eq_some hyv⟩
  have hP : ∀ {a b c : C}, IsCorner T.label a b c → P a b c := fun hc =>
    T.forall_isCorner hA (P := P) ⟨.inl hvx, .inr hl, .inl hyv⟩
      (fun a b c _ hp => ⟨hp.2.1, hp.2.2, hp.1⟩) (fun a b c z hab hba hp => ?_) hc
  · obtain ⟨u, hu⟩ := T.exists_label_eq j
    induction u using Sym2.ind with
    | _ a b =>
      obtain ⟨c, hc | hc⟩ := exists_isCorner T (T.isEdge_of_label_eq_some hu) hs
      · rcases (hP hc).1 with e | e <;> rw [hu, Option.some_inj] at e <;> simp [e]
      · rcases (hP hc).1 with e | e <;> rw [Sym2.eq_swap, hu, Option.some_inj] at e <;> simp [e]
  rcases hp.1 with hab' | hab'
  · have hba' : T.label s(b, a) = some i := by rwa [Sym2.eq_swap]
    obtain ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ :=
      label_of_mem_cornerSet_self h hl hba.1 hba' hba.2.2.1 hba.2.2.2
    · exact ⟨.inl hba', .inr e1, .inl e2⟩
    · exact ⟨.inl hba', .inl e1, .inr e2⟩
  · -- the faces `a b c` and `b a z` lie on the two sides of an edge `l`
    exact (hone hab' hba.1.cyclic_left hab.1.cyclic_left).elim

/-- With more than two edges the outer edge of a self-folded face is inner. -/
theorem isInnerEdge_outer (hcard : 2 < Fintype.card ι) (T : IdealTriangulation G p cusp ι) {i l : ι}
    {v x y : C}
    (h : (v, x, y) ∈ T.cornerSet i i) (hl : T.label s(x, y) = some l) : T.IsInnerEdge l := by
  classical
  by_contra hout
  have : (Finset.univ : Finset ι) ⊆ {i, l} := fun j _ => by
    rcases eq_or_eq_of_not_isInnerEdge T h hl hout j with rfl | rfl <;> simp
  have := (Finset.card_le_card this).trans Finset.card_le_two
  rw [Finset.card_univ] at this
  omega

omit [IsFareyAction G C] in
/-- A triangulation without self-folded face has at least three edges, if another has a face. -/
theorem two_lt_card (T A : IdealTriangulation G p cusp ι) (hT : ∀ i, T.cornerCount i i = 0)
    {i : ι} {v x y : C} (h : (v, x, y) ∈ A.cornerSet i i) :
    2 < Fintype.card ι := by
  classical
  obtain ⟨hs, -, -, -⟩ := A.mem_cornerSet_iff.mp h
  obtain ⟨u, hu⟩ := T.exists_label_eq i
  induction u using Sym2.ind with
  | _ a b =>
    have he : T.IsEdge s(a, b) := T.isEdge_of_label_eq_some hu
    obtain ⟨r, s, t, ⟨hrst, hrs, hst, htr⟩⟩ : ∃ r s t, IsCorner T.label r s t := by
      obtain ⟨c, hc | hc⟩ := exists_isCorner T (T.isEdge_of_label_eq_some hu) hs
      exacts [⟨a, b, c, hc⟩, ⟨b, a, c, hc⟩]
    obtain ⟨j₁, e₁⟩ := T.isEdge_iff_exists.mp hrs
    obtain ⟨j₂, e₂⟩ := T.isEdge_iff_exists.mp hst
    obtain ⟨j₃, e₃⟩ := T.isEdge_iff_exists.mp htr
    have hempty := fun j => T.cornerSet_self_eq_empty (hT j)
    have mem : ∀ {a b c : C} {j k : ι}, sbtw a b c → T.label s(a, b) = some j →
        T.label s(c, a) = some k → T.IsEdge s(b, c) → j ≠ k := by
      rintro a b c j k h₁ h₂ h₃ h₄ rfl
      exact (Set.eq_empty_iff_forall_notMem.mp (hempty j)) (a, b, c)
        (T.mem_cornerSet_iff.mpr ⟨h₁, h₂, by rwa [Sym2.eq_swap], h₄⟩)
    have n₁ := mem hrst e₁ e₃ hst
    have n₂ := mem hrst.cyclic_left e₂ e₁ htr
    have n₃ := mem hrst.cyclic_right e₃ e₂ hrs
    exact lt_of_lt_of_le (b := ({j₁, j₂, j₃} : Finset ι).card)
      (by simp [n₁, n₂.symm, n₃.symm]) (Finset.card_le_univ _)

/-- `IsJoinedBelow k A B`: a chain of diagonal exchanges through triangulations with at most `k`
self-folded faces leads from `A` to a re-indexing of `B`. -/
private def IsJoinedBelow (k : ℕ) (A B : IdealTriangulation G p cusp ι) : Prop :=
  ∃ σ : Equiv.Perm ι, ReflTransGen (fun X Y : IdealTriangulation G p cusp ι =>
    (∃ α, X.IsFlip Y α) ∧
    (∑ i, X.cornerCount i i) ≤ k ∧ (∑ i, Y.cornerCount i i) ≤ k) A (B.reindex σ)

omit [IsFareyAction G C] in
/-- Joining below a bound is transitive. -/
private theorem IsJoinedBelow.trans {k : ℕ} {A B D : IdealTriangulation G p cusp ι}
    (h : IsJoinedBelow k A B) (h' : IsJoinedBelow k B D) : IsJoinedBelow k A D := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  refine ⟨τ * σ, hσ.trans ?_⟩
  rw [← reindex_reindex]
  refine ReflTransGen.lift (fun X : IdealTriangulation G p cusp ι => X.reindex σ) ?_ _ _ hτ
  rintro X Y ⟨⟨α, hα⟩, hX, hY⟩
  exact ⟨⟨_, hα.reindex σ⟩, by rwa [sum_cornerCount_self_reindex],
    by rwa [sum_cornerCount_self_reindex]⟩

omit [IsFareyAction G C] in
/-- Joining below a bound is reflexive. -/
private theorem IsJoinedBelow.refl {k : ℕ} (A : IdealTriangulation G p cusp ι) :
    IsJoinedBelow k A A :=
  ⟨1, by simpa only [reindex_one] using ReflTransGen.refl⟩

omit [IsFareyAction G C] in
/-- One flip between triangulations below the bound joins them. -/
private theorem IsJoinedBelow.single {k : ℕ} {A B : IdealTriangulation G p cusp ι} {α : ι}
    (h : A.IsFlip B α)
    (hA : (∑ i, A.cornerCount i i) ≤ k) (hB : (∑ i, B.cornerCount i i) ≤ k) :
    IsJoinedBelow k A B :=
  ⟨1, by rw [reindex_one]; exact .single ⟨⟨α, h⟩, hA, hB⟩⟩

omit [IsFareyAction G C] in
/-- A flip up to names between triangulations below the bound joins them. -/
private theorem IsJoinedBelow.of_adjacent {k : ℕ} {X Y : IdealTriangulation G p cusp ι}
    {σ : Equiv.Perm ι}
    (h : Y = X.reindex σ ∨ ∃ l, Y.IsFlip (X.reindex σ) l)
    (hX : (∑ i, X.cornerCount i i) ≤ k) (hY : (∑ i, Y.cornerCount i i) ≤ k) :
    IsJoinedBelow k Y X := by
  refine ⟨σ, ?_⟩
  rcases h with rfl | ⟨l, hl⟩
  · exact .refl
  · exact .single ⟨⟨l, hl⟩, hY, by rwa [sum_cornerCount_self_reindex]⟩

/-- Two exchanges that lower the number of self-folded faces from `k + 1` end at triangulations
joined below it. -/
private theorem isJoinedBelow_of_peak {k : ℕ} {B T₁ T₂ : IdealTriangulation G p cusp ι} {α β : ι}
    (hB : (∑ i, B.cornerCount i i) ≤ k + 1) (hα : B.IsFlip T₁ α) (hβ : B.IsFlip T₂ β)
    (hlt : (∑ i, T₁.cornerCount i i) < ∑ i, B.cornerCount i i)
    (hlt' : (∑ i, T₂.cornerCount i i) < ∑ i, B.cornerCount i i) : IsJoinedBelow k T₁ T₂ := by
  by_cases hne : β = α
  · subst hne
    obtain rfl := hα.unique hβ
    exact .refl _
  obtain ⟨X, Y, σ, hX, hY, hXY⟩ := hα.exists_isFlip_adjacent hlt hβ hne
  have h₁ := hα.sum_cornerCount_self_lt_of_lt hlt hβ hne hX
  have h₂ := hβ.sum_cornerCount_self_lt_of_lt hlt' hα (Ne.symm hne) hY
  exact ((IsJoinedBelow.single hY (by omega) (by omega)).trans
    (.of_adjacent hXY (by omega) (by omega))).trans
      (.single hX.symm (by omega) (by omega))

variable (hfold : ∀ (A : IdealTriangulation G p cusp ι) (i l : ι) (v x y : C),
  (v, x, y) ∈ A.cornerSet i i → A.label s(x, y) = some l → A.IsInnerEdge l)
include hfold

/-- A triangulation with a self-folded face has an exchange that lowers their number. -/
private theorem exists_lower {A : IdealTriangulation G p cusp ι} (h : 0 < ∑ i, A.cornerCount i i) :
    ∃ (α : ι) (A' : IdealTriangulation G p cusp ι), A.IsFlip A' α ∧
      (∑ i, A'.cornerCount i i) < ∑ i, A.cornerCount i i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨⟨v, x, y⟩, hp⟩ : (A.cornerSet i i).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun e => hi (by simp [cornerCount, e])
  obtain ⟨l, hl⟩ := A.isEdge_iff_exists.mp (A.mem_cornerSet_iff.mp hp).2.2.2
  obtain ⟨A', hf⟩ := A.exists_isFlip_of_isInnerEdge (hfold A i l v x y hp hl)
    (cornerCount_self_eq_zero_of_mem_cornerSet_self hp hl)
  exact ⟨l, A', hf, hf.sum_cornerCount_self_lt_iff.mpr ⟨i, v, x, y, hp, hl⟩⟩

/-- A chain may avoid its highest level. -/
private theorem IsJoinedBelow.lower {k : ℕ} {T U : IdealTriangulation G p cusp ι}
    (h : IsJoinedBelow (k + 1) T U)
    (hT : (∑ i, T.cornerCount i i) ≤ k) (hU : (∑ i, U.cornerCount i i) ≤ k) :
    IsJoinedBelow k T U := by
  obtain ⟨σ, hσ⟩ := h
  suffices key : ∀ W, ReflTransGen (fun X Y : IdealTriangulation G p cusp ι => (∃ α, X.IsFlip Y α) ∧
      (∑ i, X.cornerCount i i) ≤ k + 1 ∧ (∑ i, Y.cornerCount i i) ≤ k + 1) T W →
      ((∑ i, W.cornerCount i i) ≤ k → IsJoinedBelow k T W) ∧
      ∀ (β : ι) (W' : IdealTriangulation G p cusp ι), k < ∑ i, W.cornerCount i i → W.IsFlip W' β →
        (∑ i, W'.cornerCount i i) < ∑ i, W.cornerCount i i → IsJoinedBelow k T W' by
    obtain ⟨τ, hτ⟩ := (key _ hσ).1 (by rwa [sum_cornerCount_self_reindex])
    exact ⟨σ * τ, by rwa [← reindex_reindex]⟩
  intro W hW
  induction hW with
  | refl => exact ⟨fun _ => .refl _, fun β W' hk => absurd hT hk.not_ge⟩
  | @tail A B _ hAB ih =>
    obtain ⟨⟨γ, hγ⟩, hA, hB⟩ := hAB
    rcases Nat.lt_or_ge k (∑ i, A.cornerCount i i) with hAk | hAk
    · obtain ⟨α, T₁, hα, hlt⟩ := exists_lower hfold (A := A) (by omega)
      refine ⟨fun hBk => ih.2 γ B hAk hγ (by omega), fun β W' hBk hβ hlt' => ?_⟩
      have hne : γ ≠ α := by
        rintro rfl
        obtain rfl := hα.unique hγ
        omega
      obtain ⟨X, Y, τ, hX, hY, hXY⟩ := hα.exists_isFlip_adjacent hlt hγ hne
      have h₁ := hα.sum_cornerCount_self_lt_of_lt hlt hγ hne hX
      have h₂ := hα.sum_cornerCount_self_le_of_eq hlt hγ hne (by omega) hY
      exact (((ih.2 α T₁ hAk hα hlt).trans (.single hY (by omega) (by omega))).trans
        (.of_adjacent hXY (by omega) (by omega))).trans
          (isJoinedBelow_of_peak hB hX hβ h₁ hlt')
    · refine ⟨fun hBk => (ih.1 hAk).trans (.single hγ hAk hBk), fun β W' hBk hβ hlt' => ?_⟩
      exact (ih.1 hAk).trans (isJoinedBelow_of_peak hB hγ.symm hβ (by omega) hlt')

omit hfold in
/-- **Connectivity without self-folded faces.** Any two triangulations without self-folded face
are joined, up to re-indexing, by diagonal exchanges through triangulations without self-folded
face. -/
theorem exists_reflTransGen_isFlip_nondegenerate (T U : IdealTriangulation G p cusp ι)
    (hT : ∀ i, T.cornerCount i i = 0) (hU : ∀ i, U.cornerCount i i = 0) :
    ∃ σ : Equiv.Perm ι, ReflTransGen (fun A B : IdealTriangulation G p cusp ι =>
      (∃ i, A.IsFlip B i) ∧ (∀ i, A.cornerCount i i = 0) ∧ ∀ i, B.cornerCount i i = 0)
      T (U.reindex σ) := by
  have hfold : ∀ (A : IdealTriangulation G p cusp ι) (i l : ι) (v x y : C),
      (v, x, y) ∈ A.cornerSet i i → A.label s(x, y) = some l → A.IsInnerEdge l :=
    fun A _ _ _ _ _ h hl => isInnerEdge_outer (two_lt_card T A hT h) A h hl
  obtain ⟨τ, hτ⟩ := exists_reflTransGen_isFlip T U
  obtain ⟨k, hk⟩ : ∃ k, IsJoinedBelow k T U := by
    suffices ∀ W, ReflTransGen (fun A B : IdealTriangulation G p cusp ι => ∃ i, A.IsFlip B i) T W →
        ∃ k, ReflTransGen (fun X Y : IdealTriangulation G p cusp ι => (∃ α, X.IsFlip Y α) ∧
          (∑ i, X.cornerCount i i) ≤ k ∧ (∑ i, Y.cornerCount i i) ≤ k) T W by
      obtain ⟨k, hk⟩ := this _ hτ
      exact ⟨k, τ, hk⟩
    intro W hW
    induction hW with
    | refl => exact ⟨0, .refl⟩
    | @tail A B _ hAB ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + (∑ i, A.cornerCount i i) + ∑ i, B.cornerCount i i,
        (ReflTransGen.mono (fun X Y h => ⟨h.1, by omega, by omega⟩) _ _ hk).tail
          ⟨hAB, by omega, by omega⟩⟩
  have hT0 := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => hT i
  have hU0 := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => hU i
  induction k with
  | zero =>
    obtain ⟨σ, hσ⟩ := hk
    refine ⟨σ, ReflTransGen.mono (fun X Y h => ⟨h.1, ?_, ?_⟩) _ _ hσ⟩ <;> intro i
    · exact Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp h.2.1) i (Finset.mem_univ i)
    · exact Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp h.2.2) i (Finset.mem_univ i)
  | succ k ih => exact ih (hk.lower hfold (by omega) (by omega))

end GarsideBaxter.DonaldsonThomas
