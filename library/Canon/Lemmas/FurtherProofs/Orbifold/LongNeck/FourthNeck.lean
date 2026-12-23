/-
The fourth neck of a manifold which consists of three pieces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Before
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ThreePieces

/-!
# The fourth neck

Three pieces are joined in two long necks: the first two pieces, and then the third one.  The last
two pieces are joined in the same neck, too.  Then there is a neck in which the first piece is
joined to them.  On the third piece its time is constant.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.IsRow A B C D`: three pieces in a row, with four necks.

## Main results

* `FurtherProofs.Orbifold.LongNeck.exists_isRow`: **the fourth neck.**
* `FurtherProofs.Orbifold.LongNeck.IsRow.isThreePieces`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

/-- Two partial homeomorphisms which agree where both are defined, and whose inverses do so. -/
private theorem exists_union {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e₁ e₂ : OpenPartialHomeomorph X Y) (heq : ∀ x ∈ e₁.source, x ∈ e₂.source → e₁ x = e₂ x)
    (himg : ∀ y ∈ e₁.target, y ∈ e₂.target → e₁.symm y ∈ e₂.source) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = e₁.source ∪ e₂.source ∧
      e.target = e₁.target ∪ e₂.target ∧ EqOn e e₁ e₁.source ∧ EqOn e e₂ e₂.source := by
  classical
  have hf₁ : EqOn (e₁.source.piecewise e₁ e₂) e₁ e₁.source := piecewise_eqOn _ _ _
  have hf₂ : EqOn (e₁.source.piecewise e₁ e₂) e₂ e₂.source := fun x hx => by
    by_cases hx₁ : x ∈ e₁.source
    · exact (hf₁ hx₁).trans (heq x hx₁ hx)
    · exact piecewise_eq_of_notMem _ _ _ hx₁
  have hg₁ : EqOn (e₁.target.piecewise e₁.symm e₂.symm) e₁.symm e₁.target := piecewise_eqOn _ _ _
  have hg₂ : EqOn (e₁.target.piecewise e₁.symm e₂.symm) e₂.symm e₂.target := fun y hy => by
    by_cases hy₁ : y ∈ e₁.target
    · have h1 := himg y hy₁ hy
      have h2 := heq _ (e₁.map_target hy₁) h1
      rw [e₁.right_inv hy₁] at h2
      rw [hg₁ hy₁, ← e₂.left_inv h1, ← h2]
    · exact piecewise_eq_of_notMem _ _ _ hy₁
  refine ⟨{ toFun := e₁.source.piecewise e₁ e₂
            invFun := e₁.target.piecewise e₁.symm e₂.symm
            source := e₁.source ∪ e₂.source
            target := e₁.target ∪ e₂.target
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := e₁.open_source.union e₂.open_source
            open_target := e₁.open_target.union e₂.open_target
            continuousOn_toFun := (e₁.continuousOn.congr hf₁).union_of_isOpen
              (e₂.continuousOn.congr hf₂) e₁.open_source e₂.open_source
            continuousOn_invFun := (e₁.continuousOn_symm.congr hg₁).union_of_isOpen
              (e₂.continuousOn_symm.congr hg₂) e₁.open_target e₂.open_target },
    rfl, rfl, hf₁, hf₂⟩
  · rintro x (hx | hx)
    · exact .inl (hf₁ hx ▸ e₁.map_source hx)
    · exact .inr (hf₂ hx ▸ e₂.map_source hx)
  · rintro y (hy | hy)
    · exact .inl (hg₁ hy ▸ e₁.map_target hy)
    · exact .inr (hg₂ hy ▸ e₂.map_target hy)
  · rintro x (hx | hx)
    · rw [hf₁ hx, hg₁ (e₁.map_source hx), e₁.left_inv hx]
    · rw [hf₂ hx, hg₂ (e₂.map_source hx), e₂.left_inv hx]
  · rintro y (hy | hy)
    · rw [hg₁ hy, hf₁ (e₁.map_target hy), e₁.right_inv hy]
    · rw [hg₂ hy, hf₂ (e₂.map_target hy), e₂.right_inv hy]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I L]
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I R]
  {T : MetricFrame I M 4} {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {s σ : L → ℝ} {s' : R → ℝ} {τ : M → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {hε : ∀ k, ε k * ε k = 1}
  {e : ∀ k, F'.EndAt (N k) (ε k)} {e' : ∀ k, F.EndAt (N k) (ε k)}

/-- The time on ends of the left half which do not run through the neck. -/
private theorem time_outer (hσ : IsEndTime (fun k => ((e k).toEnd (hε k)).toEnd) σ)
    (hτ : IsEndTime (fun k => ((e' k).toEnd (hε k)).toEnd) τ)
    (he : ∀ k p, 0 < ε k * p.1 → (e' k).map p = X.left ((e k).map p))
    (hs : ∀ k, ∀ x ∈ (e k).map.target, s x = -1) :
    (∀ x ∈ X.left.source, τ (X.left x) = σ x) ∧ ∀ x ∈ X.right.source, τ (X.right x) = -1 := by
  have hr := X.pos
  have h1 (k : κ) {x : M} (hx : x ∈ (e' k).map.target) :
      ∃ p, 0 < ε k * p.1 ∧ (e' k).map p = x :=
    ⟨_, ((e' k).mem_source_map _).1 ((e' k).map.map_target hx), (e' k).map.right_inv hx⟩
  have h2 (k : κ) {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : (e k).map p ∈ (e k).map.target :=
    (e k).map.map_source (((e k).mem_source_map p).2 hp)
  have h3 (k : κ) {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : s ((e k).map p) < 2 * r := by
    linarith [hs k _ (h2 k hp)]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h : x ∈ ⋃ k, (e k).map.target
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (e k).map.source, (e k).map p = x :=
        ⟨_, (e k).map.map_target hk, (e k).map.right_inv hk⟩
      have hp' := ((e k).mem_source_map p).1 hp
      rw [← he k p hp']
      exact (hτ.apply_map k p (((e' k).mem_source_map p).2 hp')).trans (hσ.apply_map k p hp).symm
    · refine (hτ.eq_neg_one _ fun h' => h ?_).trans (hσ.eq_neg_one x h).symm
      obtain ⟨k, hk⟩ := mem_iUnion.1 h'
      obtain ⟨p, hp, h4⟩ := h1 k hk
      rw [he k p hp] at h4
      rw [← X.left.injOn (X.isNeckHalf_left.source_eq.superset (h3 k hp)) hx h4]
      exact mem_iUnion.2 ⟨k, h2 k hp⟩
  · refine hτ.eq_neg_one _ fun h' => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 h'
    obtain ⟨p, hp, h4⟩ := h1 k hk
    have h5 := X.isNeckHalf_left.apply_eq _ (h3 k hp)
    have h6 : s' x < 2 * r := X.isNeckHalf_right.source_eq.subset hx
    have h7 := X.isNeckHalf_right.apply_eq x h6
    rw [← he k p hp, h4, hs k _ (h2 k hp)] at h5
    linarith

end Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {M₁₂ : Type*} [TopologicalSpace M₁₂] [OrbifoldSpace I M₁₂]
  {M₂₃ : Type*} [TopologicalSpace M₂₃] [OrbifoldSpace I M₂₃]
  {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [OrbifoldSpace I M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [OrbifoldSpace I M₃]
  {T : MetricFrame I M 4} {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4}
  {T₁ : MetricFrame I M₁ 4} {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4}
  {F : QuaternionBundle T} {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃}
  {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ}

/-- Three pieces in a row.  The neck `B` joins the first two, and `A` joins the third one to them.
The neck `D` joins the last two, and `C` joins the first one to them.  The whole halves of the four
necks fit together. -/
structure IsRow (A : LongNeck T₁₂ u T₃ s₃ T b) (B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a)
    (C : LongNeck T₁ s₁ T₂₃ v T a) (D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b) : Prop where
  left_left : ∀ x ∈ B.left.source, u (B.left x) ≤ 0 ∧ A.left (B.left x) = C.left x
  right_right : ∀ x ∈ D.right.source, v (D.right x) ≤ 0 ∧ C.right (D.right x) = A.right x
  time_left : ∀ x ∈ B.right.source, u (B.right x) = t₂ x
  time_right : ∀ x ∈ D.left.source, v (D.left x) = s₂ x
  left_right : ∀ x ∈ B.right.source, x ∈ D.left.source → A.left (B.right x) = C.right (D.left x)

/-- The times on the earlier neck. -/
private theorem time_eq {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
    {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b}
    (h₁ : ∀ x ∈ B.left.source, A.left (B.left x) = C.left x)
    (hu : ∀ x ∈ B.right.source, u (B.right x) = t₂ x)
    (hv : ∀ x ∈ D.left.source, v (D.left x) = s₂ x)
    (h₂ : ∀ x ∈ B.right.source, x ∈ D.left.source → A.left (B.right x) = C.right (D.left x))
    {x : M₁₂} (hx : x ∈ A.left.source) : C.time (A.left x) = B.time x := by
  rcases lt_or_ge (B.time x) a with h | h
  · have h1 : x ∈ B.left.target := B.isNeckHalf_left.target_eq.superset h
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ B.left.source, B.left z = x :=
      ⟨_, B.left.map_target h1, B.left.right_inv h1⟩
    have h2 := B.isNeckHalf_left.source_eq.subset hz
    rw [h₁ z hz, C.isNeckHalf_left.apply_eq z h2, B.isNeckHalf_left.apply_eq z h2]
  · have h1 : x ∈ B.right.target :=
      B.isNeckHalf_right.target_eq.superset (show -B.time x < a by linarith [B.pos])
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ B.right.source, B.right z = x :=
      ⟨_, B.right.map_target h1, B.right.right_inv h1⟩
    have h2 := B.isNeckHalf_right.source_eq.subset hz
    have h3 : z ∈ D.left.source := D.isNeckHalf_left.source_eq.superset
      (show t₂ z < 2 * b from hu z hz ▸ A.isNeckHalf_left.source_eq.subset hx)
    have h4 := C.isNeckHalf_right.apply_eq (D.left z) (by rwa [hv z h3])
    rw [h₂ z hz h3]
    linarith [B.isNeckHalf_right.apply_eq z h2, hv z h3]

/-- Sections are cut into three parts in both ways. -/
theorem IsRow.isThreePieces {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
    {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b} (h : IsRow A B C D) :
    IsThreePieces A B C D := by
  have ha := B.pos
  have hb := A.pos
  have mA (x : M₁₂) : x ∈ A.left.source ↔ u x < 2 * b := Set.ext_iff.1 A.isNeckHalf_left.source_eq x
  have mC (x : M₂₃) : x ∈ C.right.source ↔ v x < 2 * a :=
    Set.ext_iff.1 C.isNeckHalf_right.source_eq x
  have hBC (x : M₁) : x ∈ B.left.source ↔ x ∈ C.left.source := by
    rw [B.isNeckHalf_left.source_eq, C.isNeckHalf_left.source_eq]
  have hAD (x : M₃) : x ∈ A.right.source ↔ x ∈ D.right.source := by
    rw [A.isNeckHalf_right.source_eq, D.isNeckHalf_right.source_eq]
  refine ⟨fun y hy => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    h.left_right, fun x => time_eq (fun x hx => (h.left_left x hx).2) h.time_left h.time_right
      h.left_right, fun x hx => ?_⟩
  · have h' : y ∈ C.left.target := not_not.1 fun h => hy (C.isSharedCutoff.symm.eq_zero h)
    obtain ⟨h1, h2⟩ := h.left_left _ ((hBC _).2 (C.left.map_target h'))
    rw [C.left.right_inv h'] at h2
    rw [← h2, A.isNeckHalf_left.apply_eq _ (by linarith)]
    exact PropertyP.neckLeft_eq_one (by rw [div_le_iff₀ hb]; linarith)
  · have h' := (hBC _).2 (not_not.1 fun h => hx (C.isSharedCutoff.eq_zero h))
    exact ⟨(mA _).2 (by linarith [(h.left_left x h').1]), (h.left_left x h').2⟩
  · have h' := (hAD _).1 (not_not.1 fun h => hx (A.swap.isSharedCutoff.eq_zero h))
    exact ⟨(mC _).2 (by linarith [(h.right_right x h').1]), (h.right_right x h').2⟩
  · rw [mA, D.isNeckHalf_left.source_eq, h.time_left x hx]
    rfl
  · rw [mC, B.isNeckHalf_right.source_eq, h.time_right x hx]
    rfl
  · exact neg_injective (time_eq (A := C.swap) (B := D.swap) (C := A.swap) (D := B.swap)
      (fun x hx => (h.right_right x hx).2) h.time_right h.time_left
      (fun x hx hx' => (h.left_right x hx' hx).symm) hx)

/-- Each point is on one of the halves. -/
theorem exists_eq (X : LongNeck T₁ s₁ T₂ s₂ T b) (y : M) :
    (∃ x ∈ X.left.source, X.left x = y) ∨ ∃ x ∈ X.right.source, X.right x = y := by
  rcases lt_or_ge (X.time y) b with h | h
  · have hy := X.isNeckHalf_left.target_eq.superset h
    exact .inl ⟨_, X.left.map_target hy, X.left.right_inv hy⟩
  · have hy : y ∈ X.right.target :=
      X.isNeckHalf_right.target_eq.superset (show -X.time y < b by linarith [X.pos])
    exact .inr ⟨_, X.right.map_target hy, X.right.right_inv hy⟩

/-- The time on the neck `B` as a function on the whole manifold. -/
private theorem exists_isNeckTime {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
    (h : ∀ x, 0 < u x → B.time x = a + 1) : ∃ τ, T.IsNeckTime τ ∧
      (∀ x ∈ A.left.source, τ (A.left x) = B.time x) ∧
        ∀ x ∈ A.right.source, τ (A.right x) = a + 1 := by
  classical
  set τ : M → ℝ := A.left.target.piecewise (B.time ∘ A.left.symm) fun _ => a + 1 with hτ
  have h1 (x) (hx : x ∈ A.left.source) : τ (A.left x) = B.time x := by
    rw [hτ, piecewise_eq_of_mem _ _ _ (A.left.map_source hx), comp_apply, A.left.left_inv hx]
  have h2 (x) (hx : x ∈ A.right.source) : τ (A.right x) = a + 1 := by
    by_cases h3 : A.right x ∈ A.left.target
    · rw [hτ, piecewise_eq_of_mem _ _ _ h3]
      refine h _ ?_
      have h4 : s₃ x < 2 * b := A.isNeckHalf_right.source_eq.subset hx
      have h5 := A.isNeckHalf_right.apply_eq x h4
      have h6 := A.isNeckHalf_left.apply_eq _ (A.isNeckHalf_left.source_eq.subset
        (A.left.map_target h3))
      rw [A.left.right_inv h3] at h6
      linarith
    · rw [hτ, piecewise_eq_of_notMem _ _ _ h3]
  have h4 {x : M₃} (hx : x ∈ A.right.source) : τ =ᶠ[𝓝 (A.right x)] fun _ => a + 1 := by
    filter_upwards [A.right.open_target.mem_nhds (A.right.map_source hx)] with y hy
    rw [← A.right.right_inv hy, h2 _ (A.right.map_target hy)]
  have h3 {x : M₁₂} (hx : x ∈ A.left.source) : τ ∘ A.left =ᶠ[𝓝 x] B.time := by
    filter_upwards [A.left.open_source.mem_nhds hx] with z hz using h1 z hz
  have h5 : IsSmoothFunction I τ := isSmoothFunction_iff.2 fun y => by
    obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := A.exists_eq y
    · exact (A.isNeckHalf_left.toIsIdentification.isSmoothFunctionAt_comp_iff hx).1
        ((B.isNeckTime.contMDiff.isSmoothFunctionAt x).congr_of_eventuallyEq (h3 hx))
    · exact ((isSmoothFunction_const (a + 1)).isSmoothFunctionAt _).congr_of_eventuallyEq (h4 hx)
  refine ⟨τ, ⟨h5, fun y => ?_⟩, h1, h2⟩
  obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := A.exists_eq y
  · refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (B.isNeckTime.sum_sq_frameDeriv_le x)
    rw [← A.isNeckHalf_left.toIsIdentification.frameDeriv_comp hx i (h5.isDiffFunctionAt _),
      T₁₂.frameDeriv_congr i (h3 hx)]
  · refine (Finset.sum_eq_zero fun i _ => ?_).trans_le zero_le_one
    rw [T.frameDeriv_congr i (h4 hx), T.frameDeriv_fun_const]
    exact zero_pow two_ne_zero

variable [I.Boundaryless] {η η' κ κ' : Type*} {K : η → SliceDatum J}
  {K' : η' → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- **The fourth neck.**  Let the neck `B` join the first two of three pieces, let `A` join the
third one to them, and let `D` join the last two pieces.  Then the first piece is joined to them in
a neck. -/
theorem exists_isRow {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
    {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b}
    {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
    {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
    {W₂₃ : F₂₃.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
    {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
    {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
    (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
    (hB : B.JoinsEnds F₁₂ W₁ W₂.swap) (hB' : B.HasOuterEnds W₁ W₂.swap W₁₂.swap)
    (hD : D.JoinsEnds F₂₃ W₂ W₃) (hD' : D.HasOuterEnds W₂ W₃ W₂₃)
    (hv : IsEndTime (fun k => (W₂₃.toEnd (.inl k)).toEnd) v) :
    ∃ C : LongNeck T₁ s₁ T₂₃ v T a,
      C.JoinsEnds F W₁ W₂₃ ∧ C.HasOuterEnds W₁ W₂₃ W ∧ IsRow A B C D := by
  have ha := B.pos
  have hb := A.pos
  -- the times on the middle piece
  have hs₂ (k : η') : ∀ x ∈ (W₂.endAt (.inl k)).map.target, s₂ x = -1 := fun x hx =>
    hB.isEndTime_right.eq_neg_one x fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (W₂.isEndSystem.disjoint (i := .inr j) (j := .inl k) (by simp)) hj hx
  have ht₂ (k : η) : ∀ x ∈ (W₂.endAt (.inr k)).map.target, t₂ x = -1 := fun x hx =>
    hD.isEndTime_left.eq_neg_one x fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (W₂.isEndSystem.disjoint (i := .inl j) (j := .inr k) (by simp)) hj hx
  obtain ⟨hu₂, hu₁⟩ : (∀ x ∈ B.right.source, u (B.right x) = t₂ x) ∧
      ∀ x ∈ B.left.source, u (B.left x) = -1 :=
    time_outer (X := B.swap) (e := fun k => W₂.endAt (.inl k)) (e' := fun k => W₁₂.endAt (.inl k))
      hD.isEndTime_left hA.isEndTime_left hB'.apply_right hs₂
  obtain ⟨hv₂, hv₃⟩ := time_outer (X := D) (e := fun k => W₂.endAt (.inr k))
    (e' := fun k => W₂₃.endAt (.inl k)) hB.isEndTime_right hv hD'.apply_left ht₂
  have mA (x : M₁₂) : x ∈ A.left.source ↔ u x < 2 * b := Set.ext_iff.1 A.isNeckHalf_left.source_eq x
  have mA₃ (x : M₃) : x ∈ A.right.source ↔ s₃ x < 2 * b :=
    Set.ext_iff.1 A.isNeckHalf_right.source_eq x
  have mB (x : M₁) : x ∈ B.left.source ↔ s₁ x < 2 * a := Set.ext_iff.1 B.isNeckHalf_left.source_eq x
  have mB₂ (x : M₂) : x ∈ B.right.source ↔ s₂ x < 2 * a :=
    Set.ext_iff.1 B.isNeckHalf_right.source_eq x
  have mD (x : M₂) : x ∈ D.left.source ↔ t₂ x < 2 * b := Set.ext_iff.1 D.isNeckHalf_left.source_eq x
  have mD₃ (x : M₃) : x ∈ D.right.source ↔ s₃ x < 2 * b :=
    Set.ext_iff.1 D.isNeckHalf_right.source_eq x
  -- the time on the neck
  obtain ⟨τ, hτ, hτ₁, hτ₃⟩ := exists_isNeckTime (A := A) (B := B) fun x hx => by
    obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ := B.exists_eq x
    · linarith [hu₁ z hz]
    · have h1 : t₂ z ≠ -1 := by linarith [hu₂ z hz]
      obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 fun h => h1 (hD.isEndTime_left.eq_neg_one z h))
      have h2 := B.isNeckHalf_right.apply_eq z ((mB₂ z).1 hz)
      rw [hs₂ k z hk] at h2
      linarith
  -- the right half
  set e₁ := D.left.symm.trans (B.right.trans A.left)
  set e₂ := D.right.symm.trans A.right
  have i₁ : F₂₃.toMetricBundle.IsIdentification F.toMetricBundle e₁ :=
    hD.isIdentification_left.symm.trans (hB.isIdentification_right.trans hA.isIdentification_left)
  have i₂ : F₂₃.toMetricBundle.IsIdentification F.toMetricBundle e₂ :=
    hD.isIdentification_right.symm.trans hA.isIdentification_right
  have p₁ {z : M₂} (hz : z ∈ D.left.source) (hz' : z ∈ B.right.source) :
      D.left z ∈ e₁.source ∧ e₁ (D.left z) = A.left (B.right z) := by
    have h1 := D.left.left_inv hz
    refine ⟨⟨D.left.map_source hz, ?_, ?_⟩, congrArg (fun z => A.left (B.right z)) h1⟩
    · exact h1.symm ▸ hz'
    · show B.right (D.left.symm (D.left z)) ∈ A.left.source
      rwa [h1, mA, hu₂ z hz', ← mD]
  have p₂ {w : M₃} (hw : w ∈ D.right.source) :
      D.right w ∈ e₂.source ∧ e₂ (D.right w) = A.right w := by
    have h1 := D.right.left_inv hw
    refine ⟨⟨D.right.map_source hw, ?_⟩, congrArg A.right h1⟩
    show D.right.symm (D.right w) ∈ A.right.source
    rwa [h1, mA₃, ← mD₃]
  have q₁ {x : M₂₃} (hx : x ∈ e₁.source) : ∃ z ∈ D.left.source, z ∈ B.right.source ∧ D.left z = x :=
    ⟨_, D.left.map_target hx.1, hx.2.1, D.left.right_inv hx.1⟩
  have q₂ {x : M₂₃} (hx : x ∈ e₂.source) : ∃ w ∈ D.right.source, D.right w = x :=
    ⟨_, D.right.map_target hx.1, D.right.right_inv hx.1⟩
  have heq : ∀ x ∈ e₁.source, x ∈ e₂.source → e₁ x = e₂ x := fun x hx hx' => by
    obtain ⟨z, hz, hz', rfl⟩ := q₁ hx
    obtain ⟨w, hw, hwz⟩ := q₂ hx'
    have h1 := D.isNeckHalf_left.apply_eq z ((mD z).1 hz)
    have h2 := D.isNeckHalf_right.apply_eq w ((mD₃ w).1 hw)
    have h3 := (mD₃ w).1 hw
    rw [hwz] at h2
    obtain ⟨k, t, y, ht, h4, -, h5⟩ := hD.exists_map_eq (x := z) (by linarith) ((mD z).1 hz)
    rw [← hwz, D.right.left_inv hw] at h5
    rw [← hwz, (p₂ hw).2, hwz, (p₁ hz hz').2, h5, ← hA.apply_neck k t y ht, ← h4]
    exact congrArg A.left (hB'.apply_right k (t, y) (show 0 < 1 * t by linarith [ht.1])).symm
  have himg : ∀ y ∈ e₁.target, y ∈ e₂.target → e₁.symm y ∈ e₂.source := fun y hy hy' => by
    obtain ⟨z, hz, hz', h1⟩ := q₁ (e₁.map_target hy)
    have h2 : -A.time y < b := A.isNeckHalf_right.target_eq.subset hy'.1
    have h3 : e₁ (D.left z) = y := (congrArg e₁ h1).trans (e₁.right_inv hy)
    rw [← h3, (p₁ hz hz').2, A.isNeckHalf_left.apply_eq _ (by rw [hu₂ z hz']; exact (mD z).1 hz),
      hu₂ z hz'] at h2
    have h4 : e₁.symm y ∈ D.right.target := by
      rw [← h1, D.isNeckHalf_right.target_eq]
      show -D.time (D.left z) < b
      rw [D.isNeckHalf_left.apply_eq z ((mD z).1 hz)]
      linarith
    exact D.right.right_inv h4 ▸ (p₂ (D.right.map_target h4)).1
  obtain ⟨e, he, he', he₁, he₂⟩ := exists_union e₁ e₂ heq himg
  have he₁' {z : M₂} (hz : z ∈ D.left.source) (hz' : z ∈ B.right.source) :
      D.left z ∈ e.source ∧ e (D.left z) = A.left (B.right z) :=
    ⟨he.superset (.inl (p₁ hz hz').1), (he₁ (p₁ hz hz').1).trans (p₁ hz hz').2⟩
  have he₂' {w : M₃} (hw : w ∈ D.right.source) :
      D.right w ∈ e.source ∧ e (D.right w) = A.right w :=
    ⟨he.superset (.inr (p₂ hw).1), (he₂ (p₂ hw).1).trans (p₂ hw).2⟩
  have ie : F₂₃.toMetricBundle.IsIdentification F.toMetricBundle e :=
    .of_forall_exists fun x hx => by
      rcases he.subset hx with hx | hx
      · exact ⟨e₁, i₁, hx, he₁.eventuallyEq_of_mem (e₁.open_source.mem_nhds hx)⟩
      · exact ⟨e₂, i₂, hx, he₂.eventuallyEq_of_mem (e₂.open_source.mem_nhds hx)⟩
  have hes (x : M₂₃) : x ∈ e.source ↔ v x < 2 * a := by
    obtain ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩ := D.exists_eq x
    · refine ⟨fun hx => ?_, fun hx => (he₁' hz ((mB₂ z).2 ((hv₂ z hz).symm.trans_lt hx))).1⟩
      rcases he.subset hx with hx | hx
      · obtain ⟨z', hz', h1, h2⟩ := q₁ hx
        exact h2 ▸ (hv₂ z' hz').trans_lt ((mB₂ z').1 h1)
      · obtain ⟨w, hw, h1⟩ := q₂ hx
        exact h1 ▸ (hv₃ w hw).trans_lt (by linarith)
    · exact iff_of_true (he₂' hw).1 ((hv₃ w hw).trans_lt (by linarith))
  have hea (x : M₂₃) (hx : v x < 2 * a) : -τ (e x) = v x - a := by
    obtain ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩ := D.exists_eq x
    · rw [hv₂ z hz] at hx ⊢
      have hz' := (mB₂ z).2 hx
      rw [(he₁' hz hz').2, hτ₁ _ ((mA _).2 ((hu₂ z hz').trans_lt ((mD z).1 hz)))]
      exact B.isNeckHalf_right.apply_eq z hx
    · rw [(he₂' hw).2, hτ₃ w ((mA₃ w).2 ((mD₃ w).1 hw)), hv₃ w hw]
      ring
  have hB₁ {x : M₁} (hx : x ∈ B.left.source) : B.left x ∈ A.left.source :=
    (mA _).2 ((hu₁ x hx).trans_lt (by linarith))
  let C : LongNeck T₁ s₁ T₂₃ v T a :=
    { left := B.left.trans A.left
      right := e
      time := τ
      pos := ha
      isNeckTime := hτ
      isNeckTime_left := B.isNeckTime_left
      isNeckTime_right := hv.toIsNeckTime
      isNeckHalf_left :=
        { toIsIdentification :=
            (hB.isIdentification_left.trans hA.isIdentification_left).toIsIdentification
          source_eq := Subset.antisymm (fun x hx => (mB x).1 hx.1) fun x hx =>
            ⟨(mB x).2 hx, hB₁ ((mB x).2 hx)⟩
          target_eq := by
            refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
            · have h1 := hτ₁ _ (A.left.map_target hy.1)
              rw [A.left.right_inv hy.1] at h1
              exact h1.trans_lt (B.isNeckHalf_left.target_eq.subset hy.2)
            · obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := A.exists_eq y
              · refine ⟨A.left.map_source hx, ?_⟩
                show A.left.symm (A.left x) ∈ B.left.target
                rw [A.left.left_inv hx, B.isNeckHalf_left.target_eq]
                exact (hτ₁ x hx).symm.trans_lt hy
              · linarith [hτ₃ x hx, show τ (A.right x) < a from hy]
          apply_eq := fun x hx => (hτ₁ _ (hB₁ ((mB x).2 hx))).trans
            (B.isNeckHalf_left.apply_eq x hx) }
      isNeckHalf_right :=
        { toIsIdentification := ie.toIsIdentification
          source_eq := Set.ext hes
          target_eq := by
            refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
            · have h1 := (hes _).1 (e.map_target hy)
              have h2 := hea _ h1
              rw [e.right_inv hy] at h2
              exact h2.trans_lt (by linarith)
            · obtain ⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩ := A.exists_eq y
              · rw [mem_ofPred_eq, hτ₁ x hx] at hy
                have h1 : x ∈ B.right.target := B.isNeckHalf_right.target_eq.superset hy
                obtain ⟨z, hz, rfl⟩ : ∃ z ∈ B.right.source, B.right z = x :=
                  ⟨_, B.right.map_target h1, B.right.right_inv h1⟩
                have h2 := he₁' ((mD z).2 ((hu₂ z hz).symm.trans_lt ((mA _).1 hx))) hz
                exact h2.2 ▸ e.map_source h2.1
              · have h1 := he₂' ((mD₃ w).2 ((mA₃ w).1 hw))
                exact h1.2 ▸ e.map_source h1.1
          apply_eq := hea } }
  refine ⟨C, ⟨hB.isIdentification_left.trans hA.isIdentification_left, ie, hB.isEndTime_left, hv,
    fun k t y ht => ?_⟩, ⟨fun k p hp => ?_, fun k p hp => ?_⟩, fun x hx => ?_, fun x hx => ?_, hu₂,
      hv₂, fun x hx hx' => ?_⟩
  · set p : ℝ × (K k).Slice := (t - (2 * a + 6), y)
    have hp : 0 < -1 * p.1 := by
      show 0 < -1 * (t - (2 * a + 6))
      linarith [ht.2]
    have hp' : p ∈ (W₂.endAt (.inr k)).map.source := ((W₂.endAt (.inr k)).mem_source_map p).2 hp
    have h1 : s₂ ((W₂.endAt (.inr k)).map p) = PropertyP.lateTime (-1 * (t - (2 * a + 6)) - 1) :=
      hB.isEndTime_right.apply_map k p hp'
    have h2 : (W₂.endAt (.inr k)).map p ∈ D.left.source :=
      (mD _).2 ((ht₂ k _ ((W₂.endAt (.inr k)).map.map_source hp')).trans_lt (by linarith))
    have h3 : (W₂.endAt (.inr k)).map p ∈ B.right.source :=
      (mB₂ _).2 (h1.trans_lt ((PropertyP.lateTime_lt_iff (by linarith)).2 (by linarith [ht.1])))
    exact (congrArg A.left (hB.apply_neck k t y ht)).trans
      ((he₁' h2 h3).2.symm.trans (congrArg e (hD'.apply_left k p hp).symm))
  · exact (hA'.apply_left k p hp).trans (congrArg A.left (hB'.apply_left k p hp))
  · have h1 : s₃ ((W₃.endAt (.inr k)).map p) = -1 := hD.isEndTime_right.eq_neg_one _ fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (W₃.isEndSystem.disjoint (i := .inl j) (j := .inr k) (by simp)) hj
        ((W₃.endAt (.inr k)).map.map_source (((W₃.endAt (.inr k)).mem_source_map p).2 hp))
    have h2 := he₂' ((mD₃ ((W₃.endAt (.inr k)).map p)).2 (h1.trans_lt (by linarith)))
    exact (hA'.apply_right k p hp).trans
      (h2.2.symm.trans (congrArg e (hD'.apply_right k p hp).symm))
  · exact ⟨(hu₁ x hx).trans_le (by norm_num), rfl⟩
  · exact ⟨(hv₃ x hx).trans_le (by norm_num), (he₂' hx).2⟩
  · exact (he₁' hx' hx).2.symm

end FurtherProofs.Orbifold.LongNeck
