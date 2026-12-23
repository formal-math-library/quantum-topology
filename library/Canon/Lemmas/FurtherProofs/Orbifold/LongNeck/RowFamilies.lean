/-
Data on three pieces of an orbifold in a row and on their unions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylindricalData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RowData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.StretchedFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateTerm

/-!
# Data on three pieces and on their unions over orbifolds

Three pieces are joined in two long necks.  Cylindrical metrics and perturbations on the pieces give
such data on the union of the first two, on that of the last two and on the whole.  These data agree
on the pieces, and late on the ends their perturbations may be given.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsJoinedAt.isSliceTermAfter`: joined data on the outer
  ends.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_isHalfAt`: data on one long neck.
* `FurtherProofs.Orbifold.LongNeck.IsRow.exists_data`: data on three pieces.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η η' κ κ' : Type} {K : η → SliceDatum J}
  {K' : η' → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

section Ends

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [J.Boundaryless] in
private theorem isReindexed_swap (W : F.Ends (Sum.elim N N') (Sum.elim ε ε')) :
    W.swap.IsReindexed W (.sumComm κ' κ) := by
  refine ⟨?_, ?_, rfl, ?_⟩ <;> rintro (k | k) <;> rfl

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [J.Boundaryless] in
private theorem isReindexed_of_swap (W : F.Ends (Sum.elim N N') (Sum.elim ε ε')) :
    W.IsReindexed W.swap (.sumComm κ κ') := by
  refine ⟨?_, ?_, rfl, ?_⟩ <;> rintro (k | k) <;> rfl

omit [J.Boundaryless] in
/-- **Families with a given late term**: each sliced family coincides with one. -/
theorem Family.IsCylindrical.exists_isIn [MeasurableSpace M] [BorelSpace M] {W : F.Ends N ε}
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsCylindrical W)
    {R R₀ : ℝ} (h : P.IsSlicedAfter W 0 R) (hR₀ : 0 < R₀) {Q : Perturbation F}
    (hQ : W.IsLateTerm Q R₀) :
    ∃ P' : Family F Λ, P'.IsIn W Q (W.cylindricalData R) ∧ ∀ l, P'.CoincidesAt l P l := by
  have h1 (l) : (P.metric l, P.term l) ∈ W.cylindricalData R := by
    obtain ⟨θ, Ω, t, O, L, h1, -, h2⟩ := h l
    exact ⟨θ, Ω, t, O, L, h1, h2⟩
  obtain ⟨R₁, hQ'⟩ := hQ.exists_isSliceTermAfter
  obtain ⟨P', h2, h3⟩ := hP.exists_isOver_of_eventually (R := R₀) (fun {x} hx => by
    filter_upwards [(isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).mem_nhds
      (hR₀.trans_le hx)] with y hy l
    exact QuaternionBundle.Ends.eq_one_of_mem_cylindricalData (h1 l) hy) hQ.le_time hQ.isLocalOver
      hQ'
  exact ⟨P', ⟨h2, fun l => (h3 l).1.symm ▸
    QuaternionBundle.Ends.mem_cylindricalData_congr (h1 l) (h3 l).2⟩, h3⟩

end Ends

namespace LongNeck

section Neck

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {r c : ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {P' : Family F' Unit} {P'' : Family F'' Unit}

omit [J.Boundaryless] in
/-- **The terms on the outer ends** of joined data are those of the slices if it is so on the
halves. -/
theorem IsJoinedAt.isSliceTermAfter {P : Family F Unit} (h : X.IsJoinedAt P () P' () P'' ())
    (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) {b : ℝ} (hb : 0 ≤ b)
    (h' : ∀ k, (W'.toEnd k).IsSliceTermAfter (P'.term ()) b)
    (h'' : ∀ k, (W''.toEnd k).IsSliceTermAfter (P''.term ()) b) (k : κ ⊕ κ') :
    (W.toEnd k).IsSliceTermAfter (P.term ()) b := by
  obtain ⟨c, hc, hcr, h1, h2⟩ := h
  rcases k with k | k
  · exact LongNeck.isSliceTermAfter hX.isIdentification_left hc hcr h1.term_eq
      (W.sign_mul_self (.inl k)) (hW.apply_left k) (fun p => hX.isEndTime_left.apply_inr k) hb
        (h' (.inr k))
  · exact LongNeck.isSliceTermAfter (X := X.swap) hX.isIdentification_right hc hcr h2.term_eq
      (W.sign_mul_self (.inr k)) (hW.apply_right k) (fun p => hX.isEndTime_right.apply_inr k) hb
        (h'' (.inr k))

/-- **Data on one long neck** with given halves. -/
theorem JoinsEnds.exists_isHalfAt [Finite η] [Finite κ] [Finite κ']
    [∀ k, ConnectedSpace (K k).Slice] (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (hc : 0 < c) (hr : c + 2 ≤ r) (h' : P'.IsCylindricalAfter W' c)
    (h'' : P''.IsCylindricalAfter W'' c) :
    ∃ P : Family F Unit, P.IsCylindricalAfter W (c + 3) ∧ X.IsHalfAt c P () P' () ∧
      X.swap.IsHalfAt c P () P'' () ∧ ∀ R₁, P'.IsSlicedAfter W' 0 R₁ →
        P''.IsSlicedAfter W'' 0 R₁ → P.IsSlicedAfter W 0 R₁ := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = ρ + c := ⟨r - c, (sub_add_cancel r c).symm⟩
  obtain ⟨σ, hσ⟩ := (W'.late hc.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ)
  obtain ⟨σ', hσ'⟩ := (W''.late hc.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ')
  obtain ⟨P, h1, h2, h3, -⟩ := hX.exists_family hW (by linarith) hc hσ hσ' h' h''
  obtain ⟨h4, h5⟩ := h1.isHalfAt (l' := ()) (l'' := ())
  have h6 := h2.of_late
  rw [add_comm] at h6
  exact ⟨P.comp (f := fun _ : Unit => ((), ())) contDiff_const,
    ⟨fun _ => h6.isStraight _, h6.time_le, h6.isSliceTermAfter, h6.isLocalOver,
      h6.isLocalOver_localTerm⟩, ⟨h4.1, h4.2⟩, ⟨h5.1, h5.2⟩, fun R₁ h7 h8 _ => h3 R₁ h7 h8 _⟩

end Neck

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] {M₁₂ : Type*} [TopologicalSpace M₁₂] [OrbifoldSpace I M₁₂]
  [MeasurableSpace M₁₂] [BorelSpace M₁₂] [SigmaCompactSpace M₁₂] [T2Space M₁₂] {M₂₃ : Type*}
  [TopologicalSpace M₂₃] [OrbifoldSpace I M₂₃] [MeasurableSpace M₂₃] [BorelSpace M₂₃]
  [SigmaCompactSpace M₂₃] {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I M₁]
  [MeasurableSpace M₁] [BorelSpace M₁] [SigmaCompactSpace M₁] [T2Space M₁] {M₂ : Type*}
  [TopologicalSpace M₂] [OrbifoldSpace I M₂] [MeasurableSpace M₂] [BorelSpace M₂]
  [SigmaCompactSpace M₂] [T2Space M₂] {M₃ : Type*} [TopologicalSpace M₃] [OrbifoldSpace I M₃]
  [MeasurableSpace M₃] [BorelSpace M₃] [SigmaCompactSpace M₃] [T2Space M₃] {T : MetricFrame I M 4}
  {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4} {T₁ : MetricFrame I M₁ 4}
  {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4} {F : QuaternionBundle T}
  {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃} {F₁ : QuaternionBundle T₁}
  {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃} {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ}
  {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ} {A : LongNeck T₁₂ u T₃ s₃ T b}
  {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a} {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b}
  [Finite η] [Finite η'] [Finite κ] [Finite κ'] [∀ k, ConnectedSpace (K k).Slice]
  [∀ k, ConnectedSpace (K' k).Slice] {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
  {W₂₃ : F₂₃.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')} {P₁ : Family F₁ Unit}
  {P₂ : Family F₂ Unit} {P₃ : Family F₃ Unit} {Q₁₂ : Perturbation F₁₂} {Q₂₃ : Perturbation F₂₃}
  {Q : Perturbation F} {c R R₁₂ R₂₃ R₀ : ℝ}

omit [SigmaCompactSpace M] [SigmaCompactSpace M₁₂] [SigmaCompactSpace M₂₃] [SigmaCompactSpace M₁]
  [SigmaCompactSpace M₂] [SigmaCompactSpace M₃] in
/-- **Data on three pieces**, which are cylindrical after the time `c`, are joined to data on the
unions, with the given late terms `Q₁₂`, `Q₂₃` and `Q`.  On the ends the terms of these data are
those of the slices after the time `c`. -/
theorem IsRow.exists_data (h : IsRow A B C D) (hA : A.JoinsEnds F W₁₂ W₃)
    (hA' : A.HasOuterEnds W₁₂ W₃ W) (hB : B.JoinsEnds F₁₂ W₁ W₂.swap)
    (hB' : B.HasOuterEnds W₁ W₂.swap W₁₂.swap) (hD : D.JoinsEnds F₂₃ W₂ W₃)
    (hD' : D.HasOuterEnds W₂ W₃ W₂₃) (hc : 0 < c) (ha : c + 2 ≤ a) (hb : c + 5 ≤ b)
    (h₁ : P₁.IsCylindricalAfter W₁ c) (h₂ : P₂.IsCylindricalAfter W₂ c)
    (h₃ : P₃.IsCylindricalAfter W₃ c) (hs₁ : P₁.IsSlicedAfter W₁ 0 R)
    (hs₂ : P₂.IsSlicedAfter W₂ 0 R) (hs₃ : P₃.IsSlicedAfter W₃ 0 R) (hR₁₂ : 0 < R₁₂)
    (hQ₁₂ : W₁₂.IsLateTerm Q₁₂ R₁₂) (hR₂₃ : 0 < R₂₃) (hQ₂₃ : W₂₃.IsLateTerm Q₂₃ R₂₃) (hR₀ : 0 < R₀)
    (hQ : W.IsLateTerm Q R₀) :
    ∃ (P₁₂ : Family F₁₂ Unit) (P₂₃ : Family F₂₃ Unit) (P : Family F Unit),
      P₁₂.IsIn W₁₂ Q₁₂ (W₁₂.cylindricalData R) ∧ P₂₃.IsIn W₂₃ Q₂₃ (W₂₃.cylindricalData R) ∧
      P.IsIn W Q (W.cylindricalData R) ∧
      (∀ k, (W₁₂.toEnd k).IsSliceTermAfter (P₁₂.term ()) c) ∧
      (∀ k, (W₂₃.toEnd k).IsSliceTermAfter (P₂₃.term ()) c) ∧
      (∀ k, (W.toEnd k).IsSliceTermAfter (P.term ()) c) ∧
      B.IsHalfAt c P₁₂ () P₁ () ∧ B.swap.IsHalfAt c P₁₂ () P₂ () ∧
      D.IsHalfAt c P₂₃ () P₂ () ∧ D.swap.IsHalfAt c P₂₃ () P₃ () ∧
      A.IsHalfAt (c + 3) P () P₁₂ () ∧ A.swap.IsHalfAt (c + 3) P () P₃ () ∧
      C.IsHalfAt c P () P₁ () ∧ C.swap.IsHalfAt c P () P₂₃ () := by
  obtain ⟨X₁₂, k1, k2, k3, k4⟩ := hB.exists_isHalfAt hB' hc ha h₁
    ((isReindexed_swap W₂).isCylindricalAfter h₂)
  obtain ⟨X₂₃, l1, l2, l3, l4⟩ := hD.exists_isHalfAt hD' hc (by linarith) h₂ h₃
  have k5 := (isReindexed_of_swap W₁₂).isCylindricalAfter k1
  have k6 := (isReindexed_of_swap W₁₂).isSlicedAfter
    (k4 R hs₁ ((isReindexed_swap W₂).isSlicedAfter hs₂))
  obtain ⟨X, m1, m2, m3, m4⟩ := hA.exists_isHalfAt hA' (by linarith) (by linarith) k5
    (h₃.mono (by linarith))
  obtain ⟨n1, n2⟩ := h.isHalfAt hc.le le_rfl (by linarith) (by linarith) (by linarith)
    hA.isIdentification_left hA.isIdentification_right hB.isIdentification_right
    hD.isIdentification_left hD.isEndTime_left hB.isEndTime_right m2 m3 k2 k3
    (l2.mono (by linarith)) (l3.mono (by linarith)) h₂
  obtain ⟨P₁₂, o1, o2⟩ := k5.isCylindrical.exists_isIn k6 hR₁₂ hQ₁₂
  obtain ⟨P₂₃, p1, p2⟩ := l1.isCylindrical.exists_isIn (l4 R hs₂ hs₃) hR₂₃ hQ₂₃
  obtain ⟨P, q1, q2⟩ := m1.isCylindrical.exists_isIn (m4 R k6 hs₃) hR₀ hQ
  replace k2 := k2.congr_whole (o2 ()).symm
  replace k3 := k3.congr_whole (o2 ()).symm
  replace l2 := l2.congr_whole (p2 ()).symm
  replace l3 := l3.congr_whole (p2 ()).symm
  replace m2 := (m2.congr_whole (q2 ()).symm).congr (o2 ()).symm
  replace m3 := m3.congr_whole (q2 ()).symm
  -- the terms on the ends
  have r1 := IsJoinedAt.isSliceTermAfter ⟨c, hc.le, by linarith, k2, k3⟩ hB hB' hc.le
    (fun k A hA t y ht => h₁.term_map hA hc.le ht y)
    fun k A hA t y ht => ((isReindexed_swap W₂).isCylindricalAfter h₂).term_map hA hc.le ht y
  have r2 := IsJoinedAt.isSliceTermAfter ⟨c, hc.le, by linarith, l2, l3⟩ hD hD' hc.le
    (fun k A hA t y ht => h₂.term_map hA hc.le ht y)
    fun k A hA t y ht => h₃.term_map hA hc.le ht y
  have r3 (k) : (W₁₂.toEnd k).IsSliceTermAfter (P₁₂.term ()) c := by
    rcases k with k | k
    · exact r1 (.inr k)
    · exact r1 (.inl k)
  exact ⟨P₁₂, P₂₃, P, o1, p1, q1, r3, r2, IsJoinedAt.isSliceTermAfter ⟨c + 3, by linarith,
    by linarith, m2, m3⟩ hA hA' hc.le r3 fun k A hA t y ht => h₃.term_map hA hc.le ht y, k2, k3, l2,
    l3, m2, m3, n1.congr_whole (q2 ()).symm, (n2.congr_whole (q2 ()).symm).congr (p2 ()).symm⟩

end LongNeck

end FurtherProofs.Orbifold
