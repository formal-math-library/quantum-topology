/-
Two bent cylinders which are joined at both ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.Bent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.BentModel

/-!
# Joined bent cylinders

The coevaluation and the evaluation of an isomorphism `e` of slices are cylinders with two ends on
one side.  They are joined at both ends, with necks of any length.  If an automorphism `α` of the
bundle is put between them, the result is a wound cylinder whose bundle changes by `α`.

## Main result

* `FurtherProofs.InstantonKnot.SliceIso.exists_joinsEnds`: the joined manifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace LineData

variable {N : FloerSlice} {ι κ : Type} {A : ι → FloerSlice} {B : κ → FloerSlice}
  (X : LineData N A B)

private theorem turn_symm_mul (x : ℝ × N.Space) (p q : ℍ[ℝ]) :
    (X.turn x).symm (p * q) = (X.turn x).symm p * (X.turn x).symm q :=
  (X.turn x).injective (by simp [X.turn_mul])

/-- The two outgoing ends of a bent cylinder. -/
theorem exists_isBent_outgoing [IsEmpty ι] (hX : X.time = .half)
    (hB : ∀ k, (X.outgoing k).IsIsometric) :
    ∃ (m : X.toBordism.Model) (W : m.bundle.Ends
      (Sum.elim (fun k => (B k).datum) fun i => (A i).datum) (Sum.elim (fun _ => 1) fun _ => -1))
      (i : OpenPartialHomeomorph (ℝ × N.Space) (ℝ × N.Space)),
      W.IsReindexed m.ends (Equiv.sumComm κ ι) ∧
        IsBent W N.bundle ((Equiv.emptySum ι κ).symm.trans X.side) (fun k => (X.outgoing k).map)
          (fun k => (X.outgoing k).turn) i fun x => (X.turn x).symm := by
  obtain ⟨m, i, h1, h2, h3, h4, h5⟩ := X.exists_model hX (Sum.rec (fun i => isEmptyElim i) hB)
  obtain ⟨W, hW⟩ := m.ends.exists_isReindexed (Equiv.sumComm κ ι)
    (N' := Sum.elim (fun k => (B k).datum) fun i => (A i).datum)
    (ε' := Sum.elim (fun _ => 1) fun _ => -1) (by rintro (k | i) <;> rfl)
    (by rintro (k | i) <;> rfl)
  have h6 (k : κ) : W.endAt (.inl k) = m.ends.endAt (.inr k) := eq_of_heq (hW.endAt_heq (.inl k))
  refine ⟨m, W, i, hW, h1, h2, h3, h4, X.turn_symm_mul,
    fun k => (X.outgoing k).map.surjective, fun k t y ht => ?_, fun k t y ht => ?_⟩
  · rw [h6]
    exact (h5 (.inr k) t y ht).1
  · rw [h6]
    exact (h5 (.inr k) t y ht).2

/-- The two incoming ends of a bent cylinder. -/
theorem exists_isBent_incoming [IsEmpty κ] (hX : X.time = .half)
    (hA : ∀ i, (X.incoming i).IsIsometric) :
    ∃ (m : X.toBordism.Model) (W : m.bundle.Ends
      (Sum.elim (fun i => (A i).datum) fun k => (B k).datum) (Sum.elim (fun _ => -1) fun _ => 1))
      (i : OpenPartialHomeomorph (ℝ × N.Space) (ℝ × N.Space)),
      W.IsReindexed m.ends (Equiv.refl (ι ⊕ κ)) ∧
        IsBent W N.bundle ((Equiv.sumEmpty ι κ).symm.trans X.side) (fun i => (X.incoming i).map)
          (fun i => (X.incoming i).turn) i fun x => (X.turn x).symm := by
  obtain ⟨m, i, h1, h2, h3, h4, h5⟩ := X.exists_model hX (Sum.rec hA fun k => isEmptyElim k)
  obtain ⟨W, hW⟩ := m.ends.exists_isReindexed (Equiv.refl (ι ⊕ κ))
    (N' := Sum.elim (fun i => (A i).datum) fun k => (B k).datum)
    (ε' := Sum.elim (fun _ => -1) fun _ => 1) (by rintro (k | i) <;> rfl)
    (by rintro (k | i) <;> rfl)
  have h6 (k : ι) : W.endAt (.inl k) = m.ends.endAt (.inl k) := eq_of_heq (hW.endAt_heq (.inl k))
  refine ⟨m, W, i, hW, h1, h2, h3, h4, X.turn_symm_mul,
    fun k => (X.incoming k).map.surjective, fun k t y ht => ?_, fun k t y ht => ?_⟩
  · rw [h6]
    exact (h5 (.inl k) t y ht).1
  · rw [h6]
    exact (h5 (.inl k) t y ht).2

end LineData

variable {K N : FloerSlice} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Two bent cylinders are joined** to a wound cylinder, with necks of any length. -/
theorem SliceIso.exists_joinsEnds {e : SliceIso K N} (he : e.HasSign false) (he₁ : e.IsIsometric)
    {α : SliceIso N N} (hα : ∀ y, α.map y = y) (he' : (e.trans α).HasSign false)
    {φ : ℝ × N.Space → M} (hφ : IsWinding φ 1)
    (hφ' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ φ) :
    ∃ (m : (e.coevaluation he).toBordism.Model) (m' : ((e.trans α).evaluation he').toBordism.Model)
      (W : m.bundle.Ends
        (Sum.elim (fun k => (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).datum)
          fun i => (Sum.elim noSlice noSlice i).datum) (Sum.elim (fun _ => 1) fun _ => -1))
      (W' : m'.bundle.Ends
        (Sum.elim (fun k => (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).datum)
          fun i => (Sum.elim noSlice noSlice i).datum) (Sum.elim (fun _ => -1) fun _ => 1)),
      W.IsReindexed m.ends (Equiv.sumComm _ _) ∧ W'.IsReindexed m'.ends (Equiv.refl _) ∧
        ∀ r s s', 0 < r → IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s →
          IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s' →
            ∃ (T : MetricFrame I M 4) (F : QuaternionBundle T)
              (X : LongNeck m.frame s m'.frame s' T r) (U : ℝ × N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
              X.JoinsEnds F W W' ∧
                (∀ t (y : N.Space), 0 < t → X.left ((W.endAt (.inl (.inl ()))).map (t, y)) =
                  φ ((4 * r + 16)⁻¹ * (t + 1), y)) ∧
                (∀ t (y : K.Space), 0 < t → X.left ((W.endAt (.inl (.inr ()))).map (t, y)) =
                  φ (-((4 * r + 16)⁻¹ * (t + 1)), e.map y)) ∧
                F.IsWound N.bundle α.turn (4 * r + 16)
                  (fun p => φ ((4 * r + 16)⁻¹ * p.1, p.2)) U := by
  have hα₁ : N.bundle.IsCovered N.bundle.toMetricBundle (.refl N.Space) α.turn :=
    .of_forall fun y _ => ⟨_, .rfl, α.map.toHomeomorph.toOpenPartialHomeomorph, mem_univ y,
      .of_forall hα, α.isCovered⟩
  have h1 (k : Unit ⊕ Unit) : ((e.coevaluation he).outgoing k).IsIsometric := by
    rcases k with _ | _
    · exact isIsometric_refl N
    · exact he₁
  have h2 (k : Unit ⊕ Unit) : (((e.trans α).evaluation he').incoming k).IsIsometric := by
    rcases k with _ | _
    · exact isIsometric_refl N
    · have h3 : ⇑(e.trans α).map = e.map := funext fun y => hα (e.map y)
      show (e.trans α).IsIsometric
      unfold IsIsometric
      rw [h3]
      exact he₁
  obtain ⟨m, W, i, hW, h3⟩ := (e.coevaluation he).exists_isBent_outgoing rfl h1
  obtain ⟨m', W', i', hW', h4⟩ := ((e.trans α).evaluation he').exists_isBent_incoming rfl h2
  refine ⟨m, m', W, W', hW, hW', fun r s s' hr hs hs' => ?_⟩
  have h5 : IsWinding (fun p : ℝ × N.Space => φ ((4 * r + 16)⁻¹ * p.1, p.2)) (4 * r + 16) := by
    have h6 := hφ.scale (c := (4 * r + 16)⁻¹) (inv_ne_zero (by linarith))
    rwa [one_div, inv_inv] at h6
  have h6 := isLocalDiffeomorph_scale hφ' (c := (4 * r + 16)⁻¹) (inv_ne_zero (by linarith))
  have h7 : (Equiv.sumEmpty (Unit ⊕ Unit) (Empty ⊕ Empty)).symm.trans
      ((e.trans α).evaluation he').side = ((Equiv.emptySum (Empty ⊕ Empty)
        (Unit ⊕ Unit)).symm.trans (e.coevaluation he).side).trans Equiv.boolNot :=
    Equiv.ext (by rintro (_ | _) <;> rfl)
  have h8 : (fun k => ⇑(((e.trans α).evaluation he').incoming k).map) =
      fun k => ⇑((e.coevaluation he).outgoing k).map := by
    funext k y
    rcases k with _ | _
    · rfl
    · exact hα _
  rw [h7, h8] at h4
  have : Nonempty (e.coevaluation he).toBordism.Space := inferInstanceAs (Nonempty (ℝ × N.Space))
  have : Nonempty ((e.trans α).evaluation he').toBordism.Space :=
    inferInstanceAs (Nonempty (ℝ × N.Space))
  obtain ⟨T, F, X, U, hX, h9, h10⟩ :=
    h3.exists_isWound h4 hα₁ α.turn_mul (by rintro (_ | _) y <;> rfl) h5 h6 hs hs' hr
  refine ⟨T, F, X, U, hX, fun t y ht => ?_, fun t y ht => ?_, h10⟩
  · refine (h9 (.inl ()) t y ht).trans ?_
    show φ ((4 * r + 16)⁻¹ * (1 * (t + 1)), y) = _
    rw [one_mul]
  · refine (h9 (.inr ()) t y ht).trans ?_
    show φ ((4 * r + 16)⁻¹ * (-1 * (t + 1)), e.map y) = _
    rw [neg_one_mul, mul_neg]

end FurtherProofs.InstantonKnot
