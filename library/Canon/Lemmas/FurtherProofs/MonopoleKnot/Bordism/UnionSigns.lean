/-
The union law of signs for composites and closures of bordisms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Stretching
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ReorderedLabels

/-!
# Signs over unions of bordisms

Take signs in normal form for the linearised monopole equations over bordisms, for the order of the
incoming and of the outgoing ends and for given signs over the cylinders.  If two bordisms are
composed, or if the first incoming and outgoing ends of a bordism are joined, along longer and
longer necks, the signs over the union are the products of the signs over the parts, up to one sign
for each neck and a sign which belongs to the degrees of the limits.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.sliceSigns s`: the signs over the cylinders over the ends.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.exists_multipliesAlong_composite`: **composites**.
* `FurtherProofs.MonopoleKnot.Bordism.exists_multipliesAlong_closure`: **joined ends**.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {t : L → ℝ} {t' : R → ℝ} {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' t T'' t' (T i) (r i)}

namespace Bordism

variable {m n q : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
  {Y'' : Fin q → FramedSlice} {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
  {N'' : ∀ i, (Y'' i).FloerData}

/-- The signs over the cylinders over the ends. -/
def sliceSigns (s : ∀ {Y : FramedSlice} (N : Y.FloerData), N.toSliceDatum.NormalSigns) :
    ∀ k, (slices N N' k).NormalSigns
  | .inl i => s (N i)
  | .inr i => s (N' i)

private theorem isRegular_slices : ∀ k, (slices N N' k).IsRegular
  | .inl i => (N i).isRegular
  | .inr i => (N' i).isRegular

private theorem hasParity_lines {ε : Fin m ⊕ Fin n → ℝ} (hε : ∀ k, ε k * ε k = 1) :
    ∀ k (s t : (slices N N' k).Label), HasParity ((slices N N' k).lines (ε k) (hε k) s.term t.term)
      (s.degree (degree k) + t.degree (degree k))
  | .inl i => SliceDatum.hasParity_lines (N i).isRegular.hasRegularLines (N i).orientation
      (fun _ => rfl) _ _
  | .inr i => SliceDatum.hasParity_lines (N' i).isRegular.hasRegularLines (N' i).orientation
      (fun _ => rfl) _ _

variable {s : ∀ {Y : FramedSlice} (N : Y.FloerData), N.toSliceDatum.NormalSigns}
  {o' : FormSigns T'} {o'' : FormSigns T''} {o : ∀ i, FormSigns (T i)}

private theorem orients_endSigns {D : SliceDatum} (σ : D.NormalSigns) {ε : ℝ} (hε : ε * ε = 1)
    (s t : D.Label) : Orients (D.lines ε hε s.term t.term) (endSigns ε σ.line s t) :=
  SliceDatum.orients_endSigns (σ.isNormalLine (by norm_num)) hε s t

private theorem heq_parity {K K' : FramedSlice} {D : K.FloerData} {D' : K'.FloerData}
    (hK : K = K') (hD : HEq D D') : HEq D.parity D'.parity := by
  subst hK
  obtain rfl := eq_of_heq hD
  rfl

variable (s) in
private theorem heq_signs {K K' : FramedSlice} {D : K.FloerData} {D' : K'.FloerData}
    (hK : K = K') (hD : HEq D D') : HEq (s D) (s D') := by
  subst hK
  obtain rfl := eq_of_heq hD
  rfl

section Composite

variable {V' : S'.Ends (slices N N') (Sum.elim (fun _ => -1) fun _ => 1)}
  {V'' : S''.Ends (slices N' N'') (Sum.elim (fun _ => -1) fun _ => 1)}
  {V : ∀ i, (S i).Ends (slices N N'') (Sum.elim (fun _ => -1) fun _ => 1)}

set_option maxHeartbeats 1600000 in
/-- **The union law of signs for composites of bordisms.** -/
theorem exists_multipliesAlong_composite [l.NeBot] (hr : Tendsto r l atTop)
    (hX : ∀ i, IsNeckOf (X i) (S i) V'.swap V'') (hW : ∀ i, HasOuterEnds (X i) V'.swap V'' (V i))
    {ρ' ρ'' ρ} (σ' : V'.NormalSigns (Sum.elim Fin.val Fin.val) degree (sliceSigns s) ρ' o')
    (σ'' : V''.NormalSigns (Sum.elim Fin.val Fin.val) degree (sliceSigns s) ρ'' o'')
    (σ : ∀ i, (V i).NormalSigns (Sum.elim Fin.val Fin.val) degree (sliceSigns s) ρ (o i)) :
    ∃ c : ι → ℤ, (∀ i, c i * c i = 1) ∧ ∀ x y w, (∀ k, x (.inr k) = y (.inl k)) →
      (∀ k, w (.inl k) = x (.inl k)) → (∀ k, w (.inr k) = y (.inr k)) →
      MultipliesAlong l (fun i => (X i).pieces PairSpace
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right))
        (fun i => c i * (-1) ^ (σ'.parity x * σ''.parity y).val)
        (fun i => (V i).operators w 1) (fun i => (σ i).sign w 1) (V'.operators x 1) (σ'.sign x 1)
        (V''.operators y 1) (σ''.sign y 1) := by
  obtain ⟨g, hg, ho, hc⟩ := σ'.areCoherent.exists_reorder (W' := V'.swap) (f := Sum.swap)
    (Equiv.sumComm _ _).bijective (by rintro (k | k) <;> rfl) rfl (p' := degree)
    (s' := sliceSigns s) (by rintro (k | k) <;> exact .rfl) (by rintro (k | k) <;> exact .rfl)
  obtain ⟨c, hc, h3⟩ := MonopoleKnot.exists_multipliesAlong_composite hr hX hW
    (r₂ := Sum.elim Fin.val Fin.val) (r₃ := Sum.elim Fin.val Fin.val) isRegular_slices
    isRegular_slices
    (fun x y w h => isGlueingAlong_operators hr hX hW isRegular_slices isRegular_slices h)
    (fun x => ho x ▸ σ'.hasParity (g x) 1) (fun x => σ''.hasParity x 1)
    (fun i x => (σ i).hasParity x 1) hc σ''.areCoherent (fun i => (σ i).areCoherent)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (hasParity_lines _) (hasParity_lines _)
    (fun _ => orients_endSigns _ _) (fun _ => orients_endSigns _ _) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    fun _ s t => (endSigns_neg_one t s).trans (endSigns_one s t).symm
  refine ⟨c, hc, fun x y w h0 h1 h2 => ?_⟩
  have h4 := h3 (Sum.rec (fun k => x (.inr k)) fun k => x (.inl k)) y w
    ⟨fun k => (h0 k).symm, h1, h2⟩
  have h5 := hg (Sum.rec (fun k => x (.inr k)) fun k => x (.inl k)) x
    (by rintro (k | k) <;> exact .rfl)
  simp only [ho, h5] at h4
  exact h4

end Composite

section Closure

variable {K : FramedSlice} {D : K.FloerData}
  {V' : S'.Ends (slices (consData D N) (consData D N')) (Sum.elim (fun _ => -1) fun _ => 1)}
  {V'' : S''.Ends (slices (fun _ : Fin 1 => D) fun _ : Fin 1 => D)
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {V : ∀ i, (S i).Ends (slices N N') (Sum.elim (fun _ => -1) fun _ => 1)}
  {W' : S'.Ends (Sum.elim (fun b => (bif b then D else D).toSliceDatum) (slices N N'))
    (Sum.elim (fun b => bif b then 1 else -1) (Sum.elim (fun _ => -1) fun _ => 1))}
  {W'' : S''.Ends (Sum.elim (fun b => (bif b then D else D).toSliceDatum) Empty.elim)
    (Sum.elim (fun b => bif b then -1 else 1) Empty.elim)}
  {W : ∀ i, (S i).Ends (Sum.elim (slices N N') Empty.elim)
    (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) Empty.elim)}

set_option maxHeartbeats 1600000 in
/-- **The union law of signs for closures of bordisms.** -/
theorem exists_multipliesAlong_closure [l.NeBot] (hr : Tendsto r l atTop)
    (hV' : ∀ k, W'.toEnd k = V'.toEnd (closureEnd k)) (ht' : W'.time = V'.time)
    (hV'' : ∀ b, W''.toEnd (.inl b) = V''.toEnd (bif b then .inl 0 else .inr 0))
    (ht'' : W''.time = V''.time) (hV : ∀ i k, (W i).toEnd (.inl k) = (V i).toEnd k)
    (ht : ∀ i, (W i).time = (V i).time) (hX : ∀ i, IsNeckOf (X i) (S i) W' W'')
    (hW : ∀ i, HasOuterEnds (X i) W' W'' (W i)) {ρ' ρ'' ρ}
    (σ' : V'.NormalSigns (Sum.elim Fin.val Fin.val) degree (sliceSigns s) ρ' o')
    (σ'' : V''.NormalSigns (Sum.elim Fin.val Fin.val) degree (sliceSigns s) ρ'' o'')
    (σ : ∀ i, (V i).NormalSigns (Sum.elim Fin.val Fin.val) degree (sliceSigns s) ρ (o i)) :
    ∃ c : ι → ℤ, (∀ i, c i * c i = 1) ∧
      ∀ (x : ∀ k, (slices (consData D N) (consData D N') k).Label)
        (y : ∀ k, (slices (fun _ : Fin 1 => D) (fun _ : Fin 1 => D) k).Label)
        (w : ∀ k, (slices N N' k).Label),
      HEq (x (.inl 0)) (y (.inr 0)) → HEq (x (.inr 0)) (y (.inl 0)) →
      (∀ i, HEq (w (.inl i)) (x (.inl i.succ))) → (∀ i, HEq (w (.inr i)) (x (.inr i.succ))) →
      MultipliesAlong l (fun i => (X i).pieces PairSpace
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
          (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right))
        (fun i => c i * (-1) ^ ((y (.inl 0)).degree D.parity * (σ'.parity x + σ''.parity y + 1) +
          (σ''.parity y + (y (.inl 0)).degree D.parity + (y (.inr 0)).degree D.parity) *
            ∑ i, (w (.inl i)).degree (N i).parity).val)
        (fun i => (V i).operators w 1) (fun i => (σ i).sign w 1) (V'.operators x 1) (σ'.sign x 1)
        (V''.operators y 1) (σ''.sign y 1) := by
  obtain ⟨g₁, e₁, o₁, c₁⟩ := σ'.areCoherent.exists_reorder bijective_closureEnd hV' ht'
    (p' := Sum.rec (fun b => (bif b then D else D).parity) degree)
    (s' := Sum.rec (fun b => s (bif b then D else D)) (sliceSigns s))
    (by
      rintro ((_ | _) | i | i)
      · exact heq_parity (D := D) (D' := consData D N 0) rfl .rfl
      · exact heq_parity (D := D) (D' := consData D N' 0) rfl .rfl
      · exact heq_parity (D := N i) (D' := consData D N i.succ) rfl .rfl
      · exact heq_parity (D := N' i) (D' := consData D N' i.succ) rfl .rfl)
    (by
      rintro ((_ | _) | i | i)
      · exact heq_signs s (D := D) (D' := consData D N 0) rfl .rfl
      · exact heq_signs s (D := D) (D' := consData D N' 0) rfl .rfl
      · exact heq_signs s (D := N i) (D' := consData D N i.succ) rfl .rfl
      · exact heq_signs s (D := N' i) (D' := consData D N' i.succ) rfl .rfl)
  have hb : Bijective (Sum.elim (fun b => bif b then .inl 0 else .inr 0) Empty.elim :
    Bool ⊕ Empty → Fin 1 ⊕ Fin 1) := by decide
  obtain ⟨g₂, e₂, o₂, c₂⟩ := σ''.areCoherent.exists_reorder hb (Sum.rec hV'' fun k => k.elim) ht''
    (p' := Sum.rec (fun b => (bif b then D else D).parity) fun k => k.elim)
    (s' := Sum.rec (fun b => s (bif b then D else D)) fun k => k.elim)
    (by rintro ((_ | _) | ⟨⟨⟩⟩) <;> exact .rfl) (by rintro ((_ | _) | ⟨⟨⟩⟩) <;> exact .rfl)
  have hf : Bijective (Sum.elim id Empty.elim : (Fin m ⊕ Fin n) ⊕ Empty → Fin m ⊕ Fin n) :=
    ⟨by
      rintro (j | ⟨⟨⟩⟩) (k | ⟨⟨⟩⟩) h
      exact congrArg Sum.inl h, fun k => ⟨.inl k, rfl⟩⟩
  have h1 (i) := (σ i).areCoherent.exists_reorder hf (Sum.rec (hV i) fun k => k.elim) (ht i)
    (p' := Sum.rec degree fun k => k.elim) (s' := Sum.rec (sliceSigns s) fun k => k.elim)
    (by rintro (k | ⟨⟨⟩⟩); exact .rfl) (by rintro (k | ⟨⟨⟩⟩); exact .rfl)
  choose g e o' c using h1
  have hp (b : Bool) (ε : ℝ) (hε : ε * ε = 1) (t t' : (bif b then D else D).toSliceDatum.Label) :
      HasParity ((bif b then D else D).toSliceDatum.lines ε hε t.term t'.term)
      (t.degree (bif b then D else D).parity + t'.degree (bif b then D else D).parity) :=
    SliceDatum.hasParity_lines (bif b then D else D).isRegular.hasRegularLines
      (bif b then D else D).orientation (fun _ => rfl) ε hε t t'
  have hN₁ : ∀ k, (Sum.elim (fun b => (bif b then D else D).toSliceDatum)
      (slices N N') k).IsRegular :=
    Sum.rec (fun b => (bif b then D else D).isRegular) isRegular_slices
  have hN₂ : ∀ k, (Sum.elim (fun b => (bif b then D else D).toSliceDatum)
      (Empty.elim : Empty → SliceDatum) k).IsRegular :=
    Sum.rec (fun b => (bif b then D else D).isRegular) fun k => k.elim
  obtain ⟨χ, hχ, h3⟩ := MonopoleKnot.exists_multipliesAlong_closure hr hX hW hN₁ hN₂
    (fun x y w h => isGlueingAlong_operators hr hX hW hN₁ hN₂ h)
    (fun x => o₁ x ▸ σ'.hasParity (g₁ x) 1) (fun y => o₂ y ▸ σ''.hasParity (g₂ y) 1)
    (fun i w => o' i w ▸ (σ i).hasParity (g i w) 1) c₁ c₂ c
    (by rintro (_ | _) (k | k) <;> exact Nat.succ_pos _)
    (by rintro (j | j) (k | k) <;> exact Nat.succ_lt_succ_iff.symm)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (by
      rintro (b | k) s t
      exacts [hp b _ _ s t, hasParity_lines (fun k => W'.sign_mul_self (.inr k)) k s t])
    (by
      rintro (b | ⟨⟨⟩⟩) s t
      exact hp b _ _ s t)
    (fun _ => orients_endSigns _ _) (fun _ => orients_endSigns _ _) (fun _ _ _ => rfl)
    (by
      rintro (_ | _) s t
      exacts [(endSigns_one t s).trans (endSigns_neg_one s t).symm,
        (endSigns_neg_one t s).trans (endSigns_one s t).symm])
  refine ⟨χ, hχ, fun x y w h0 h0' h1 h1' => ?_⟩
  have h4 := h3 (Sum.rec (Bool.rec (y (.inr 0)) (y (.inl 0))) w)
    (Sum.rec (Bool.rec (y (.inr 0)) (y (.inl 0))) fun k => k.elim) (Sum.rec w fun k => k.elim)
    ⟨fun _ => rfl, fun _ => rfl, fun k => k.elim⟩
  have e₁' := e₁ (Sum.rec (Bool.rec (y (.inr 0)) (y (.inl 0))) w) x (by
    rintro ((_ | _) | i | i)
    exacts [h0.symm, h0'.symm, h1 i, h1' i])
  have e₂' := e₂ (Sum.rec (Bool.rec (y (.inr 0)) (y (.inl 0))) fun k => k.elim) y (by
    rintro ((_ | _) | ⟨⟨⟩⟩) <;> exact .rfl)
  have e' (i) := e i (Sum.rec w fun k => k.elim) w (by rintro (k | ⟨⟨⟩⟩); exact .rfl)
  have h5 : (∑ k : Fin m ⊕ Fin n, if Sum.elim (fun _ => -1) (fun _ => 1) k = (1 : ℝ) then 0 else
      (w k).degree (degree k)) = ∑ i, (w (.inl i)).degree (N i).parity := by
    have h6 : (-1 : ℝ) ≠ 1 := by norm_num
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => if_neg h6)
      (Finset.sum_eq_zero fun i _ => if_pos rfl)).trans (add_zero _)
  simp only [o₁, o₂, o', e₁', e₂', e'] at h4
  rw [← h5]
  exact h4

end Closure

end Bordism

end FurtherProofs.MonopoleKnot
