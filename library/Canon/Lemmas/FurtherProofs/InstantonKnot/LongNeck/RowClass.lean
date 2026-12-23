/-
Classes of data on three pieces which are joined in two necks of any lengths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CylindricalData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.FormerData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedProducts
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.TwoLengths

/-!
# Cylindrical data on longer necks

The data on both halves of a long neck are sliced along products, among which are the ends.  Then so
are the data on the whole, for each length of the neck.  The same holds for three pieces which are
joined in two necks.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.longerFamily_mem_cylindricalData`: one neck.
* `FurtherProofs.InstantonKnot.LongNeck.IsRow.isIn_longerFamily`: **two necks**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {η κ κ' : Type}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

section Neck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {r a t ρ : ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {Λ Λ' Λ'' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P : Family F Λ} {l : Λ} {P' : Family F' Λ'}
  {l' : Λ'} {S : Slab r}

/-- The metric is constant where the neck becomes longer. -/
theorem IsHalfAt.metric_eq_one_of_mem_slab (h : X.IsHalfAt t P l P' l') (hS : t ≤ S.lower)
    (hS' : S.upper ≤ 2 * r - t) (h1 : ∀ x, t < s x → (P'.metric l').toFun x = 1) {y : M}
    (hy : X.time y + r ∈ Ioo S.lower S.upper) : (P.metric l).toFun y = 1 := by
  obtain ⟨h2, h3⟩ := X.apply_left_symm (y := y) (by linarith [hy.2, S.le])
  rw [← X.left.right_inv h2, h.metric_eq (by linarith [hy.2]), h1 _ (by linarith [hy.1])]

variable (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (ha : 0 ≤ a)
include hX hW

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] in
/-- **Positive metrics** on a longer neck. -/
theorem JoinsEnds.isOver_longerFamily {Q : Perturbation F} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hQ : ∀ x ∈ Q.support, R₀ ≤ W.time x) (hP : P.IsOver W Q)
    (h1 : ∀ l y, X.time y + r ∈ Ioo S.lower S.upper → (P.metric l).toFun y = 1) :
    (hX.longerFamily hW S ha P).IsOver W Q where
  posDef l y := by
    show ((X.longer S a).toFun y * (P.metric l).toFun y).PosDef
    by_cases hy : X.time y + r ∈ Ioo S.lower S.upper
    · rw [h1 l y hy, mul_one]
      exact X.isNeckTime.posDef_slowed _ _ y
    · rw [X.longer_eq_one S ha hy, one_mul]
      exact hP.posDef l y
  isAdapted := hP.isAdapted
  exists_isLocalOver := hP.exists_isLocalOver
  fixedTerm_eq := hP.fixedTerm_eq
  eventually_eq_one l {x} hx := by
    have h2 : R₀ ≤ W.time x := closure_minimal hQ
      (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous) hx
    filter_upwards [hP.eventually_eq_one l hx, (isOpen_lt continuous_const
      W.isEndSystem.contMDiff.continuous).mem_nhds (hR₀.trans_le h2)] with y hy hy'
    exact (congrArg₂ (· * ·) (hX.longer_eq_one_of_time_pos S ha hW y hy') hy).trans (one_mul _)

variable [J.Boundaryless] [∀ k, ConnectedSpace (K k).Slice] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] [SigmaCompactSpace L] [T2Space L] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {P'' : Family F'' Λ''} {l'' : Λ''}

/-- **Cylindrical data** on a longer neck. -/
theorem JoinsEnds.longerFamily_mem_cylindricalData (ht : 0 ≤ t) (hS : t ≤ S.lower)
    (hS' : S.upper ≤ 2 * r - t) (h' : X.IsHalfAt t P l P' l') (h'' : X.swap.IsHalfAt t P l P'' l'')
    (metric' : ∀ x, t < s x → (P'.metric l').toFun x = 1)
    (metric'' : ∀ x, t < s' x → (P''.metric l'').toFun x = 1)
    (term' : ∀ k, (W'.toEnd (.inl k)).IsSliceTermAfter (P'.term l') t)
    (term'' : ∀ k, (W''.toEnd (.inl k)).IsSliceTermAfter (P''.term l'') t)
    (hP' : (P'.metric l', P'.term l') ∈ W'.cylindricalData ρ)
    (hP'' : (P''.metric l'', P''.term l'') ∈ W''.cylindricalData ρ) :
    ((hX.longerFamily hW S ha P).metric l, (hX.longerFamily hW S ha P).term l) ∈
      W.cylindricalData ρ := by
  have hC := W.isEndSystem.isCompact_le 0
  have hG (y) (hy : y ∉ {x | W.time x ≤ 0}) : (X.longer S a).toFun y = 1 :=
    hX.longer_eq_one_of_time_pos S ha hW y (not_le.1 hy)
  set Q := hX.longerFamily hW S ha P
  have h1 := h'.lengthened_left hX S ha ht hS hS' (Q := Q) (m := l) (fun _ => rfl) (fun _ _ => rfl)
    hC hG metric' term'
  have h2 := h''.lengthened_right hX S ha ht hS hS' (Q := Q) (m := l) (fun _ => rfl)
    (fun _ _ => rfl) hC hG metric'' term''
  have h3 : t < r + a / 2 := by linarith [S.lt]
  obtain ⟨η', Ω', t', N₁, J₁, h4, h5⟩ := hP'
  obtain ⟨η'', Ω'', t'', N₂, J₂, h6, h7⟩ := hP''
  obtain ⟨ι, Ω, t₀, P₀, J₀, h8, h9, -⟩ := (hX.joinsEnds_lengthened S ha).exists_isProductSystem
    (hX.hasOuterEnds_lengthened S ha hW) (G := (Q.stretch hC hG).metric l)
    (fun x hx => h1.metric_eq (by linarith)) (fun x hx => h2.metric_eq (by linarith)) h4 h6
  have h10 := (h9 (Q := (Q.stretch hC hG).term l)
    (fun A A' hA hA' hAA' x hx => h1.term_eq hA hA' (by linarith) fun y hy =>
      hAA' y ((le_max_right _ _).trans (hy.trans_le (max_le h3.le hx))))
    (fun A A' hA hA' hAA' x hx => h2.term_eq hA hA' (by linarith) fun y hy =>
      hAA' y ((le_max_right _ _).trans (hy.trans_le (max_le h3.le hx)))) h5 h7).of_stretch
  exact ⟨ι, Ω, t₀, P₀, J₀, h8.of_stretch fun x =>
    ((X.longer S a).relative_toFun_mul (Q.metric l) x).symm,
      (funext fun A => Q.term_stretch hC hG l A) ▸ h10⟩

end Neck

variable
  {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂] [IsManifold I ∞ M₁₂]
  [MeasurableSpace M₁₂] [BorelSpace M₁₂]
  {M₂₃ : Type*} [TopologicalSpace M₂₃] [ChartedSpace H M₂₃] [IsManifold I ∞ M₂₃]
  [MeasurableSpace M₂₃] [BorelSpace M₂₃] [BoundarylessManifold I M₂₃] [SigmaCompactSpace M₂₃]
  [T2Space M₂₃]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁] [MeasurableSpace M₁]
  [BorelSpace M₁] [SigmaCompactSpace M₁] [T2Space M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂] [MeasurableSpace M₂]
  [BorelSpace M₂] [SigmaCompactSpace M₂] [T2Space M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H M₃] [IsManifold I ∞ M₃] [MeasurableSpace M₃]
  [BorelSpace M₃] [SigmaCompactSpace M₃] [T2Space M₃]
  {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4}
  {T₁ : MetricFrame I M₁ 4} {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4}
  {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃}
  {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ}
  {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
  {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b}
  {η' : Type} {K' : η' → SliceDatum J} [J.Boundaryless] [∀ k, ConnectedSpace (K k).Slice]
  [∀ k, ConnectedSpace (K' k).Slice] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
  {W₂₃ : F₂₃.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  {S₁ : Slab a} {S₂ : Slab b} {m n t ρ R₀ : ℝ} {P : Family F Unit} {P₁₂ : Family F₁₂ Unit}
  {P₂₃ : Family F₂₃ Unit} {P₁ : Family F₁ Unit} {P₂ : Family F₂ Unit} {P₃ : Family F₃ Unit}
  {Q : Perturbation F}

/-- **Three pieces** with cylindrical data, and two necks of any lengths. -/
theorem IsRow.isIn_longerFamily (h : IsRow A B C D) (hA : A.JoinsEnds F W₁₂ W₃)
    (hA' : A.HasOuterEnds W₁₂ W₃ W) (hC : C.JoinsEnds F W₁ W₂₃) (hC' : C.HasOuterEnds W₁ W₂₃ W)
    (hD : D.JoinsEnds F₂₃ W₂ W₃) (hD' : D.HasOuterEnds W₂ W₃ W₂₃) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (ht : 0 ≤ t) (hS₁ : t ≤ S₁.lower) (hS₁' : S₁.upper ≤ 2 * a - t) (hS₂ : t ≤ S₂.lower)
    (hS₂' : S₂.upper ≤ 2 * b - t) (hR₀ : 0 < R₀) (hQ : ∀ x ∈ Q.support, R₀ ≤ W.time x)
    (hP : P.IsOver W Q) (h₁₂ : A.IsHalfAt t P () P₁₂ ()) (h₁ : C.IsHalfAt t P () P₁ ())
    (h₂₃ : C.swap.IsHalfAt t P () P₂₃ ()) (h₂ : D.IsHalfAt t P₂₃ () P₂ ())
    (h₃ : D.swap.IsHalfAt t P₂₃ () P₃ ())
    (metric₁₂ : ∀ x, t < W₁₂.time x → (P₁₂.metric ()).toFun x = 1)
    (metric₂₃ : ∀ x, t < W₂₃.time x → (P₂₃.metric ()).toFun x = 1)
    (term₂₃ : ∀ k, (W₂₃.toEnd (.inl k)).IsSliceTermAfter (P₂₃.term ()) t)
    (hP₁ : P₁.IsCylindricalAfter W₁ t) (hP₂ : P₂.IsCylindricalAfter W₂ t)
    (hP₃ : P₃.IsCylindricalAfter W₃ t) (mem₁ : (P₁.metric (), P₁.term ()) ∈ W₁.cylindricalData ρ)
    (mem₂ : (P₂.metric (), P₂.term ()) ∈ W₂.cylindricalData ρ)
    (mem₃ : (P₃.metric (), P₃.term ()) ∈ W₃.cylindricalData ρ) :
    (hC.longerFamily hC' S₁ hm (hA.longerFamily hA' S₂ hn P)).IsIn W Q (W.cylindricalData ρ) := by
  obtain ⟨h4, h5⟩ := h.isHalfAt_right hn ht (Q := hA.longerFamily hA' S₂ hn P)
    (Q₂₃ := hD.longerFamily hD' S₂ hn P₂₃) ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩ h₁ h₂₃
  have h6 := hD.longerFamily_mem_cylindricalData hD' hn ht hS₂ hS₂' h₂ h₃
    (fun x hx => hP₂.metric_eq_one (hD.isEndTime_left.lt_time ht hx))
    (fun x hx => hP₃.metric_eq_one (hD.isEndTime_right.lt_time ht hx))
    (fun k Z hZ z y hz => hP₂.term_map (k := .inl k) hZ ht hz y)
    (fun k Z hZ z y hz => hP₃.term_map (k := .inl k) hZ ht hz y) mem₂ mem₃
  refine ⟨hC.isOver_longerFamily hC' hm hR₀ hQ (hA.isOver_longerFamily hA' hn hR₀ hQ hP
    fun _ y hy => h₁₂.metric_eq_one_of_mem_slab hS₂ hS₂' (fun x hx =>
      metric₁₂ x (hA.isEndTime_left.lt_time ht hx)) hy) fun _ y hy =>
        h4.metric_eq_one_of_mem_slab hS₁ hS₁' (fun x hx =>
          hP₁.metric_eq_one (hC.isEndTime_left.lt_time ht hx)) hy, fun _ =>
    hC.longerFamily_mem_cylindricalData hC' hm ht hS₁ hS₁' h4 h5
      (fun x hx => hP₁.metric_eq_one (hC.isEndTime_left.lt_time ht hx)) (fun x hx => ?_)
      (fun k Z hZ z y hz => hP₁.term_map (k := .inl k) hZ ht hz y) term₂₃ mem₁ h6⟩
  have h7 := hC.isEndTime_right.lt_time ht hx
  exact (congrArg₂ (· * ·) (hD.longer_eq_one_of_time_pos S₂ hn hD' x (ht.trans_lt h7))
    (metric₂₃ x h7)).trans (one_mul _)

end FurtherProofs.InstantonKnot.LongNeck
