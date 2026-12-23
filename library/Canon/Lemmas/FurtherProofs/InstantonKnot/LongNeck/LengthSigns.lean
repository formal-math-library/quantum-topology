/-
Signs of operators over two necks of any lengths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SteadySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LongerFamily

/-!
# Signs and the lengths of two necks

A four-manifold has two necks which become longer, and the perturbation stays what it is.  Consider
operators which contain the linearised equations at one connection for all these lengths and have
the same further unknowns and equations.  If they are invertible for all late lengths, then their
signs are the same.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.sign_longerFamily_eq`: **the signs**.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂] [IsManifold I ∞ M₁₂]
  {M₂₃ : Type*} [TopologicalSpace M₂₃] [ChartedSpace H M₂₃] [IsManifold I ∞ M₂₃]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H M₃] [IsManifold I ∞ M₃]
  {T : MetricFrame I M 4} {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4}
  {T₁ : MetricFrame I M₁ 4} {T₃ : MetricFrame I M₃ 4} {F : QuaternionBundle T}
  {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃} {F₁ : QuaternionBundle T₁}
  {F₃ : QuaternionBundle T₃} {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ}
  {A : LongNeck T₁₂ u T₃ s₃ T b} {C : LongNeck T₁ s₁ T₂₃ v T a} {η η' κ κ' : Type*}
  {K : η → SliceDatum J} {K' : η' → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
  {W₂₃ : F₂₃.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  {P : Family F Unit} {Q : Perturbation F} {r : κ ⊕ κ' → ℕ}
  {d : ∀ k, (Sum.elim N N' k).CriticalClass → ZMod 2} {o₀ : ∀ k, (Sum.elim N N' k).Signs}
  {x : ∀ k, (Sum.elim N N' k).CriticalClass} {Z : M → FormSpace} {c : ℝ≥0} {R R₀ : ℝ} {p q : ℕ}

/-- **The signs do not change** with the lengths of the two necks. -/
theorem sign_longerFamily_eq (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
    (hC : C.JoinsEnds F W₁ W₂₃) (hC' : C.HasOuterEnds W₁ W₂₃ W) {S₁ : Slab a} {S₂ : Slab b}
    (σ : W.SignSystem Q r d o₀) (hR₀ : 0 < R₀) (hQ : ∀ x ∈ Q.support, R₀ ≤ W.time x)
    (hP : ∀ {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n),
      (hC.longerFamily hC' S₁ hm (hA.longerFamily hA' S₂ hn P)).IsOver W Q)
    (hZ : F.theory.IsField Z) (hc : F.imaginaryForms.IsEmbedded c) (hZx : Z ∈ W.withLimits x)
    {V : ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
    (hVP : ∀ {m n} (hm : 0 ≤ m) (hn : 0 ≤ n), corner (V m n hm hn) =
      (hC.longerFamily hC' S₁ hm (hA.longerFamily hA' S₂ hn P)).operator () Z)
    (hV : ∀ {m n m' n'} (hm : 0 ≤ m) (hn : 0 ≤ n) (hm' : 0 ≤ m') (hn' : 0 ≤ n'),
      HaveSameBorder (V m n hm hn) (V m' n' hm' hn'))
    (hi : ∀ {m n} (hm : 0 ≤ m) (hn : 0 ≤ n), R ≤ m → R ≤ n → (V m n hm hn).IsInvertible)
    {m n m' n' : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hm' : 0 ≤ m') (hn' : 0 ≤ n') (hRm : R ≤ m)
    (hRn : R ≤ n) (hRm' : R ≤ m') (hRn' : R ≤ n') :
    (σ.signs (hP hm hn) x).sign ⟨((), Z), hZx⟩ (V m n hm hn) =
      (σ.signs (hP hm' hn') x).sign ⟨((), Z), hZx⟩ (V m' n' hm' hn') := by
  -- all late lengths as squares
  have h0 (a : ℝ) : 0 ≤ max R 0 + a ^ 2 := add_nonneg (le_max_right R 0) (sq_nonneg a)
  have h1 (a : ℝ) : R ≤ max R 0 + a ^ 2 :=
    (le_max_left R 0).trans (le_add_of_nonneg_right (sq_nonneg a))
  have h2 {m : ℝ} (h : R ≤ m) (hm : 0 ≤ m) : ∃ a : ℝ, m = max R 0 + a ^ 2 :=
    ⟨√(m - max R 0), by rw [Real.sq_sqrt (sub_nonneg.2 (max_le h hm)), add_sub_cancel]⟩
  have h3 : ContDiff ℝ ∞ fun a : ℝ => max R 0 + a ^ 2 := contDiff_const.add (contDiff_id.pow 2)
  obtain ⟨m, rfl⟩ := h2 hRm hm
  obtain ⟨n, rfl⟩ := h2 hRn hn
  obtain ⟨m', rfl⟩ := h2 hRm' hm'
  obtain ⟨n', rfl⟩ := h2 hRn' hn'
  have ht (l : ℝ × ℝ) : (hC.longerFamily hC' S₁ (h0 l.1)
      (hA.longerFamily hA' S₂ (h0 l.2) P)).term () = P.term () := rfl
  refine σ.sign_eq_of_haveSameBorder (Λ := ℝ × ℝ)
    (P := fun l => hC.longerFamily hC' S₁ (h0 l.1) (hA.longerFamily hA' S₂ (h0 l.2) P))
    (S := fun l => V _ _ (h0 l.1) (h0 l.2)) (fun l => hP _ _) ?_
    (hC.longerFamily hC' S₁ (h0 0) (hA.longerFamily hA' S₂ (h0 0) P)).isCompact_core
    (fun l x hx => (hC.longerFamily hC' S₁ (h0 l.1)
      (hA.longerFamily hA' S₂ (h0 l.2) P)).metric_eq_one () hx) (fun l y hy => ?_) hZ hc hZx
    (fun l l' => (ht l).trans (ht l').symm) (fun _ _ => hV _ _ _ _) (fun _ => hVP _ _)
    (fun l => hi _ _ (h1 _) (h1 _)) (m, n) (m', n')
  · exact ((C.isSmoothFamily_longer S₁).comp (h3.comp contDiff_fst)).mul
      (((A.isSmoothFamily_longer S₂).comp (h3.comp contDiff_snd)).mul
        (MetricFrame.isSmoothFamily_const (P.metric ())))
  · have h4 : R₀ ≤ W.time y := closure_minimal hQ
      (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous) hy
    have h5 (l : ℝ × ℝ) (y : M) (hy : 0 < W.time y) : ((hC.longerFamily hC' S₁ (h0 l.1)
        (hA.longerFamily hA' S₂ (h0 l.2) P)).metric ()).toFun y = (P.metric ()).toFun y := by
      show (C.longer S₁ _).toFun y * ((A.longer S₂ _).toFun y * (P.metric ()).toFun y) = _
      rw [hC.longer_eq_one_of_time_pos S₁ (h0 _) hC' y hy, one_mul,
        hA.longer_eq_one_of_time_pos S₂ (h0 _) hA' y hy, one_mul]
    have h6 : ∀ᶠ y in 𝓝 y, (P.metric ()).toFun y = 1 ∧ 0 < W.time y := by
      filter_upwards [(hP (h0 l.1) (h0 l.2)).eventually_eq_one () hy, (isOpen_lt continuous_const
        W.isEndSystem.contMDiff.continuous).mem_nhds (hR₀.trans_le h4)] with y h6 h7
      exact ⟨(h5 l y h7).symm.trans h6, h7⟩
    exact (h6.prod_inr_nhds l).mono fun z hz => (h5 z.1 z.2 hz.2).trans hz.1

end FurtherProofs.InstantonKnot.LongNeck
