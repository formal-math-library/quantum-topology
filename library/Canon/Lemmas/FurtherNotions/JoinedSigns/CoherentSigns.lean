/-
Signs over a cobordism and over the cylinders over its ends that fit together.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.JoinedTransport
import Canon.Lemmas.FurtherNotions.JoinedSigns.LimitSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherOrder

/-!
# Signs of joined operators

Cylinders are joined to the two ends of a cobordism.  The signs over the cobordism relative to
complex linear limits fit to coherent signs over the cylinders.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.AreSmallSigns.areJoinedSigns`: signs relative
  to coherent signs fit together.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm Multiplies Orients)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {w : F.TwoForm} {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm} {ι : Type*} {x₁ : ι → N₁.ZeroTerm}
  {x₀ : ι → N₀.ZeroTerm} {ε₁ ε₀ ε : ℝ} {ς₁ : ι ⊕ ι → ι ⊕ ι → N₁.WeightSigns}
  {ς₀ : ι ⊕ ι → ι ⊕ ι → N₀.WeightSigns}

namespace QuaternionBundle.Cobordism

variable {i j : ι} {δ δ' : F.WeightSigns}

private theorem exists_joined {δ δ' : BorderFunction F.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 T.volume)}
    (hw : Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    (h₁ : SliceDatum.AreLimitSigns v₁ x₁ ε₁ ς₁) (h₀ : SliceDatum.AreLimitSigns v₀ x₀ ε₀ ς₀)
    (e₁ : ε ∈ Ioc 0 ε₁) (e₀ : ε ∈ Ioc 0 ε₀)
    (hδ : W.AreRelativeSigns w (v₁.limit x₁ ε (.inl j)) (v₁.limit x₁ ε (.inr j))
      (v₀.limit x₀ ε (.inl j)) (v₀.limit x₀ ε (.inr j)) (ς₁ (.inl j) (.inr j) ε)
      (ς₀ (.inl j) (.inr j) ε) δ)
    (hδ' : W.AreRelativeSigns w (v₁.limit x₁ ε (.inl i)) (v₁.limit x₁ ε (.inr i))
      (v₀.limit x₀ ε (.inl i)) (v₀.limit x₀ ε (.inr i)) (ς₁ (.inl i) (.inr i) ε)
      (ς₀ (.inl i) (.inr i) ε) δ') :
    ∃ η, Orients (W.operators (v₁.limit x₁ ε (.inl i)) (v₀.limit x₀ ε (.inl j))) η ∧
      Multiplies atTop (W.pieces (.inl 0)) 1
        (W.operators (v₁.limit x₁ ε (.inl i)) (v₀.limit x₀ ε (.inl j))) η
        (W.operators (v₁.limit x₁ ε (.inl j)) (v₀.limit x₀ ε (.inl j))) δ
        (N₁.lines (-1) (v₁.limit x₁ ε (.inl j)) (v₁.limit x₁ ε (.inl i))) (ς₁ (.inl j) (.inl i) ε) ∧
      Multiplies atTop (fun a => (W.pieces (.inr 0) a).swap) 1
        (W.operators (v₁.limit x₁ ε (.inl i)) (v₀.limit x₀ ε (.inl j))) η
        (N₀.lines 1 (v₀.limit x₀ ε (.inl i)) (v₀.limit x₀ ε (.inl j))) (ς₀ (.inl j) (.inl i) ε)
        (W.operators (v₁.limit x₁ ε (.inl i)) (v₀.limit x₀ ε (.inl i))) δ' := by
  obtain ⟨a, d, ρ, ha, hd, hρ₁, hρ₀, hρ⟩ :=
    exists_coherent hw (h₁.areCoherentSigns e₁) (h₀.areCoherentSigns e₀)
  have hi₁ := h₁.isInvertible e₁
  have hi₀ := h₀.isInvertible e₀
  have h4 (s t : ι ⊕ ι) (k : ι) := hρ s t _ (mem_range_self k) _ (mem_range_self k)
  have h5 := (h4 (.inl j) (.inl j) j).isMultiple (hi₁ _) (hi₁ _) (hi₀ _) (hi₀ _) hδ
  have h6 := (h4 (.inl i) (.inl i) i).isMultiple (hi₁ _) (hi₁ _) (hi₀ _) (hi₀ _) hδ'
  have g₁ := isGlueing_inl (W := W) (hi₁ (.inl j)) (hi₁ (.inl i)) (hi₀ (.inl j))
  have g₀ := isGlueing_inr (W := W) (hi₁ (.inl i)) (hi₀ (.inl i)) (hi₀ (.inl j))
  have h8 := (h4 (.inl i) (.inl j) i).orients
  refine ⟨ρ (.inl i) (.inl j), h8, ?_, ?_⟩
  · exact g₁.multiplies_of_isMultiple (hρ₁ (.inl j) (.inl j) (.inl i)) (.refl _ _) h5 (.refl _ _)
      (one_mul 1) (one_mul 1)
  · have h7 := g₀.multiplies_swap h8 (ha (.inl i) (.inl i))
      (hd (.inl i) (.inl j)) (hρ₀ (.inl i) (.inl i) (.inl j))
    rw [mul_comm (a _ _), ← mul_pow, neg_one_mul, neg_neg, one_pow] at h7
    exact g₀.swap.multiplies_of_isMultiple h7 (.refl _ _) (.refl _ _) h6 (one_mul 1) (one_mul 1)

/-- **Signs relative to coherent signs fit together.** -/
theorem AreSmallSigns.areJoinedSigns
    (hδ : W.AreSmallSigns w v₁ v₀ (x₁ j) (x₀ j) (ς₁ (.inl j) (.inr j)) (ς₀ (.inl j) (.inr j)) δ)
    (hδ' : W.AreSmallSigns w v₁ v₀ (x₁ i) (x₀ i) (ς₁ (.inl i) (.inr i)) (ς₀ (.inl i) (.inr i)) δ')
    (hw : Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    (h₁ : SliceDatum.AreLimitSigns v₁ x₁ ε₁ ς₁) (h₀ : SliceDatum.AreLimitSigns v₀ x₀ ε₀ ς₀) :
    W.AreJoinedSigns (x₁ i) (x₁ j) (x₀ i) (x₀ j) (ς₁ (.inl j) (.inl i)) (ς₀ (.inl j) (.inl i)) δ
      δ' := by
  obtain ⟨ε₂, hε₂, h2, -⟩ := hδ
  obtain ⟨ε₃, hε₃, h3, -⟩ := hδ'
  filter_upwards [Ioc_mem_nhdsGT h₁.pos, Ioc_mem_nhdsGT h₀.pos, Ioc_mem_nhdsGT hε₂,
    Ioc_mem_nhdsGT hε₃] with ε e₁ e₀ e₂ e₃
  exact exists_joined hw h₁ h₀ e₁ e₀ (h2 ε e₂) (h3 ε e₃)

end QuaternionBundle.Cobordism

end FurtherProofs.Orbifold
