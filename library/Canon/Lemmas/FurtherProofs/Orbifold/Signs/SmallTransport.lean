/-
The deformation to the complex linear part over a bordism, and borders of the limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReadBordism
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmallFormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Bordisms

/-!
# Deformed operators between spaces of sections

The linearised operator over a four-orbifold with one incoming and one outgoing end is deformed to
its complex linear part, with a small exponential weight.  Transport along this deformation compares
borders of the two limits.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreFormSigns.eventually_transportSign_iff`: **the
  transported sign** for all small weights.
-/

open scoped Manifold Topology
open Set Filter Manifold MeasureTheory SingularInstanton
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm IsMultiple OrientsMoving Pieces
  complexSigns continuous_withCorner corner corner_withCorner withCorner withCorner_corner)

noncomputable section

/-- The sign does not change if the corner moves a little. -/
private theorem FurtherProofs.InstantonKnot.OrientsMoving.eventually_withCorner {Z E F : Type*}
    [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {D : Z → E →L[ℝ] F}
    {𝒟 : Z → Set (E →L[ℝ] F)} {σ : Z → BorderFunction E F} (h : OrientsMoving D 𝒟 σ)
    {K : Z → E →L[ℝ] F} (hK : Continuous K) (hK' : ∀ z, K z ∈ 𝒟 z) {z : Z} {m n : ℕ}
    {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hS : corner S = K z) (hi : S.IsInvertible) :
    ∀ᶠ z' in 𝓝 z, (withCorner S (K z')).IsInvertible ∧ σ z' (withCorner S (K z')) = σ z S := by
  obtain ⟨V, hV, h1⟩ := h.exists_nhds z
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hi.eventually_nhds
  have h2 : Tendsto (fun z' => withCorner S (K z')) (𝓝 z) (𝓝 S) :=
    ((continuous_withCorner S).comp hK).tendsto' _ _
      ((congrArg (withCorner S) hS.symm).trans (withCorner_corner S))
  filter_upwards [hV, h2 (Metric.ball_mem_nhds S hr)] with z' hz' h3
  exact ⟨hb _ h3, (h1 z (mem_of_mem_nhds hV) z' hz' (hS ▸ hK' z)
    (corner_withCorner S (K z') ▸ hK' z') fun R hR =>
      hb R ((convex_ball S r).segment_subset (Metric.mem_ball_self hr) h3 hR)).symm⟩

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open FurtherProofs.Orbifold.LongNeck (bothLabels bothSigns)
open SliceDatum (AreContinuedSigns Label)

set_option maxSynthPendingDepth 3

/-- Two slices with signs are given by those at the two ends. -/
private theorem exists_heq_bothSigns (N : Fin 1 ⊕ Fin 1 → SliceDatum (𝓡 3))
    (D : ∀ e, (N e).NormalSigns) : ∃ (N₁ N₀ : SliceDatum (𝓡 3)) (D₁ : N₁.NormalSigns)
      (D₀ : N₀.NormalSigns), N = Sum.elim (fun _ => N₁) (fun _ => N₀) ∧
        HEq D (bothSigns (fun _ : Fin 1 => D₁) fun _ : Fin 1 => D₀) := by
  obtain ⟨N₁, N₀, rfl⟩ : ∃ N₁ N₀, N = Sum.elim (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀ :=
    ⟨N (.inl 0), N (.inr 0), funext fun e => by
      rcases e with e | e <;> obtain rfl := Subsingleton.elim e 0 <;> rfl⟩
  refine ⟨N₁, N₀, D (.inl 0), D (.inr 0), rfl, heq_of_eq (funext fun e => ?_)⟩
  rcases e with e | e <;> obtain rfl := Subsingleton.elim e 0 <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {τ : M → ℝ}
  {c : Fin 1 ⊕ Fin 1 → ℝ} {w : F.TwoForm}
  {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  {S : F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin 0 → ℝ)}
  {U Y : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]

section Cobordism

variable {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {hτ : Ends.IsClock W τ c} {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm} {β₁ : N₁.ZeroTerm}
  {β₀ : N₀.ZeroTerm}

/-- The limits at the two ends. -/
private theorem operators_eq
    (β : ∀ e, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) e).ZeroTerm) :
    Ends.operators W β = Cobordism.operators W (β (.inl 0)) (β (.inr 0)) :=
  congrArg (Ends.operators W) (funext fun e => by
    rcases e with e | e <;> obtain rfl := Subsingleton.elim e 0 <;> rfl)

/-- Signs which belong to a two-form are continued to relative signs for small weights. -/
private theorem AreFormSigns.exists_continued {D₁ : N₁.NormalSigns} {D₀ : N₀.NormalSigns}
    {σ : (∀ k, Label (bothSigns (fun _ : Fin 1 => D₁) (fun _ : Fin 1 => D₀) k).unitForm) →
      T.Metric → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : Ends.AreFormSigns W (bothSigns (fun _ => D₁) fun _ => D₀) (fun _ => 0) w σ)
    (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular) {ε₁ ε₀ : ℝ} {ς₁ ς₀}
    (hς₁ : AreContinuedSigns D₁.signs ε₁ ς₁) (hς₀ : AreContinuedSigns D₀.signs ε₀ ς₀)
    (X : ∀ k, {B // (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).term.IsCritical B})
    (hβ₁ : N₁.term.limitTerm (X (.inl 0)).2.1 = β₁)
    (hβ₀ : N₀.term.limitTerm (X (.inr 0)).2.1 = β₀) :
    ∃ δ : F.WeightSigns, Cobordism.AreSmallSigns W w D₁.unitForm D₀.unitForm β₁ β₀
        (fun ε => ς₁ ε (.inl (X (.inl 0))) (.inr (X (.inl 0))))
        (fun ε => ς₀ ε (.inl (X (.inr 0))) (.inr (X (.inr 0)))) δ ∧
      (∃ ε₂ > 0, ∃ K, OrientsMoving K (fun ε : Icc (0 : ℝ) ε₂ => Cobordism.operators W
        (β₁ - (ε : ℝ) • .id ℝ _) (β₀ - (ε : ℝ) • .id ℝ _)) fun ε => δ ε) ∧
      IsMultiple 1 (Cobordism.operators W β₁ β₀) (σ (fun k => .inl (X k)) 1) (δ 0) := by
  have h1 : (fun k => .inl (X k)) = bothLabels (DK := fun _ : Fin 1 => D₁)
      (DN := fun _ : Fin 1 => D₀) (fun _ => .inl (X (.inl 0))) fun _ => .inl (X (.inr 0)) :=
    funext fun k => by rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0 <;> rfl
  subst hβ₁ hβ₀
  exact (hσ.exists_areSmallSigns hN₁ hN₀ hς₁ hς₀ (X (.inl 0)) (X (.inr 0))).imp fun δ h =>
    ⟨h.1, h.2.1, fun p q S hS i => (h.2.2 S hS i).trans (by rw [h1])⟩

variable (hτ) in
/-- The sign for all small weights is that without a weight. -/
private theorem eventually_sign_eq (hL : L ∈ Cobordism.operators W β₁ β₀) {δ : F.WeightSigns}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {K} (hK : OrientsMoving K (fun ε : Icc (0 : ℝ) ε₀ =>
      Cobordism.operators W (β₁ - (ε : ℝ) • .id ℝ _) (β₀ - (ε : ℝ) • .id ℝ _)) fun ε => δ ε)
    (hS : corner S = L) (hS' : S.IsInvertible) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (withCorner S (F.withWeight (hτ.isExponent.const_mul ε) L)).IsInvertible ∧
        δ ε (withCorner S (F.withWeight (hτ.isExponent.const_mul ε) L)) = δ 0 S := by
  have h0 := left_mem_Icc.2 hε₀.le
  have h1 := hK.eventually_withCorner (z := ⟨0, h0⟩)
    (K := fun ε => F.withWeight (hτ.isExponent.const_mul ε) L)
    ((continuous_withWeight hτ.isExponent).comp continuous_subtype_val)
    (fun ε => Cobordism.withWeight_mem hτ hL ε) (hS.trans (withWeight_zero hτ.isExponent L).symm)
    hS'
  exact nhdsWithin_le_of_mem (Icc_mem_nhdsGT hε₀) ((eventually_nhds_subtype_iff (Icc 0 ε₀) ⟨0, h0⟩
    fun ε => (withCorner S (F.withWeight (hτ.isExponent.const_mul ε) L)).IsInvertible ∧
      δ ε (withCorner S (F.withWeight (hτ.isExponent.const_mul ε) L)) = δ 0 S).1 h1)

/-- There are relative signs for all small weights. -/
private theorem eventually_exists_areRelativeSigns (hL : L ∈ Cobordism.operators W β₁ β₀)
    {σ₁ : N₁.WeightSigns} {σ₀ : N₀.WeightSigns} {δ : F.WeightSigns}
    {ρ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hδ : Cobordism.AreSmallSigns W w v₁ v₀ β₁ β₀ σ₁ σ₀ δ ∧
      (∃ ε₀ > 0, ∃ K, OrientsMoving K (fun ε : Icc (0 : ℝ) ε₀ => Cobordism.operators W
        (β₁ - (ε : ℝ) • .id ℝ _) (β₀ - (ε : ℝ) • .id ℝ _)) fun ε => δ ε) ∧
      IsMultiple 1 (Cobordism.operators W β₁ β₀) ρ (δ 0))
    (hS : corner S = L) (hS' : S.IsInvertible) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ δ', ∃ S' :
      F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin 0 → ℝ),
        Cobordism.AreRelativeSigns W w (β₁ - ε • .id ℝ _) (v₁.complexPart β₁ - ε • .id ℝ _)
          (β₀ - ε • .id ℝ _) (v₀.complexPart β₀ - ε • .id ℝ _) (σ₁ ε) (σ₀ ε) δ' ∧
        corner S' = F.withWeight (hτ.isExponent.const_mul ε) L ∧ S'.IsInvertible ∧ δ' S' = ρ S := by
  obtain ⟨⟨ε₁, hε₁, h1, -⟩, ⟨ε₀, hε₀, K, hK⟩, h2⟩ := hδ
  filter_upwards [eventually_sign_eq hτ hL hε₀ hK hS hS', Ioc_mem_nhdsGT hε₁] with ε h3 hε
  exact ⟨δ ε, _, h1 ε hε, corner_withCorner S _, h3.1, h3.2.trans
    ((h2 S (hS ▸ hL) hS').trans (one_mul _))⟩

end Cobordism

variable {N : Fin 1 ⊕ Fin 1 → SliceDatum (𝓡 3)}
  {W : F.Ends N (Sum.elim (fun _ => -1) fun _ => 1)} {hτ : W.IsClock τ c}
  {D : ∀ e, (N e).NormalSigns} {σ : (∀ e, Label (D e).unitForm) → T.Metric →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  {ε₀ : Fin 1 ⊕ Fin 1 → ℝ} {ς : ∀ e, ℝ → (N e).EndLabel → (N e).EndLabel → BorderFunction
    (N e).bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 (N e).frame.cylinder.volume)}
  {X : ∀ e, {B // (N e).term.IsCritical B}}

/-- **The transported sign over a bordism** for all small weights `exp (ε t)` is the product of the
sign of the operator which belongs to the two-form and of the signs of the borders of its limits. -/
theorem AreFormSigns.eventually_transportSign_iff (hσ : W.AreFormSigns D (fun _ => 0) w σ)
    (hN : ∀ e, (N e).term.IsRegular) (hw : W.IsAtEnds (fun e => (D e).unitForm) w)
    (hς : ∀ e, AreContinuedSigns (D e).signs (ε₀ e) (ς e))
    (hL : L ∈ W.operators fun e => (N e).term.limitTerm (X e).2.1) (hS : corner S = L)
    (hS' : S.IsInvertible) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {U0 : Submodule ℝ U} {Y0 : Submodule ℝ Y}
      {Q0 Q : Set (U → ℝ)}
      {R : Realisation U0 Y0 Q0 F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
      {ν : Seminorm ℝ U0} {μ : Seminorm ℝ Y0} {A : ℝ → U → Y} {A₀ A₁ : U → Y},
      IsDeformation hτ L (w.complexPart L) ε R ν μ A A₀ A₁ Q → ∀ {m n : Fin 1 ⊕ Fin 1 → ℕ}
        {ψ : ∀ e, ℝ → Fin (m e) → Y} {q : ∀ e, ℝ → U → Fin (n e) → ℝ}
        {M₀ : ∀ e, Matrix (Fin (n e)) (Fin (m e)) ℝ} {s : Fin 1 ⊕ Fin 1 → ℤ},
        (∀ e t i, (fun u => q e t u i) ∈ Q) →
        (∀ e, R.HasPlacedSign ν μ atTop (fun r => (W.pieces e r).swap)
          ((N e).line ((D e).unitForm.switch ((N e).term.limitTerm (X e).2.1) -
            .const ℝ (ε • .id ℝ _))) (ς e ε (.inl (X e)) (.inr (X e)))
          (fun r => ψ e (2 * r + 3 + Sum.elim (fun _ => -1) (fun _ => 1) e * c e))
          (fun r => q e (2 * r + 3 + Sum.elim (fun _ => -1) (fun _ => 1) e * c e)) (M₀ e) (s e)) →
        ∀ {f : Border U Y}, R.HasReadSign
          (F.withWeight (hτ.isExponent.const_mul ε) (w.complexPart L))
          (complexSigns w.jetStructure w.lpStructure) f 1 → (∀ i, (fun u => f.Q u i) ∈ Q) →
            Even f.m → ∀ t : ℤ, (∀ᶠ a in atTop, TransportSign (fun r => A (a * (1 - 2 * r))) U0 Y0 Q
              ⟨m (.inl 0), n (.inl 0), ψ (.inl 0) a, q (.inl 0) a, M₀ (.inl 0)⟩
              (f.append ⟨m (.inr 0), n (.inr 0), ψ (.inr 0) a, q (.inr 0) a, M₀ (.inr 0)⟩) t) ↔
                t = σ (fun e => .inl (X e)) 1 S * (s (.inl 0) * s (.inr 0)) := by
  obtain ⟨N₁, N₀, D₁, D₀, h1, h2⟩ := exists_heq_bothSigns N D
  subst h1
  have h3 := eq_of_heq h2
  subst h3
  refine Exists.elim (hσ.exists_continued (hN (.inl 0)) (hN (.inr 0)) (hς (.inl 0)) (hς (.inr 0)) X
    rfl rfl) fun δ hδ => ?_
  have hw' : Ends.IsAtEnds W (fun | .inl _ => D₁.unitForm | .inr _ => D₀.unitForm) w := by
    refine (congrArg (Ends.IsAtEnds W · w) (funext ?_)).mp hw
    rintro (e | e) <;> rfl
  rw [operators_eq (W := W)] at hL
  refine (eventually_exists_areRelativeSigns (hτ := hτ) hL hδ hS hS').mono fun ε h U0 Y0 Q0 Q R ν μ
    A A₀ A₁ hA m n ψ q M₀ s hq hp f hf hfQ hfm t => ?_
  obtain ⟨δ', S', h1, h2, h3, h4⟩ := h
  have h5 := Realisation.hasReadSign_empty (R := R) h3 δ'
  rw [h2] at h5
  have h6 := hp (.inl 0)
  have h7 := hp (.inr 0)
  simp only [Sum.elim_inl, Sum.elim_inr, neg_one_mul, one_mul, ← sub_eq_add_neg, add_sub_assoc,
    add_assoc] at h6 h7
  have h8 := hA.transportSign_iff hL (Cobordism.complexPart_mem hL hw') h1
    (b₁ := D₁.unitForm.switch (N₁.term.limitTerm (X (.inl 0)).2.1))
    (b₀ := D₀.unitForm.switch (N₀.term.limitTerm (X (.inr 0)).2.1)) (fun _ => rfl) (fun _ => rfl) h5
    (fun i => i.elim0) hf hfQ hfm (hq _) (hq _) h6 h7 t
  refine (eventually_congr (.of_forall fun a => ?_)).trans (h8.trans (Eq.congr_right ?_))
  · exact iff_of_eq (congrArg (TransportSign _ _ _ _ · _ t)
      (Realisation.empty_append _ _ _ _).symm)
  · change (-1) ^ (0 * _) * _ = _
    rw [zero_mul, pow_zero, one_mul, h4]

end FurtherProofs.Orbifold.QuaternionBundle.Ends
