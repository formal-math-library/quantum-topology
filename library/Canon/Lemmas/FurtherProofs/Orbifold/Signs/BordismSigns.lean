/-
Coherent signs over a four-orbifold with two ends are relative signs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ContinuedSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RelativeSigns

/-!
# Coherent signs over a bordism

The linearised equations over a four-orbifold with one incoming and one outgoing end have coherent
signs, which are unique up to one common sign.  If the signs over the cylinders over the ends are in
normal form, they are the signs relative to the framings of the limits and to a self-dual two-form.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.exists_areSmallSigns`
-/

open scoped Manifold ContDiff
open Set Filter Function Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsMultiple Multiplies Orients OrientsMoving
  complexSigns corner endSigns endSigns_neg_one endSigns_one)
open SliceDatum (LabelSigns endTerm)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm}

namespace QuaternionBundle.Ends

/-- The slices at the two ends. -/
private abbrev slices (N₁ N₀ : SliceDatum (𝓡 3)) : Fin 1 ⊕ Fin 1 → SliceDatum (𝓡 3) :=
  Sum.elim (fun _ => N₁) fun _ => N₀

/-- The signs of the two ends. -/
private abbrev sides : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => -1) fun _ => 1

private theorem injective_sides : Injective sides := by
  rintro (j | j) (k | k) h
  · exact congrArg _ (Subsingleton.elim j k)
  · norm_num at h
  · norm_num at h
  · exact congrArg _ (Subsingleton.elim j k)

/-- The limits at the two ends. -/
private def labels (s₁ : N₁.EndLabel) (s₀ : N₀.EndLabel) : ∀ k, (slices N₁ N₀ k).EndLabel
  | .inl _ => s₁
  | .inr _ => s₀

/-- The two-forms at the two ends. -/
private def unitForms (v₁ : N₁.UnitForm) (v₀ : N₀.UnitForm) : ∀ k, (slices N₁ N₀ k).UnitForm
  | .inl _ => v₁
  | .inr _ => v₀

/-- The critical connections at the two ends. -/
private def critical (X₁ : {B // N₁.term.IsCritical B}) (X₀ : {B // N₀.term.IsCritical B}) :
    ∀ k, {B // (slices N₁ N₀ k).term.IsCritical B}
  | .inl _ => X₁
  | .inr _ => X₀

private theorem inl_critical (X₁ : {B // N₁.term.IsCritical B}) (X₀ : {B // N₀.term.IsCritical B}) :
    (fun k => .inl (critical X₁ X₀ k)) = labels (.inl X₁) (.inl X₀) :=
  funext fun k => by rcases k with k | k <;> rfl

private theorem inr_critical (X₁ : {B // N₁.term.IsCritical B}) (X₀ : {B // N₀.term.IsCritical B}) :
    (fun k => .inr (critical X₁ X₀ k)) = labels (.inr X₁) (.inr X₀) :=
  funext fun k => by rcases k with k | k <;> rfl

private theorem update_inl (s₁ t : N₁.EndLabel) (s₀ : N₀.EndLabel) :
    update (labels s₁ s₀) (.inl 0) t = labels t s₀ := by
  funext k
  rcases k with k | k
  · obtain rfl := Subsingleton.elim k 0
    exact update_self ..
  · exact update_of_ne (by simp) ..

private theorem update_inr (s₁ : N₁.EndLabel) (s₀ t : N₀.EndLabel) :
    update (labels s₁ s₀) (.inr 0) t = labels s₁ t := by
  funext k
  rcases k with k | k
  · exact update_of_ne (by simp) ..
  · obtain rfl := Subsingleton.elim k 0
    exact update_self ..

private theorem operators_labels (z : ℝ) (s₁ : N₁.EndLabel) (s₀ : N₀.EndLabel) :
    Ends.operators W (fun k => endTerm (unitForms v₁ v₀ k) z (labels s₁ s₀ k)) =
      Cobordism.operators W (endTerm v₁ z s₁) (endTerm v₀ z s₀) :=
  congrArg (Ends.operators W) (funext fun k => by rcases k with k | k <;> rfl)

/-- **Coherent signs** for a small weight are relative signs. -/
private theorem areRelativeSigns {w : F.TwoForm} {z : ℝ}
    {ρ : (∀ k, (slices N₁ N₀ k).EndLabel) →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    {ς : ∀ k, (slices N₁ N₀ k).EndLabel → (slices N₁ N₀ k).EndLabel →
      BorderFunction (slices N₁ N₀ k).bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 (slices N₁ N₀ k).frame.cylinder.volume)}
    (hρ : ∀ x, Orients (Ends.operators W fun k => endTerm (unitForms v₁ v₀ k) z (x k)) (ρ x))
    (hm : ∀ x k t, (sides k = 1 → ∃ C : ∀ k, {B // (slices N₁ N₀ k).term.IsCritical B},
        x = fun k => .inr (C k)) → Multiplies atTop (W.pieces k) 1
      (Ends.operators W fun j => endTerm (unitForms v₁ v₀ j) z (update x k t j)) (ρ (update x k t))
      (Ends.operators W fun j => endTerm (unitForms v₁ v₀ j) z (x j)) (ρ x)
      ((slices N₁ N₀ k).lines (sides k) (endTerm (unitForms v₁ v₀ k) z (x k))
        (endTerm (unitForms v₁ v₀ k) z t)) (endSigns (sides k) (ς k) (x k) t))
    (hC : ∀ C : ∀ k, {B // (slices N₁ N₀ k).term.IsCritical B},
      IsMultiple 1 (Ends.operators W fun k => endTerm (unitForms v₁ v₀ k) z (.inr (C k)))
        (complexSigns w.jetStructure w.lpStructure) (ρ fun k => .inr (C k)))
    (X₁ : {B // N₁.term.IsCritical B}) (X₀ : {B // N₀.term.IsCritical B}) :
    Cobordism.AreRelativeSigns W w (endTerm v₁ z (.inl X₁)) (endTerm v₁ z (.inr X₁))
      (endTerm v₀ z (.inl X₀)) (endTerm v₀ z (.inr X₀)) (ς (.inl 0) (.inl X₁) (.inr X₁))
      (ς (.inr 0) (.inl X₀) (.inr X₀)) (ρ (labels (.inl X₁) (.inl X₀))) := by
  have h1 (s₁ : N₁.EndLabel) (s₀ : N₀.EndLabel) :
      Orients (Cobordism.operators W (endTerm v₁ z s₁) (endTerm v₀ z s₀)) (ρ (labels s₁ s₀)) := by
    rw [← operators_labels]
    exact hρ _
  have h2 (s₁ t : N₁.EndLabel) (s₀ : N₀.EndLabel) : Multiplies atTop (W.pieces (.inl 0)) 1
      (Cobordism.operators W (endTerm v₁ z t) (endTerm v₀ z s₀)) (ρ (labels t s₀))
      (Cobordism.operators W (endTerm v₁ z s₁) (endTerm v₀ z s₀)) (ρ (labels s₁ s₀))
      (N₁.lines (-1) (endTerm v₁ z s₁) (endTerm v₁ z t)) (ς (.inl 0) s₁ t) := by
    have h := hm (labels s₁ s₀) (.inl 0) t fun h => by norm_num at h
    have e : endSigns (-1) (ς (.inl 0)) s₁ t = ς (.inl 0) s₁ t := endSigns_neg_one ..
    rw [update_inl] at h
    rw [← operators_labels, ← operators_labels, ← e]
    exact h
  have h3 (t : N₀.EndLabel) : Multiplies atTop (W.pieces (.inr 0)) 1
      (Cobordism.operators W (endTerm v₁ z (.inr X₁)) (endTerm v₀ z t)) (ρ (labels (.inr X₁) t))
      (Cobordism.operators W (endTerm v₁ z (.inr X₁)) (endTerm v₀ z (.inr X₀)))
      (ρ (labels (.inr X₁) (.inr X₀))) (N₀.lines 1 (endTerm v₀ z (.inr X₀)) (endTerm v₀ z t))
      (ς (.inr 0) t (.inr X₀)) := by
    have h := hm (labels (.inr X₁) (.inr X₀)) (.inr 0) t fun _ =>
      ⟨critical X₁ X₀, (inr_critical X₁ X₀).symm⟩
    have e : endSigns 1 (ς (.inr 0)) (.inr X₀) t = ς (.inr 0) t (.inr X₀) := endSigns_one ..
    rw [update_inr] at h
    rw [← operators_labels, ← operators_labels, ← e]
    exact h
  have h4 : IsMultiple 1 (Cobordism.operators W (endTerm v₁ z (.inr X₁)) (endTerm v₀ z (.inr X₀)))
      (complexSigns w.jetStructure w.lpStructure) (ρ (labels (.inr X₁) (.inr X₀))) := by
    rw [← operators_labels, ← inr_critical]
    exact hC (critical X₁ X₀)
  refine ⟨h1 _ _, ρ (labels (.inr X₁) (.inl X₀)), h1 _ _, h2 _ _ _,
    fun _ _ _ _ S₁ S₂ hS₁ hS₂ i₁ i₂ => ?_⟩
  have h5 := h3 (.inl X₀) S₁ S₂ hS₁ hS₂ i₁ i₂
  rwa [(h4 S₁ hS₁ i₁).trans (one_mul _)] at h5

/-- **Coherent signs over a bordism** are relative signs, up to one common sign. -/
theorem IsCoherent.exists_areSmallSigns (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular)
    {w : F.TwoForm} (hw : Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    {d : ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass → ZMod 2}
    {o₁ : N₁.Signs} {o₀ : N₀.Signs} {σ₁ : LabelSigns v₁} {σ₀ : LabelSigns v₀}
    (ho₁ : SliceDatum.IsNormal v₁ o₁ σ₁) (ho₀ : SliceDatum.IsNormal v₀ o₀ σ₀) {ε₁ ε₀ : ℝ} {ς₁ ς₀}
    (hς₁ : SliceDatum.AreContinuedSigns σ₁ ε₁ ς₁) (hς₀ : SliceDatum.AreContinuedSigns σ₀ ε₀ ς₀)
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
    (hP : P.IsCylindrical W) {o : ∀ x, P.Signs (Ends.withLimits W x)}
    (ho : Ends.IsCoherent W (fun _ => 0) d (fun | .inl _ => o₁ | .inr _ => o₀) P o) {l : Λ}
    (hl : ∀ x, (P.metric l).toFun x = 1) :
    ∃ e : ℤˣ, ∀ (X₁ : {B // N₁.term.IsCritical B}) (X₀ : {B // N₀.term.IsCritical B}), ∃ δ,
      Cobordism.AreSmallSigns W w v₁ v₀ (N₁.term.limitTerm X₁.2.1) (N₀.term.limitTerm X₀.2.1)
        (fun ε => ς₁ ε (.inl X₁) (.inr X₁)) (fun ε => ς₀ ε (.inl X₀) (.inr X₀)) δ ∧
      (∃ ε₂ > 0, ∃ D, OrientsMoving D (fun ε : Icc (0 : ℝ) ε₂ =>
        Cobordism.operators W (N₁.term.limitTerm X₁.2.1 - (ε : ℝ) • .id ℝ _)
          (N₀.term.limitTerm X₀.2.1 - (ε : ℝ) • .id ℝ _)) fun ε => δ ε) ∧
      ∀ {A : M → FormSpace} (hA : A ∈ Ends.near W (fun | .inl _ => X₁ | .inr _ => X₀)) {p q : ℕ}
        {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
          Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}, corner S = P.operator l A →
        S.IsInvertible → (Ends.nearSigns W o univ (fun | .inl _ => X₁ | .inr _ => X₀)).sign
          ⟨(l, A), mem_univ l, hA⟩ S = e * δ 0 S := by
  have hε : 0 < min ε₁ ε₀ := lt_min hς₁.pos hς₀.pos
  have h := ho.exists_smallSigns (v := unitForms v₁ v₀) (σ := fun | .inl _ => σ₁ | .inr _ => σ₀)
    (ς := fun | .inl _ => ς₁ | .inr _ => ς₀) injective_sides hw hP
    (fun | .inl _ => hN₁ | .inr _ => hN₀) hl (fun | .inl _ => ho₁ | .inr _ => ho₀) hε
    fun | .inl _ => hς₁.mono hε (min_le_left _ _) | .inr _ => hς₀.mono hε (min_le_right _ _)
  obtain ⟨ρ, h1, h2, h3, h4, e, h5⟩ := h
  refine ⟨e, fun X₁ X₀ => ⟨ρ (labels (.inl X₁) (.inl X₀)), ⟨min ε₁ ε₀, hε, fun ε hε => ?_, ?_⟩,
    ⟨min ε₁ ε₀, hε, ?_⟩, fun {A} hA {p q S} hS i => ?_⟩⟩
  · refine areRelativeSigns (ρ := fun x => ρ x ε) (fun x => ?_) (h3 ε hε) (h4 ε hε) X₁ X₀
    obtain ⟨D, hD⟩ := h1 x
    exact hD.orients ⟨ε, hε⟩
  · have h6 := h1 (labels (.inl X₁) (.inl X₀))
    simp only [operators_labels] at h6
    exact h6
  · have h6 := h2 (critical X₁ X₀)
    have h7 (z : ℝ) : Ends.operators W (fun k => endTerm (unitForms v₁ v₀ k) z
        (.inl (critical X₁ X₀ k))) =
          Cobordism.operators W (endTerm v₁ z (.inl X₁)) (endTerm v₀ z (.inl X₀)) := by
      rw [← operators_labels, ← inl_critical]
    simp only [h7, inl_critical] at h6
    exact h6
  · have h6 := h5 (critical X₁ X₀) hA hS i
    rw [inl_critical] at h6
    exact h6

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
