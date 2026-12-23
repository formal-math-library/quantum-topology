/-
Long necks over the parts of a slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Ends

/-!
# Long necks over parts

Ends of two four-orbifolds are joined in a long neck.  If the slices of these ends are disjoint
unions of parts, the same neck joins the ends with the parts as slices.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.sum`: the parts of two families of slices.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.divide`: **the ends with the parts are joined.**
-/

open Function Manifold Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace SliceDatum

/-- Slices are parts of themselves. -/
theorem areLocalParts_refl {κ : Type*} (N : κ → SliceDatum J) :
    AreLocalParts N N id fun k => OpenPartialHomeomorph.refl (N k).Slice where
  isClopenPart k := ⟨(N k).bundle.toMetricBundle.isIdentification_refl, rfl, isClosed_univ⟩
  bijective := bijective_id
  toFun_comp _ _ _ := rfl

variable {κ₁ κ₁' κ₂ κ₂' : Type*} {N₁ : κ₁ → SliceDatum J} {N₁' : κ₁' → SliceDatum J}
  {N₂ : κ₂ → SliceDatum J} {N₂' : κ₂' → SliceDatum J} {f₁ : κ₁' → κ₁} {f₂ : κ₂' → κ₂}
  {j₁ : ∀ e, OpenPartialHomeomorph (N₁' e).Slice (N₁ (f₁ e)).Slice}
  {j₂ : ∀ e, OpenPartialHomeomorph (N₂' e).Slice (N₂ (f₂ e)).Slice}

/-- The inclusions of the parts of two families of slices. -/
def sumInclusion (j₁ : ∀ e, OpenPartialHomeomorph (N₁' e).Slice (N₁ (f₁ e)).Slice)
    (j₂ : ∀ e, OpenPartialHomeomorph (N₂' e).Slice (N₂ (f₂ e)).Slice) : ∀ e, OpenPartialHomeomorph
      (Sum.elim N₁' N₂' e).Slice (Sum.elim N₁ N₂ (Sum.map f₁ f₂ e)).Slice
  | .inl e => j₁ e
  | .inr e => j₂ e

/-- **The parts of two families of slices.** -/
theorem AreLocalParts.sum (h₁ : AreLocalParts N₁' N₁ f₁ j₁) (h₂ : AreLocalParts N₂' N₂ f₂ j₂) :
    AreLocalParts (Sum.elim N₁' N₂') (Sum.elim N₁ N₂) (Sum.map f₁ f₂) (sumInclusion j₁ j₂) where
  isClopenPart := Sum.rec h₁.isClopenPart h₂.isClopenPart
  bijective := by
    refine ⟨?_, ?_⟩
    · rintro ⟨e | e, x⟩ ⟨e' | e', x'⟩ h <;> obtain ⟨h, h'⟩ := Sigma.mk.inj_iff.1 h
      · exact congrArg (fun p : Σ e, (N₁' e).Slice => (⟨.inl p.1, p.2⟩ :
          Σ e, (Sum.elim N₁' N₂' e).Slice)) (h₁.bijective.1 (a₁ := ⟨e, x⟩) (a₂ := ⟨e', x'⟩)
            (Sigma.ext (Sum.inl_injective h) h'))
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inr_ne_inl h).elim
      · exact congrArg (fun p : Σ e, (N₂' e).Slice => (⟨.inr p.1, p.2⟩ :
          Σ e, (Sum.elim N₁' N₂' e).Slice)) (h₂.bijective.1 (a₁ := ⟨e, x⟩) (a₂ := ⟨e', x'⟩)
            (Sigma.ext (Sum.inr_injective h) h'))
    · rintro ⟨k | k, y⟩
      · obtain ⟨⟨e, x⟩, h⟩ := h₁.bijective.2 ⟨k, y⟩
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
        obtain rfl := eq_of_heq h
        exact ⟨⟨.inl e, x⟩, rfl⟩
      · obtain ⟨⟨e, x⟩, h⟩ := h₂.bijective.2 ⟨k, y⟩
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
        obtain rfl := eq_of_heq h
        exact ⟨⟨.inr e, x⟩, rfl⟩
  toFun_comp := Sum.rec (fun e _ => h₁.toFun_comp e) fun e _ => h₂.toFun_comp e

end SliceDatum

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {η η' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J} {f : η' → η}
  {j : ∀ e, OpenPartialHomeomorph (K' e).Slice (K (f e)).Slice}

/-- The time on the ends with the parts of the slices. -/
private theorem isEndTime_divide {δ : ℝ} {κ κ' : Type*} {N : κ → SliceDatum J}
    {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} (h : SliceDatum.AreParts K' K f j)
    {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => δ) ε)}
    {W' : F.Ends (Sum.elim K' N') (Sum.elim (fun _ => δ) ε')}
    (hW : ∀ e p, (W'.endAt (.inl e)).map p = (W.endAt (.inl (f e))).map (p.1, j e p.2)) {s : M → ℝ}
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) :
    IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s where
  toIsNeckTime := hs.toIsNeckTime
  apply_map e p hp := (congrArg s (hW e p)).trans (hs.apply_map (f e) (p.1, j e p.2)
    (((W.endAt (.inl (f e))).mem_source_map _).2 (((W'.endAt (.inl e)).mem_source_map p).1 hp)))
  eq_neg_one x hx := hs.eq_neg_one x fun h1 => hx <| by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h1
    obtain ⟨⟨t, y⟩, h2, rfl⟩ := (W.endAt (.inl k)).map.image_source_eq_target.superset hk
    obtain ⟨⟨e, z⟩, h3⟩ := h.bijective.2 ⟨k, y⟩
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h3
    obtain rfl := eq_of_heq h3
    refine mem_iUnion.2 ⟨e, ?_⟩
    have h4 : (t, z) ∈ (W'.endAt (.inl e)).map.source :=
      ((W'.endAt (.inl e)).mem_source_map _).2 (((W.endAt (.inl (f e))).mem_source_map _).1 h2)
    exact (hW e (t, z)) ▸ (W'.endAt (.inl e)).map.map_source h4

/-- **The ends with the parts of the slices are joined** in the same neck. -/
theorem JoinsEnds.divide {κ₁ κ₁' κ₂ κ₂' : Type*} {N₁ : κ₁ → SliceDatum J} {N₁' : κ₁' → SliceDatum J}
    {N₂ : κ₂ → SliceDatum J} {N₂' : κ₂' → SliceDatum J} {ε₁ : κ₁ → ℝ} {ε₁' : κ₁' → ℝ} {ε₂ : κ₂ → ℝ}
    {ε₂' : κ₂' → ℝ} [J.Boundaryless] [I.Boundaryless] [I₁.Boundaryless]
    {W₁ : F'.Ends (Sum.elim K N₁) (Sum.elim (fun _ => 1) ε₁)}
    {W₂ : F''.Ends (Sum.elim K N₂) (Sum.elim (fun _ => -1) ε₂)} (hX : X.JoinsEnds F W₁ W₂)
    (h : SliceDatum.AreParts K' K f j)
    {W₁' : F'.Ends (Sum.elim K' N₁') (Sum.elim (fun _ => 1) ε₁')}
    {W₂' : F''.Ends (Sum.elim K' N₂') (Sum.elim (fun _ => -1) ε₂')}
    (h₁ : ∀ e p, (W₁'.endAt (.inl e)).map p = (W₁.endAt (.inl (f e))).map (p.1, j e p.2))
    (h₂ : ∀ e p, (W₂'.endAt (.inl e)).map p = (W₂.endAt (.inl (f e))).map (p.1, j e p.2)) :
    X.JoinsEnds F W₁' W₂' where
  isIdentification_left := hX.isIdentification_left
  isIdentification_right := hX.isIdentification_right
  isEndTime_left := isEndTime_divide h h₁ hX.isEndTime_left
  isEndTime_right := isEndTime_divide h h₂ hX.isEndTime_right
  apply_neck e t y ht := by
    rw [h₁, h₂]
    exact hX.apply_neck (f e) t (j e y) ht

end LongNeck

end FurtherProofs.Orbifold
