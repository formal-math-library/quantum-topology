/-
Signs over a four-orbifold with one incoming and one outgoing end, relative to signs at the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RelativeOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovedOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SliceTransposed
import Canon.Lemmas.FurtherProofs.SingularSigns.LineFramings

/-!
# Relative signs over a bordism

Over a four-orbifold with one incoming and one outgoing end the operators with complex linear limits
have complex signs.  If operators over the cylinders over the ends are joined with them, they get
any other limits.  So signs over the two cylinders give signs of all operators over the bordism.
With a small weight there are such signs for all limits, which do not jump as the weight changes.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.AreRelativeSigns.isMultiple`: they are
  unique.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.exists_areRelativeSigns`: they exist.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.exists_areSmallSigns`: they exist for all
  small weights.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction HasEnds ImaginaryForm IsGlueing IsMoving IsMultiple
  IsOperatorClass Multiplies Orients OrientsMoving Pieces complexSigns corner corner_together
  isInvertible_together together)

set_option maxSynthPendingDepth 3

section Abstract

variable {ι E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {l : Filter ι} [l.NeBot]

/-- If signs and the signs of the first pieces are changed by common factors and still multiply, the
factors agree. -/
private theorem eq_of_isMultiple {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {𝒟 : Set (E →L[ℝ] F)}
    {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ τ : BorderFunction E F}
    {σ₁ τ₁ : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₂ F₂} {c d χ : ℤ}
    (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (hσ : Orients 𝒟 σ) (hc : IsMultiple c 𝒟 σ τ)
    (hd : IsMultiple d 𝒟₁ σ₁ τ₁) (hσ' : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (hτ' : Multiplies l P χ 𝒟 τ 𝒟₁ τ₁ 𝒟₂ σ₂) : c = d := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.second.exists_isInvertible
  obtain ⟨ε₁, hε₁, e₁⟩ := hσ' S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε₂, hε₂, e₂⟩ := hτ' S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε₃, hε₃, e₃⟩ := h.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  rw [corner_together] at e₃
  obtain ⟨i, f₁, f₂, f₃, T, hT, s⟩ := (e₁.and (e₂.and (e₃.and
    (h.exists_isSplit hS₁ hS₂ (lt_min hε₁ (lt_min hε₂ hε₃)))))).exists
  have hT' : corner ((P i).glued T (together S₁ S₂)) ∈ 𝒟 := by rwa [Pieces.corner_glued]
  have j := f₃ T (s.mono ((min_le_right _ _).trans (min_le_right _ _)))
  have h1 := f₂ T hT (s.mono ((min_le_right _ _).trans (min_le_left _ _)))
  rw [hc _ hT' j, hd S₁ hS₁ i₁] at h1
  have h2 := hσ.mul_self hT' j
  rw [f₁ T hT (s.mono (min_le_left _ _))] at h1 h2
  linear_combination (-1) ^ (p₁ * (p₂ + q₂)) * (χ * (σ₁ S₁ * σ₂ S₂)) * h1 + (d - c) * h2

/-- Signs over a manifold with ends multiply up to one common sign if a cylinder is joined. -/
private theorem exists_multiplies {κ : Type*} [DecidableEq κ] {𝓛 : κ → Type*} {E₀ F₀ : κ → Type*}
    [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)]
    [∀ k, NormedSpace ℝ (F₀ k)] [∀ k, CompleteSpace (E₀ k)] [∀ k, CompleteSpace (F₀ k)]
    {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
    {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)}
    {𝒟 : (∀ k, 𝓛 k) → Set (E →L[ℝ] F)} {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)}
    (h : HasEnds l P Y 𝒟 𝒟₀) {x : ∀ k, 𝓛 k} {k : κ} {t : 𝓛 k} {σ σ' : BorderFunction E F}
    {σ₀ : BorderFunction (E₀ k) (F₀ k)} (hσ' : Orients (𝒟 (update x k t)) σ')
    (hσ : Orients (𝒟 x) σ) (hσ₀ : Orients (𝒟₀ k (x k) t) σ₀)
    {τ : 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)} {χ : ℤ}
    (hτ : ∀ s t, Orients (𝒟₀ k s t) (τ s t))
    (hτ' : ∀ r s t, ∀ᶠ a in l, Multiplies l (Y k a) χ (𝒟₀ k r t) (τ r t) (𝒟₀ k r s) (τ r s)
      (𝒟₀ k s t) (τ s t)) :
    ∃ ρ, ρ * ρ = 1 ∧ Multiplies l (P k) ρ (𝒟 (update x k t)) σ' (𝒟 x) σ (𝒟₀ k (x k) t) σ₀ := by
  have h1 := h.same x k (x k) t
  rw [update_eq_self] at h1
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h1.first.second.exists_isInvertible
  obtain ⟨p₃, q₃, S₃, hS₃, i₃⟩ := h1.later.second.exists_isInvertible
  exact h1.exists_multiplies_later hσ' hσ (hτ _ _) hσ₀ hS₂ hS₃ i₂ i₃
    ((hτ' (x k) (x k) t).frequently.mono fun a ha => ⟨_, ha S₂ S₃ hS₂ hS₃ i₂ i₃⟩)

/-- An orientation of a class. -/
theorem exists_orients {𝒟 : Set (E →L[ℝ] F)} (h : IsOperatorClass 𝒟) :
    ∃ σ, Orients 𝒟 σ := by
  obtain ⟨p, q, S, hS, i⟩ := h.exists_isInvertible
  exact (h.exists_orients hS i (one_mul 1)).imp fun _ => And.left

end Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

/-- Coherent signs over a cylinder, for all regular limits. -/
private theorem SliceDatum.exists_lineSigns {N : SliceDatum I} {ε : ℝ} (hε : ε * ε = 1) :
    ∃ τ : N.RegularTerm → N.RegularTerm → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume),
      (∀ s t, Orients (N.lines ε s.1 t.1) (τ s t)) ∧ ∀ r s t, ∀ᶠ a : Ioi (0 : ℝ) in atTop,
        Multiplies atTop (N.cuts ε hε a) 1 (N.lines ε r.1 t.1) (τ r t) (N.lines ε r.1 s.1) (τ r s)
          (N.lines ε s.1 t.1) (τ s t) := by
  have h (s : N.RegularTerm) := s.2
  simp only [line_eq hε, lines_eq hε] at h ⊢
  exact MetricBundle.exists_lineSigns (Ψ := N.frame.cylinderEnd ε hε)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) h
      (χ := fun _ _ => 1) fun _ _ => rfl

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {β : ∀ k, (N k).ZeroTerm}
  (hβ : ∀ k, ((N k).line (.const ℝ (β k))).IsInvertible) {k : κ} {c : (N k).ZeroTerm}
  (hc : ((N k).line (.const ℝ c)).IsInvertible)

include hβ hc

/-- The operators are glued if a cylinder is joined to an end. -/
private theorem isGlueing_operators : IsGlueing atTop (W.pieces k) (W.operators (update β k c))
    (W.operators β) ((N k).lines (ε k) (β k) c) := by
  have h := (W.hasEnds_operators (β := fun k (s : (N k).RegularTerm) => s.1) fun k s =>
    s.2).isGlueing (fun k => ⟨β k, hβ k⟩) k ⟨c, hc⟩
  simp only [apply_update (fun _ => Subtype.val)] at h
  exact h

/-- Signs multiply up to one common sign if a cylinder is joined to an end. -/
private theorem exists_multiplies_operators
    {σ σ' : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    {σ₀ : BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    (hσ' : Orients (W.operators (update β k c)) σ') (hσ : Orients (W.operators β) σ)
    (hσ₀ : Orients ((N k).lines (ε k) (β k) c) σ₀) : ∃ ρ, ρ * ρ = 1 ∧
      Multiplies atTop (W.pieces k) ρ (W.operators (update β k c)) σ' (W.operators β) σ
        ((N k).lines (ε k) (β k) c) σ₀ := by
  obtain ⟨τ, hτ, hτ'⟩ := SliceDatum.exists_lineSigns (N := N k) (W.sign_mul_self k)
  have h := exists_multiplies (W.hasEnds_operators (β := fun k (s : (N k).RegularTerm) => s.1)
    fun k s => s.2) (x := fun k => ⟨β k, hβ k⟩) (k := k) (t := ⟨c, hc⟩) (σ := σ) (σ' := σ')
      (σ₀ := σ₀)
  simp only [apply_update (fun _ => Subtype.val)] at h
  exact h hσ' hσ hσ₀ hτ hτ'

end QuaternionBundle.Ends

variable {N₁ N₀ : SliceDatum (𝓡 3)}

namespace QuaternionBundle.Cobordism

variable (W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀)

variable {W} {w : F.TwoForm} {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm} {β₁ c₁ : N₁.ZeroTerm}
  {β₀ c₀ : N₀.ZeroTerm}

section Glueing

variable {σ₁ : BorderFunction N₁.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N₁.frame.cylinder.volume)}
  {σ₀ : BorderFunction N₀.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N₀.frame.cylinder.volume)}
  {γ δ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}

/-- The limits at the two ends. -/
private def limits (β₁ : N₁.ZeroTerm) (β₀ : N₀.ZeroTerm) :
    ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N₁) (fun _ => N₀) k).ZeroTerm
  | .inl _ => β₁
  | .inr _ => β₀

variable (W) in
private theorem operators_eq (β₁ : N₁.ZeroTerm) (β₀ : N₀.ZeroTerm) :
    W.operators β₁ β₀ = Ends.operators W (limits β₁ β₀) :=
  congrArg (Ends.operators W) (funext fun k => by rcases k with k | k <;> rfl)

variable (W) in
private theorem operators_update_inl (β₁ c₁ : N₁.ZeroTerm) (β₀ : N₀.ZeroTerm) :
    Ends.operators W (update (limits β₁ β₀) (.inl 0) c₁) = W.operators c₁ β₀ := by
  refine (congrArg (Ends.operators W) (funext fun k => ?_)).trans (W.operators_eq c₁ β₀).symm
  rcases k with k | k
  · obtain rfl := Subsingleton.elim k 0
    exact update_self ..
  · exact update_of_ne (by simp) ..

variable (W) in
private theorem operators_update_inr (β₁ : N₁.ZeroTerm) (β₀ c₀ : N₀.ZeroTerm) :
    Ends.operators W (update (limits β₁ c₀) (.inr 0) β₀) = W.operators β₁ β₀ := by
  refine (congrArg (Ends.operators W) (funext fun k => ?_)).trans (W.operators_eq β₁ β₀).symm
  rcases k with k | k
  · exact update_of_ne (by simp) ..
  · obtain rfl := Subsingleton.elim k 0
    exact update_self ..

private theorem isInvertible_limits (h₁ : (N₁.line (.const ℝ β₁)).IsInvertible)
    (h₀ : (N₀.line (.const ℝ β₀)).IsInvertible) : ∀ k : Fin 1 ⊕ Fin 1,
      ((Sum.elim (fun _ => N₁) (fun _ => N₀) k).line (.const ℝ (limits β₁ β₀ k))).IsInvertible
  | .inl _ => h₁
  | .inr _ => h₀

/-- A cylinder is joined to the incoming end. -/
theorem isGlueing_inl (h₁ : (N₁.line (.const ℝ β₁)).IsInvertible)
    (h₁' : (N₁.line (.const ℝ c₁)).IsInvertible) (h₀ : (N₀.line (.const ℝ β₀)).IsInvertible) :
    IsGlueing atTop (W.pieces (.inl 0)) (W.operators c₁ β₀) (W.operators β₁ β₀)
      (N₁.lines (-1) β₁ c₁) := by
  have h := Ends.isGlueing_operators W (isInvertible_limits h₁ h₀) (k := .inl 0) (c := c₁) h₁'
  rwa [operators_update_inl, ← operators_eq] at h

/-- A cylinder is joined to the outgoing end. -/
theorem isGlueing_inr (h₁ : (N₁.line (.const ℝ β₁)).IsInvertible)
    (h₀' : (N₀.line (.const ℝ c₀)).IsInvertible) (h₀ : (N₀.line (.const ℝ β₀)).IsInvertible) :
    IsGlueing atTop (W.pieces (.inr 0)) (W.operators β₁ β₀) (W.operators β₁ c₀)
      (N₀.lines 1 c₀ β₀) := by
  have h := Ends.isGlueing_operators W (isInvertible_limits h₁ h₀') (k := .inr 0) (c := β₀) h₀
  rwa [operators_update_inr, ← operators_eq] at h

theorem exists_multiplies_inl (h₁ : (N₁.line (.const ℝ β₁)).IsInvertible)
    (h₁' : (N₁.line (.const ℝ c₁)).IsInvertible) (h₀ : (N₀.line (.const ℝ β₀)).IsInvertible)
    (hγ : Orients (W.operators c₁ β₀) γ) (hδ : Orients (W.operators β₁ β₀) δ)
    (hσ₁ : Orients (N₁.lines (-1) β₁ c₁) σ₁) : ∃ ρ, ρ * ρ = 1 ∧
      Multiplies atTop (W.pieces (.inl 0)) ρ (W.operators c₁ β₀) γ (W.operators β₁ β₀) δ
        (N₁.lines (-1) β₁ c₁) σ₁ := by
  have h := Ends.exists_multiplies_operators W (isInvertible_limits h₁ h₀) (k := .inl 0) (c := c₁)
    h₁' (σ := δ) (σ' := γ) (σ₀ := σ₁)
  rw [operators_update_inl, ← operators_eq] at h
  exact h hγ hδ hσ₁

theorem exists_multiplies_inr (h₁ : (N₁.line (.const ℝ β₁)).IsInvertible)
    (h₀' : (N₀.line (.const ℝ c₀)).IsInvertible) (h₀ : (N₀.line (.const ℝ β₀)).IsInvertible)
    (hγ : Orients (W.operators β₁ β₀) γ) (hδ : Orients (W.operators β₁ c₀) δ)
    (hσ₀ : Orients (N₀.lines 1 c₀ β₀) σ₀) : ∃ ρ, ρ * ρ = 1 ∧
      Multiplies atTop (W.pieces (.inr 0)) ρ (W.operators β₁ β₀) γ (W.operators β₁ c₀) δ
        (N₀.lines 1 c₀ β₀) σ₀ := by
  have h := Ends.exists_multiplies_operators W (isInvertible_limits h₁ h₀') (k := .inr 0) (c := β₀)
    h₀ (σ := δ) (σ' := γ) (σ₀ := σ₀)
  rw [operators_update_inr, ← operators_eq] at h
  exact h hγ hδ hσ₀

end Glueing

section Signs

variable {σ₁ : BorderFunction N₁.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N₁.frame.cylinder.volume)}
  {σ₀ : BorderFunction N₀.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N₀.frame.cylinder.volume)}
  {δ δ' : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  (h₁ : (N₁.line (.const ℝ β₁)).IsInvertible) (h₁' : (N₁.line (.const ℝ c₁)).IsInvertible)
  (h₀ : (N₀.line (.const ℝ β₀)).IsInvertible) (h₀' : (N₀.line (.const ℝ c₀)).IsInvertible)

include h₁ h₁' h₀ h₀'

/-- **Relative signs are unique.** -/
theorem AreRelativeSigns.isMultiple (h : W.AreRelativeSigns w β₁ c₁ β₀ c₀ σ₁ σ₀ δ)
    (h' : W.AreRelativeSigns w β₁ c₁ β₀ c₀ σ₁ σ₀ δ') : IsMultiple 1 (W.operators β₁ β₀) δ δ' := by
  obtain ⟨γ, hγ, h2, h3⟩ := h.exists_multiplies
  obtain ⟨γ', hγ', h2', h3'⟩ := h'.exists_multiplies
  have g := isGlueing_inl (W := W) h₁ h₁' h₀
  obtain ⟨c, -, hc⟩ := hγ.exists_isMultiple hγ' g.whole
  obtain ⟨d, -, hd⟩ := h.orients.exists_isMultiple h'.orients g.first
  obtain rfl := eq_of_isMultiple (isGlueing_inr (W := W) h₁' h₀' h₀) hγ hc (.refl _ _) h3 h3'
  exact eq_of_isMultiple g hγ hc hd h2 h2' ▸ hd

/-- **Relative signs exist** if the limits `c₁` and `c₀` are complex linear. -/
theorem exists_areRelativeSigns (hw : Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    (hc₁ : N₁.line (.const ℝ c₁) ∘L v₁.jetStructure = v₁.lpStructure ∘L N₁.line (.const ℝ c₁))
    (hc₀ : N₀.line (.const ℝ c₀) ∘L v₀.jetStructure = v₀.lpStructure ∘L N₀.line (.const ℝ c₀))
    (hσ₁ : Orients (N₁.lines (-1) β₁ c₁) σ₁) (hσ₀ : Orients (N₀.lines 1 c₀ β₀) σ₀) :
    ∃ δ, W.AreRelativeSigns w β₁ c₁ β₀ c₀ σ₁ σ₀ δ := by
  have g₁ := isGlueing_inl (W := W) h₁ h₁' h₀
  have g₀ := isGlueing_inr (W := W) h₁' h₀' h₀
  have hτ : Orients (W.operators c₁ c₀) (complexSigns w.jetStructure w.lpStructure) :=
    g₀.first.orients_complexSigns w.jetStructure_comp_self w.lpStructure_comp_self
      fun _ hL => hw.isAlmostComplex hL fun | .inl _ => hc₁ | .inr _ => hc₀
  obtain ⟨γ, hγ⟩ := exists_orients g₁.whole
  obtain ⟨δ, hδ⟩ := exists_orients g₁.first
  obtain ⟨ρ, hρ, h2⟩ := exists_multiplies_inl h₁ h₁' h₀ hγ hδ hσ₁
  obtain ⟨ρ', hρ', h3⟩ := exists_multiplies_inr h₁' h₀' h₀ hγ hτ hσ₀
  have hm (c : ℤ) (𝒟) (σ : BorderFunction F.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 T.volume)) : IsMultiple c 𝒟 σ ⟨fun S => c * σ S⟩ :=
      fun _ _ _ _ _ => rfl
  have hρρ : ρ * ρ' * (ρ * ρ') = 1 := by rw [mul_mul_mul_comm, hρ, hρ', one_mul]
  refine ⟨⟨fun S => ρ * ρ' * δ S⟩, hδ.of_isMultiple (hm _ _ _) hρρ, ⟨fun S => ρ' * γ S⟩,
    hγ.of_isMultiple (hm _ _ _) hρ', ?_, ?_⟩
  · have h4 := g₁.multiplies_of_isMultiple h2 (hm ρ' _ _) (hm (ρ * ρ') _ _) (.refl _ _) hρρ
      (one_mul 1)
    rwa [mul_one, show ρ' * (ρ * ρ') * ρ = 1 by linear_combination hρρ] at h4
  · have h4 := g₀.multiplies_of_isMultiple h3 (hm ρ' _ _) (.refl _ _) (.refl _ _) (one_mul 1)
      (one_mul 1)
    rwa [mul_one, mul_one, hρ'] at h4

end Signs

/-- Complex linear parts with a weight are complex linear. -/
theorem line_sub_comp_jetStructure {N : SliceDatum (𝓡 3)} (v : N.UnitForm) (β : N.ZeroTerm)
    (ε : ℝ) : N.line (.const ℝ (v.complexPart β - ε • .id ℝ _)) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (.const ℝ (v.complexPart β - ε • .id ℝ _)) := by
  have h := v.line_comp_jetStructure_iff.2 (v.product_comp_complexPart β)
  rw [SliceDatum.line_sub_smul]
  refine ContinuousLinearMap.ext fun K => (congrArg₂ (· - ·) (DFunLike.congr_fun h K)
    (congrArg (ε • ·) (v.jetValue_jetStructure K))).trans ?_
  exact (congrArg _ (map_smul v.lpStructure ε _).symm).trans (map_sub v.lpStructure _ _).symm

/-- The operators move with the weight. -/
theorem isMoving_operators {s : Set ℝ}
    (h₁ : ∀ ε : s, (N₁.line (.const ℝ (β₁ - (ε : ℝ) • .id ℝ _))).IsInvertible)
    (h₀ : ∀ ε : s, (N₀.line (.const ℝ (β₀ - (ε : ℝ) • .id ℝ _))).IsInvertible) :
    IsMoving (fun ε : s => -(ε : ℝ) • F.imaginaryForms.jetValue) fun ε : s =>
      W.operators (β₁ - (ε : ℝ) • .id ℝ _) (β₀ - (ε : ℝ) • .id ℝ _) := by
  have h := Ends.isMoving_operators W (β := limits β₁ β₀) continuous_subtype_val
    fun (ε : s) => fun | .inl _ => h₁ ε | .inr _ => h₀ ε
  have h' (ε : ℝ) : (fun k => limits β₁ β₀ k - ε • .id ℝ _) =
      limits (β₁ - ε • .id ℝ _) (β₀ - ε • .id ℝ _) := by
    funext k
    rcases k with k | k <;> rfl
  simp only [h', ← operators_eq] at h
  exact h

/-- **Relative signs exist** for all small weights. -/
theorem exists_areSmallSigns (hw : Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    {σ₁ : N₁.WeightSigns} {σ₀ : N₀.WeightSigns}
    (h₁ : N₁.AreSmallSigns (v₁.complexPart β₁) β₁ σ₁)
    (h₀ : N₀.AreSmallSigns (v₀.complexPart β₀) β₀ σ₀) :
    ∃ δ, W.AreSmallSigns w v₁ v₀ β₁ β₀ σ₁ σ₀ δ := by
  obtain ⟨ε₁, hε₁, D₁, k₁⟩ := h₁.exists_orientsMoving
  obtain ⟨ε₂, hε₂, D₀, k₀⟩ := h₀.exists_orientsMoving
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 ε₁ ∩ Ioc 0 ε₂ :=
    inter_mem (Ioc_mem_nhdsGT hε₁) (Ioc_mem_nhdsGT hε₂)
  obtain ⟨ε₀, hε₀, hi⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (h2.and (h₁.eventually_isInvertible.and h₀.eventually_isInvertible))
  replace k₁ := k₁.comap (continuous_inclusion fun ε hε => (hi hε).1.1)
  replace k₀ := k₀.comap (continuous_inclusion fun ε hε => (hi hε).1.2)
  have i₁ (ε : Ioc 0 ε₀) := (hi ε.2).2.1
  have i₀ (ε : Ioc 0 ε₀) := (hi ε.2).2.2
  have : SimplyConnectedSpace (Ioc 0 ε₀) :=
    haveI := (convex_Ioc 0 ε₀).contractibleSpace ⟨ε₀, right_mem_Ioc.2 hε₀⟩
    inferInstance
  have : LocallyPathConnectedSpace (Ioc 0 ε₀) := (convex_Ioc 0 ε₀).locallyPathConnectedSpace
  let e : Ioc 0 ε₀ := ⟨ε₀, right_mem_Ioc.2 hε₀⟩
  simp only [SliceDatum.lines_neg] at k₀
  obtain ⟨δ₀, hδ₀⟩ := exists_areRelativeSigns (i₁ e).2 (i₁ e).1 (i₀ e).2 (i₀ e).1 hw
    (line_sub_comp_jetStructure v₁ β₁ ε₀) (line_sub_comp_jetStructure v₀ β₀ ε₀) (k₁.orients e)
      (k₀.orients e)
  obtain ⟨γ₀, hγ₀, h3, h4⟩ := hδ₀.exists_multiplies
  obtain ⟨γ, hγ, hγ'⟩ := (isMoving_operators (W := W) (fun ε => (i₁ ε).1)
    fun ε => (i₀ ε).2).exists_orientsMoving (z₀ := e) hγ₀
  obtain ⟨δ, hδ, hδ'⟩ := (isMoving_operators (W := W) (fun ε => (i₁ ε).2)
    fun ε => (i₀ ε).2).exists_orientsMoving (z₀ := e) hδ₀.orients
  have hτ := (isMoving_operators (W := W) (fun ε => (i₁ ε).1)
    fun ε => (i₀ ε).1).orientsMoving_complexSigns w.jetStructure_comp_self w.lpStructure_comp_self
      fun ε _ hL => hw.isAlmostComplex hL fun
        | .inl _ => line_sub_comp_jetStructure v₁ β₁ ε
        | .inr _ => line_sub_comp_jetStructure v₀ β₀ ε
  have g₁ (ε) := isGlueing_inl (W := W) (i₁ ε).2 (i₁ ε).1 (i₀ ε).2
  have g₀ (ε) := isGlueing_inr (W := W) (i₁ ε).1 (i₀ ε).1 (i₀ ε).2
  replace h3 := (g₁ e).multiplies_of_isMultiple h3 hγ' hδ' (.refl _ _) (one_mul 1) (one_mul 1)
  replace h4 := (g₀ e).multiplies_of_isMultiple h4 hγ' (.refl _ _) (.refl _ _) (one_mul 1)
    (one_mul 1)
  simp only [mul_one] at h3 h4
  refine ⟨extend Subtype.val δ fun _ => δ₀, ε₀, hε₀, fun ε hε => ?_,
    fun ε => -(ε : ℝ) • F.imaginaryForms.jetValue, ?_⟩
  · rw [show extend Subtype.val δ (fun _ => δ₀) ε = δ ⟨ε, hε⟩ from
      Subtype.val_injective.extend_apply δ _ ⟨ε, hε⟩]
    exact ⟨hδ.orients ⟨ε, hε⟩, γ ⟨ε, hε⟩, hγ.orients ⟨ε, hε⟩,
      hγ.multiplies hδ k₁ g₁ h3 ⟨ε, hε⟩, hγ.multiplies hτ k₀ g₀ h4 ⟨ε, hε⟩⟩
  · simp only [Subtype.val_injective.extend_apply]
    exact hδ

end QuaternionBundle.Cobordism

end FurtherProofs.Orbifold
