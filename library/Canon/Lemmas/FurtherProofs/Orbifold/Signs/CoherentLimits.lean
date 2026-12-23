/-
Coherent signs for given limits, over cylinders and over bordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexNormal
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RelativeSigns

/-!
# Coherent signs for given limits

Let terms of order zero over a slice be given whose operators over the cylinder are isomorphisms.
Some of them may be complex linear.  The operators over the cylinder with these limits have signs
which multiply if the cylinder is cut, and which are the complex signs for complex linear limits.
The operators over a bordism with such limits have signs which fit to them.  So the signs relative
to complex linear limits do not depend on the choice of these limits.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.AreCoherentSigns`: such signs over a cylinder.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_areCoherentSigns`: they exist.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.exists_coherent`: signs over a bordism.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.exists_forall_areRelativeSigns`: **signs
  relative to any complex linear limits.**
-/

open scoped BoundedContinuousFunction Manifold RealInnerProductSpace Topology
open Filter Function Manifold MeasureTheory Set

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction HasParity ImaginaryForm IsGlueing IsLineAction IsMultiple
  IsNormalLine Multiplies Orients complexSigns endSign endSigns endSigns_neg_one endSigns_one
  fieldForm hasParity_of_isAlmostComplex imaginary imaginaryPair imaginaryProduct imaginarySymbol
  pairsIn valuesIn)

/-- The trivial action. -/
abbrev trivialAction (𝓛 : Type*) : MulAction Unit 𝓛 where
  smul _ s := s
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialAction

namespace SliceDatum

variable {N : SliceDatum (𝓡 3)} {𝓛 : Type*}

/-- The signs `σ s t` of the operators over the cylinder with the limits `β s` and `β t` are
**coherent**: they multiply if the cylinder is cut, and they are complex signs for the limits in
`C`, which are complex linear. -/
structure AreCoherentSigns (v : N.UnitForm) (β : 𝓛 → N.ZeroTerm) (C : Set 𝓛)
    (σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)) : Prop where
  isInvertible (s : 𝓛) : (N.line (.const ℝ (β s))).IsInvertible
  line_comp_jetStructure {s : 𝓛} : s ∈ C → N.line (.const ℝ (β s)) ∘L v.jetStructure =
    v.lpStructure ∘L N.line (.const ℝ (β s))
  orients (s t : 𝓛) : Orients (N.lines (-1) (β s) (β t)) (σ s t)
  multiplies (r s t : 𝓛) : ∀ᶠ a : Ioi (0 : ℝ) in atTop,
    Multiplies atTop (N.cuts (-1) (by norm_num) a) 1 (N.lines (-1) (β r) (β t)) (σ r t)
      (N.lines (-1) (β r) (β s)) (σ r s) (N.lines (-1) (β s) (β t)) (σ s t)
  isMultiple {s t : 𝓛} : s ∈ C → t ∈ C → IsMultiple 1 (N.lines (-1) (β s) (β t)) (σ s t)
    (complexSigns v.jetStructure v.lpStructure)

theorem isLineAction (β : 𝓛 → N.ZeroTerm) :
    IsLineAction atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) (by norm_num) a)
      (fun s t => N.lines (-1) (β s) (β t)) (1 : Unit →* _) (1 : Unit →* _) where
  isCarried _ := .of_forall fun _ => .of_forall fun _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  mem _ _ _ _ h := h

private theorem coeFn_jetStructure (v : N.UnitForm) (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.cylinder.imaginaryForms.jetValue (v.jetStructure K) =ᵐ[N.frame.cylinder.volume]
      fun p => (-imaginaryProduct.toContinuousBilinearMap (fieldForm (v.toFun p.2)))
        (N.bundle.cylinder.imaginaryForms.jetValue K p) := by
  rw [v.jetValue_jetStructure]
  exact v.coeFn_valueTerm _

private theorem lpStructure_comp_self (v : N.UnitForm) :
    v.lpStructure ∘L v.lpStructure = -.id ℝ _ :=
  ContinuousLinearMap.ext v.valueTerm_valueTerm

private theorem one_apply_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (g : Unit) (u : E) :
    (1 : Unit →* E ≃L[ℝ] E) g (A u) = A ((1 : Unit →* E ≃L[ℝ] E) g u) := rfl

private theorem one_eq_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set 𝓛} (s : 𝓛) (_ : s ∉ C) (g : Unit)
    (_ : g • s = s) : (1 : Unit →* E ≃L[ℝ] E) g = 1 ∧ (1 : Unit →* F ≃L[ℝ] F) g = 1 ∧
      ∀ t : 𝓛, g • t = t :=
  ⟨rfl, rfl, fun _ => rfl⟩

variable {v : N.UnitForm} {β : 𝓛 → N.ZeroTerm} {C : Set 𝓛}
  (hi : ∀ s, (N.line (.const ℝ (β s))).IsInvertible)
  (hβ : ∀ s ∈ C, N.line (.const ℝ (β s)) ∘L v.jetStructure =
    v.lpStructure ∘L N.line (.const ℝ (β s))) (hC : C.Nonempty)
include hi hβ hC

/-- The normal form for the trivial group. -/
theorem exists_isNormalLine_one : ∃ σ, IsNormalLine atTop
    (fun a : Ioi (0 : ℝ) => N.cuts (-1) (by norm_num) a) (fun s t => N.lines (-1) (β s) (β t))
    (1 : Unit →* _) (1 : Unit →* _) C (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ := by
  have hε : (-1 : ℝ) * -1 = 1 := by norm_num
  have h1 := isLineAction β
  simp only [line_eq hε, lines_eq hε] at hi h1 hβ ⊢
  exact MetricBundle.exists_isNormalLine (Ψ := N.frame.cylinderEnd (-1) hε)
    (F := N.bundle.imaginaryPairs) (F' := N.bundle.cylinder.imaginaryForms) (γ := imaginarySymbol)
    (L := (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary)))
    (L' := (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4))
    (A := v.jetStructure) (A' := v.lpStructure) (β := β)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (Y := fun y => -imaginaryProduct.toContinuousBilinearMap (fieldForm (v.toFun y)))
    (Y' := fun y => -imaginaryProduct.toContinuousBilinearMap (fieldForm (v.toFun y)))
    (coeFn_jetStructure v) v.coeFn_valueTerm v.jetStructure_comp_self
    (lpStructure_comp_self v) hi h1 hC (fun _ _ h => h) hβ
    (one_apply_comm _) (one_apply_comm _) one_eq_one

/-- **Coherent signs for given limits** exist. -/
theorem exists_areCoherentSigns : ∃ σ, AreCoherentSigns v β C σ :=
  (exists_isNormalLine_one hi hβ hC).imp fun _ h =>
    ⟨hi, fun hs => hβ _ hs, h.orients, h.multiplies, h.eq_given⟩

end SliceDatum

/-- The parity of the operators over a cylinder is the sum of the degrees of their two limits. -/
private theorem exists_degree {ι 𝓛 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {l : Filter ι}
    [l.NeBot] {Y : ι → InstantonKnot.Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
    (h : ∀ r s t, IsGlueing l Y (𝒟 r t) (𝒟 r s) (𝒟 s t)) :
    ∃ d : 𝓛 → ZMod 2, ∀ s t, HasParity (𝒟 s t) (d s + d t) := by
  rcases isEmpty_or_nonempty 𝓛 with _ | ⟨⟨s₀⟩⟩
  · exact ⟨0, isEmptyElim⟩
  choose d hd using fun s => (h s₀ s₀ s).second.exists_hasParity
  refine ⟨d, fun s t => ?_⟩
  obtain ⟨e, he⟩ := (h s s t).second.exists_hasParity
  rwa [(hd t).unique ((h s₀ s t).hasParity (hd s) he) (h s₀ s₀ t).second, ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

/-- The operators over a cylinder from one limit to complex linear ones have one parity. -/
theorem SliceDatum.AreCoherentSigns.exists_hasParity {N : SliceDatum (𝓡 3)} {v : N.UnitForm}
    {𝓛 : Type*} {β : 𝓛 → N.ZeroTerm} {C : Set 𝓛} {σ : 𝓛 → 𝓛 → BorderFunction
      N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (h : AreCoherentSigns v β C σ) (s : 𝓛) :
    ∃ e : ZMod 2, ∀ t ∈ C, HasParity (N.lines (-1) (β s) (β t)) e := by
  have hε : (-1 : ℝ) * -1 = 1 := by norm_num
  have h1 := isGlueing_lines hε h.isInvertible 0
  obtain ⟨d, hd⟩ := exists_degree h1
  rcases C.eq_empty_or_nonempty with rfl | ⟨t₀, h₀⟩
  · exact ⟨0, by simp⟩
  refine ⟨d s + d t₀, fun t ht => ?_⟩
  have h2 := (hd t t₀).unique (hasParity_of_isAlmostComplex v.jetStructure_comp_self
    (SliceDatum.lpStructure_comp_self v) fun K hK =>
      isAlmostComplex_of_mem_lines hε (β := ⟨_, h.isInvertible t, h.line_comp_jetStructure ht⟩)
        (β' := ⟨_, h.isInvertible t₀, h.line_comp_jetStructure h₀⟩) hK) (h1 t t t₀).whole
  rw [← CharTwo.add_eq_zero.1 h2]
  exact hd s t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {w : F.TwoForm} {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm} {𝓛 : Type*} {β₁ : 𝓛 → N₁.ZeroTerm}
  {β₀ : 𝓛 → N₀.ZeroTerm} {C : Set 𝓛}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction N₁.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N₁.frame.cylinder.volume)}
  {σ₀ : 𝓛 → 𝓛 → BorderFunction N₀.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N₀.frame.cylinder.volume)}

/-- The two ends. -/
private def both {α : Type*} (s t : α) : Fin 1 ⊕ Fin 1 → α
  | .inl _ => s
  | .inr _ => t

private theorem update_both_inl {α : Type*} (s t u : α) :
    update (both s t) (.inl 0) u = both u t := by
  funext k
  rcases k with k | k
  · obtain rfl := Subsingleton.elim k 0
    exact update_self ..
  · exact update_of_ne (by simp) ..

private theorem update_both_inr {α : Type*} (s t u : α) :
    update (both s t) (.inr 0) u = both s u := by
  funext k
  rcases k with k | k
  · exact update_of_ne (by simp) ..
  · obtain rfl := Subsingleton.elim k 0
    exact update_self ..

/-- The limits at the two ends. -/
private def limitAt (β₁ : 𝓛 → N₁.ZeroTerm) (β₀ : 𝓛 → N₀.ZeroTerm) : ∀ k : Fin 1 ⊕ Fin 1, 𝓛 →
    (Sum.elim (fun _ => N₁) (fun _ => N₀) k : SliceDatum (𝓡 3)).ZeroTerm
  | .inl _ => β₁
  | .inr _ => β₀

private theorem operators_both (s t : 𝓛) :
    (QuaternionBundle.Ends.operators W fun k => limitAt β₁ β₀ k (both s t k)) =
      W.operators (β₁ s) (β₀ t) :=
  congrArg (QuaternionBundle.Ends.operators W) (funext fun k => by rcases k with k | k <;> rfl)

private theorem endSign_inl (d : Fin 1 ⊕ Fin 1 → 𝓛 → ZMod 2) (a : (Fin 1 ⊕ Fin 1 → 𝓛) → ZMod 2)
    (x : Fin 1 ⊕ Fin 1 → 𝓛) (u : 𝓛) :
    endSign (Sum.elim (fun _ => -1) fun _ => 1) (fun _ => 0) d a x (.inl 0) u = 1 := by
  have h : (-1 : ℝ) ≠ 1 := by norm_num
  simp [endSign, h]

private theorem endSign_inr (d : Fin 1 ⊕ Fin 1 → 𝓛 → ZMod 2) (a : (Fin 1 ⊕ Fin 1 → 𝓛) → ZMod 2)
    (x : Fin 1 ⊕ Fin 1 → 𝓛) (u : 𝓛) :
    endSign (Sum.elim (fun _ => -1) fun _ => 1) (fun _ => 0) d a x (.inr 0) u =
      (-1) ^ ((d (.inr 0) (x (.inr 0)) + d (.inr 0) u) * a x).val := by
  simp [endSign]

namespace QuaternionBundle.Cobordism

variable (hw : Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
  (h₁ : SliceDatum.AreCoherentSigns v₁ β₁ C σ₁) (h₀ : SliceDatum.AreCoherentSigns v₀ β₀ C σ₀)
include hw h₁ h₀

/-- Signs over a bordism that are the complex signs for complex linear limits. -/
private theorem exists_complex : ∃ (a : 𝓛 → 𝓛 → ZMod 2) (d : 𝓛 → ZMod 2) (ρ : 𝓛 → 𝓛 →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)),
      (∀ s t, HasParity (W.operators (β₁ s) (β₀ t)) (a s t)) ∧
      (∀ s t, HasParity (N₀.lines 1 (β₀ s) (β₀ t)) (d s + d t)) ∧
      (∀ s t, Orients (W.operators (β₁ s) (β₀ t)) (ρ s t)) ∧
      (∀ s t u, Multiplies atTop (W.pieces (.inl 0)) 1 (W.operators (β₁ u) (β₀ t)) (ρ u t)
        (W.operators (β₁ s) (β₀ t)) (ρ s t) (N₁.lines (-1) (β₁ s) (β₁ u)) (σ₁ s u)) ∧
      (∀ s t u, Multiplies atTop (W.pieces (.inr 0)) ((-1) ^ ((d t + d u) * a s t).val)
        (W.operators (β₁ s) (β₀ u)) (ρ s u) (W.operators (β₁ s) (β₀ t)) (ρ s t)
        (N₀.lines 1 (β₀ t) (β₀ u)) (σ₀ u t)) ∧
      ∀ s ∈ C, ∀ t ∈ C, IsMultiple 1 (W.operators (β₁ s) (β₀ t))
        (complexSigns w.jetStructure w.lpStructure) (ρ s t) := by
  have h : (-1 : ℝ) * -1 = 1 := by norm_num
  obtain ⟨d₁, hd₁⟩ := exists_degree fun r s t =>
    SliceDatum.isGlueing_lines (ε := 1) (one_mul 1) h₁.isInvertible 0 r s t
  obtain ⟨d₀, hd₀⟩ := exists_degree fun r s t =>
    SliceDatum.isGlueing_lines (ε := 1) (one_mul 1) h₀.isInvertible 0 r s t
  obtain ⟨c, hc, ρ, h2, h3, h4⟩ := hw.exists_multiplies (𝓛 := fun _ => 𝓛) (𝓒 := fun _ => C) h
    (β := limitAt β₁ β₀) (f := fun _ => Subtype.val)
    (σ := fun | .inl _ => σ₁ | .inr _ => σ₀)
    (d := fun | .inl _ => d₁ | .inr _ => d₀) (r := fun _ => 0)
    (fun k s => by
      rcases k with k | k
      exacts [h₁.isInvertible s, h₀.isInvertible s])
    (fun k s => by
      rcases k with k | k
      exacts [h₁.line_comp_jetStructure s.2, h₀.line_comp_jetStructure s.2])
    (fun k s t => by
      rcases k with k | k
      exacts [h₁.orients s t, h₀.orients s t])
    (fun k r s t => by
      rcases k with k | k
      exacts [h₁.multiplies r s t, h₀.multiplies r s t])
    (fun k s t => by
      rcases k with k | k
      exacts [h₁.isMultiple s.2 t.2, h₀.isMultiple s.2 t.2])
    (fun k s t => by
      rcases k with k | k
      exacts [hd₁ s t, hd₀ s t])
    (fun j k hjk _ => by
      rcases j with j | j <;> rcases k with k | k
      · exact congrArg _ (Subsingleton.elim j k)
      · exact absurd hjk (by norm_num)
      · exact absurd hjk (by norm_num)
      · exact congrArg _ (Subsingleton.elim j k))
  have e (s t : 𝓛) : ∑ k : Fin 1 ⊕ Fin 1, (match k with | .inl _ => d₁ | .inr _ => d₀)
      (both s t k) = d₁ s + d₀ t := by simp [both]
  refine ⟨fun s t => c + (d₁ s + d₀ t), d₀, fun s t => ρ (both s t), fun s t => ?_, hd₀,
    fun s t => operators_both (W := W) s t ▸ h2 (both s t), fun s t u => ?_, fun s t u => ?_,
    fun s hs t ht => ?_⟩
  · have h5 := hc (both s t)
    rw [operators_both] at h5
    simpa [both] using h5
  · have h5 := h3 (both s t) (.inl 0) u
    simp only [update_both_inl, operators_both] at h5
    rw [endSign_inl] at h5
    exact endSigns_neg_one (σ := σ₁) s u ▸ h5
  · have h5 := h3 (both s t) (.inr 0) u
    simp only [update_both_inr, operators_both] at h5
    rw [endSign_inr, e] at h5
    exact endSigns_one (σ := σ₀) t u ▸ h5
  · have h5 := h4 (both ⟨s, hs⟩ ⟨t, ht⟩)
    have e : (fun k => ((both ⟨s, hs⟩ ⟨t, ht⟩ k : C) : 𝓛)) = both s t := by
      funext k
      rcases k with k | k <;> rfl
    rw [e] at h5
    exact operators_both (W := W) (β₁ := β₁) (β₀ := β₀) s t ▸ e ▸ h5

/-- **Coherent signs over a bordism** are signs relative to any complex linear limits. -/
theorem exists_coherent : ∃ (a : 𝓛 → 𝓛 → ZMod 2) (d : 𝓛 → ZMod 2) (ρ : 𝓛 → 𝓛 →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)),
      (∀ s t, HasParity (W.operators (β₁ s) (β₀ t)) (a s t)) ∧
      (∀ s t, HasParity (N₀.lines 1 (β₀ s) (β₀ t)) (d s + d t)) ∧
      (∀ s t u, Multiplies atTop (W.pieces (.inl 0)) 1 (W.operators (β₁ u) (β₀ t)) (ρ u t)
        (W.operators (β₁ s) (β₀ t)) (ρ s t) (N₁.lines (-1) (β₁ s) (β₁ u)) (σ₁ s u)) ∧
      (∀ s t u, Multiplies atTop (W.pieces (.inr 0)) ((-1) ^ ((d t + d u) * a s t).val)
        (W.operators (β₁ s) (β₀ u)) (ρ s u) (W.operators (β₁ s) (β₀ t)) (ρ s t)
        (N₀.lines 1 (β₀ t) (β₀ u)) (σ₀ u t)) ∧
      ∀ s t, ∀ s' ∈ C, ∀ t' ∈ C,
        W.AreRelativeSigns w (β₁ s) (β₁ s') (β₀ t) (β₀ t') (σ₁ s s') (σ₀ t t') (ρ s t) := by
  obtain ⟨a, d, ρ, ha, hd, hρ, h2, h3, hc⟩ := exists_complex hw h₁ h₀
  refine ⟨a, d, ρ, ha, hd, h2, h3, fun s t s' hs t' ht => ?_⟩
  have h4 := isGlueing_inr (W := W) (h₁.isInvertible s') (h₀.isInvertible t') (h₀.isInvertible t)
  have h5 : a s' t' = 0 := (ha _ _).unique (hasParity_of_isAlmostComplex w.jetStructure_comp_self
    w.lpStructure_comp_self fun _ hL => hw.isAlmostComplex hL fun
      | .inl _ => h₁.line_comp_jetStructure hs
      | .inr _ => h₀.line_comp_jetStructure ht) h4.first
  have h6 := h3 s' t' t
  rw [h5, mul_zero, ZMod.val_zero, pow_zero] at h6
  have h7 : IsMultiple 1 (W.operators (β₁ s') (β₀ t')) (ρ s' t')
      (complexSigns w.jetStructure w.lpStructure) := fun _ _ S hS h => by
    rw [hc s' hs t' ht S hS h, one_mul, one_mul]
  have h8 := h4.multiplies_of_isMultiple h6 (.refl _ _) h7 (.refl _ _) (one_mul 1) (one_mul 1)
  rw [one_mul, one_mul] at h8
  exact ⟨hρ _ _, ρ s' t, hρ _ _, h2 _ _ _, h8⟩

/-- **Signs relative to any complex linear limits.** -/
theorem exists_forall_areRelativeSigns (s t : 𝓛) : ∃ δ, ∀ s' ∈ C, ∀ t' ∈ C,
    W.AreRelativeSigns w (β₁ s) (β₁ s') (β₀ t) (β₀ t') (σ₁ s s') (σ₀ t t') δ :=
  (exists_coherent hw h₁ h₀).elim fun _ h => h.elim fun _ h => h.elim fun ρ h =>
    ⟨ρ s t, h.2.2.2.2 s t⟩

end QuaternionBundle.Cobordism

end FurtherProofs.Orbifold
