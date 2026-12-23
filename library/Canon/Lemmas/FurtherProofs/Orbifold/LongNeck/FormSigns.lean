/-
The signs of unions of four-orbifolds with ends which belong to self-dual two-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FormDegree
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedOrientations
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UnionOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmallWeightClasses

/-!
# The union law for signs which belong to two-forms

Some outgoing ends of a four-orbifold are joined to incoming ends of another one by longer and
longer necks, and self-dual two-forms of length one on the halves and on the whole orbifolds agree.
Then the signs which belong to them multiply, without a further sign.

## Main definitions

* `FurtherProofs.Orbifold.LongNeck.bothSigns`: the degrees and signs for two families of slices.
* `FurtherProofs.Orbifold.LongNeck.AreGluedForms`: the two-forms agree.

## Main results

* `FurtherProofs.Orbifold.LongNeck.multipliesAlong_labelClass`: **the union law** for operators
  with given limits.
* `FurtherProofs.Orbifold.LongNeck.IsStretching.exists_isGlued_of_isOrientedBy`: **the union law**
  for orientations of the linearised equations.
-/

open scoped Manifold Topology
open Filter Function Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (BorderFunction HasCoherentSigns ImaginaryForm IsGlueingAlong IsMultiple MultipliesAlong
  Orientation Pieces complexSigns endSign endSigns endSigns_neg_one endSigns_one fieldForm
  imaginaryProduct neg_one_pow_mul_self)
open FurtherProofs.PropertyP (FormSpace IsAlmostComplex)

noncomputable section

namespace FurtherProofs.Orbifold

open SliceDatum (ComplexTerm Label NormalSigns)

/-- Signs of complex linear operators multiply without a further factor. -/
private theorem eventually_eq_one {ι : Type*} {l : Filter ι} {E F : ι → Type*} {E₁ F₁ E₂ F₂ : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ : ι → ℤ} {𝒟 : ∀ i, Set (E i →L[ℝ] F i)}
    {σ : ∀ i, BorderFunction (E i) (F i)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {σ₁ : BorderFunction E₁ F₁}
    {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₂ : BorderFunction E₂ F₂}
    (h : MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) {J : ∀ i, E i →L[ℝ] E i} {J' : ∀ i, F i →L[ℝ] F i}
    {J₁ : E₁ →L[ℝ] E₁} {J₁' : F₁ →L[ℝ] F₁} {J₂ : E₂ →L[ℝ] E₂} {J₂' : F₂ →L[ℝ] F₂}
    (hP : ∀ᶠ i in l, (P i).IsComplex (J i) (J' i) (J₁.prodMap J₂) (J₁'.prodMap J₂'))
    (hJ : ∀ i, J i ∘L J i = -.id ℝ (E i)) (hJ' : ∀ i, J' i ∘L J' i = -.id ℝ (F i))
    (hJ₁ : J₁ ∘L J₁ = -.id ℝ E₁) (hJ₁' : J₁' ∘L J₁' = -.id ℝ F₁) (hJ₂ : J₂ ∘L J₂ = -.id ℝ E₂)
    (hJ₂' : J₂' ∘L J₂' = -.id ℝ F₂) (h𝒟 : ∀ i, ∀ T ∈ 𝒟 i, IsAlmostComplex (J i) (J' i) T)
    (h𝒟₁ : ∀ T ∈ 𝒟₁, IsAlmostComplex J₁ J₁' T) (h𝒟₂ : ∀ T ∈ 𝒟₂, IsAlmostComplex J₂ J₂' T)
    (hσ : ∀ i, IsMultiple 1 (𝒟 i) (σ i) (complexSigns (J i) (J' i)))
    (hσ₁ : IsMultiple 1 𝒟₁ σ₁ (complexSigns J₁ J₁'))
    (hσ₂ : IsMultiple 1 𝒟₂ σ₂ (complexSigns J₂ J₂')) : ∀ᶠ i in l, χ i = 1 := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.second.exists_isInvertible
  obtain ⟨δ, hδ, f⟩ := h.isExhausting.exists_complexSigns_eq hP hJ hJ' hJ₁ hJ₁' hJ₂ hJ₂' h𝒟 h𝒟₁ h𝒟₂
    S₁ S₂ hS₁ hS₂ i₁ i₂
  have e₁ := left_ne_zero_of_mul_eq_one (h.orients_first.mul_self hS₁ i₁)
  have e₂ := left_ne_zero_of_mul_eq_one (h.orients_second.mul_self hS₂ i₂)
  filter_upwards [f, h.eventually_exists hS₁ hS₂ i₁ i₂ hδ] with i g ⟨_, T, hT, s, j, e⟩
  have h1 := (hσ i _ (by rwa [Pieces.corner_glued]) j).symm.trans (g T hT s)
  rw [e, hσ₁ S₁ hS₁ i₁, hσ₂ S₂ hS₂ i₂] at h1
  simp only [one_mul] at h1
  exact mul_right_cancel₀ (mul_ne_zero e₁ e₂)
    ((mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h1).trans (one_mul _).symm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

section Coherent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Fintype κ] [DecidableEq κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ} {w : F.TwoForm}
  {σ : (∀ k, Label (D k).unitForm) → T.Metric →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}

/-- **Signs which belong to a two-form** are coherent. -/
theorem QuaternionBundle.Ends.AreFormSigns.hasCoherentSigns (h : W.AreFormSigns D r w σ)
    (hN : ∀ k, (N k).term.IsRegular) {𝓛 : κ → Type*} (f : ∀ k, 𝓛 k → Label (D k).unitForm) :
    HasCoherentSigns atTop W.pieces (fun x => W.labelClass (fun k => f k (x k)) 1)
      (fun x => σ (fun k => f k (x k)) 1)
      (fun k s t => (N k).lines (ε k) (f k s).term (f k t).term)
      (fun k s t => endSigns (ε k) (D k).signs (f k s) (f k t))
      (endSign ε (fun k => OrderDual.toDual (r k)) (fun k s => (D k).degree (f k s))
        fun x => 0 + ∑ k, (D k).degree (f k (x k))) := by
  have h1 (x : ∀ k, 𝓛 k) := (h.areLabelSigns.orientsMoving fun k => f k (x k)).orients 1
  have h2 (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) := h.areLabelSigns.multiplies (fun k => f k (x k)) k
    (f k t) 1
  simp only [QuaternionBundle.Ends.labelClass_one] at h1 h2 ⊢
  have hi (k : κ) (s : 𝓛 k) := (f k s).isInvertible_line (hN k)
  have h3 := InstantonKnot.AreEndCuts.hasCoherentSigns (D := F.principalPart)
    (K := fun k s => (N k).line (.const ℝ (f k s).term)) (σ := fun x => σ (fun k => f k (x k)) 1)
    (σ₀ := fun k s t => endSigns (ε k) (D k).signs (f k s) (f k t))
    (χ := endSign ε (fun k => OrderDual.toDual (r k)) (fun k s => (D k).degree (f k s))
      fun x => 0 + ∑ k, (D k).degree (f k (x k)))
    (𝒟₀ := fun k s t => (N k).lines (ε k) (f k s).term (f k t).term) W.areEndCuts
    (fun k => W.hasCylinder_line k (β := fun s => (f k s).term) (hi k))
    (W.hasEnds_operators (β := fun k s => (f k s).term) hi) h1
    (fun k s t => h.areLabelSigns.orients k (f k s) (f k t))
  refine h3 (fun x k t => ?_) fun x k => ?_
  · have h4 := h2 x k t
    rw [← show (fun j => f j (update x k t j)) = update (fun j => f j (x j)) k (f k t) from
      funext fun j => apply_update f x k t j] at h4
    exact h4
  · simp [endSign, CharTwo.add_self_eq_zero]

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {o : ∀ x, P.Signs (W.withLimits x)}

/-- Signs which belong to a two-form are the orientations which belong to it, for the first metric.
-/
private theorem exists_areSigns (ho : W.IsOrientedBy D r w o) (hP : P.IsCylindrical W) {l : Λ}
    (hl : P.metric l = 1) :
    ∃ σ, W.AreFormSigns D r w σ ∧ ∀ B, W.AreSigns o l B (σ (fun k => .inl (B k)) 1) ∧
      W.limitClass P l B = W.labelClass (fun k => (.inl (B k) : Label (D k).unitForm)) 1 := by
  obtain ⟨σ, h, h1⟩ := ho
  refine ⟨σ, h, fun B => ⟨h1 l 1 hl B, ?_⟩⟩
  rw [QuaternionBundle.Ends.labelClass_one]
  exact QuaternionBundle.Ends.limitClass_eq_operators hP (fun x => by rw [hl]; rfl)
    (fun k => (D k).unitForm) B

end Coherent

namespace LongNeck

/-- Operators over the cylinder which are moved in time have the same limits. -/
private theorem comp_comp_mem_lines {N : SliceDatum J} {β₀ β₁ : N.ZeroTerm}
    {T : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hT : T ∈ N.lines 1 β₀ β₁) (c : ℝ) :
    (((N.frame.isIdentification_translate c).lpEquiv (ImaginaryForm 4) rfl rfl).symm :
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume →L[ℝ] _) ∘L T ∘L
        ((MetricBundle.IsIdentification.jetEquiv (F := N.bundle.cylinder.imaginaryForms)
          (F' := N.bundle.cylinder.imaginaryForms)
          ((N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) rfl rfl :
            N.bundle.cylinder.imaginaryForms.jets ≃ₗᵢ[ℝ] N.bundle.cylinder.imaginaryForms.jets) :
              N.bundle.cylinder.imaginaryForms.jets →L[ℝ] _) ∈ N.lines 1 β₀ β₁ :=
  MetricBundle.moveLp_symm_comp_mem_lineOperators (Ψ := N.frame.cylinderEnd 1 (one_mul 1))
    (F := N.bundle.imaginaryPairs) (F' := N.bundle.cylinder.imaginaryForms)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) hT c

section Both

variable {η κ : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}

/-- The signs for two families of slices. -/
def bothSigns (DK : ∀ k, (K k).NormalSigns) (DN : ∀ k, (N k).NormalSigns) :
    ∀ k, (Sum.elim K N k).NormalSigns
  | .inl k => DK k
  | .inr k => DN k

variable {DK : ∀ k, (K k).NormalSigns} {DN : ∀ k, (N k).NormalSigns}

/-- The limits for two families of slices. -/
def bothLabels (s : ∀ k, Label (DK k).unitForm) (t : ∀ k, Label (DN k).unitForm) :
    ∀ k, Label (bothSigns DK DN k).unitForm
  | .inl k => s k
  | .inr k => t k

end Both

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {ρ : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (ρ i)} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} [l.NeBot] [Fintype η] [Fintype κ]
  [Fintype κ'] [DecidableEq η] [DecidableEq κ] [DecidableEq κ'] {DK : ∀ k, (K k).NormalSigns}
  {DN : ∀ k, (N k).NormalSigns} {DN' : ∀ k, (N' k).NormalSigns}
  (hK : ∀ k, (K k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
  (hN' : ∀ k, (N' k).term.IsRegular) {w' : F'.TwoForm} {w'' : F''.TwoForm} {w : ∀ i, (F i).TwoForm}
  {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ} {r : κ ⊕ κ' → ℕ}
  {q : (κ → ZMod 2) → (κ' → ZMod 2) → ZMod 2 → ZMod 2} (hq : IsFormDegree ε ε' r₁ r₂ r q)

section Labels

variable (hρ : Tendsto ρ l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
  (hW : ∀ i, (X i).HasOuterEnds W' W'' (W i)) {σ' : (∀ k, Label (bothSigns DK DN k).unitForm) →
    T'.Metric → BorderFunction F'.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T'.volume)}
  {σ'' : (∀ k, Label (bothSigns DK DN' k).unitForm) →
    T''.Metric → BorderFunction F''.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T''.volume)}
  {σ : ∀ i, (∀ k, Label (bothSigns DN DN' k).unitForm) →
    (T i).Metric → BorderFunction (F i).imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (T i).volume)}
  (h' : W'.AreFormSigns (bothSigns DK DN) r₁ w' σ')
  (h'' : W''.AreFormSigns (bothSigns DK DN') r₂ w'' σ'')
  (h : ∀ i, (W i).AreFormSigns (bothSigns DN DN') r (w i) (σ i))

include hK hN hN' hq hρ hW h' h'' h

/-- The signs multiply up to one sign for each neck. -/
private theorem exists_multipliesAlong_labelClass : ∃ χ : ι → ℤ, (∀ i, χ i * χ i = 1) ∧
    ∀ (x : ∀ k, Label (DK k).unitForm) (y : ∀ k, Label (DN k).unitForm)
      (z : ∀ k, Label (DN' k).unitForm), MultipliesAlong l
        (fun i => (X i).pieces (ImaginaryForm 4) (hX i).isIdentification_forms_left
          (hX i).isIdentification_forms_right)
        (fun i => χ i * (-1) ^ (q (fun k => (DN k).degree (y k)) (fun k => (DN' k).degree (z k))
          (∑ k, (DK k).degree (x k))).val)
        (fun i => (W i).labelClass (bothLabels y z) 1) (fun i => σ i (bothLabels y z) 1)
        (W'.labelClass (bothLabels x y) 1) (σ' (bothLabels x y) 1)
        (W''.labelClass (bothLabels x z) 1) (σ'' (bothLabels x z) 1) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₁ L
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₂ R
  have (i : ι) := OrbifoldSpace.sigmaCompactSpace_quotient I (M i)
  let 𝓨 := (∀ k, Label (DK k).unitForm) × (∀ k, Label (DN k).unitForm) ×
    ∀ k, Label (DN' k).unitForm
  let f₁ (k : η ⊕ κ) (z : 𝓨) : Label (bothSigns DK DN k).unitForm := bothLabels z.1 z.2.1 k
  let f₂ (k : η ⊕ κ') (z : 𝓨) : Label (bothSigns DK DN' k).unitForm := bothLabels z.1 z.2.2 k
  let f (k : κ ⊕ κ') (z : 𝓨) : Label (bothSigns DN DN' k).unitForm := bothLabels z.2.1 z.2.2 k
  have i₁ : ∀ k, (Sum.elim K N k).term.IsRegular := Sum.rec hK hN
  have i₂ : ∀ k, (Sum.elim K N' k).term.IsRegular := Sum.rec hK hN'
  have h₁ := h'.hasCoherentSigns i₁ f₁
  have h₂ := h''.hasCoherentSigns i₂ f₂
  have hM i := (h i).hasCoherentSigns (Sum.rec hN hN') f
  have h0 : ¬(-1 : ℝ) = 1 := by norm_num
  have hc (k : η) (s t : 𝓨) : (Sum.elim K N' (.inl k)).lines (Sum.elim (fun _ => -1) ε' (.inl k))
      (f₂ (.inl k) t).term (f₂ (.inl k) s).term = (Sum.elim K N (.inl k)).lines
        (Sum.elim (fun _ => 1) ε (.inl k)) (f₁ (.inl k) s).term (f₁ (.inl k) t).term ∧
      endSigns (Sum.elim (fun _ => -1) ε' (.inl k)) (bothSigns DK DN' (.inl k)).signs
        (f₂ (.inl k) t) (f₂ (.inl k) s) = endSigns (Sum.elim (fun _ => 1) ε (.inl k))
          (bothSigns DK DN (.inl k)).signs (f₁ (.inl k) s) (f₁ (.inl k) t) :=
    ⟨SliceDatum.lines_neg, (endSigns_neg_one _ _).trans (endSigns_one _ _).symm⟩
  have hg (x : η ⊕ κ → 𝓨) (y : η ⊕ κ' → 𝓨) (z : κ ⊕ κ' → 𝓨) (hxy : ∀ k, y (.inl k) = x (.inl k))
      (hxz : ∀ k, z (.inl k) = x (.inr k)) (hyz : ∀ k, z (.inr k) = y (.inr k)) :
      IsGlueingAlong l (fun i => (X i).pieces (ImaginaryForm 4) (hX i).isIdentification_forms_left
          (hX i).isIdentification_forms_right) (fun i => (W i).labelClass (fun k => f k (z k)) 1)
        (W'.labelClass (fun k => f₁ k (x k)) 1) (W''.labelClass (fun k => f₂ k (y k)) 1) := by
    simp only [QuaternionBundle.Ends.labelClass_one]
    exact isGlueingAlong_operators hρ hX hW (β := fun k => (f₁ k (x k)).term)
      (β' := fun k => (f₂ k (y k)).term) (β'' := fun k => (f k (z k)).term)
      ⟨fun k => congrArg (fun z : 𝓨 => (z.1 k).term) (hxy k),
        fun k => congrArg (fun z : 𝓨 => (z.2.1 k).term) (hxz k),
        fun k => congrArg (fun z : 𝓨 => (z.2.2 k).term) (hyz k)⟩
      (fun k => (f₁ k (x k)).isInvertible_line (i₁ k))
      fun k => (f₂ k (y k)).isInvertible_line (i₂ k)
  let d₁ (k : η ⊕ κ) (z : 𝓨) : ZMod 2 := (bothSigns DK DN k).degree (f₁ k z)
  let d₂ (k : η ⊕ κ') (z : 𝓨) : ZMod 2 := (bothSigns DK DN' k).degree (f₂ k z)
  let d (k : κ ⊕ κ') (z : 𝓨) : ZMod 2 := (bothSigns DN DN' k).degree (f k z)
  have p₁ (x : η ⊕ κ → 𝓨) : InstantonKnot.HasParity (W'.labelClass (fun k => f₁ k (x k)) 1)
      (0 + ∑ k, d₁ k (x k)) := (zero_add (∑ k, d₁ k (x k))).symm ▸ h'.hasParity _ 1
  have p₂ (x : η ⊕ κ' → 𝓨) : InstantonKnot.HasParity (W''.labelClass (fun k => f₂ k (x k)) 1)
      (0 + ∑ k, d₂ k (x k)) := (zero_add (∑ k, d₂ k (x k))).symm ▸ h''.hasParity _ 1
  obtain ⟨χ, hχ, h3⟩ := (areUnions hρ hX hW).exists_multipliesAlong
    (𝓛 := fun _ : SliceDatum J => 𝓨) h₁ h₂ hM
    (fun k s t => ⟨rfl, rfl⟩) (fun k s t => ⟨rfl, rfl⟩) hc
    (fun k b s t T hT => comp_comp_mem_lines hT b)
    (fun x y z hz => hg x y z hz.joined hz.left hz.right) p₁ p₂ (e := formSign q d₁ d₂)
    (fun x y => neg_one_pow_mul_self _)
    (fun x y w k t hw => hq.mul_joined (fun _ => rfl) (fun _ => zero_add _) (fun _ => zero_add _)
      hw.joined k t)
    (fun x y w k t hw => .of_forall fun _ => hq.mul_left (d := d) (fun _ => rfl)
      (fun _ => zero_add _) (fun _ => zero_add _) hw.joined (fun _ => rfl) (fun _ => rfl)
      (fun _ => zero_add _) hw.left hw.right k t)
    (fun x y w k t hw => .of_forall fun _ => hq.mul_right (d := d) (fun _ => rfl)
      (fun _ => zero_add _) hw.joined (fun _ => rfl) (fun _ => rfl)
      (fun _ => zero_add _) hw.left hw.right k t)
  exact ⟨χ, hχ, fun x y z => h3 (fun _ => ⟨x, y, z⟩) (fun _ => ⟨x, y, z⟩) (fun _ => ⟨x, y, z⟩)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

/-- On the halves of a long neck the two-form `w` is `w'` and `w''`. -/
structure AreGluedForms {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
    [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
    (X : LongNeck T' s T'' s' T r) (w' : F'.TwoForm) (w'' : F''.TwoForm) (w : F.TwoForm) :
    Prop where
  left (x : L) : s x < 3 / 2 * r → w.toFun (X.left x) = w'.toFun x
  right (x : R) : s' x < 3 / 2 * r → w.toFun (X.right x) = w''.toFun x

/-- **The union law** for the signs of operators with given limits: `x` and `y` over the halves,
which agree on the neck, and `z` over the whole orbifolds. -/
theorem multipliesAlong_labelClass (hw' : W'.IsAtEnds (fun k => (bothSigns DK DN k).unitForm) w')
    (hw'' : W''.IsAtEnds (fun k => (bothSigns DK DN' k).unitForm) w'')
    (hw : ∀ i, (W i).IsAtEnds (fun k => (bothSigns DN DN' k).unitForm) (w i))
    (hwX : ∀ᶠ i in l, AreGluedForms (X i) w' w'' (w i))
    {x : ∀ k, Label (bothSigns DK DN k).unitForm} {y : ∀ k, Label (bothSigns DK DN' k).unitForm}
    {z : ∀ k, Label (bothSigns DN DN' k).unitForm} (hxy : ∀ k : η, x (.inl k) = y (.inl k))
    (hxz : ∀ k : κ, z (.inl k) = x (.inr k)) (hyz : ∀ k : κ', z (.inr k) = y (.inr k)) :
    MultipliesAlong l (fun i => (X i).pieces (ImaginaryForm 4)
        (hX i).isIdentification_forms_left (hX i).isIdentification_forms_right)
      (fun _ => (-1) ^ (q (fun k => (DN k).degree (x (.inr k)))
        (fun k => (DN' k).degree (y (.inr k))) (∑ k, (DK k).degree (x (.inl k)))).val)
      (fun i => (W i).labelClass z 1) (fun i => σ i z 1) (W'.labelClass x 1) (σ' x 1)
      (W''.labelClass y 1) (σ'' y 1) := by
  obtain ⟨χ, -, h1⟩ := exists_multipliesAlong_labelClass hK hN hN' hq hρ hX hW h' h'' h
  let C (k : η) : ComplexTerm (DK k).unitForm := Classical.arbitrary _
  let C' (k : κ) : ComplexTerm (DN k).unitForm := Classical.arbitrary _
  let C'' (k : κ') : ComplexTerm (DN' k).unitForm := Classical.arbitrary _
  let C₁ : ∀ k, ComplexTerm (bothSigns DK DN k).unitForm := Sum.rec C C'
  let C₂ : ∀ k, ComplexTerm (bothSigns DK DN' k).unitForm := Sum.rec C C''
  let C₀ : ∀ k, ComplexTerm (bothSigns DN DN' k).unitForm := Sum.rec C' C''
  have e₁ : bothLabels (fun k => .inr (C k)) (fun k => .inr (C' k)) = fun k => .inr (C₁ k) :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have e₂ : bothLabels (fun k => .inr (C k)) (fun k => .inr (C'' k)) = fun k => .inr (C₂ k) :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have e₀ : bothLabels (fun k => .inr (C' k)) (fun k => .inr (C'' k)) = fun k => .inr (C₀ k) :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have h2 := h1 (fun k => .inr (C k)) (fun k => .inr (C' k)) fun k => .inr (C'' k)
  rw [e₁, e₂] at h2
  simp only [e₀, NormalSigns.degree_inr, Finset.sum_const_zero] at h2
  have h3 : ∀ᶠ i in l, χ i = 1 := by
    have h4 : q (fun _ => 0) (fun _ => 0) 0 = 0 := hq.apply_zero
    simp only [h4, ZMod.val_zero, pow_zero, mul_one] at h2
    refine eventually_eq_one h2 (hwX.mono fun i hi => ?_) (fun i => (w i).jetStructure_comp_self)
      (fun i => (w i).lpStructure_comp_self) w'.jetStructure_comp_self w'.lpStructure_comp_self
      w''.jetStructure_comp_self w''.lpStructure_comp_self (fun i T hT => ?_) (fun T hT => ?_)
      (fun T hT => ?_) (fun i => (h i).isMultiple_complexSigns C₀) (h'.isMultiple_complexSigns C₁)
      (h''.isMultiple_complexSigns C₂)
    · exact (X i).isComplex_pieces _ _ (Y := fun a => -imaginaryProduct (fieldForm ((w i).toFun a)))
        (Y₁ := fun a => -imaginaryProduct (fieldForm (w'.toFun a)))
        (Y₂ := fun a => -imaginaryProduct (fieldForm (w''.toFun a))) (w i).coeFn_lpStructure
        w'.coeFn_lpStructure w''.coeFn_lpStructure (w i).jetValue_jetStructure
        w'.jetValue_jetStructure w''.jetValue_jetStructure
        (fun a ha => congrArg (fun b => -imaginaryProduct (fieldForm b)) (hi.left a ha).symm)
        fun a ha => congrArg (fun b => -imaginaryProduct (fieldForm b)) (hi.right a ha).symm
    · rw [QuaternionBundle.Ends.labelClass_one] at hT
      exact (hw i).isAlmostComplex hT fun k => (C₀ k).2.2
    · rw [QuaternionBundle.Ends.labelClass_one] at hT
      exact hw'.isAlmostComplex hT fun k => (C₁ k).2.2
    · rw [QuaternionBundle.Ends.labelClass_one] at hT
      exact hw''.isAlmostComplex hT fun k => (C₂ k).2.2
  have e₃ : bothLabels (DK := DK) (DN := DN) (fun k => x (.inl k)) (fun k => x (.inr k)) = x :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have e₄ : bothLabels (DK := DK) (DN := DN') (fun k => x (.inl k)) (fun k => y (.inr k)) = y :=
    funext (Sum.rec hxy fun _ => rfl)
  have e₅ : bothLabels (DK := DN) (DN := DN') (fun k => x (.inr k)) (fun k => y (.inr k)) = z :=
    funext (Sum.rec (fun k => (hxz k).symm) fun k => (hyz k).symm)
  have h5 := h1 (fun k => x (.inl k)) (fun k => x (.inr k)) fun k => y (.inr k)
  rw [e₃, e₄] at h5
  simp only [e₅] at h5
  exact h5.congr (h3.mono fun i hi => (congrArg (· * _) hi).trans (one_mul _))

end Labels

include hK hN hN' hq

/-- **The union law** for orientations of the linearised equations which belong to two-forms, if the
metrics are those of the orbifolds at one parameter. -/
theorem IsStretching.exists_isGlued_of_isOrientedBy {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ']
    [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ']
    [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ''] [FiniteDimensional ℝ Λ']
    [FiniteDimensional ℝ Λ''] {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
    {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
    {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
    (hX : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hQ : ∀ i, (Q i).IsCylindrical (W i))
    (hm' : Q'.metric 0 = 1) (hm'' : Q''.metric 0 = 1) (hm : ∀ i, (Q i).metric 0 = 1)
    {o' : ∀ x, Q'.Signs (W'.withLimits x)} {o'' : ∀ x, Q''.Signs (W''.withLimits x)}
    {o : ∀ i x, (Q i).Signs ((W i).withLimits x)}
    (ho' : W'.IsOrientedBy (bothSigns DK DN) r₁ w' o')
    (ho'' : W''.IsOrientedBy (bothSigns DK DN') r₂ w'' o'')
    (ho : ∀ i, (W i).IsOrientedBy (bothSigns DN DN') r (w i) (o i))
    (hw' : W'.IsAtEnds (fun k => (bothSigns DK DN k).unitForm) w')
    (hw'' : W''.IsAtEnds (fun k => (bothSigns DK DN' k).unitForm) w'')
    (hw : ∀ i, (W i).IsAtEnds (fun k => (bothSigns DN DN' k).unitForm) (w i))
    (hwX : ∀ᶠ i in l, AreGluedForms (X i) w' w'' (w i)) (l₁ : Λ') (l₂ : Λ'')
    {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
    {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} (hB : ∀ k, B (.inl k) = B' (.inl k)) :
    ∃ U₁ ∈ 𝓝 l₁, ∃ U₂ ∈ 𝓝 l₂, Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
        (hX.joinsEnds i).isIdentification_forms_left (hX.joinsEnds i).isIdentification_forms_right)
      (fun _ _ _ => (-1) ^ (q (fun k => (DN k).degree (.inl (B (.inr k))))
        (fun k => (DN' k).degree (.inl (B' (.inr k))))
        (∑ k, (DK k).degree (.inl (B (.inl k))))).val)
      (fun i => (W i).nearSigns (o i) (U₁ ×ˢ U₂) (outerLimits B B')) (W'.nearSigns o' U₁ B)
      (W''.nearSigns o'' U₂ B') := by
  obtain ⟨σ', h', e'⟩ := exists_areSigns ho' hX.isCylindrical_left hm'
  obtain ⟨σ'', h'', e''⟩ := exists_areSigns ho'' hX.isCylindrical_right hm''
  choose σ h e using fun i => exists_areSigns (ho i) (hQ i) (hm i)
  have h1 := multipliesAlong_labelClass hK hN hN' hq hX.tendsto hX.joinsEnds hX.hasOuterEnds h' h''
    h hw' hw'' hw hwX (x := fun k => .inl (B k)) (y := fun k => .inl (B' k))
    (z := fun k => .inl (outerLimits B B' k)) (fun k => congrArg Sum.inl (hB k)) (fun _ => rfl)
    fun _ => rfl
  rw [← (e' B).2, ← (e'' B').2, ← show (fun i => (W i).limitClass (Q i) 0 (outerLimits B B')) =
    fun i => (W i).labelClass (fun k => (.inl (outerLimits B B' k) :
      Label (bothSigns DN DN' k).unitForm)) 1 from funext fun i => (e i _).2] at h1
  exact hX.exists_isGlued_of_multipliesAlong hQ hK hN hN' hX.isCylindrical_left.isStraight
    hX.isCylindrical_right.isStraight (fun i => (hQ i).isStraight) (e' B).1 (e'' B').1
    (fun i => (e i _).1) hB h1 l₁ l₂

end LongNeck

end FurtherProofs.Orbifold
