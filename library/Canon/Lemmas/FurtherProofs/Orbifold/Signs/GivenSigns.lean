/-
Coherent signs of operators with given limits at the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EitherSign
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenLimits

/-!
# Coherent signs of operators with given limits

Let terms of order zero over the ends of a four-orbifold be given whose operators over the cylinders
are isomorphisms, and let these operators have signs which multiply.  Then the operators over the
orbifold with these limits have coherent signs.  They can be chosen so that they are the signs of a
complex structure wherever the limits are complex linear.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAtEnds.exists_multiplies`
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Function Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι κ : Type*} [DecidableEq κ] [Finite κ] {𝓛 𝓒 : κ → Type*} {l : Filter ι} [l.NeBot]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)]
  [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
  {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)}
  {𝒟 : (∀ k, 𝓛 k) → Set (E →L[ℝ] F)} {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)}
  [CompleteSpace E] [CompleteSpace F] {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)}
  {χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ}

/-- **Coherent signs with given ones** for some of the limits. -/
private theorem HasEnds.exists_multiplies_given (h : HasEnds l P Y 𝒟 𝒟₀)
    (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t)) (h₀ : ∀ x k t, χ x k t * χ x k t = 1)
    {σ : (∀ k, 𝓛 k) → BorderFunction E F} (hσ : ∀ x, Orients (𝒟 x) (σ x))
    (hσ' : ∀ x k t, Multiplies l (P k) (χ x k t) (𝒟 (update x k t)) (σ (update x k t)) (𝒟 x) (σ x)
      (𝒟₀ k (x k) t) (σ₀ k (x k) t)) {f : ∀ k, 𝓒 k → 𝓛 k} {τ : BorderFunction E F}
    (hτ : ∀ x : ∀ k, 𝓒 k, Orients (𝒟 fun k => f k (x k)) τ)
    (hτ' : ∀ (x : ∀ k, 𝓒 k) k t, Multiplies l (P k) (χ (fun k => f k (x k)) k (f k t))
      (𝒟 fun j => f j (update x k t j)) τ (𝒟 fun k => f k (x k)) τ (𝒟₀ k (f k (x k)) (f k t))
      (σ₀ k (f k (x k)) (f k t))) :
    ∃ ρ : (∀ k, 𝓛 k) → BorderFunction E F, (∀ x, Orients (𝒟 x) (ρ x)) ∧
      (∀ x k t, Multiplies l (P k) (χ x k t) (𝒟 (update x k t)) (ρ (update x k t)) (𝒟 x) (ρ x)
        (𝒟₀ k (x k) t) (σ₀ k (x k) t)) ∧
      ∀ x : ∀ k, 𝓒 k, IsMultiple 1 (𝒟 fun k => f k (x k)) τ (ρ fun k => f k (x k)) := by
  obtain ⟨c, hc, h1⟩ := (h.comp f).exists_isMultiple (fun _ _ _ => hσ₀ _ _ _)
    (fun _ _ _ => h₀ _ _ _) hτ (fun _ => hσ _) hτ' fun x k t => by
      simp only [apply_update f]
      exact hσ' (fun k => f k (x k)) k (f k t)
  refine ⟨fun x => ⟨fun S => c * σ x S⟩, fun x => (hσ x).of_isMultiple (fun _ _ _ _ _ => rfl) hc,
    fun x k t => ?_, fun x p q S hS i => ?_⟩
  · have h2 := (h.isGlueing x k t).multiplies_of_isMultiple (hσ' x k t)
      (τ := ⟨fun S => c * σ (update x k t) S⟩) (τ₁ := ⟨fun S => c * σ x S⟩)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (.refl _ _) hc (one_mul 1)
    rwa [mul_one, hc, one_mul] at h2
  · exact (congrArg (c * ·) (h1 x S hS i)).trans (by linear_combination τ S * hc)

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction HasEnds HasParity ImaginaryForm IsMultiple Multiplies Orients
  complexSigns endSign endSigns hasParity_of_isAlmostComplex isMultiple_endSigns_of_neg
  neg_one_pow_mul_self orients_endSigns_of_neg)
open SliceDatum (hasParity_lines isAlmostComplex_of_mem_lines lines_neg multiplies_endSigns_lines)

set_option maxSynthPendingDepth 3

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

private theorem endSign_mul_self {κ R : Type*} {𝓛 : κ → Type*} [LinearOrder R] (ε : κ → ℝ)
    (r : κ → R) (d : ∀ k, 𝓛 k → ZMod 2) (a : (∀ k, 𝓛 k) → ZMod 2) (x : ∀ k, 𝓛 k) (k : κ)
    (t : 𝓛 k) : endSign ε r d a x k t * endSign ε r d a x k t = 1 := by
  rw [endSign, mul_mul_mul_comm, neg_one_pow_mul_self, mul_one]
  split_ifs
  · exact neg_one_pow_mul_self _
  · exact one_mul 1

/-- Limits with the same degree are changed without a sign. -/
private theorem endSign_eq_one {κ R : Type*} {𝓛 : κ → Type*} [LinearOrder R] (ε : κ → ℝ)
    (r : κ → R) (d : ∀ k, 𝓛 k → ZMod 2) (a : (∀ k, 𝓛 k) → ZMod 2) (x : ∀ k, 𝓛 k) {k : κ}
    {t : 𝓛 k} (h : d k (x k) + d k t = 0) : endSign ε r d a x k t = 1 := by
  rw [endSign, h, zero_mul, zero_mul, ZMod.val_zero, pow_zero, mul_one, ite_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Fintype κ] [DecidableEq κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {v : ∀ k, (N k).UnitForm} {w : F.TwoForm} {𝓛 𝓒 : κ → Type*} {β : ∀ k, 𝓛 k → (N k).ZeroTerm}
  {f : ∀ k, 𝓒 k → 𝓛 k} {σ : ∀ k, 𝓛 k → 𝓛 k →
    BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)} {d : ∀ k, 𝓛 k → ZMod 2} {R : Type*}
  [LinearOrder R] {r : κ → R}

namespace QuaternionBundle.Ends

/-- **Coherent signs of the operators with given limits.** -/
theorem IsAtEnds.exists_multiplies (hw : W.IsAtEnds v w) (h : (-1 : ℝ) * -1 = 1)
    (hβ : ∀ k s, ((N k).line (.const ℝ (β k s))).IsInvertible)
    (hf : ∀ k C, (N k).line (.const ℝ (β k (f k C))) ∘L (v k).jetStructure =
      (v k).lpStructure ∘L (N k).line (.const ℝ (β k (f k C))))
    (hσ : ∀ k s t, Orients ((N k).lines (-1) (β k s) (β k t)) (σ k s t))
    (hσ' : ∀ k r s t, ∀ᶠ a : Ioi (0 : ℝ) in atTop, Multiplies atTop ((N k).cuts (-1) h a) 1
      ((N k).lines (-1) (β k r) (β k t)) (σ k r t) ((N k).lines (-1) (β k r) (β k s)) (σ k r s)
      ((N k).lines (-1) (β k s) (β k t)) (σ k s t))
    (hσc : ∀ k C C', IsMultiple 1 ((N k).lines (-1) (β k (f k C)) (β k (f k C')))
      (σ k (f k C) (f k C')) (complexSigns (v k).jetStructure (v k).lpStructure))
    (hd : ∀ k s t, HasParity ((N k).lines 1 (β k s) (β k t)) (d k s + d k t))
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) :
    ∃ c, (∀ x : ∀ k, 𝓛 k, HasParity (W.operators fun k => β k (x k)) (c + ∑ k, d k (x k))) ∧
      ∃ ρ : (∀ k, 𝓛 k) → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume),
        (∀ x, Orients (W.operators fun k => β k (x k)) (ρ x)) ∧
        (∀ x k t, Multiplies atTop (W.pieces k)
          (endSign ε r d (fun x => c + ∑ k, d k (x k)) x k t)
          (W.operators fun j => β j (update x k t j)) (ρ (update x k t))
          (W.operators fun k => β k (x k)) (ρ x) ((N k).lines (ε k) (β k (x k)) (β k t))
          (endSigns (ε k) (σ k) (x k) t)) ∧
        ∀ C : ∀ k, 𝓒 k, IsMultiple 1 (W.operators fun k => β k (f k (C k)))
          (complexSigns w.jetStructure w.lpStructure) (ρ fun k => f k (C k)) := by
  have h1 := W.hasEnds_operators hβ
  have e := W.sign_mul_self
  have hσ₀ (k : κ) (s t : 𝓛 k) : Orients ((N k).lines (ε k) (β k s) (β k t))
      (endSigns (ε k) (σ k) s t) :=
    orients_endSigns_of_neg (𝒟 := fun ε _ s t => (N k).lines ε (β k s) (β k t)) (e k)
      (fun _ _ _ _ => lines_neg) (fun _ => hσ k) s t
  obtain ⟨c, hc, ρ, h2, h3⟩ := HasEnds.exists_orientsMoving_endSign (Z := Unit) (D := 0)
    (fun _ => h1) (fun x => ⟨continuous_const, fun _ => h1.isOperatorClass x, fun hT _ => by
      rwa [sub_self, add_zero]⟩) hσ₀ (fun k r s t =>
        (Filter.Eventually.of_forall fun a : Ioi (0 : ℝ) =>
          multiplies_endSigns_lines (e k) (hβ k) (hd k) (hσ k) (hσ' k) a r s t).frequently)
    (fun k => hasParity_lines (e k) (hd k)) e hr
  refine ⟨c, fun x => hc x default, h1.exists_multiplies_given hσ₀
    (endSign_mul_self ε r d _) (fun x => (h2 x).orients default) (fun x k t => h3 x k t default)
    (fun C => ?_) fun C k t => ?_⟩
  · exact (h1.isOperatorClass fun k => f k (C k)).orients_complexSigns w.jetStructure_comp_self
      w.lpStructure_comp_self fun L hL => hw.isAlmostComplex hL fun k => hf k (C k)
  · have h4 (K : (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
        Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)
        (hK : K ∈ (N k).lines (ε k) (β k (f k (C k))) (β k (f k t))) :
        PropertyP.IsAlmostComplex (v k).jetStructure (v k).lpStructure K :=
      isAlmostComplex_of_mem_lines (e k) (β := ⟨_, hβ k _, hf k (C k)⟩)
        (β' := ⟨_, hβ k _, hf k t⟩) hK
    have hJ : (v k).lpStructure ∘L (v k).lpStructure = -.id ℝ _ :=
      ContinuousLinearMap.ext (v k).valueTerm_valueTerm
    have h5 : d k (f k (C k)) + d k (f k t) = 0 := (hasParity_lines (e k) (hd k) _ _).unique
      (hasParity_of_isAlmostComplex (v k).jetStructure_comp_self hJ h4)
      (h1.isGlueing (fun k => f k (C k)) k (f k t)).second
    have h6 : IsMultiple 1 ((N k).lines (ε k) (β k (f k (C k))) (β k (f k t)))
        (endSigns (ε k) (σ k) (f k (C k)) (f k t))
        (complexSigns (v k).jetStructure (v k).lpStructure) :=
      isMultiple_endSigns_of_neg (𝒟 := fun ε _ s t => (N k).lines ε (β k s) (β k t)) (e k)
        (fun _ _ _ _ => lines_neg) (fun _ => hσc k _ _) fun _ => hσc k _ _
    intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
    rw [endSign_eq_one ε r d _ _ h5, ← (h6 S₂ hS₂ i₂).trans (one_mul _)]
    exact (h1.isGlueing (fun k => f k (C k)) k (f k t)).isExhausting.exists_complexSigns_eq
      (J := fun _ => w.jetStructure) (J' := fun _ => w.lpStructure)
      (𝒟 := fun _ => W.operators fun j => β j (f j (update C k t j))) (hw.eventually_isComplex k)
      (fun _ => w.jetStructure_comp_self) (fun _ => w.lpStructure_comp_self)
      w.jetStructure_comp_self w.lpStructure_comp_self (v k).jetStructure_comp_self hJ
      (fun _ L hL => hw.isAlmostComplex hL fun j => hf j (update C k t j))
      (fun L hL => hw.isAlmostComplex hL fun j => hf j (C j)) h4 S₁ S₂ hS₁ hS₂ i₁ i₂

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
