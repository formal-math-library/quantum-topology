/-
Signs of operators over four-orbifolds which belong to a self-dual two-form.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CommonSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenLimitSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LabelSystems

/-!
# Signs which belong to a two-form

The signs of the operators with given limits at the ends of a four-orbifold exist, and there are two
choices.  If the limits are complex linear, the operators have signs which belong to a self-dual
two-form of length one.  So a two-form which is given at the ends makes the choice.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns`: degrees and signs of all limits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreFormSigns`: signs which belong to a two-form.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsOrientedBy`: orientations which belong to a
  two-form.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAtEnds.exists_areFormSigns`: **they exist.**
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreFormSigns.isMultiple`: **they are unique.**
-/

open scoped Manifold
open Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
  (AreGaugeSigns BorderFunction ImaginaryForm IsMultiple complexSigns endSigns
  hasParity_of_isAlmostComplex hull)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

open SliceDatum (ComplexTerm Label)
open Function (update)

/-- Degrees and signs in normal form of all limits over the cylinder.  Complex linear limits have
the degree zero. -/
structure SliceDatum.NormalSigns (N : SliceDatum J) where
  /-- The one-form which gives the complex structure. -/
  unitForm : N.UnitForm
  /-- The degrees of the limits. -/
  degree : Label unitForm → ZMod 2
  degree_inr (C : ComplexTerm unitForm) : degree (.inr C) = 0
  /-- The signs, with the late limit in the first place. -/
  signs : Label unitForm → Label unitForm → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)
  areNormalSigns : N.AreNormalSigns degree signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Fintype κ] [DecidableEq κ] {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

/-- The signs `σ` of the operators with given limits **belong to the two-form `w`**.  They multiply
when operators over the cylinders are glued to the ends, which have the order `r`, and for complex
linear limits they are those of complex linear operators. -/
structure AreFormSigns (W : F.Ends N ε) (D : ∀ k, (N k).NormalSigns) (r : κ → ℕ) (w : F.TwoForm)
    (σ : (∀ k, Label (D k).unitForm) → T.Metric →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)) : Prop where
  hasParity (x : ∀ k, Label (D k).unitForm) (G : T.Metric) :
    InstantonKnot.HasParity (W.labelClass x G) (∑ k, (D k).degree (x k))
  areLabelSigns : W.AreLabelSigns (fun k => endSigns (ε k) (D k).signs)
    (labelSign ε r (fun k => (D k).degree) 0) σ
  isMultiple_complexSigns (C : ∀ k, ComplexTerm (D k).unitForm) :
    IsMultiple 1 (W.labelClass (fun k => .inr (C k)) 1) (σ (fun k => .inr (C k)) 1)
      (complexSigns w.jetStructure w.lpStructure)

variable {W : F.Ends N ε} {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ} {w : F.TwoForm}

/-- **Signs which belong to a two-form exist.** -/
theorem IsAtEnds.exists_areFormSigns (hw : W.IsAtEnds (fun k => (D k).unitForm) w)
    (hN : ∀ k, (N k).term.IsRegular) (hr : ∀ j k, ε j = ε k → r j = r k → j = k) :
    ∃ σ, W.AreFormSigns D r w σ := by
  have h0 : (-1 : ℝ) * -1 = 1 := by norm_num
  have hD (k : κ) := (D k).areNormalSigns.isNormalLine h0
  have hE := W.hasEnds_isMoving (v := fun k => (D k).unitForm) hN
  obtain ⟨c, σ, hc, h⟩ := W.exists_areLabelSigns hN (fun k => (D k).areNormalSigns) hr
  obtain ⟨c', hc', ρ, hρ, hρ', hρc⟩ := hw.exists_multiplies h0
    (β := fun k (s : Label (D k).unitForm) => s.term) (f := fun k => Sum.inr)
    (σ := fun k => (D k).signs) (d := fun k => (D k).degree)
    (r := fun k => OrderDual.toDual (r k)) (fun k => Label.isInvertible_line (hN k))
    (fun k C => C.2.2) (fun k => (hD k).orients) (fun k => (hD k).multiplies)
    (fun k C C' => (hD k).eq_given ⟨C, rfl⟩ ⟨C', rfl⟩) (fun k => (D k).areNormalSigns.hasParity) hr
  simp only [← labelClass_one] at hc' hρ hρ' hρc
  have hc₀ : c = 0 := by
    let C : ∀ k, ComplexTerm (D k).unitForm := fun _ => Classical.arbitrary _
    have h1 := (hc (fun k => .inr (C k)) 1).unique (hasParity_of_isAlmostComplex
      w.jetStructure_comp_self w.lpStructure_comp_self fun T hT => hw.isAlmostComplex
        (labelClass_one (W := W) (fun k => .inr (C k)) ▸ hT) fun k => (C k).2.2)
      ((hE.1 1).isOperatorClass _)
    simpa [(D _).degree_inr] using h1
  have hcc : c' = c := by
    let C : ∀ k, Label (D k).unitForm := fun _ => .inr (Classical.arbitrary _)
    exact add_right_cancel ((hc' C).unique (hc C 1) ((hE.1 1).isOperatorClass _))
  subst hcc hc₀
  obtain ⟨e, he, h1⟩ := (hE.1 1).exists_isMultiple h.orients h.mul_self
    (fun x => (h.orientsMoving x).orients 1) hρ (fun x k t => h.multiplies x k t 1) hρ'
  refine ⟨fun x G => ⟨fun S => e * σ x G S⟩, fun x G => ?_, { h with
    orientsMoving := fun x => ⟨(h.orientsMoving x).toIsMoving, fun G =>
      ((h.orientsMoving x).orients G).of_isMultiple (fun _ _ _ _ _ => rfl) he, fun hS i =>
        ((h.orientsMoving x).eventually_eq hS i).mono fun _ h2 => congrArg (e * ·) h2⟩
    multiplies := fun x k t G => ?_ }, fun C p q S hS i => ?_⟩
  · exact zero_add (∑ k, (D k).degree (x k)) ▸ hc x G
  · have h2 := ((hE.1 G).isGlueing x k t).multiplies_of_isMultiple (h.multiplies x k t G)
      (τ := ⟨fun S => e * σ (update x k t) G S⟩) (τ₁ := ⟨fun S => e * σ x G S⟩)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (.refl _ _) he (one_mul 1)
    rwa [mul_one, he, one_mul] at h2
  · have h2 := (hρc C S hS i).symm.trans (h1 _ S hS i)
    exact (one_mul _).symm.trans (h2.trans (one_mul _).symm)

/-- **Signs which belong to a two-form are unique.** -/
theorem AreFormSigns.isMultiple
    {σ σ' : (∀ k, Label (D k).unitForm) → T.Metric →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (h : W.AreFormSigns D r w σ) (h' : W.AreFormSigns D r w σ') (hN : ∀ k, (N k).term.IsRegular)
    (x : ∀ k, Label (D k).unitForm) (G : T.Metric) :
    IsMultiple 1 (W.labelClass x G) (σ x G) (σ' x G) := by
  have hE := (W.hasEnds_isMoving (v := fun k => (D k).unitForm) hN).1 1
  have hσ := h.areLabelSigns
  have hσ' := h'.areLabelSigns
  obtain ⟨e, -, h1⟩ := hE.exists_isMultiple hσ.orients hσ.mul_self
    (fun x => (hσ.orientsMoving x).orients 1) (fun x => (hσ'.orientsMoving x).orients 1)
    (fun x k t => hσ.multiplies x k t 1) fun x k t => hσ'.multiplies x k t 1
  have he : e = 1 := by
    let C : ∀ k, ComplexTerm (D k).unitForm := fun _ => Classical.arbitrary _
    obtain ⟨p, q, S, hS, i⟩ := (hE.isOperatorClass fun k => .inr (C k)).exists_isInvertible
    linear_combination σ (fun k => .inr (C k)) 1 S * (h.isMultiple_complexSigns C S hS i -
      h'.isMultiple_complexSigns C S hS i - h1 _ S hS i) +
        (1 - e) * ((hσ.orientsMoving _).orients 1).mul_self hS i
  exact (hσ.orientsMoving x).isMultiple (hσ'.orientsMoving x) (he ▸ h1 x) G

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ}

omit [DecidableEq κ] in
/-- The signs of the classes of operators are those of the linearised equations. -/
private theorem areSigns_signs {Z : Type*} [TopologicalSpace Z]
    {𝒟 : (∀ k, {B // (N k).term.IsCritical B}) → Z →
      Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)}
    {D : Z → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {σ : (∀ k, {B // (N k).term.IsCritical B}) → Z →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (h : AreGaugeSigns F.jetAction F.lpAction (fun B => {A : F.Field | A.1 ∈ W.near B}) D 𝒟 σ)
    {f : Λ → Z} (hf : Continuous f)
    (h𝒟 : ∀ l B (A : F.Field), A.1 ∈ W.near B → P.operator l A.1 ∈ 𝒟 B (f l)) (l : Λ)
    (B : ∀ k, {B // (N k).term.IsCritical B}) :
    W.AreSigns (P.signs W h hf h𝒟) l B (σ B (f l)) := fun A hA hB _ _ _ hR hi =>
  ((P.isGivenBy_signs W h hf h𝒟 univ B).sign_eq
    (y := ⟨⟨(l, A), mem_univ l, hB⟩, hA⟩) hR hi).symm

/-- The orientations `o` of the linearised equations **belong to the two-form `w`**: they are signs
of the operators with given limits which belong to it. -/
def IsOrientedBy (W : F.Ends N ε) (D : ∀ k, (N k).NormalSigns) (r : κ → ℕ) (w : F.TwoForm)
    (o : ∀ x, P.Signs (W.withLimits x)) : Prop :=
  ∃ σ, W.AreFormSigns D r w σ ∧ ∀ (l : Λ) (G : T.Metric), P.metric l = G.toStretch →
    ∀ B, W.AreSigns o l B (σ (fun k => .inl (B k)) G)

/-- **Coherent orientations which belong to a two-form exist.** -/
theorem IsAtEnds.exists_isOrientedBy (hw : W.IsAtEnds (fun k => (D k).unitForm) w)
    (hN : ∀ k, (N k).term.IsRegular) (hr : ∀ j k, ε j = ε k → r j = r k → j = k)
    (hP : P.IsCylindrical W) {d : ∀ k, (N k).CriticalClass → ZMod 2}
    (hd : ∀ k B, (D k).degree (.inl B) = d k ⟦B⟧) {o₀ : ∀ k, (N k).Signs}
    (ho₀ : ∀ k (x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N k)
      (fun _ : Fin 1 => N k) j).term.IsCritical B}),
      (((N k).cylinder.nearSigns (o₀ k) univ x).comap (continuous_subtype_val
        (p := fun y => (N k).bundle.cylinder.theory.IsField y.1.2))).IsGivenBy
          (fun _ => hull ((N k).lines 1 ((N k).term.limitTerm (x (.inl 0)).2.1)
            ((N k).term.limitTerm (x (.inr 0)).2.1)))
          fun _ => (D k).signs (.inl (x (.inr 0))) (.inl (x (.inl 0)))) :
    ∃ o : ∀ x, P.Signs (W.withLimits x), W.IsCoherent r d o₀ P o ∧ W.IsOrientedBy D r w o := by
  obtain ⟨σ, h⟩ := hw.exists_areFormSigns hN hr
  have hc (x : ∀ k, Label (D k).unitForm) (G : T.Metric) :
      InstantonKnot.HasParity (W.labelClass x G) (0 + ∑ k, (D k).degree (x k)) := by
    rw [zero_add]
    exact h.hasParity x G
  refine ⟨_, isCoherent_signs hN (fun k => (D k).areNormalSigns) h.areLabelSigns hd ho₀
    hw.hasComplexSigns hc hP, σ, h, fun l G hG B => ?_⟩
  obtain rfl : hP.metricAt l = G := (MetricFrame.Metric.mk.injEq ..).mpr hG
  exact areSigns_signs _ _ _ l B

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
