/-
Coherent signs over a four-orbifold with ends are continued to small weights.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmallWeightClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.LabelParity
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitParities
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovedOperators
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.EndSigns

/-!
# Coherent signs and small weights

The linearised equations over a four-orbifold with ends have coherent signs.  With a small weight on
the ends the limits move a little.  The signs are continued to these operators and stay coherent.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAtEnds.exists_orientsMoving_endTerm`: there are
  **coherent signs for all small weights**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.exists_smallSigns`: coherent signs of
  the linearised equations are continued to them, up to one common sign.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι κ : Type*} {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
  [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
  {l : Filter ι} {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}

variable [CompleteSpace E] [CompleteSpace F]

/-- **Coherent signs which do not jump** are unique up to one common sign. -/
theorem HasEnds.exists_isMultiple_of_orientsMoving [Finite κ] [DecidableEq κ] [l.NeBot]
    [∀ k, CompleteSpace (E₀ k)] [∀ k, CompleteSpace (F₀ k)]
    {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)} {Z : Type*}
    [TopologicalSpace Z] [PreconnectedSpace Z] {𝓛 : κ → Type*}
    {𝒟 : (∀ k, 𝓛 k) → Z → Set (E →L[ℝ] F)} {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Z → Set (E₀ k →L[ℝ] F₀ k)}
    (h : ∀ z, HasEnds l P Y (fun x => 𝒟 x z) fun k s t => 𝒟₀ k s t z)
    {σ : (∀ k, 𝓛 k) → Z → BorderFunction E F} (hσ : ∀ x, ∃ D, OrientsMoving D (𝒟 x) (σ x))
    {σ₀ : ∀ k, 𝓛 k → 𝓛 k → Z → BorderFunction (E₀ k) (F₀ k)}
    (hσ₀ : ∀ k s t, ∃ D, OrientsMoving D (𝒟₀ k s t) (σ₀ k s t)) {χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ}
    (hχ : ∀ x k t, χ x k t * χ x k t = 1) {z₁ z₀ : Z}
    (hσ₁ : ∀ x k t, Multiplies l (P k) (χ x k t) (𝒟 (update x k t) z₁) (σ (update x k t) z₁)
      (𝒟 x z₁) (σ x z₁) (𝒟₀ k (x k) t z₁) (σ₀ k (x k) t z₁))
    {τ : (∀ k, 𝓛 k) → BorderFunction E F} (hτ : ∀ x, Orients (𝒟 x z₀) (τ x))
    (hτ' : ∀ x k t, Multiplies l (P k) (χ x k t) (𝒟 (update x k t) z₀) (τ (update x k t)) (𝒟 x z₀)
      (τ x) (𝒟₀ k (x k) t z₀) (σ₀ k (x k) t z₀)) :
    ∃ c, c * c = 1 ∧ ∀ x, IsMultiple c (𝒟 x z₀) (σ x z₀) (τ x) := by
  choose D hD using hσ
  choose D₀ hD₀ using hσ₀
  exact (h z₀).exists_isMultiple (fun k s t => (hD₀ k s t).orients z₀) hχ
    (fun x => (hD x).orients z₀) hτ (fun x k t => (hD _).multiplies (hD x) (hD₀ k (x k) t)
      (fun z => (h z).isGlueing x k t) (hσ₁ x k t) z₀) hτ'

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction HasParity ImaginaryForm IsMultiple Multiplies Orients
  OrientsMoving complexSigns corner endSign endSigns endSigns_neg_one endSigns_one)
open SliceDatum (LabelSigns endLines endTerm)

set_option maxSynthPendingDepth 3

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum J} {v : N.UnitForm} {σ : LabelSigns v} {ε₀ : ℝ}
  {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}

/-- The signs at an end of either sign do not jump. -/
private theorem exists_orientsMoving_endSigns {S : Set ℝ} {s t : N.EndLabel}
    (h : ∀ s' t', (s' = s ∧ t' = t) ∨ (s' = t ∧ t' = s) →
      ∃ D, OrientsMoving D (fun ε : S => endLines v ε s' t') fun ε => ς ε s' t') {e : ℝ}
    (he : e * e = 1) : ∃ D, OrientsMoving D
      (fun ε : S => N.lines e (endTerm v ε s) (endTerm v ε t)) fun ε => endSigns e (ς ε) s t := by
  rcases mul_self_eq_one_iff.1 he with rfl | rfl
  · obtain ⟨D, hD⟩ := h t s (.inr ⟨rfl, rfl⟩)
    have h1 (ε : S) : endLines v ε t s = N.lines 1 (endTerm v ε s) (endTerm v ε t) := lines_neg
    simp only [h1] at hD
    simp only [endSigns_one]
    exact ⟨D, hD⟩
  · simp only [endSigns_neg_one]
    exact h s t (.inl ⟨rfl, rfl⟩)

private theorem AreContinuedSigns.orientsMoving_endSigns (h : AreContinuedSigns σ ε₀ ς) {e : ℝ}
    (he : e * e = 1) (X Y : {B // N.term.IsCritical B}) : ∃ D, OrientsMoving D
      (fun ε : Icc 0 ε₀ => N.lines e (endTerm v ε (.inl X)) (endTerm v ε (.inl Y)))
      fun ε => endSigns e (ς ε) (.inl X) (.inl Y) :=
  exists_orientsMoving_endSigns (by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h.orientsMoving X Y
    · exact h.orientsMoving Y X) he

/-- The signs without a weight at an end of either sign. -/
private theorem AreContinuedSigns.isMultiple_endSigns (h : AreContinuedSigns σ ε₀ ς) {s : ℝ}
    (hs : s * s = 1) (X Y : {B // N.term.IsCritical B}) :
    IsMultiple 1 (N.lines s (endTerm v 0 (.inl X)) (endTerm v 0 (.inl Y)))
      (endSigns s σ (.inl X) (.inl Y)) (endSigns s (ς 0) (.inl X) (.inl Y)) := by
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl
  · have h1 : endLines v 0 (.inl Y) (.inl X) =
        N.lines 1 (endTerm v 0 (.inl X)) (endTerm v 0 (.inl Y)) := lines_neg
    rw [← h1, endSigns_one, endSigns_one]
    exact h.isMultiple Y X
  · rw [endSigns_neg_one, endSigns_neg_one]
    exact h.isMultiple X Y

/-- The signs in normal form are the orientations. -/
theorem IsNormal.areSigns {o : N.Signs} (h : IsNormal v o σ) (B C : {B // N.term.IsCritical B}) :
    N.cylinder.AreSigns o () (limitPair B C) (σ (.inl C) (.inl B)) := by
  intro A hA hB p q R hR hi
  have h1 : limitPair B C = fun | .inl _ => B | .inr _ => C := by
    funext k
    rcases k with k | k <;> rfl
  have h2 : (fun k => ⟦limitPair B C k⟧) = limits ⟦B⟧ ⟦C⟧ := by
    funext k
    rcases k with k | k <;> rfl
  have h3 (x) (hx : x = limits ⟦B⟧ ⟦C⟧) (hA' : A ∈ N.cylinder.withLimits x) :
      σ (.inl C) (.inl B) R = (o x).sign ⟨((), A), hA'⟩ R := by
    subst hx
    exact (h.sign_eq B C hA' (h1 ▸ hB) hR hi).symm
  exact h3 _ h2 _

private theorem IsNormal.orients_limitLines {o : N.Signs} (h : IsNormal v o σ)
    (B C : {B // N.term.IsCritical B}) : Orients (N.limitLines 1 B C) (σ (.inl C) (.inl B)) := by
  have h1 : N.lines (-1) (Label.term (.inl C : Label v)) (Label.term (.inl B : Label v)) =
      N.limitLines 1 B C := lines_neg
  exact h1 ▸ h.isNormalLine.orients (.inl C) (.inl B)

/-- **The degrees** of the limits. -/
private theorem AreContinuedSigns.exists_degree (h : AreContinuedSigns σ ε₀ ς)
    (hN : N.term.IsRegular) {d₀ : N.CriticalClass → ZMod 2}
    (hd₀ : N.cylinder.HasParity (N.family Unit) fun x => d₀ (x (.inl 0)) + d₀ (x (.inr 0))) :
    ∃ d : N.EndLabel → ZMod 2, (∀ B, d (.inl B) = d₀ ⟦B⟧) ∧ ∀ s t,
      HasParity (N.lines 1 (endTerm v ε₀ s) (endTerm v ε₀ t)) (d s + d t) := by
  rcases isEmpty_or_nonempty {B // N.term.IsCritical B} with _ | _
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hi := h.areEndSigns.isInvertible (right_mem_Ioc.2 h.pos)
  have h1 (B C : {B // N.term.IsCritical B}) :
      HasParity (N.lines 1 (endTerm v ε₀ (.inl B)) (endTerm v ε₀ (.inl C)))
        (d₀ ⟦B⟧ + d₀ ⟦C⟧) := by
    have : PreconnectedSpace (Icc 0 ε₀) := Subtype.preconnectedSpace isPreconnected_Icc
    obtain ⟨D, hD⟩ := h.orientsMoving_endSigns (one_mul 1) B C
    refine hD.toIsMoving.hasParity (z₀ := ⟨0, left_mem_Icc.2 h.pos.le⟩) ?_
      ⟨ε₀, right_mem_Icc.2 h.pos.le⟩
    have h2 := hasParity_limitLines hN hd₀ B C
    rw [endTerm_zero, endTerm_zero]
    exact h2
  obtain ⟨d, h2, -, h3⟩ := InstantonKnot.exists_degree_of_isGlueing
    (𝒟 := fun s t : N.EndLabel => N.lines 1 (endTerm v ε₀ s) (endTerm v ε₀ t))
    (isGlueing_lines (one_mul 1) hi 0) h1 fun B C =>
      InstantonKnot.hasParity_of_isAlmostComplex (J' := v.lpStructure) v.jetStructure_comp_self
        (ContinuousLinearMap.ext v.valueTerm_valueTerm) fun _ hK =>
          isAlmostComplex_of_mem_lines (one_mul 1)
            (β := ⟨_, hi (.inr B), line_endTerm_comp_jetStructure ε₀ B⟩)
            (β' := ⟨_, hi (.inr C), line_endTerm_comp_jetStructure ε₀ C⟩) hK
  exact ⟨d, h2, h3⟩

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {W : F.Ends N ε} {l : Λ}

namespace QuaternionBundle.Ends

/-- **Signs are continued** to other weights. -/
private theorem exists_orientsMoving_endTerm {v : ∀ k, (N k).UnitForm} {S : Set ℝ}
    (hS : Convex ℝ S) {x : ∀ k, (N k).EndLabel}
    (hx : ∀ z ∈ S, ∀ k, ((N k).line (.const ℝ (endTerm (v k) z (x k)))).IsInvertible) {z₀ : ℝ}
    (hz₀ : z₀ ∈ S) {ρ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hρ : Orients (W.operators fun k => endTerm (v k) z₀ (x k)) ρ) :
    ∃ δ : ℝ → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume),
      (∃ D, OrientsMoving D (fun z : S => W.operators fun k => endTerm (v k) z (x k))
        fun z => δ z) ∧ IsMultiple 1 (W.operators fun k => endTerm (v k) z₀ (x k)) ρ (δ z₀) := by
  have h1 (k : κ) : ∃ β : (N k).ZeroTerm, ∀ z, endTerm (v k) z (x k) = β - z • .id ℝ _ := by
    rcases x k with B | B <;> exact ⟨_, fun z => rfl⟩
  choose β hβ using h1
  simp only [hβ] at hx hρ ⊢
  have h2 := W.isMoving_operators (f := fun z : S => (z : ℝ)) continuous_subtype_val
    (β := β) fun z => hx z z.2
  have h3 := h2.exists_orientsMoving_of_convex hS (z₀ := ⟨z₀, hz₀⟩) hρ
  obtain ⟨δ, h3, h4⟩ := h3
  exact ⟨δ, ⟨_, h3⟩, h4⟩

variable [DecidableEq κ] {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs} {o : ∀ x, P.Signs (W.withLimits x)}
  {a : (∀ k, (N k).CriticalClass) → ZMod 2} {v : ∀ k, (N k).UnitForm}
  {σ : ∀ k, LabelSigns (v k)}

/-- **Coherent signs** of the linearised equations are coherent signs of all operators with these
limits. -/
theorem IsCoherent.exists_multiplies_operators (ho : W.IsCoherent r d o₀ P o)
    (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular) (hl : ∀ x, (P.metric l).toFun x = 1)
    (hd : ∀ k, (N k).cylinder.HasParity ((N k).family Unit) fun x =>
      d k (x (.inl 0)) + d k (x (.inr 0)))
    (ha : W.HasParity P a) (hσ : ∀ k, SliceDatum.IsNormal (v k) (o₀ k) (σ k)) :
    ∃ τ : (∀ k, {B // (N k).term.IsCritical B}) →
        BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume),
      (∀ X, Orients (W.operators fun k => (N k).term.limitTerm (X k).2.1) (τ X)) ∧
      (∀ X, W.AreSigns o l X (τ X)) ∧ ∀ X k C, Multiplies atTop (W.pieces k)
        ((-1) ^ (changeDegree ε r d a (fun j => ⟦X j⟧) k ⟦C⟧).val)
        (W.operators fun j => (N j).term.limitTerm (update X k C j).2.1) (τ (update X k C))
        (W.operators fun j => (N j).term.limitTerm (X j).2.1) (τ X)
        ((N k).limitLines (ε k) (X k) C) (endSigns (ε k) (σ k) (.inl (X k)) (.inl C)) := by
  have hτ := exists_areSigns_limitClass hP hN (hP.isStraight l) o
  choose τ hτ hτ' using hτ
  have hco := ho.hasCoherentSigns hP hN (hP.isStraight l) hτ hτ' ha hd
    (τ := fun k B C => σ k (.inl C) (.inl B)) (fun k => (hσ k).orients_limitLines)
    fun k => (hσ k).areSigns
  have e (X : ∀ k, {B // (N k).term.IsCritical B}) := limitClass_eq_operators hP hl v X
  refine ⟨τ, fun X => e X ▸ hτ X, hτ', fun X k C => ?_⟩
  rw [← e, ← e]
  exact fun _ _ _ _ _ _ h₁ h₂ i₁ i₂ => (hco.multipliesAlong X k C).exists_eq h₁ h₂ i₁ i₂

variable {ε₀ : ℝ} {ς : ∀ k, ℝ → (N k).EndLabel → (N k).EndLabel →
    BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}

/-- The signs over the cylinders without a weight. -/
private theorem multiplies_endTerm_zero (hN : ∀ k, (N k).term.IsRegular)
    (hς : ∀ k, SliceDatum.AreContinuedSigns (σ k) ε₀ (ς k))
    {X : ∀ k, {B // (N k).term.IsCritical B}} {k : κ} {C : {B // (N k).term.IsCritical B}} {χ : ℤ}
    {τ₁ τ₂ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (h : Multiplies atTop (W.pieces k) χ
      (W.operators fun j => (N j).term.limitTerm (update X k C j).2.1) τ₁
      (W.operators fun j => (N j).term.limitTerm (X j).2.1) τ₂
      ((N k).limitLines (ε k) (X k) C) (endSigns (ε k) (σ k) (.inl (X k)) (.inl C))) :
    Multiplies atTop (W.pieces k) χ
      (W.operators fun j => endTerm (v j) 0 (.inl (update X k C j))) τ₁
      (W.operators fun j => endTerm (v j) 0 (.inl (X j))) τ₂
      ((N k).lines (ε k) (endTerm (v k) 0 (.inl (X k))) (endTerm (v k) 0 (.inl C)))
      (endSigns (ε k) (ς k 0) (.inl (X k)) (.inl C)) := by
  have h1 := (hς k).isMultiple_endSigns (W.sign_mul_self k) (X k) C
  have h2 := W.hasEnds_operators (β := fun k (B : {B // (N k).term.IsCritical B}) =>
    (N k).term.limitTerm B.2.1) fun k => SliceDatum.isInvertible_limitLine (hN k)
  simp only [SliceDatum.endTerm_zero] at h1 ⊢
  have h3 := (h2.isGlueing X k C).multiplies_of_isMultiple h (.refl _ _) (.refl _ _) h1 (one_mul 1)
    (one_mul 1)
  rwa [one_mul, one_mul, one_mul] at h3

/-- **Coherent signs with small weights** are those of the linearised equations, up to one common
sign. -/
theorem IsCoherent.exists_sign_eq (ho : W.IsCoherent r d o₀ P o) (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).term.IsRegular) (hl : ∀ x, (P.metric l).toFun x = 1)
    (hd : ∀ k, (N k).cylinder.HasParity ((N k).family Unit) fun x =>
      d k (x (.inl 0)) + d k (x (.inr 0)))
    (ha : W.HasParity P a) (hσ : ∀ k, SliceDatum.IsNormal (v k) (o₀ k) (σ k)) (hε₀ : 0 < ε₀)
    (hς : ∀ k, SliceDatum.AreContinuedSigns (σ k) ε₀ (ς k))
    {ρ : (∀ k, {B // (N k).term.IsCritical B}) → ℝ →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hρ : ∀ X, ∃ D, OrientsMoving D
      (fun z : Icc 0 ε₀ => W.operators fun k => endTerm (v k) z (.inl (X k))) fun z => ρ X z)
    (hρ' : ∀ X k C, Multiplies atTop (W.pieces k)
      ((-1) ^ (changeDegree ε r d a (fun j => ⟦X j⟧) k ⟦C⟧).val)
      (W.operators fun j => endTerm (v j) ε₀ (.inl (update X k C j))) (ρ (update X k C) ε₀)
      (W.operators fun j => endTerm (v j) ε₀ (.inl (X j))) (ρ X ε₀)
      ((N k).lines (ε k) (endTerm (v k) ε₀ (.inl (X k))) (endTerm (v k) ε₀ (.inl C)))
      (endSigns (ε k) (ς k ε₀) (.inl (X k)) (.inl C))) :
    ∃ e : ℤˣ, ∀ (X : ∀ k, {B // (N k).term.IsCritical B}) {A : M → FormSpace} (hA : A ∈ W.near X)
      {p q : ℕ} {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}, corner S = P.operator l A →
      S.IsInvertible → (W.nearSigns o univ X).sign ⟨(l, A), mem_univ l, hA⟩ S = e * ρ X 0 S := by
  have hτ := ho.exists_multiplies_operators hP hN hl hd ha hσ
  obtain ⟨τ, hτ, hτ', hτm⟩ := hτ
  have h0 : (0 : ℝ) ∈ Icc 0 ε₀ := left_mem_Icc.2 hε₀.le
  have h1 : ε₀ ∈ Icc 0 ε₀ := right_mem_Icc.2 hε₀.le
  have hE (z : Icc 0 ε₀) := W.hasEnds_operators (β := fun k (B : {B // (N k).term.IsCritical B}) =>
    endTerm (v k) z (.inl B)) fun k => (hς k).isInvertible_line (hN k) z.2
  have : PreconnectedSpace (Icc 0 ε₀) := Subtype.preconnectedSpace isPreconnected_Icc
  have h2 := InstantonKnot.HasEnds.exists_isMultiple_of_orientsMoving
    (𝒟 := fun X (z : Icc 0 ε₀) => W.operators fun k => endTerm (v k) z (.inl (X k)))
    (𝒟₀ := fun k B C (z : Icc 0 ε₀) =>
      (N k).lines (ε k) (endTerm (v k) z (.inl B)) (endTerm (v k) z (.inl C)))
    (σ := fun X z => ρ X z) (σ₀ := fun k B C z => endSigns (ε k) (ς k z) (.inl B) (.inl C)) hE hρ
    (fun k => (hς k).orientsMoving_endSigns (W.sign_mul_self k))
    (χ := fun X k C => (-1) ^ (changeDegree ε r d a (fun j => ⟦X j⟧) k ⟦C⟧).val)
    (fun _ _ _ => InstantonKnot.neg_one_pow_mul_self _) (z₁ := ⟨ε₀, h1⟩) (z₀ := ⟨0, h0⟩)
  have h3 (X : ∀ k, {B // (N k).term.IsCritical B}) :
      Orients (W.operators fun k => endTerm (v k) 0 (.inl (X k))) (τ X) := by
    simp only [SliceDatum.endTerm_zero]
    exact hτ X
  obtain ⟨c, hc, h4⟩ := h2 hρ' h3 fun X k C => multiplies_endTerm_zero hN hς (hτm X k C)
  refine ⟨⟨c, c, hc, hc⟩, fun X {A} hA {p q S} hS i => ?_⟩
  have h5 : F.theory.IsField A := P.isField_of_isInvertible (z := (l, A)) hS i
  have h6 : corner S ∈ W.operators fun k => endTerm (v k) 0 (.inl (X k)) := by
    simp only [SliceDatum.endTerm_zero]
    rw [hS, ← limitClass_eq_operators hP hl v X]
    exact operator_mem_limitClass hP h5 hA
  exact (hτ' X h5 hA S hS i).symm.trans (h4 X S h6 i)

omit [DecidableEq κ] in
/-- Signs are continued to all positive weights, and to the weight `0` if the limits are regular. -/
private theorem exists_orientsMoving_Ioc {x : ∀ k, (N k).EndLabel} (hε₀ : 0 < ε₀)
    (hx : ∀ z ∈ Ioc 0 ε₀, ∀ k, ((N k).line (.const ℝ (endTerm (v k) z (x k)))).IsInvertible)
    {ρ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hρ : Orients (W.operators fun k => endTerm (v k) ε₀ (x k)) ρ) :
    ∃ δ : ℝ → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume),
      (∃ D, OrientsMoving D (fun z : Ioc 0 ε₀ => W.operators fun k => endTerm (v k) z (x k))
        fun z => δ z) ∧
      ((∀ z ∈ Icc 0 ε₀, ∀ k, ((N k).line (.const ℝ (endTerm (v k) z (x k)))).IsInvertible) →
        ∃ D, OrientsMoving D (fun z : Icc 0 ε₀ => W.operators fun k => endTerm (v k) z (x k))
          fun z => δ z) ∧
      IsMultiple 1 (W.operators fun k => endTerm (v k) ε₀ (x k)) ρ (δ ε₀) := by
  by_cases h : ∀ z ∈ Icc 0 ε₀, ∀ k, ((N k).line (.const ℝ (endTerm (v k) z (x k)))).IsInvertible
  · obtain ⟨δ, ⟨D, hD⟩, h1⟩ := exists_orientsMoving_endTerm (W := W) (convex_Icc 0 ε₀) h
      (right_mem_Icc.2 hε₀.le) hρ
    exact ⟨δ, ⟨_, hD.comap (f := fun z : Ioc 0 ε₀ => (⟨z, Ioc_subset_Icc_self z.2⟩ : Icc 0 ε₀))
      (by fun_prop)⟩, fun _ => ⟨D, hD⟩, h1⟩
  · obtain ⟨δ, hδ, h1⟩ := exists_orientsMoving_endTerm (W := W) (convex_Ioc 0 ε₀) hx
      (right_mem_Ioc.2 hε₀) hρ
    exact ⟨δ, hδ, fun h' => (h h').elim, h1⟩

/-- **Coherent signs for all small weights.** -/
theorem IsAtEnds.exists_orientsMoving_endTerm {w : F.TwoForm} (hw : W.IsAtEnds v w)
    (hN : ∀ k, (N k).term.IsRegular) (hε₀ : 0 < ε₀)
    (hς : ∀ k, SliceDatum.AreContinuedSigns (σ k) ε₀ (ς k)) {d : ∀ k, (N k).EndLabel → ZMod 2}
    (hd : ∀ k s t, InstantonKnot.HasParity ((N k).lines 1 (endTerm (v k) ε₀ s) (endTerm (v k) ε₀ t))
      (d k s + d k t)) {R : Type*} [LinearOrder R] {r : κ → R}
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) :
    ∃ c, (∀ x : ∀ k, (N k).EndLabel, InstantonKnot.HasParity
        (W.operators fun k => endTerm (v k) ε₀ (x k)) (c + ∑ k, d k (x k))) ∧
      ∃ ρ : (∀ k, (N k).EndLabel) → ℝ →
          BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume),
        (∀ x, ∃ D, OrientsMoving D
          (fun z : Ioc 0 ε₀ => W.operators fun k => endTerm (v k) z (x k)) fun z => ρ x z) ∧
        (∀ X : ∀ k, {B // (N k).term.IsCritical B}, ∃ D, OrientsMoving D
          (fun z : Icc 0 ε₀ => W.operators fun k => endTerm (v k) z (.inl (X k)))
            fun z => ρ (fun k => .inl (X k)) z) ∧
        (∀ z ∈ Ioc 0 ε₀, ∀ x k t, Multiplies atTop (W.pieces k)
          (endSign ε r d (fun x => c + ∑ k, d k (x k)) x k t)
          (W.operators fun j => endTerm (v j) z (update x k t j)) (ρ (update x k t) z)
          (W.operators fun j => endTerm (v j) z (x j)) (ρ x z)
          ((N k).lines (ε k) (endTerm (v k) z (x k)) (endTerm (v k) z t))
          (endSigns (ε k) (ς k z) (x k) t)) ∧
        ∀ z ∈ Ioc 0 ε₀, ∀ C : ∀ k, {B // (N k).term.IsCritical B},
          IsMultiple 1 (W.operators fun k => endTerm (v k) z (.inr (C k)))
            (complexSigns w.jetStructure w.lpStructure) (ρ (fun k => .inr (C k)) z) := by
  have h1 : ε₀ ∈ Ioc 0 ε₀ := right_mem_Ioc.2 hε₀
  have hi (z : ℝ) (hz : z ∈ Ioc 0 ε₀) (k : κ) := (hς k).areEndSigns.isInvertible hz
  have hn (k : κ) := (hς k).areEndSigns.isNormalLine h1
  have h2 := hw.exists_multiplies (𝓛 := fun k => (N k).EndLabel) (β := fun k => endTerm (v k) ε₀)
    (𝓒 := fun k => {B // (N k).term.IsCritical B}) (f := fun _ => .inr) (σ := fun k => ς k ε₀)
    (by norm_num) (hi ε₀ h1)
    (fun k B => SliceDatum.line_endTerm_comp_jetStructure ε₀ B) (fun k => (hn k).orients)
    (fun k => (hn k).multiplies)
    (fun k C C' => (hn k).eq_given (mem_range_self C) (mem_range_self C')) hd hr
  obtain ⟨c, hc, ρ₀, hρ₀, hm, hC⟩ := h2
  have h3 (x : ∀ k, (N k).EndLabel) :=
    exists_orientsMoving_Ioc hε₀ (fun z hz k => hi z hz k (x k)) (hρ₀ x)
  choose ρ h3 h4 h5 using h3
  refine ⟨c, hc, ρ, h3, fun X => h4 _ fun z hz k => (hς k).isInvertible_line (hN k) hz (X k),
    fun z hz x k t => ?_, fun z hz C => ?_⟩
  · have : PreconnectedSpace (Ioc 0 ε₀) := Subtype.preconnectedSpace isPreconnected_Ioc
    obtain ⟨D₁, hD₁⟩ := h3 (update x k t)
    obtain ⟨D₂, hD₂⟩ := h3 x
    obtain ⟨D₀, hD₀⟩ := SliceDatum.exists_orientsMoving_endSigns (s := x k) (t := t)
      (fun s' t' _ => (hς k).areEndSigns.orientsMoving s' t') (W.sign_mul_self k)
    have h6 := ((W.hasEnds_operators (hi ε₀ h1)).isGlueing x k t).multiplies_of_isMultiple
      (hm x k t) (h5 _) (h5 x) (.refl _ _) (one_mul 1) (one_mul 1)
    rw [one_mul, one_mul, one_mul] at h6
    exact hD₁.multiplies hD₂ hD₀ (fun z => (W.hasEnds_operators (hi z z.2)).isGlueing x k t)
      (z₀ := ⟨ε₀, h1⟩) h6 ⟨z, hz⟩
  · have : PreconnectedSpace (Ioc 0 ε₀) := Subtype.preconnectedSpace isPreconnected_Ioc
    obtain ⟨D, hD⟩ := h3 fun k => .inr (C k)
    have h6 := hD.toIsMoving.orientsMoving_complexSigns w.jetStructure_comp_self
      w.lpStructure_comp_self fun z L hL => hw.isAlmostComplex hL fun k =>
        SliceDatum.line_endTerm_comp_jetStructure z.1 (C k)
    exact h6.isMultiple hD (z₀ := ⟨ε₀, h1⟩) (fun p q S hS i => (h5 _ S hS i).trans
      (congrArg (1 * ·) ((hC C S hS i).trans (one_mul _)))) ⟨z, hz⟩

omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ Λ] in
/-- If all ends have the same order, the degrees of the limits do not matter. -/
private theorem IsCoherent.congr_degree (ho : W.IsCoherent (fun _ => 0) d o₀ P o)
    (d' : ∀ k, (N k).CriticalClass → ZMod 2) : W.IsCoherent (fun _ => 0) d' o₀ P o := by
  have h1 : W.changeSign (fun _ => 0) d' = W.changeSign (fun _ => 0) d := by
    funext x k s
    simp [changeSign]
  exact ⟨ho.isInvariant, h1 ▸ ho.incoming, h1 ▸ ho.outgoing⟩

omit [Fintype κ] [DecidableEq κ] in
/-- The two factors of a change of a critical connection are equal. -/
private theorem endSign_eq_neg_one_pow {d₀ : ∀ k, (N k).CriticalClass → ZMod 2}
    {d : ∀ k, (N k).EndLabel → ZMod 2} (hd : ∀ k B, d k (.inl B) = d₀ k ⟦B⟧)
    {p : (∀ k, (N k).EndLabel) → ZMod 2} (X : ∀ k, {B // (N k).term.IsCritical B})
    (hp : p (fun k => .inl (X k)) = a fun k => ⟦X k⟧) (k : κ) (C : {B // (N k).term.IsCritical B}) :
    endSign ε (fun _ => (0 : ℕ)) d p (fun k => .inl (X k)) k (.inl C) =
      (-1) ^ (changeDegree ε (fun _ => 0) d₀ a (fun k => ⟦X k⟧) k ⟦C⟧).val := by
  rw [endSign, changeDegree, InstantonKnot.laterSum, hp, hd, hd]
  simp only [lt_self_iff_false, and_false, finsum_false, finsum_zero, mul_zero, ZMod.val_zero,
    pow_zero, mul_one, zero_add]
  split_ifs
  · rfl
  · rw [mul_zero, ZMod.val_zero, pow_zero]

/-- **Coherent signs and small weights.**  Let there be at most one end on each side. -/
theorem IsCoherent.exists_smallSigns (hε : Injective ε) {w : F.TwoForm} (hw : W.IsAtEnds v w)
    (ho : W.IsCoherent (fun _ => 0) d o₀ P o) (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).term.IsRegular) (hl : ∀ x, (P.metric l).toFun x = 1)
    (hσ : ∀ k, SliceDatum.IsNormal (v k) (o₀ k) (σ k)) (hε₀ : 0 < ε₀)
    (hς : ∀ k, SliceDatum.AreContinuedSigns (σ k) ε₀ (ς k)) :
    ∃ ρ : (∀ k, (N k).EndLabel) → ℝ →
        BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume),
      (∀ x, ∃ D, OrientsMoving D
        (fun z : Ioc 0 ε₀ => W.operators fun k => endTerm (v k) z (x k)) fun z => ρ x z) ∧
      (∀ X : ∀ k, {B // (N k).term.IsCritical B}, ∃ D, OrientsMoving D
        (fun z : Icc 0 ε₀ => W.operators fun k => endTerm (v k) z (.inl (X k)))
          fun z => ρ (fun k => .inl (X k)) z) ∧
      (∀ z ∈ Ioc 0 ε₀, ∀ x k t,
        (ε k = 1 → ∃ C : ∀ k, {B // (N k).term.IsCritical B}, x = fun k => .inr (C k)) →
          Multiplies atTop (W.pieces k) 1
            (W.operators fun j => endTerm (v j) z (update x k t j)) (ρ (update x k t) z)
            (W.operators fun j => endTerm (v j) z (x j)) (ρ x z)
            ((N k).lines (ε k) (endTerm (v k) z (x k)) (endTerm (v k) z t))
            (endSigns (ε k) (ς k z) (x k) t)) ∧
      (∀ z ∈ Ioc 0 ε₀, ∀ C : ∀ k, {B // (N k).term.IsCritical B},
        IsMultiple 1 (W.operators fun k => endTerm (v k) z (.inr (C k)))
          (complexSigns w.jetStructure w.lpStructure) (ρ (fun k => .inr (C k)) z)) ∧
      ∃ e : ℤˣ, ∀ (X : ∀ k, {B // (N k).term.IsCritical B}) {A : M → FormSpace} (hA : A ∈ W.near X)
        {p q : ℕ} {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
          Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}, corner S = P.operator l A →
        S.IsInvertible → (W.nearSigns o univ X).sign ⟨(l, A), mem_univ l, hA⟩ S =
          e * ρ (fun k => .inl (X k)) 0 S := by
  choose d₀ hd₀ using fun k => SliceDatum.exists_hasParity_cylinder (hN k)
  obtain ⟨a, ha⟩ := exists_hasParity W hN hP.isAdapted hP.isStraight
  choose d' hd' hd using fun k => (hς k).exists_degree (hN k) (hd₀ k)
  have h1 := hw.exists_orientsMoving_endTerm hN hε₀ hς hd (r := fun _ => (0 : ℕ))
    fun j k h _ => hε h
  obtain ⟨c, hc, ρ, h1, h2, h3, h4⟩ := h1
  have h5 (X : ∀ k, {B // (N k).term.IsCritical B}) :
      c + ∑ k, d' k (.inl (X k)) = a fun k => ⟦X k⟧ := by
    have : PreconnectedSpace (Icc 0 ε₀) := Subtype.preconnectedSpace isPreconnected_Icc
    obtain ⟨D, hD⟩ := h2 X
    have h6 := hasParity_limitClass hP hN (hP.isStraight l) ha X
    rw [limitClass_eq_operators hP hl v X] at h6
    refine (hc _).unique (hD.toIsMoving.hasParity (z₀ := ⟨0, left_mem_Icc.2 hε₀.le⟩) ?_
      ⟨ε₀, right_mem_Icc.2 hε₀.le⟩) (hD.isOperatorClass ⟨ε₀, right_mem_Icc.2 hε₀.le⟩)
    simp only [SliceDatum.endTerm_zero]
    exact h6
  refine ⟨ρ, h1, h2, fun z hz x k t hx => ?_, h4, ?_⟩
  · have h6 : endSign ε (fun _ => (0 : ℕ)) d' (fun x => c + ∑ k, d' k (x k)) x k t = 1 := by
      simp only [endSign, lt_self_iff_false, and_false, finsum_false, finsum_zero, mul_zero,
        ZMod.val_zero, pow_zero, mul_one]
      split_ifs with hk
      · obtain ⟨C, rfl⟩ := hx hk
        obtain ⟨D, hD⟩ := h1 fun k => .inr (C k)
        rw [(hc _).unique (InstantonKnot.hasParity_of_isAlmostComplex w.jetStructure_comp_self
          w.lpStructure_comp_self fun L hL => hw.isAlmostComplex hL fun k =>
            SliceDatum.line_endTerm_comp_jetStructure ε₀ (C k))
          (hD.isOperatorClass ⟨ε₀, right_mem_Ioc.2 hε₀⟩), mul_zero, ZMod.val_zero, pow_zero]
      · rfl
    exact h6 ▸ h3 z hz x k t
  · refine (ho.congr_degree d₀).exists_sign_eq hP hN hl hd₀ ha hσ hε₀ hς h2 fun X k C => ?_
    have h6 := h3 ε₀ (right_mem_Ioc.2 hε₀) (fun k => .inl (X k)) k (.inl C)
    rw [endSign_eq_neg_one_pow hd' X (h5 X) k C] at h6
    have h7 : update (fun k => .inl (X k)) k (.inl C) =
        fun j => (.inl (update X k C j) : (N j).EndLabel) :=
      funext fun j => (apply_update (fun k B => (.inl B : (N k).EndLabel)) X k C j).symm
    rw [h7] at h6
    exact h6

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
