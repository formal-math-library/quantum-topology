/-
Signs of the linearised monopole equations on a cylinder between two data.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OwnLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.CarriedLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CylinderSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LargestDatum

/-!
# Signs on a cylinder between two data

A four-manifold is identified with the cylinder over a slice, and its ends are halves of this
cylinder.  The datum on the right may have more allowed pairs than the one on the left.  Then signs
which multiply at both ends are those of the cylinder, up to one sign for all limits.  Operators
which do not depend on the time have the sign one.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.allowLimits`: the limits as limits for the
  datum with more allowed pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.carriedSigns`: signs over the four-manifold,
  on the cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.exists_isMultiple_between`: the signs agree up
  to one sign.
* `FurtherProofs.MonopoleKnot.SliceDatum.sign_operator_eq_one`: operators which do not depend on
  the time.
-/

open scoped ContDiff
open Set Filter Function MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism

open InstantonKnot

section Factors

variable {ι E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace E] [CompleteSpace F] {l : Filter ι}
  [l.NeBot] {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {χ c c₁ : ℤ} {𝒟 : Set (E →L[ℝ] F)}
  {σ τ : BorderFunction E F} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {σ₁ τ₁ : BorderFunction E₁ F₁}
  {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₂ : BorderFunction E₂ F₂}

/-- Signs which multiply in the same way differ by one factor. -/
private theorem eq_of_multiplies (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) (h₁ : Orients 𝒟₁ σ₁)
    (h₂ : Orients 𝒟₂ σ₂) (hτ : Multiplies l P χ 𝒟 τ 𝒟₁ τ₁ 𝒟₂ σ₂)
    (hσ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (m : IsMultiple c 𝒟 τ σ) (m₁ : IsMultiple c₁ 𝒟₁ τ₁ σ₁)
    (hc₁ : c₁ * c₁ = 1) (hχ : χ * χ = 1) : c = c₁ := by
  have h1 := h.multiplies_unique h₁ h₂
    (h.multiplies_of_isMultiple hτ m m₁ (.refl _ _) hc₁ (one_mul 1)) hσ
  linear_combination χ * c₁ * h1 - c * (χ * χ * hc₁ + hχ) + c₁ * hχ

end Factors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {D : SliceDatum}
  {A : Set (MonopoleFloer.Field D.Slice)}
  {hA : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ A → gaugeField D.isLocalFrameOn D.field g x ∈ A}
  (h : D.allowed ⊆ A)

/-- The limits at the two ends, as limits for the datum with more allowed pairs. -/
def allowLimits
    (x : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D.allow A hA) k : SliceDatum).Label) :
    (D.allow A hA).EndLabels
  | .inl _ => SliceDatum.Label.allow (D := D) h (x (.inl ()))
  | .inr _ => x (.inr ())

variable {W : S.Cobordism (fun _ : Unit => D) fun _ : Unit => D.allow A hA}
  {j : OpenPartialHomeomorph (ℝ × D.Slice) M} (hj : D.spinc.pairs.IsIdentification S.pairs j)
  (hs : j.source = univ) (ht : j.target = univ) {c : ℝ}
  (hl : ∀ p, 0 < -1 * p.1 → W.map (.inl ()) p = j (p.1 + -1 * c, p.2))
  (hr : ∀ p, 0 < 1 * p.1 → W.map (.inr ()) p = j (p.1 + 1 * c, p.2))

include hl hr in
/-- Operators between two limits over the cylinder have these limits over the four-manifold. -/
theorem carriedOperator_mem
    {x : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D.allow A hA) k : SliceDatum).Label}
    {K : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hK : K ∈ (D.allow A hA).between (allowLimits h x)) :
    carriedOperator hj hs ht K ∈ W.operators x 1 := by
  have h0 := (SliceDatum.lines_of_neg (N := D.allow A hA) (one_mul 1) (by norm_num) rfl _ _).ge hK
  have h1 : K ∈ D.lines (-1) (by norm_num) ((D.allow A hA).late (allowLimits h x)).term
      (SliceDatum.Label.term (N := D) (x (.inl ()))) :=
    (congrArg (fun t : D.ZeroTerm => K ∈ D.lines (-1) (by norm_num) _ t)
      (SliceDatum.Label.term_allow h _)).mp h0
  have h2 : K ∈ D.lines 1 (by norm_num) (D.allow A hA |>.early (allowLimits h x)).term
      (SliceDatum.Label.term (N := D.allow A hA) (x (.inr ()))) := hK
  have h3 := W.isSplitting_carriedOperator (k := .inl ()) hj hs ht hl h1
  have h4 := W.isSplitting_carriedOperator (k := .inr ()) hj hs ht hr h2
  obtain ⟨b, -, -, rfl⟩ := hK
  exact carriedOperator_mem_operators hj hs ht rfl (Sum.rec (fun _ => h3) fun _ => h4)

include hj hs ht hl hr in
/-- The operators over the four-manifold have the parity of those over the cylinder. -/
theorem parity_eq {e e' : ZMod 2}
    {x : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D.allow A hA) k : SliceDatum).Label}
    (h𝒟 : IsOperatorClass ((D.allow A hA).between (allowLimits h x)))
    (he : HasParity (W.operators x 1) e)
    (he' : HasParity ((D.allow A hA).between (allowLimits h x)) e') : e = e' := by
  obtain ⟨p, q, K, hK, i⟩ := h𝒟.exists_isInvertible
  have h1 := he (corner_carried_symm_mem (a := (hj.jetEquiv hs ht).toContinuousLinearEquiv)
    (b := (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv)
    (carriedOperator_mem h hj hs ht hl hr hK)) (isInvertible_carried i)
  exact h1.symm.trans (he' hK i)

variable {h' : (-1 : ℝ) * -1 = 1} {ρ : (D.allow A hA).LineSigns}
  (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => (D.allow A hA).cuts (-1) h' a)
    (fun s t : (D.allow A hA).Label => (D.allow A hA).lines (-1) h' s.term t.term)
    (D.allow A hA).jetTurns (D.allow A hA).lpTurns (range .inr)
    (fun _ _ => complexSigns (D.allow A hA).jetsI (D.allow A hA).lpI) ρ)
  (hN : (D.allow A hA).IsRegular) {p : (D.allow A hA).CriticalClass → ZMod 2}
  (hp : ∀ s t : (D.allow A hA).Label,
    HasParity ((D.allow A hA).lines (-1) h' s.term t.term) (s.degree p + t.degree p))
  {σ : (∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D.allow A hA) k : SliceDatum).Label) →
    BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
  (h𝒟 : ∀ x, IsOperatorClass (W.operators x 1)) (hσ : ∀ x, Orients (W.operators x 1) (σ x))
  (hml : ∀ x (t : D.Label), Multiplies atTop (W.pieces (.inl ())) 1
    (W.operators (update x (.inl ()) t) 1) (σ (update x (.inl ()) t)) (W.operators x 1) (σ x)
    ((D.allow A hA).lines (-1) h' ((D.allow A hA).early (allowLimits h x)).term (t.allow h).term)
    (ρ ((D.allow A hA).early (allowLimits h x)) (t.allow h)))
  (hmr : ∀ x (t : (D.allow A hA).Label), Multiplies atTop (W.pieces (.inr ()))
    ((-1) ^ ((((D.allow A hA).early (allowLimits h x)).degree p +
      ((D.allow A hA).late (allowLimits h x)).degree p) *
        (((D.allow A hA).late (allowLimits h x)).degree p + t.degree p)).val)
    (W.operators (update x (.inr ()) t) 1) (σ (update x (.inr ()) t)) (W.operators x 1) (σ x)
    ((D.allow A hA).lines 1 (one_mul 1) ((D.allow A hA).late (allowLimits h x)).term t.term)
    (ρ t ((D.allow A hA).late (allowLimits h x))))

/-- The signs over the four-manifold as signs over the cylinder. -/
abbrev carriedSigns (σ : BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)) :
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume) :=
  σ.carried (hj.jetEquiv hs ht).toContinuousLinearEquiv
    (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv

include hρ hN hp h𝒟 hσ hl hr hml hmr in
/-- **Signs which multiply at both ends** are those of the cylinder, up to one sign. -/
theorem exists_isMultiple_between : ∃ e : ℤ, e * e = 1 ∧ ∀ x,
    IsMultiple e ((D.allow A hA).between (allowLimits h x))
      (ρ ((D.allow A hA).late (allowLimits h x)) ((D.allow A hA).early (allowLimits h x)))
        (carriedSigns hj hs ht (σ x)) := by
  have h0 (x : (D.allow A hA).EndLabels) : IsOperatorClass ((D.allow A hA).between x) :=
    (SliceDatum.isGlueing_lines hN.hasRegularLines 1 (one_mul 1) 0 ((D.allow A hA).early x)
      ((D.allow A hA).early x) ((D.allow A hA).late x)).whole
  have h1 (s t : (D.allow A hA).Label) :
      Orients ((D.allow A hA).lines 1 (one_mul 1) s.term t.term) (ρ t s) :=
    (congrArg (Orients · _) (SliceDatum.lines_of_neg h' (one_mul 1) (neg_neg 1).symm _ _)).mpr
      (hρ.orients _ _)
  have h2 (x) : Orients ((D.allow A hA).between (allowLimits h x)) (carriedSigns hj hs ht (σ x)) :=
    ⟨fun hS hS' => ((hσ x).carried (h𝒟 x)).mul_eq_sign (carriedOperator_mem h hj hs ht hl hr hS)
      (carriedOperator_mem h hj hs ht hl hr hS')⟩
  choose e he he' using fun x => (h1 _ _).exists_isMultiple (h2 x) (h0 _)
  have h3 (x) (t : D.Label) : e (update x (.inl ()) t) = e x := by
    have g1 := W.multiplies_carried (k := .inl ()) hj hs ht hl
      (𝒟' := (D.allow A hA).lines (-1) h' ((D.allow A hA).late (allowLimits h x)).term
        (t.allow h).term)
      (𝒟₁' := (D.allow A hA).lines (-1) h' ((D.allow A hA).late (allowLimits h x)).term
        ((D.allow A hA).early (allowLimits h x)).term) (hml x t)
      (fun K hK => carriedOperator_mem h hj hs ht hl hr (x := update x (.inl ()) t)
        ((SliceDatum.lines_of_neg (one_mul 1) h' rfl _ _).le hK))
      fun K hK => carriedOperator_mem h hj hs ht hl hr (x := x)
        ((SliceDatum.lines_of_neg (one_mul 1) h' rfl _ _).le hK)
    have g2 := SliceDatum.multiplies_endSigns hρ h' hN hp (-(3 + c) / 2)
      ((D.allow A hA).late (allowLimits h x)) ((D.allow A hA).early (allowLimits h x)) (t.allow h)
    rw [if_neg (by norm_num), endSigns_neg_one, endSigns_neg_one, endSigns_neg_one] at g2
    have g3 := SliceDatum.isGlueing_lines hN.hasRegularLines (-1) h' (-(3 + c) / 2)
      ((D.allow A hA).late (allowLimits h x)) ((D.allow A hA).early (allowLimits h x)) (t.allow h)
    exact eq_of_multiplies g3
      ⟨fun hS hS' => (h2 x).mul_eq_sign ((SliceDatum.lines_of_neg (one_mul 1) h' rfl _ _).le hS)
        ((SliceDatum.lines_of_neg (one_mul 1) h' rfl _ _).le hS')⟩ (hρ.orients _ _) g2 g1
      (fun _ _ S hS i => he' (update x (.inl ()) t) S
        ((SliceDatum.lines_of_neg (one_mul 1) h' rfl _ _).le hS) i)
      (fun _ _ S hS i => he' x S ((SliceDatum.lines_of_neg (one_mul 1) h' rfl _ _).le hS) i) (he x)
      (one_mul 1)
  have h4 (x) (t : (D.allow A hA).Label) : e (update x (.inr ()) t) = e x := by
    have g1 := W.multiplies_carried (k := .inr ()) hj hs ht hr
      (𝒟' := (D.allow A hA).lines 1 (one_mul 1) ((D.allow A hA).early (allowLimits h x)).term
        t.term)
      (𝒟₁' := (D.allow A hA).between (allowLimits h x)) (hmr x t)
      (fun K hK => carriedOperator_mem h hj hs ht hl hr (x := update x (.inr ()) t) hK)
      fun K hK => carriedOperator_mem h hj hs ht hl hr (x := x) hK
    have g2 := SliceDatum.multiplies_endSigns hρ (one_mul 1) hN hp (-(3 + c) / 2)
      ((D.allow A hA).early (allowLimits h x)) ((D.allow A hA).late (allowLimits h x)) t
    rw [if_pos rfl, endSigns_one, endSigns_one, endSigns_one] at g2
    have g3 := SliceDatum.isGlueing_lines hN.hasRegularLines 1 (one_mul 1) (-(3 + c) / 2)
      ((D.allow A hA).early (allowLimits h x)) ((D.allow A hA).late (allowLimits h x)) t
    exact eq_of_multiplies g3 (h2 x) (h1 _ _) g2 g1 (he' (update x (.inr ()) t)) (he' x) (he x)
      (neg_one_pow_mul_self _)
  obtain ⟨r⟩ : Nonempty (∀ k : Unit ⊕ Unit,
    (Sum.elim (fun _ => D) (fun _ => D.allow A hA) k : SliceDatum).Label) :=
      ⟨fun _ => .inr (Classical.arbitrary _)⟩
  refine ⟨e r, he r, fun x => ?_⟩
  rw [eq_of_update (f := e) (fun x => Sum.rec (fun _ => h3 x) fun _ => h4 x) r x]
  exact he' x

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {h : (-1 : ℝ) * -1 = 1} {ρ : D.LineSigns}

/-- Operators which do not depend on the time have the same limits at both ends. -/
theorem Label.operator_mem_lines (s : D.Label) {ε : ℝ} (hε : ε * ε = 1) :
    s.operator ∈ D.lines ε hε s.term s.term :=
  MetricBundle.const_mem_lineOperators (Ψ := D.metric.cylinderEnd ε hε) (F := D.pairs)
    (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) s.term

/-- **Operators which do not depend on the time** have the sign one. -/
theorem sign_operator_eq_one (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) h a)
    (fun s t : D.Label => D.lines (-1) h s.term t.term) D.jetTurns D.lpTurns (range .inr)
    (fun _ _ => complexSigns D.jetsI D.lpI) ρ) (s : D.Label)
    {p q : ℕ} (hp : p = 0) (hq : q = 0) {K : D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ)} (hK : corner K = s.operator)
    (hi : K.IsInvertible) : ρ s s K = 1 := by
  subst hp hq
  have h0 := s.operator_mem_lines h
  have h1 : corner K ∈ D.lines (-1) h s.term s.term := hK ▸ h0
  obtain ⟨a, h2⟩ := (hρ.multiplies s s s).exists
  have h4 : IsSplitting atTop (D.cuts (-1) h a) (fun _ => s.operator)
      (s.operator.prodMap s.operator) :=
    MetricBundle.isSplitting_of_mem_lineOperators D.isIdentification_pairs h0
  have h3 := h2.eq_of_isSplitting h1 h1 h1 hi hi (hK ▸ h4)
  rw [(hρ.orients s s).mul_self h1 hi, one_mul] at h3
  exact h3

end FurtherProofs.MonopoleKnot.SliceDatum
