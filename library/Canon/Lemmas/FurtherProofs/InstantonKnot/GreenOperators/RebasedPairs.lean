/-
Signs of pairs of limits of operators over a line, for other Green operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairSigns

/-!
# Pairs of limits and other Green operators

The operators over a line are read over the inverse of one static operator.  Another static
operator, which differs by a term, gives other unknowns, other limits and another complex structure,
and the signs of the operators are carried over.  The numbers of the pairs of limits do not change.

## Main definitions

* `FurtherProofs.InstantonKnot.IsOtherGreen`: the inverse of the other static operator.
* `FurtherProofs.InstantonKnot.AreOtherSigns`: the signs which are carried over.
* `FurtherProofs.InstantonKnot.otherTerm`: the term of the complex structure.

## Main results

* `FurtherProofs.InstantonKnot.ArePartnerPaths.of_isOtherGreen`: partners stay partners.
* `FurtherProofs.InstantonKnot.ArePairSigns.mul_eq_mul_of_isOtherGreen`: **the numbers of pairs do
  not see the static operator.**
-/

open MeasureTheory Set
open FurtherProofs.PropertyP
open AffineMap (lineMap lineMap_apply_module')
open private comp_mem_greenHull from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Rebased

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R R₁ : PathOperator H} {R' R₁' : PathOperator H'} {b J C : H →L[ℝ] H}
  {b' : H' →L[ℝ] H'} {σ : ℝ}

/-- The static operator `1 + b R` is invertible, and `R₁` is the other Green operator, with the
inverse `R⁻¹ + b`. -/
structure IsOtherGreen (b : H →L[ℝ] H) (R R₁ : PathOperator H) : Prop where
  isInvertible : (greenOperator R (.const ℝ b)).IsInvertible
  comp_eq : R₁ ∘L greenOperator R (.const ℝ b) = R

/-- The signs `τ₁` of operators over the other Green operator are the signs `τ` of the operators in
the class `𝒟`. -/
def AreOtherSigns (b : H →L[ℝ] H) (R : PathOperator H) (𝒟 : Set (PathOperator H))
    (τ τ₁ : BorderFunction (SquarePaths H) (SquarePaths H)) : Prop :=
  ∀ {m n : ℕ} {S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)},
    corner (S ∘L (greenOperator R (.const ℝ b)).prodMap (.id ℝ _)) ∈ 𝒟 → S.IsInvertible →
      τ₁ S = τ (S ∘L (greenOperator R (.const ℝ b)).prodMap (.id ℝ _))

theorem IsOtherGreen.exists_equiv (h : IsOtherGreen b R R₁) :
    ∃ G : SquarePaths H ≃L[ℝ] SquarePaths H,
      G.toContinuousLinearMap = greenOperator R (.const ℝ b) ∧
        R₁ = R ∘L G.symm.toContinuousLinearMap := by
  obtain ⟨G, hG⟩ := h.isInvertible
  refine ⟨G, hG, ?_⟩
  rw [← h.comp_eq, ← hG, ContinuousLinearMap.comp_assoc]
  ext f
  simp

/-- Direct sums. -/
theorem IsOtherGreen.sum (h : IsOtherGreen b R R₁) (h' : IsOtherGreen b' R' R₁') :
    IsOtherGreen (termSum b b') (greenSum R R') (greenSum R₁ R₁') where
  isInvertible := isInvertible_greenOperator_termSum h.isInvertible h'.isInvertible
  comp_eq := ContinuousLinearMap.ext fun f => (lpProd H H' volume).injective <| by
    have h1 := lpProd_greenOperator (R := R) (R' := R') (c := .const ℝ (termSum b b'))
      (b := .const ℝ b) (b' := .const ℝ b') (fun _ => rfl) f
    rw [ContinuousLinearMap.comp_apply, lpProd_greenSum, h1, lpProd_greenSum]
    exact Prod.ext (DFunLike.congr_fun h.comp_eq _) (DFunLike.congr_fun h'.comp_eq _)

variable (b J C) in
/-- The term with which the complex structure `J` commutes with the inverse of the other Green
operator. -/
def otherTerm : H →L[ℝ] H := C + (b ∘L J - J ∘L b)

theorem conjugateTerm_otherTerm (h : J ∘L J = -.id ℝ H) (β : H →L[ℝ] H) :
    conjugateTerm J (otherTerm b J C) (β - b) = conjugateTerm J C β - b := by
  have h1 (x : H) : J (J x) = -x := DFunLike.congr_fun h x
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [conjugateTerm, otherTerm, add_apply, neg_apply, sub_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, h1]
  abel

theorem linearTerm_otherTerm (h : J ∘L J = -.id ℝ H) (z : unitInterval) (β : H →L[ℝ] H) :
    linearTerm J (otherTerm b J C) z (β - b) = linearTerm J C z β - b := by
  rw [linearTerm, linearTerm, conjugateTerm_otherTerm h, lineMap_apply_module',
    lineMap_apply_module']
  module

theorem besidePath_otherTerm {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
    (h : J ∘L J = -.id ℝ _) (p : unitInterval → H →L[ℝ] H) (q : unitInterval → H' →L[ℝ] H')
    (z : unitInterval) : besidePath J (otherTerm (termSum b b') J C) (fun z => p z - b)
      (fun z => q z - b') z = besidePath J C p q z - termSum b b' := by
  rw [besidePath, besidePath, ← linearTerm_otherTerm h]
  congr 1

section Other

variable {G : SquarePaths H ≃L[ℝ] SquarePaths H}
  (hG : G.toContinuousLinearMap = greenOperator R (.const ℝ b))

include hG

/-- The classes of operators over the other Green operator. -/
private theorem carriedClass_eq (β₀ β₁ : H →L[ℝ] H) :
    carriedClass G (.refl ℝ (SquarePaths H)) (greenHull σ R β₀ β₁) =
      greenHull σ (R ∘L G.symm.toContinuousLinearMap) (β₀ - b) (β₁ - b) := by
  refine Set.ext fun T => ⟨fun hT => ?_, fun hT => comp_mem_greenHull hG hT⟩
  have h1 := comp_symm_mem_greenHull (σ := σ) (β₀ := β₀) (β₁ := β₁) hG
    (T := T ∘L G.toContinuousLinearMap) hT
  rwa [ContinuousLinearMap.comp_assoc, G.coe_comp_coe_symm, ContinuousLinearMap.comp_id] at h1

/-- The complex structure of the unknowns. -/
private theorem IsComplexFor.onUnknowns_eq (h : IsComplexFor R J C) (f : SquarePaths H) :
    onUnknowns (R ∘L G.symm.toContinuousLinearMap) J (otherTerm b J C) (G f) =
      G (onUnknowns R J C f) := by
  obtain ⟨B, hB⟩ : ∃ B : PathOperator H, B = b.compLpL 2 volume := ⟨_, rfl⟩
  have h1 (g : SquarePaths H) : G g = g + B (R g) := by
    have h1 := DFunLike.congr_fun hG g
    rwa [greenOperator, add_apply, ContinuousLinearMap.comp_apply, fibreMul_const, ← hB] at h1
  have h2 (g : SquarePaths H) : (otherTerm b J C).compLpL 2 volume g = C.compLpL 2 volume g +
      (B (J.compLpL 2 volume g) - J.compLpL 2 volume (B g)) := by
    rw [otherTerm, sub_eq_add_neg, ContinuousLinearMap.add_compLpL, ContinuousLinearMap.add_compLpL,
      add_apply, add_apply, neg_compLpL, hB, compLpL_compLpL, compLpL_compLpL, sub_eq_add_neg]
  rw [h1 (onUnknowns R J C f), h.apply_onUnknowns]
  change J.compLpL 2 volume (G f) + (otherTerm b J C).compLpL 2 volume (R (G.symm (G f))) =
    J.compLpL 2 volume f + C.compLpL 2 volume (R f) + B (J.compLpL 2 volume (R f))
  rw [G.symm_apply_apply, h2, h1, map_add]
  abel

/-- **Ratios of coherent signs and complex ones** over the other Green operator. -/
private theorem IsPathRatio.comp_symm [CompleteSpace H] {p₀ p₁ : unitInterval → H →L[ℝ] H}
    {τ : BorderFunction (SquarePaths H) (SquarePaths H)} {c : ℤ}
    (h : IsPathRatio σ R J C p₀ p₁ τ c) (hJ : IsComplexFor R J C)
    (h₀ : conjugateTerm J C (p₀ 1) = p₀ 1) (h₁ : conjugateTerm J C (p₁ 1) = p₁ 1) :
    IsPathRatio σ (R ∘L G.symm.toContinuousLinearMap) J (otherTerm b J C) (fun z => p₀ z - b)
      (fun z => p₁ z - b) (τ.carried G (.refl ℝ _)) c := by
  obtain ⟨D, ς, hς, e0, e1⟩ := h
  have h2 := hς.carried (a := G) (b := .refl ℝ (SquarePaths H))
  simp only [carriedClass_eq hG] at h2
  refine ⟨_, _, h2, fun p q S hS i => ?_, fun p q S hS i => ?_⟩
  · rw [← carriedClass_eq hG] at hS
    exact e0 _ (corner_carried_symm_mem hS) (isInvertible_carried i)
  · have h3 : J.compLpL 2 volume ∘L J.compLpL 2 volume = -.id ℝ (SquarePaths H) :=
      ContinuousLinearMap.ext hJ.apply_apply
    have h3' : onUnknowns R J C ∘L onUnknowns R J C = -.id ℝ (SquarePaths H) :=
      ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns
    have h8 {T : PathOperator H} (hT : T ∈ greenHull σ R (p₀ 1) (p₁ 1)) :
        IsAlmostComplex (onUnknowns R J C) (J.compLpL 2 volume) T := by
      have k1 := hJ.neg_comp_comp_mem_greenHull hT
      rw [h₀, h₁] at k1
      have k2 := comp_mem_approximable (J.compLpL 2 volume)
        ((hς.isOperatorClass 1).sub_mem hT k1)
      have k3 : J.compLpL 2 volume ∘L (-(J.compLpL 2 volume ∘L T ∘L onUnknowns R J C) - T) =
          T ∘L onUnknowns R J C - J.compLpL 2 volume ∘L T := by
        refine ContinuousLinearMap.ext fun f => ?_
        change J.compLpL 2 volume (-J.compLpL 2 volume (T (onUnknowns R J C f)) - T f) =
          T (onUnknowns R J C f) - J.compLpL 2 volume (T f)
        rw [map_sub, map_neg, hJ.apply_apply, neg_neg]
      rwa [k3] at k2
    have h4 := complexSigns_carried G (.refl ℝ (SquarePaths H)) h3' h3
      (𝒟 := carriedClass G (.refl ℝ (SquarePaths H)) (greenHull σ R (p₀ 1) (p₁ 1)))
      (fun T hT => h8 hT)
    have h5 : G.toContinuousLinearMap ∘L onUnknowns R J C ∘L G.symm.toContinuousLinearMap =
        onUnknowns (R ∘L G.symm.toContinuousLinearMap) J (otherTerm b J C) := by
      refine ContinuousLinearMap.ext fun f => ?_
      obtain ⟨g, rfl⟩ := G.surjective f
      rw [hJ.onUnknowns_eq hG g]
      change G (onUnknowns R J C (G.symm (G g))) = _
      rw [G.symm_apply_apply]
    rw [← carriedClass_eq hG] at hS
    have h6 := e1 _ (corner_carried_symm_mem hS) (isInvertible_carried i)
    have h7 := h4 S hS i
    rw [h5, one_mul] at h7
    exact h6.trans (congrArg (c * ·) h7.symm)

/-- Operators over the other Green operator become complex linear. -/
private theorem IsComplexFor.linearised_comp_symm (hJ : IsComplexFor R J C) (z : unitInterval)
    {p q : ℕ} (S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) :
    linearised (R ∘L G.symm.toContinuousLinearMap) J (otherTerm b J C) z
      (S ∘L (G.symm.prodCongr (.refl ℝ (Fin p → ℝ))).toContinuousLinearMap) =
        linearised R J C z S ∘L (G.symm.prodCongr (.refl ℝ (Fin p → ℝ))).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨f, hf⟩ := G.surjective u.1
  have h1 : G.symm (onUnknowns (R ∘L G.symm.toContinuousLinearMap) J (otherTerm b J C) u.1) =
      onUnknowns R J C (G.symm u.1) := by
    rw [← hf, hJ.onUnknowns_eq hG, G.symm_apply_apply, G.symm_apply_apply]
  change S (G.symm u.1, u.2) - (z / 2 : ℝ) • (S (G.symm u.1, u.2) +
    (J.compLpL 2 volume).prodMap (pairI q) (S (G.symm (onUnknowns _ J _ u.1), pairI p u.2))) = _
  rw [h1]
  rfl

end Other

section Pairs

variable {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}

/-- **Partners** for other Green operators. -/
theorem ArePartnerPaths.of_isOtherGreen {p : unitInterval → H →L[ℝ] H}
    {q : unitInterval → H' →L[ℝ] H'} (h : ArePartnerPaths R R' J C p q)
    (hJ : IsComplexFor (greenSum R R') J C) (hR : IsOtherGreen b R R₁)
    (hR' : IsOtherGreen b' R' R₁') : ArePartnerPaths R₁ R₁' J (otherTerm (termSum b b') J C)
      (fun z => p z - b) fun z => q z - b' where
  continuous_fst := h.continuous_fst.sub continuous_const
  continuous_snd := h.continuous_snd.sub continuous_const
  isInvertible_fst z := by
    obtain ⟨G, hG, rfl⟩ := hR.exists_equiv
    have h1 := (h.isInvertible_fst z).comp (f := G.symm.toContinuousLinearMap) ⟨_, rfl⟩
    rwa [greenOperator_comp_symm hG] at h1
  isInvertible_snd z := by
    obtain ⟨G, hG, rfl⟩ := hR'.exists_equiv
    have h1 := (h.isInvertible_snd z).comp (f := G.symm.toContinuousLinearMap) ⟨_, rfl⟩
    rwa [greenOperator_comp_symm hG] at h1
  isLinearBeside z := by
    obtain ⟨G, hG, h1⟩ := (hR.sum hR').exists_equiv
    have h2 := h.isLinearBeside z
    have h3 := h2.comp_comp (G.symm.prodCongr (.refl ℝ _)) (.refl ℝ _)
    rw [greenTogether_withoutBorder] at h3 ⊢
    rw [h1]
    refine (congrArg IsBelow ?_).mp h3
    refine (hJ.linearised_comp_symm hG z _).symm.trans (congrArg _ ?_)
    refine (congrArg withoutBorder (greenOperator_comp_symm hG (.const ℝ (termSum (p 1) (q 1)))))

variable [CompleteSpace H] [CompleteSpace H']
  {hσ : σ * σ = 1} {𝓛 𝓜 : Type*} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ υ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' υ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ υ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
    (SquarePaths (WithLp 2 (H × H')))} {E : LimitPath β → LimitPath β' → ℤ}
  {E₁ : LimitPath (fun s => β s - b) → LimitPath (fun s => β' s - b') → ℤ}

/-- Operators which are carried over, after an operator on the unknowns. -/
private theorem carried_comp_prodMap {X Y V V' U W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] {a : X ≃L[ℝ] Y} {b : V ≃L[ℝ] V'}
    {A : Y →L[ℝ] Y} {B : X →L[ℝ] X} {S S' : X × U →L[ℝ] V × W}
    (h : ∀ y, a.symm (A y) = B (a.symm y)) (hS : S ∘L B.prodMap (.id ℝ U) = S') :
    carried a b S ∘L A.prodMap (.id ℝ U) = carried a b S' := by
  subst hS
  refine ContinuousLinearMap.ext fun u => ?_
  exact congrArg (fun x => (b (S (x, u.2)).1, (S (x, u.2)).2)) (h u.1)

omit [CompleteSpace H] [CompleteSpace H'] in
/-- Operators beside each other, over other Green operators. -/
private theorem greenTogether_comp_prodMap {p₁ q₁ p₂ q₂ : ℕ}
    (S : SquarePaths H × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H × (Fin q₁ → ℝ))
    (T : SquarePaths H' × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H' × (Fin q₂ → ℝ)) :
    greenTogether S T ∘L
        (greenOperator (greenSum R R') (.const ℝ (termSum b b'))).prodMap (.id ℝ _) =
      greenTogether (S ∘L (greenOperator R (.const ℝ b)).prodMap (.id ℝ _))
        (T ∘L (greenOperator R' (.const ℝ b')).prodMap (.id ℝ _)) := by
  refine carried_comp_prodMap
    (B := (greenOperator R (.const ℝ b)).prodMap (greenOperator R' (.const ℝ b')))
    (fun f => ?_) ?_
  · exact lpProd_greenOperator (R := R) (R' := R') (c := .const ℝ (termSum b b'))
      (b := .const ℝ b) (b' := .const ℝ b') (fun _ => rfl) f
  · exact ContinuousLinearMap.ext fun _ => rfl

/-- Ratios agree if the signs agree for one operator. -/
private theorem IsPathRatio.eq_of_apply_eq {J C : H →L[ℝ] H} {p₀ p₁ : unitInterval → H →L[ℝ] H}
    {τ τ' : BorderFunction (SquarePaths H) (SquarePaths H)} {c c' : ℤ}
    (h : IsPathRatio σ R J C p₀ p₁ τ c) (h' : IsPathRatio σ R J C p₀ p₁ τ' c') {m n : ℕ}
    {S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    (hS : corner S ∈ greenHull σ R (p₀ 0) (p₁ 0)) (hSi : S.IsInvertible) (hτ : τ' S = τ S) :
    c = c' := by
  obtain ⟨D, ς, hς, h0, h1⟩ := h
  obtain ⟨D', ς', hς', h0', h1'⟩ := h'
  refine IsPathRatio.eq (τ := τ) ⟨D, ς, hς, h0, h1⟩ ⟨D', ς', hς', ?_, h1'⟩
  obtain ⟨a, -, ha⟩ := (hς.orients 0).exists_isMultiple (hς'.orients 0) (hς.isOperatorClass 0)
  have h2 := (hς.orients 0).mul_self hS hSi
  have h3 := ha S hS hSi
  rw [h0' S hS hSi, hτ, ← h0 S hS hSi] at h3
  have h4 : a = 1 := by linear_combination (1 - a) * h2 - ς 0 S * h3
  intro m n T hT i
  rw [ha T hT i, h4, h0 T hT i, one_mul]

/-- Operators which are carried over, for the old unknowns. -/
private theorem carried_refl_comp {X Y V U W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : X ≃L[ℝ] Y) (S : X × U →L[ℝ] V × W) :
    carried a (.refl ℝ V) S ∘L a.toContinuousLinearMap.prodMap (.id ℝ U) = S :=
  ContinuousLinearMap.ext fun u => by
    change S (a.symm (a u.1), u.2) = S u
    rw [a.symm_apply_apply]

omit [CompleteSpace H] in
/-- An operator over the other Green operator. -/
private theorem IsOtherGreen.exists_operator (hR : IsOtherGreen b R R₁) {β₀ β₁ : H →L[ℝ] H}
    {m n : ℕ} {S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    (hS : corner S ∈ greenHull σ R β₀ β₁) (hSi : S.IsInvertible) :
    ∃ S' : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ),
      S' ∘L (greenOperator R (.const ℝ b)).prodMap (.id ℝ _) = S ∧
        corner S' ∈ greenHull σ R₁ (β₀ - b) (β₁ - b) ∧ S'.IsInvertible := by
  obtain ⟨G, hG, rfl⟩ := hR.exists_equiv
  refine ⟨carried G (.refl ℝ _) S, ?_, ?_, isInvertible_carried hSi⟩
  · rw [← hG]
    exact carried_refl_comp G S
  · rw [corner_carried]
    exact comp_symm_mem_greenHull hG hS

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The signs of both copies over the other Green operators. -/
private theorem ArePairSigns.isMultiple_carried (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    {C₁ : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} (h₁ : ArePairSigns hσ R₁ R₁' J C₁
      (fun s => β s - b) (fun s => β' s - b') υ₀ υ' υ E₁) (hR : IsOtherGreen b R R₁)
    (hR' : IsOtherGreen b' R' R₁') {s t : 𝓛} {i j : 𝓜}
    (he : HasParity (greenHull σ R (β s) (β t)) 0)
    (hυ₀ : AreOtherSigns b R (greenHull σ R (β s) (β t)) (τ₀ s t) (υ₀ s t))
    (hυ' : AreOtherSigns b' R' (greenHull σ R' (β' i) (β' j)) (τ' i j) (υ' i j)) :
    ∃ (m n : ℕ) (X : SquarePaths (WithLp 2 (H × H')) × (Fin m → ℝ) →L[ℝ]
        SquarePaths (WithLp 2 (H × H')) × (Fin n → ℝ)), X.IsInvertible ∧
      corner X ∈ greenHull σ (greenSum R₁ R₁') (termSum (β s - b) (β' i - b'))
        (termSum (β t - b) (β' j - b')) ∧ υ (s, i) (t, j) X = τ (s, i) (t, j)
          (X ∘L (greenOperator (greenSum R R') (.const ℝ (termSum b b'))).prodMap (.id ℝ _)) := by
  obtain ⟨e, d, he₁, -, hs⟩ := h.areSumsOfSigns
  obtain ⟨e', d', he₁', -, hs'⟩ := h₁.areSumsOfSigns
  obtain ⟨p₁, q₁, S, hS, hSi⟩ :=
    (h.isGreenLine_left.isSignedLine.isOperatorClass s t).exists_isInvertible
  obtain ⟨p₂, q₂, T, hT, hTi⟩ :=
    (h.isGreenLine_right.isSignedLine.isOperatorClass i j).exists_isInvertible
  obtain ⟨S', rfl, m₁, i₁⟩ := hR.exists_operator hS hSi
  obtain ⟨T', rfl, m₂, i₂⟩ := hR'.exists_operator hT hTi
  refine ⟨_, _, greenTogether S' T', isInvertible_carried (isInvertible_together i₁ i₂),
    corner_greenTogether_mem m₁ m₂, ?_⟩
  have h4 : e (s, i) (t, j) = 0 := (he₁ (s, i) (t, j) hS hSi).symm.trans (he hS hSi)
  have h5 : e' (s, i) (t, j) = 0 := (he₁' (s, i) (t, j) m₁ i₁).symm.trans (he hS hSi)
  rw [greenTogether_comp_prodMap, hs (s := (s, i)) (t := (t, j)) hS hT hSi hTi,
    hs' (s := (s, i)) (t := (t, j)) m₁ m₂ i₁ i₂, h4, h5, mul_zero, mul_zero, hυ₀ hS i₁, hυ' hT i₂]

/-- **The numbers of pairs of limits do not see the Green operators.** -/
theorem ArePairSigns.mul_eq_mul_of_isOtherGreen (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    (h₁ : ArePairSigns hσ R₁ R₁' J (otherTerm (termSum b b') J C) (fun s => β s - b)
      (fun s => β' s - b') υ₀ υ' υ E₁) (hR : IsOtherGreen b R R₁) (hR' : IsOtherGreen b' R' R₁')
    {p p' : LimitPath β} {q q' : LimitPath β'} {p₁ p₁' : LimitPath fun s => β s - b}
    {q₁ q₁' : LimitPath fun s => β' s - b'} (hp₁ : p₁.1 = (p.1.1, fun z => p.1.2 z - b))
    (hp₁' : p₁'.1 = (p'.1.1, fun z => p'.1.2 z - b)) (hq₁ : q₁.1 = (q.1.1, fun z => q.1.2 z - b'))
    (hq₁' : q₁'.1 = (q'.1.1, fun z => q'.1.2 z - b')) (hp : ArePartnerPaths R R' J C p.1.2 q.1.2)
    (hp' : ArePartnerPaths R R' J C p'.1.2 q'.1.2)
    (he : HasParity (greenHull σ R (β p.1.1) (β p'.1.1)) 0)
    (hυ₀ : AreOtherSigns b R (greenHull σ R (β p.1.1) (β p'.1.1)) (τ₀ p.1.1 p'.1.1)
      (υ₀ p.1.1 p'.1.1))
    (hυ' : AreOtherSigns b' R' (greenHull σ R' (β' q.1.1) (β' q'.1.1)) (τ' q.1.1 q'.1.1)
      (υ' q.1.1 q'.1.1)) : E p q * E p' q' = E₁ p₁ q₁ * E₁ p₁' q₁' := by
  have h2 (p : unitInterval → H →L[ℝ] H) (q : unitInterval → H' →L[ℝ] H') :
      conjugateTerm J C (besidePath J C p q 1) = besidePath J C p q 1 := by
    rw [besidePath_one]
    exact h.isComplexFor.conjugateTerm_linearTerm _
  obtain ⟨G, hG, hG₁⟩ := (hR.sum hR').exists_equiv
  have h3 := (h.isPathRatio hp hp').comp_symm hG h.isComplexFor (h2 _ _) (h2 _ _)
  have h4 := h₁.isPathRatio (p := p₁) (p' := p₁') (q := q₁) (q' := q₁')
    (by rw [hp₁, hq₁]; exact hp.of_isOtherGreen h.isComplexFor hR hR')
    (by rw [hp₁', hq₁']; exact hp'.of_isOtherGreen h.isComplexFor hR hR')
  have h5 (p : unitInterval → H →L[ℝ] H) (q : unitInterval → H' →L[ℝ] H') :
      besidePath J (otherTerm (termSum b b') J C) (fun z => p z - b) (fun z => q z - b') =
        fun z => besidePath J C p q z - termSum b b' :=
    funext fun z => besidePath_otherTerm h.isComplexFor.comp_self p q z
  rw [hp₁, hp₁', hq₁, hq₁', h5, h5, hG₁] at h4
  obtain ⟨m, n, X, hXi, hX, hXτ⟩ := h.isMultiple_carried h₁ hR hR' he hυ₀ hυ'
  refine h3.eq_of_apply_eq h4 (S := X) ?_ hXi ?_
  · rw [besidePath_zero, besidePath_zero, ← hG₁]
    rw [p.2, q.2, p'.2, q'.2]
    exact hX
  · rw [hXτ, ← hG]
    rfl

end Pairs

end FurtherProofs.InstantonKnot
