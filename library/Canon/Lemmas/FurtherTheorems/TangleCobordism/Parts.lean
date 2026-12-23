import Canon.Lemmas.FurtherTheorems.TangleCobordism.CodeMatrices
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Extension

/-!
# The parts of a chain of a closed diagram

A chain of a union of two marked tangle diagrams, the outside a mirror image, has a part inside for
every basis element outside: its coefficients there, with the marks outside that are not end points
set to zero.

## Main definitions

* `FurtherTheorems.TangleCobordism.ClosureDatum.part`: the part of a chain.

## Main results

* `FurtherTheorems.TangleCobordism.ClosureDatum.part_glue`: the parts of a product.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism.ClosureDatum

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ : MarkedCode ε} {m : LinkMarking X} (c : ClosureDatum D₀ D₁ m)

open Classical in
/-- Setting the marks outside that are not end points to zero. -/
def evalInside : MvPolynomial m.MarkVar ℚ →ₐ[ℚ] MvPolynomial D₁.Mark ℚ :=
  aeval fun x => if h : ∃ y, c.mark₁ y = x then MvPolynomial.X h.choose else 0

/-- A mark inside keeps its variable. -/
theorem evalInside_X (y : D₁.Mark) :
    c.evalInside (MvPolynomial.X (c.mark₁ y)) = MvPolynomial.X y := by
  have h : ∃ z, c.mark₁ z = c.mark₁ y := ⟨y, rfl⟩
  rw [evalInside, aeval_X, dif_pos h, c.mark₁_injective h.choose_spec]

/-- A polynomial in the marks inside is kept. -/
theorem evalInside_rename (p : MvPolynomial D₁.Mark ℚ) :
    c.evalInside (rename c.mark₁ p) = p := by
  refine AlgHom.congr_fun (φ₁ := c.evalInside.comp (rename c.mark₁)) (φ₂ := AlgHom.id ℚ _)
    (algHom_ext fun y => ?_) p
  rw [AlgHom.comp_apply, rename_X, evalInside_X, AlgHom.id_apply]

/-- An end point is a mark of the outside and of the inside. -/
theorem mark_boundaryMark (p : Fin a ⊕ Fin b) :
    c.mark₀ (D₀.marking.boundaryMark D₀.orientation p) =
      c.mark₁ (D₁.marking.boundaryMark D₁.orientation p) :=
  (c.mark_eq_iff _ _).2 ⟨p, rfl, rfl⟩

/-- An end point keeps its variable. -/
theorem evalInside_boundaryMark (p : Fin a ⊕ Fin b) :
    c.evalInside (MvPolynomial.X (c.mark₀ (D₀.marking.boundaryMark D₀.orientation p))) =
      MvPolynomial.X (D₁.marking.boundaryMark D₁.orientation p) := by
  rw [mark_boundaryMark, evalInside_X]

/-- A mark outside that is no end point is set to zero. -/
theorem evalInside_eq_zero {x : D₀.Mark}
    (h : ∀ p, x ≠ D₀.marking.boundaryMark D₀.orientation p) :
    c.evalInside (MvPolynomial.X (c.mark₀ x)) = 0 := by
  rw [evalInside, aeval_X, dif_neg]
  rintro ⟨y, hy⟩
  obtain ⟨p, hp, -⟩ := (c.mark_eq_iff _ _).1 hy.symm
  exact h p hp

/-- The part inside of a chain for the basis element `γ` outside. -/
def part (γ : MirrorIndex n D₀) : m.Chain n →ₗ[ℚ] D₁.Chain n :=
  (Finsupp.linearEquivFunOnFinite ℚ _ _).symm.toLinearMap ∘ₗ
    LinearMap.pi fun γ₁ => c.evalInside.toLinearMap ∘ₗ
      LinearMap.proj (joinIndex γ γ₁) ∘ₗ (c.chainEquiv n).toLinearMap.restrictScalars ℚ

/-- The coefficients of the part of a chain. -/
theorem part_apply (γ : MirrorIndex n D₀) (v : m.Chain n) (γ₁ : D₁.Index n) :
    c.part γ v γ₁ = c.evalInside (c.chainEquiv n v (joinIndex γ γ₁)) := rfl

open Classical in
/-- The part of a product. -/
theorem part_glue (γ γ' : MirrorIndex n D₀) (q : MvPolynomial D₀.Mark ℚ) (v : D₁.Chain n) :
    c.part γ (c.glue γ' q v) =
      if γ = γ' then c.evalInside (rename c.mark₀ q) • v else 0 := by
  refine Finsupp.ext fun γ₁ => ?_
  rw [part_apply, chainEquiv_glue]
  by_cases h : γ = γ'
  · rw [if_pos h, if_pos h, map_mul, evalInside_rename, Finsupp.smul_apply, smul_eq_mul]
  · rw [if_neg h, if_neg h, map_zero, Finsupp.zero_apply]

/-- A chain inside is the part of its product with a basis element outside. -/
theorem part_glue_one (γ : MirrorIndex n D₀) (v : D₁.Chain n) :
    c.part γ (c.glue γ 1 v) = v := by
  rw [part_glue, if_pos rfl, map_one, map_one, one_smul]

/-- The part of a chain does not change the marks inside. -/
theorem part_rename_smul (γ : MirrorIndex n D₀) (p : MvPolynomial m.MarkVar ℚ) (v : m.Chain n) :
    c.part γ (p • v) = c.evalInside p • c.part γ v := by
  refine Finsupp.ext fun γ₁ => ?_
  rw [part_apply, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, Finsupp.smul_apply, smul_eq_mul,
    part_apply]

open Classical in
/-- The component of a chain at the basis element `γ` outside. -/
def component (γ : MirrorIndex n D₀) : m.Chain n →ₗ[ℚ] m.Chain n :=
  ((c.chainEquiv n).symm.toLinearMap.restrictScalars ℚ) ∘ₗ
    LinearMap.pi fun δ => if (fun r => δ (.inl r)) = γ then
      LinearMap.proj δ ∘ₗ (c.chainEquiv n).toLinearMap.restrictScalars ℚ else 0

open Classical in
/-- The coefficients of the component of a chain. -/
theorem chainEquiv_component (γ γ₀ : MirrorIndex n D₀) (v : m.Chain n) (γ₁ : D₁.Index n) :
    c.chainEquiv n (c.component γ v) (joinIndex γ₀ γ₁) =
      if γ₀ = γ then c.chainEquiv n v (joinIndex γ₀ γ₁) else 0 := by
  refine (congrFun ((c.chainEquiv n).apply_symm_apply _) _).trans ?_
  rw [LinearMap.pi_apply]
  by_cases h : γ₀ = γ
  · rw [if_pos h]
    exact congrArg (fun f : m.Chain n →ₗ[ℚ] MvPolynomial m.MarkVar ℚ => f v) (if_pos h)
  · rw [if_neg h]
    exact congrArg (fun f : m.Chain n →ₗ[ℚ] MvPolynomial m.MarkVar ℚ => f v) (if_neg h)

open Classical in
/-- The component of a product. -/
theorem component_glue (γ γ' : MirrorIndex n D₀) (q : MvPolynomial D₀.Mark ℚ) (v : D₁.Chain n) :
    c.component γ (c.glue γ' q v) = if γ = γ' then c.glue γ' q v else 0 := by
  refine c.chain_ext fun γ₀ γ₁ => ?_
  rw [chainEquiv_component]
  by_cases h : γ = γ'
  · subst h
    rw [if_pos rfl]
    split_ifs with h₀
    · rfl
    · rw [chainEquiv_glue, if_neg h₀]
  · rw [if_neg h, map_zero, Pi.zero_apply, chainEquiv_glue]
    split_ifs with h₀ h₁
    · exact absurd (h₀.symm.trans h₁) h
    · rfl
    · rfl

/-- The differential of a factor has no diagonal entries. -/
theorem factorMatrix_self {A : Type} [CommRing A] (k : Bool ⊕ (Unit ⊕ Unit)) (y : Fin 4 → A)
    (x : FactorGen n k) : factorMatrix n k y x x = 0 := by
  by_contra h
  have e := factorMatrix_ne_zero n k y x x h
  rw [add_self_bidegree] at e
  exact absurd (congrArg Prod.fst e) (by decide)

/-- The map between the terms of a factor has no diagonal entries. -/
theorem edgeMatrix_self {A : Type} [CommRing A] (k : Bool ⊕ (Unit ⊕ Unit)) (y : Fin 4 → A)
    (x : FactorGen n k) : edgeMatrix n k y x x = 0 := by
  by_contra h
  have e := edgeMatrix_ne_zero n k y x x h
  rw [add_self_bidegree] at e
  exact absurd (congrArg Prod.snd e) (by decide)

/-- The part of a product whose choice outside is changed. -/
theorem part_glue_update {γ : MirrorIndex n D₀} {r : D₀.Position}
    {h : FactorGen n (mirrorKind (D₀.kind r))} {q : MvPolynomial D₀.Mark ℚ}
    (hq : γ r = h → q = 0) (v : D₁.Chain n) :
    c.part γ (c.glue (Function.update γ r h) q v) = 0 := by
  classical
  rw [part_glue]
  split_ifs with e
  · rw [hq (by rw [e, Function.update_self]), map_zero, map_zero, zero_smul]
  · rfl

/-- The differential of the factorizations on the part of a chain. -/
theorem part_factorDifferential_component (γ : MirrorIndex n D₀) (v : m.Chain n) :
    c.part γ (m.factorDifferential n (c.component γ v)) = D₁.factorDifferential n (c.part γ v) := by
  classical
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero]
  | h₁ v w hv hw => simp only [map_add, hv, hw]
  | h₂ γ' q v =>
    rw [component_glue, part_glue]
    by_cases h : γ = γ'
    · subst h
      rw [if_pos rfl, if_pos rfl, factorDifferential_glue, map_add, part_glue, if_pos rfl,
        factorDifferential_eq_changeChain, map_smul, map_sum, Finset.sum_eq_zero, add_zero]
      intro r _
      rw [map_sum]
      refine Finset.sum_eq_zero fun h _ => ?_
      rw [map_zsmul, part_glue_update, smul_zero]
      rintro rfl
      rw [factorMatrix_self, zero_mul]
    · rw [if_neg h, if_neg h]
      simp only [map_zero]

/-- The differential of the complex on the part of a chain. -/
theorem part_edgeDifferential_component (γ : MirrorIndex n D₀) (v : m.Chain n) :
    c.part γ (m.edgeDifferential n (c.component γ v)) = D₁.edgeDifferential n (c.part γ v) := by
  classical
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero]
  | h₁ v w hv hw => simp only [map_add, hv, hw]
  | h₂ γ' q v =>
    rw [component_glue, part_glue]
    by_cases h : γ = γ'
    · subst h
      rw [if_pos rfl, if_pos rfl, edgeDifferential_glue, map_add, part_glue, if_pos rfl,
        edgeDifferential_eq_changeChain, map_smul, map_sum, Finset.sum_eq_zero, add_zero]
      intro r _
      rw [map_sum]
      refine Finset.sum_eq_zero fun h _ => ?_
      rw [map_zsmul, part_glue_update, smul_zero]
      rintro rfl
      rw [edgeMatrix_self, zero_mul]
    · rw [if_neg h, if_neg h]
      simp only [map_zero]

/-- An exchange of basis elements inside on the part of a chain. -/
theorem part_replaceGen (γ : MirrorIndex n D₀) (r : D₁.Position) (x y : FactorGen n (D₁.kind r))
    (v : m.Chain n) :
    c.part γ (m.replaceGen n (c.factor.symm (.inr r)) ((c.genEquiv n (.inr r)).symm x)
      ((c.genEquiv n (.inr r)).symm y) v) = D₁.replaceGen n r x y (c.part γ v) := by
  classical
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero]
  | h₁ v w hv hw => simp only [map_add, hv, hw]
  | h₂ γ' q v =>
    rw [replaceGen_glue_inr, part_glue, part_glue, replaceGen_eq_changeChain]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]

/-- The signs of an even map are trivial inside. -/
theorem gradingChain_zero (v : D₁.Chain n) : gradingChain 0 v = v := by
  refine Finsupp.ext fun γ => ?_
  rw [gradingChain_apply, gradingSign, koszul]
  simp [paritySign]

/-- The signs of an even map are trivial outside. -/
theorem mirrorSign_zero (r : D₀.Position) (γ : MirrorIndex n D₀) : mirrorSign 0 r γ = 1 := by
  rw [mirrorSign, passingSign, koszul]
  simp [paritySign]

open Classical in
/-- The projection to a basis element of a factor outside. -/
theorem replaceGen_self_glue (r : D₀.Position) (x : FactorGen n (mirrorKind (D₀.kind r)))
    (γ : MirrorIndex n D₀) (q : MvPolynomial D₀.Mark ℚ) (v : D₁.Chain n) :
    m.replaceGen n (c.factor.symm (.inl r)) ((c.genEquiv n (.inl r)).symm x)
        ((c.genEquiv n (.inl r)).symm x) (c.glue γ q v) = if γ r = x then c.glue γ q v else 0 := by
  rw [replaceGen_glue_inl, add_self_bidegree, mirrorSign_zero, gradingChain_zero, one_smul]
  by_cases h : γ r = x
  · subst h
    rw [if_pos rfl, if_pos rfl, Function.update_eq_self]
  · rw [if_neg h, if_neg h]

/-- A chain that all projections to the choices of `γ` fix has no other component. -/
theorem component_eq_self {γ : MirrorIndex n D₀} {v : m.Chain n}
    (h : ∀ r, m.replaceGen n (c.factor.symm (.inl r)) ((c.genEquiv n (.inl r)).symm (γ r))
      ((c.genEquiv n (.inl r)).symm (γ r)) v = v) : c.component γ v = v := by
  classical
  have key : ∀ (r : D₀.Position) (x : FactorGen n (mirrorKind (D₀.kind r))) (v : m.Chain n)
      (γ₀ : MirrorIndex n D₀) (γ₁ : D₁.Index n), γ₀ r ≠ x →
      c.chainEquiv n (m.replaceGen n (c.factor.symm (.inl r)) ((c.genEquiv n (.inl r)).symm x)
        ((c.genEquiv n (.inl r)).symm x) v) (joinIndex γ₀ γ₁) = 0 := by
    intro r x v γ₀ γ₁ hx
    induction v using c.glue_induction with
    | h₀ => simp only [map_zero, Pi.zero_apply]
    | h₁ v w hv hw => simp only [map_add, Pi.add_apply, hv, hw, add_zero]
    | h₂ γ' q v =>
      rw [replaceGen_self_glue]
      split_ifs with h'
      · rw [chainEquiv_glue, if_neg fun e : γ₀ = γ' => hx (by rw [e, h'])]
      · rw [map_zero, Pi.zero_apply]
  refine c.chain_ext fun γ₀ γ₁ => ?_
  rw [chainEquiv_component]
  by_cases hγ : γ₀ = γ
  · rw [if_pos hγ]
  · obtain ⟨r, hr⟩ := Function.ne_iff.1 hγ
    rw [if_neg hγ, ← h r, key r _ v γ₀ γ₁ hr]

end FurtherTheorems.TangleCobordism.ClosureDatum
