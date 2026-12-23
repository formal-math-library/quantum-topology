import Canon.Lemmas.FurtherTheorems.TangleCobordism.Parts

/-!
# Maps of closed diagrams that are the identity outside

A map of the chains of two unions with the same outside that commutes with the marks outside and
with the projections to the basis elements there has a part inside.

## Main definitions

* `FurtherTheorems.TangleCobordism.ClosureDatum.KeepsOutside`: the condition on a map.
* `FurtherTheorems.TangleCobordism.ClosureDatum.inside`: the part of a map.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism.ClosureDatum

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X X' : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ D₁' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking X'}
  (c : ClosureDatum D₀ D₁ m) (c' : ClosureDatum D₀ D₁' m')

/-- The map commutes with the marks outside and with the projections to basis elements there. -/
structure KeepsOutside (f : m.Chain n →ₗ[ℚ] m'.Chain n) : Prop where
  map_mark : ∀ x v, f ((MvPolynomial.X (c.mark₀ x) : MvPolynomial m.MarkVar ℚ) • v) =
    (MvPolynomial.X (c'.mark₀ x) : MvPolynomial m'.MarkVar ℚ) • f v
  map_replaceGen : ∀ (r : D₀.Position) (x : FactorGen n (mirrorKind (D₀.kind r))) v,
    f (m.replaceGen n (c.factor.symm (.inl r)) ((c.genEquiv n (.inl r)).symm x)
        ((c.genEquiv n (.inl r)).symm x) v) =
      m'.replaceGen n (c'.factor.symm (.inl r)) ((c'.genEquiv n (.inl r)).symm x)
        ((c'.genEquiv n (.inl r)).symm x) (f v)

/-- The part of a map inside, at the basis element `γ` outside. -/
def inside (γ : MirrorIndex n D₀) (f : m.Chain n →ₗ[ℚ] m'.Chain n) :
    D₁.Chain n →ₗ[ℚ] D₁'.Chain n :=
  c'.part γ ∘ₗ f ∘ₗ c.glue γ 1

/-- The part of a map, on a chain. -/
theorem inside_apply (γ : MirrorIndex n D₀) (f : m.Chain n →ₗ[ℚ] m'.Chain n) (v : D₁.Chain n) :
    c.inside c' γ f v = c'.part γ (f (c.glue γ 1 v)) := rfl

variable {c c'}

namespace KeepsOutside

variable {f : m.Chain n →ₗ[ℚ] m'.Chain n} (h : c.KeepsOutside c' f)

include h

/-- The map is linear over the polynomials in the marks outside. -/
theorem map_rename (q : MvPolynomial D₀.Mark ℚ) (v : m.Chain n) :
    f (rename c.mark₀ q • v) = rename c'.mark₀ q • f v := by
  induction q using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [rename_C, rename_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
      algebraMap_smul, algebraMap_smul, map_smul]
  | add p q hp hq => rw [map_add, map_add, add_smul, add_smul, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, mul_smul, mul_smul, hp, rename_X, rename_X, h.map_mark]

/-- The image of a product has only the component of its basis element outside. -/
theorem component_map_glue (γ : MirrorIndex n D₀) (q : MvPolynomial D₀.Mark ℚ) (v : D₁.Chain n) :
    c'.component γ (f (c.glue γ q v)) = f (c.glue γ q v) := by
  classical
  refine c'.component_eq_self fun r => ?_
  rw [← h.map_replaceGen, replaceGen_self_glue, if_pos rfl]

/-- The part of the map is linear over the end points. -/
theorem inside_smul (γ : MirrorIndex n D₀) (q : MvPolynomial D₀.Mark ℚ) (v : D₁.Chain n) :
    c.inside c' γ f (c.evalInside (rename c.mark₀ q) • v) =
      c'.evalInside (rename c'.mark₀ q) • c.inside c' γ f v := by
  induction q using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [rename_C, rename_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, AlgHom.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_smul, add_smul, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, mul_smul, mul_smul, hp, rename_X, rename_X]
    congr 1
    by_cases hi : ∃ p, i = D₀.marking.boundaryMark D₀.orientation p
    · obtain ⟨p, rfl⟩ := hi
      rw [evalInside_boundaryMark, evalInside_boundaryMark, inside_apply, ← rename_smul_glue',
        rename_X, ← mark_boundaryMark, h.map_mark, part_rename_smul, evalInside_boundaryMark]
      rfl
    · push Not at hi
      rw [evalInside_eq_zero _ hi, evalInside_eq_zero _ hi, zero_smul, zero_smul, map_zero]

/-- The part of the image of a chain is the image of its part. -/
theorem part_map (γ : MirrorIndex n D₀) (v : m.Chain n) :
    c'.part γ (f v) = c.inside c' γ f (c.part γ v) := by
  classical
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero]
  | h₁ v w hv hw => simp only [map_add, hv, hw]
  | h₂ γ' q v =>
    rw [part_glue]
    by_cases hγ : γ = γ'
    · subst hγ
      rw [if_pos rfl, h.inside_smul, inside_apply, ← part_rename_smul, ← h.map_rename,
        rename_smul_glue, mul_one]
    · rw [if_neg hγ, map_zero, ← h.component_map_glue]
      refine Finsupp.ext fun γ₁ => ?_
      rw [part_apply, chainEquiv_component, if_neg hγ, map_zero, Finsupp.zero_apply]

/-- The part of a composite is the composite of the parts. -/
theorem inside_comp {X'' : Σ P : Diagram.PD, P.Orientation} {D : MarkedCode ε}
    {m'' : LinkMarking X''} {c'' : ClosureDatum D₀ D m''} (γ : MirrorIndex n D₀)
    (g : m''.Chain n →ₗ[ℚ] m.Chain n) :
    c''.inside c' γ (f ∘ₗ g) = c.inside c' γ f ∘ₗ c''.inside c γ g :=
  LinearMap.ext fun v => h.part_map γ (g (c''.glue γ 1 v))

/-- The differential of factorizations after the part of the map. -/
theorem factorDifferential_inside (γ : MirrorIndex n D₀) (v : D₁.Chain n) :
    D₁'.factorDifferential n (c.inside c' γ f v) =
      c'.part γ (m'.factorDifferential n (f (c.glue γ 1 v))) := by
  rw [inside_apply, ← part_factorDifferential_component, h.component_map_glue]

/-- The differential of the complex after the part of the map. -/
theorem edgeDifferential_inside (γ : MirrorIndex n D₀) (v : D₁.Chain n) :
    D₁'.edgeDifferential n (c.inside c' γ f v) =
      c'.part γ (m'.edgeDifferential n (f (c.glue γ 1 v))) := by
  rw [inside_apply, ← part_edgeDifferential_component, h.component_map_glue]

/-- The differential of factorizations before the part of the map. -/
theorem inside_factorDifferential (γ : MirrorIndex n D₀) (v : D₁.Chain n) :
    c.inside c' γ f (D₁.factorDifferential n v) =
      c'.part γ (f (m.factorDifferential n (c.glue γ 1 v))) := by
  classical
  rw [h.part_map, ← c.part_glue_one γ v, ← part_factorDifferential_component, component_glue,
    if_pos rfl, part_glue_one]

/-- The differential of the complex before the part of the map. -/
theorem inside_edgeDifferential (γ : MirrorIndex n D₀) (v : D₁.Chain n) :
    c.inside c' γ f (D₁.edgeDifferential n v) =
      c'.part γ (f (m.edgeDifferential n (c.glue γ 1 v))) := by
  classical
  rw [h.part_map, ← c.part_glue_one γ v, ← part_edgeDifferential_component, component_glue,
    if_pos rfl, part_glue_one]

end KeepsOutside

section Extends

variable {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
  (h : c.Extends c' g f) {π : ZMod 2 × ZMod 2}
  (hπ : ∀ ρ v, g (gradingChain ρ v) = paritySign (koszul ρ π) • gradingChain ρ (g v))

include h hπ

/-- The extension of a map passes the changes outside, with the sign of its grading. -/
theorem Extends.map_sum_glue (ρ : ZMod 2 × ZMod 2) (γ : MirrorIndex n D₀)
    (Q : ∀ r : D₀.Position, FactorGen n (mirrorKind (D₀.kind r)) → MvPolynomial D₀.Mark ℚ)
    (v : D₁.Chain n) :
    paritySign (koszul ρ π) • f (∑ r, ∑ x, mirrorSign ρ r γ •
        c.glue (Function.update γ r x) (Q r x) (gradingChain ρ v)) =
      ∑ r, ∑ x, mirrorSign ρ r γ •
        c'.glue (Function.update γ r x) (Q r x) (gradingChain ρ (g v)) := by
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_zsmul, h, hπ, map_zsmul, smul_comm, smul_smul (paritySign _), paritySign_mul_self,
    one_smul]

/-- The extension of a map on the differential of the factorizations. -/
theorem Extends.factorDifferential_sub (γ : MirrorIndex n D₀) (q : MvPolynomial D₀.Mark ℚ)
    (v : D₁.Chain n) :
    m'.factorDifferential n (f (c.glue γ q v)) -
        paritySign π.1 • f (m.factorDifferential n (c.glue γ q v)) =
      c'.glue γ q (D₁'.factorDifferential n (g v) -
        paritySign π.1 • g (D₁.factorDifferential n v)) := by
  have e := h.map_sum_glue hπ (1, 0) γ (fun r x =>
    factorMatrix n (mirrorKind (D₀.kind r)) (endValues (D₀.ends r) ∘ Fin.rev) x (γ r) * q) v
  rw [show koszul (1, 0) π = π.1 by simp [koszul]] at e
  rw [h, factorDifferential_glue, factorDifferential_glue, map_add, h,
    factorDifferential_eq_changeChain, factorDifferential_eq_changeChain, smul_add, map_sub,
    map_zsmul, e, add_sub_add_right_eq_sub]

/-- The extension of a map on the differential of the complex. -/
theorem Extends.edgeDifferential_sub (γ : MirrorIndex n D₀) (q : MvPolynomial D₀.Mark ℚ)
    (v : D₁.Chain n) :
    m'.edgeDifferential n (f (c.glue γ q v)) -
        paritySign π.2 • f (m.edgeDifferential n (c.glue γ q v)) =
      c'.glue γ q (D₁'.edgeDifferential n (g v) -
        paritySign π.2 • g (D₁.edgeDifferential n v)) := by
  have e := h.map_sum_glue hπ (0, 1) γ (fun r x =>
    edgeMatrix n (mirrorKind (D₀.kind r)) (endValues (D₀.ends r) ∘ Fin.rev) x (γ r) * q) v
  rw [show koszul (0, 1) π = π.2 by simp [koszul]] at e
  rw [h, edgeDifferential_glue, edgeDifferential_glue, map_add, h,
    edgeDifferential_eq_changeChain, edgeDifferential_eq_changeChain, smul_add, map_sub,
    map_zsmul, e, add_sub_add_right_eq_sub]

end Extends

end FurtherTheorems.TangleCobordism.ClosureDatum
