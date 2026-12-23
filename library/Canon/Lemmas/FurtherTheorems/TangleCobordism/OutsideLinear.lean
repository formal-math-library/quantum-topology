import Canon.Lemmas.FurtherTheorems.TangleCobordism.Degrees
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Matching

/-!
# Maps that are the identity on matched factors, for a tangle and for its closure

A matching of two closed diagrams with the same outside is a matching inside together with the
identity outside.  A map inside that is the identity of the matched factors there gives, tensored
with the identity outside, a map that is the identity of all matched factors, and conversely.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsLinkIdentityAt`: a map is the identity of a factor.
* `FurtherTheorems.TangleCobordism.MatchesInside`: a matching that is the identity outside.

## Main results

* `FurtherTheorems.TangleCobordism.MatchesInside.isOutsideLinear_inside`,
  `FurtherTheorems.TangleCobordism.MatchesInside.isOutsideLinear_of_extends`: the two directions.
* `FurtherTheorems.TangleCobordism.matchesInside_matchEnds`: a matching given by marks.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X X' : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ D₁' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking X'}

/-- The map `f`, of parity `p` and cohomological degree `h`, is an identity of the factors `r` and
`s` of two marked link diagrams, tensored with a map of the other factors. -/
def IsLinkIdentityAt (p : ZMod 2) (h : ℤ) (f : m.Chain n →ₗ[ℚ] m'.Chain n) (r : m.Position)
    (s : m'.Position) : Prop :=
  ∀ (e : m.kind r = m'.kind s) (x y : FactorGen n (m.kind r)) (v : m.Chain n),
    f (m.replaceGen n r x y v) =
      (paritySign (p * (genParity n (m.kind r) x + genParity n (m.kind r) y)) *
        (h * (genHeight n (m.kind r) y - genHeight n (m.kind r) x)).negOnePow : ℤ) •
        m'.replaceGen n s (e ▸ x) (e ▸ y) (f v)

/-- Basis elements of factors of one kind, carried along equalities of kinds. -/
theorem factorGen_cast {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') (x : FactorGen n k) :
    (e ▸ x : FactorGen n k') = cast (congrArg (FactorGen n) e) x := by
  subst e
  rfl

namespace ClosureDatum

variable {c : ClosureDatum D₀ D₁ m} {c' : ClosureDatum D₀ D₁' m'}

/-- The parity of a basis element of a factor of the union. -/
theorem genParity_genEquiv_symm (q : D₀.Position ⊕ D₁.Position) (x : FactorGen n (jointKind q)) :
    genParity n (m.kind (c.factor.symm q)) ((c.genEquiv n q).symm x) =
      genParity n (jointKind q) x :=
  congrArg Prod.fst (c.bidegree_genEquiv_symm q x)

/-- The cohomological degree of a basis element of a factor of the union. -/
theorem genHeight_genEquiv_symm (q : D₀.Position ⊕ D₁.Position) (x : FactorGen n (jointKind q)) :
    genHeight n (m.kind (c.factor.symm q)) ((c.genEquiv n q).symm x) =
      genHeight n (jointKind q) x := by
  have key : ∀ {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') (x : FactorGen n k'),
      genHeight n k ((Equiv.cast (congrArg (FactorGen n) e)).symm x) = genHeight n k' x := by
    rintro k _ rfl x
    rfl
  exact key (c.kind_symm q) x

/-- An exchange of basis elements inside, on a product. -/
theorem replaceGen_glue (r : D₁.Position) (x y : FactorGen n (D₁.kind r)) (γ : MirrorIndex n D₀)
    (q : MvPolynomial D₀.Mark ℚ) (v : D₁.Chain n) :
    m.replaceGen n (c.factor.symm (.inr r)) ((c.genEquiv n (.inr r)).symm x)
        ((c.genEquiv n (.inr r)).symm y) (c.glue γ q v) =
      c.glue γ q (D₁.replaceGen n r x y v) := by
  rw [replaceGen_glue_inr, replaceGen_eq_changeChain]

/-- Basis elements of matched factors inside. -/
theorem genEquiv_symm_cast_inr {r : D₁.Position} {s : D₁'.Position} (e : D₁.kind r = D₁'.kind s)
    (e' : m.kind (c.factor.symm (.inr r)) = m'.kind (c'.factor.symm (.inr s)))
    (x : FactorGen n (D₁.kind r)) :
    (e' ▸ (c.genEquiv n (.inr r)).symm x : FactorGen n (m'.kind (c'.factor.symm (.inr s)))) =
      (c'.genEquiv n (.inr s)).symm (e ▸ x : FactorGen n (D₁'.kind s)) := by
  rw [factorGen_cast, factorGen_cast]
  show cast _ (cast _ x) = cast _ (cast _ x)
  rw [cast_cast, cast_cast]

/-- Basis elements of a factor outside in the two unions. -/
theorem genEquiv_symm_cast_inl {r : D₀.Position}
    (e : m.kind (c.factor.symm (.inl r)) = m'.kind (c'.factor.symm (.inl r)))
    (x : FactorGen n (mirrorKind (D₀.kind r))) :
    (e ▸ (c.genEquiv n (.inl r)).symm x : FactorGen n (m'.kind (c'.factor.symm (.inl r)))) =
      (c'.genEquiv n (.inl r)).symm x := by
  rw [factorGen_cast]
  show cast _ (cast _ x) = cast _ x
  rw [cast_cast]

/-- The part of a map that is the identity of a factor inside is so too. -/
theorem isIdentityAt_inside {p : ZMod 2} {h : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    {r : D₁.Position} {s : D₁'.Position}
    (hf : IsLinkIdentityAt p h f (c.factor.symm (.inr r)) (c'.factor.symm (.inr s)))
    (γ : MirrorIndex n D₀) : IsIdentityAt n p h (c.inside c' γ f) r s := by
  intro e x y v
  have e' : m.kind (c.factor.symm (.inr r)) = m'.kind (c'.factor.symm (.inr s)) := by
    rw [c.kind₁, c'.kind₁, e]
  rw [inside_apply, ← replaceGen_glue, hf e', genEquiv_symm_cast_inr e, genEquiv_symm_cast_inr e,
    map_zsmul, part_replaceGen, genParity_genEquiv_symm, genParity_genEquiv_symm,
    genHeight_genEquiv_symm, genHeight_genEquiv_symm]
  rfl

/-- The extension of a map that is the identity of a factor inside is so too. -/
theorem Extends.isLinkIdentityAt_inr {p : ZMod 2} {h : ℤ} {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : c.Extends c' g f) {r : D₁.Position} {s : D₁'.Position}
    (hg : IsIdentityAt n p h g r s) :
    IsLinkIdentityAt p h f (c.factor.symm (.inr r)) (c'.factor.symm (.inr s)) := by
  intro e' x y v
  have e : D₁.kind r = D₁'.kind s := by rw [← c.kind₁, ← c'.kind₁, e']
  obtain ⟨x, rfl⟩ := (c.genEquiv n (.inr r)).symm.surjective x
  obtain ⟨y, rfl⟩ := (c.genEquiv n (.inr r)).symm.surjective y
  rw [genEquiv_symm_cast_inr e, genEquiv_symm_cast_inr e, genParity_genEquiv_symm,
    genParity_genEquiv_symm, genHeight_genEquiv_symm, genHeight_genEquiv_symm]
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero, smul_zero]
  | h₁ v w hv hw => simp only [map_add, hv, hw, smul_add]
  | h₂ γ q v =>
    rw [replaceGen_glue, hf, hf, replaceGen_glue, hg e, map_zsmul]

/-- The sign with which a map passes an exchange of basis elements. -/
theorem koszul_bidegree_add {p : ZMod 2} {h : ℤ} {k : Bool ⊕ (Unit ⊕ Unit)} (x y : FactorGen n k) :
    (paritySign (p * (genParity n k x + genParity n k y)) *
        (h * (genHeight n k y - genHeight n k x)).negOnePow : ℤ) =
      paritySign (koszul (bidegree n k x + bidegree n k y) (p, h)) := by
  rw [koszul, KhovanovRozansky.DiscMatching.paritySign_add, ← paritySign_intCast]
  refine congrArg₂ (fun u w => paritySign u * paritySign w) (mul_comm _ _) ?_
  have h₁ : ∀ x y z : ZMod 2, x * (y - z) = (z + y) * x := by decide
  rw [Int.cast_mul, Int.cast_sub, h₁]
  rfl

/-- The extension of a map is the identity of the factors outside. -/
theorem Extends.isLinkIdentityAt_inl {p : ZMod 2} {h : ℤ} {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : c.Extends c' g f)
    (hg : ∀ ρ v, g (gradingChain ρ v) = paritySign (koszul ρ (p, h)) • gradingChain ρ (g v))
    (r : D₀.Position) :
    IsLinkIdentityAt p h f (c.factor.symm (.inl r)) (c'.factor.symm (.inl r)) := by
  intro e x y v
  obtain ⟨x, rfl⟩ := (c.genEquiv n (.inl r)).symm.surjective x
  obtain ⟨y, rfl⟩ := (c.genEquiv n (.inl r)).symm.surjective y
  rw [genEquiv_symm_cast_inl, genEquiv_symm_cast_inl, koszul_bidegree_add,
    bidegree_genEquiv_symm, bidegree_genEquiv_symm]
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero, smul_zero]
  | h₁ v w hv hw => simp only [map_add, hv, hw, smul_add]
  | h₂ γ q v =>
    rw [replaceGen_glue_inl, hf, replaceGen_glue_inl]
    split_ifs
    · rw [map_zsmul, hf, hg, map_zsmul, smul_comm]
    · rw [map_zero, smul_zero]

/-- The part of a map that is linear over a mark inside is so too. -/
theorem inside_X_smul {f : m.Chain n →ₗ[ℚ] m'.Chain n} {x : D₁.Mark} {y : D₁'.Mark}
    (hf : ∀ v, f ((MvPolynomial.X (c.mark₁ x) : MvPolynomial m.MarkVar ℚ) • v) =
      (MvPolynomial.X (c'.mark₁ y) : MvPolynomial m'.MarkVar ℚ) • f v)
    (γ : MirrorIndex n D₀) (v : D₁.Chain n) :
    c.inside c' γ f ((MvPolynomial.X x : MvPolynomial D₁.Mark ℚ) • v) =
      (MvPolynomial.X y : MvPolynomial D₁'.Mark ℚ) • c.inside c' γ f v := by
  rw [inside_apply, ← rename_smul_glue', rename_X, hf, part_rename_smul, evalInside_X]
  rfl

/-- The extension of a map that is linear over a mark inside is so too. -/
theorem Extends.map_mark₁ {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : c.Extends c' g f) {x : D₁.Mark} {y : D₁'.Mark}
    (hg : ∀ v, g ((MvPolynomial.X x : MvPolynomial D₁.Mark ℚ) • v) =
      (MvPolynomial.X y : MvPolynomial D₁'.Mark ℚ) • g v) (v : m.Chain n) :
    f ((MvPolynomial.X (c.mark₁ x) : MvPolynomial m.MarkVar ℚ) • v) =
      (MvPolynomial.X (c'.mark₁ y) : MvPolynomial m'.MarkVar ℚ) • f v := by
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero, smul_zero]
  | h₁ v w hv hw => simp only [map_add, hv, hw, smul_add]
  | h₂ γ q v =>
    rw [← rename_X, ← rename_X, rename_smul_glue', hf, hf, rename_smul_glue', hg]

/-- The extension of a map is linear over the marks outside. -/
theorem Extends.map_mark₀ {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : c.Extends c' g f) (x : D₀.Mark) (v : m.Chain n) :
    f ((MvPolynomial.X (c.mark₀ x) : MvPolynomial m.MarkVar ℚ) • v) =
      (MvPolynomial.X (c'.mark₀ x) : MvPolynomial m'.MarkVar ℚ) • f v := by
  induction v using c.glue_induction with
  | h₀ => simp only [map_zero, smul_zero]
  | h₁ v w hv hw => simp only [map_add, hv, hw, smul_add]
  | h₂ γ q v => rw [← rename_X, ← rename_X, rename_smul_glue, hf, hf, rename_smul_glue]

end ClosureDatum

/-- A matching of two unions with the same outside: the outside is matched identically, the marks
inside by `R` and the factors inside by `S`. -/
structure MatchesInside (c : ClosureDatum D₀ D₁ m) (c' : ClosureDatum D₀ D₁' m')
    (R : D₁.Mark → D₁'.Mark → Prop) (S : D₁.Position → D₁'.Position → Prop)
    (P : m.Position ≃. m'.Position) (τ : m.MarkVar ≃. m'.MarkVar) : Prop where
  mark₀ : ∀ x, c'.mark₀ x ∈ τ (c.mark₀ x)
  mark₁ : ∀ x y, c'.mark₁ y ∈ τ (c.mark₁ x) ↔ R x y
  factor₀ : ∀ r, c'.factor.symm (.inl r) ∈ P (c.factor.symm (.inl r))
  factor₁ : ∀ r s, c'.factor.symm (.inr s) ∈ P (c.factor.symm (.inr r)) ↔ S r s

namespace MatchesInside

variable {c : ClosureDatum D₀ D₁ m} {c' : ClosureDatum D₀ D₁' m'}
  {R : D₁.Mark → D₁'.Mark → Prop} {S : D₁.Position → D₁'.Position → Prop}
  {P : m.Position ≃. m'.Position} {τ : m.MarkVar ≃. m'.MarkVar} (h : MatchesInside c c' R S P τ)

include h

/-- The matching, read backwards. -/
theorem symm : MatchesInside c' c (flip R) (flip S) P.symm τ.symm where
  mark₀ x := τ.mem_iff_mem.2 (h.mark₀ x)
  mark₁ x y := τ.mem_iff_mem.trans (h.mark₁ y x)
  factor₀ r := P.mem_iff_mem.2 (h.factor₀ r)
  factor₁ r s := P.mem_iff_mem.trans (h.factor₁ s r)

/-- A matched mark of the first union and its partner are one mark outside or related ones
inside. -/
theorem mark_cases {x : m.MarkVar} {x' : m'.MarkVar} (hx : x' ∈ τ x) :
    (∃ y, x = c.mark₀ y ∧ x' = c'.mark₀ y) ∨ ∃ y y', x = c.mark₁ y ∧ x' = c'.mark₁ y' ∧ R y y' := by
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := c.exists_mark x
  · exact .inl ⟨y, rfl, Option.mem_unique hx (h.mark₀ y)⟩
  · obtain ⟨y', rfl⟩ | ⟨y', rfl⟩ := c'.exists_mark x'
    · exact .inl ⟨y', τ.inj hx (h.mark₀ y'), rfl⟩
    · exact .inr ⟨y, y', rfl, rfl, (h.mark₁ y y').1 hx⟩

/-- A matched factor of the first union and its partner are one factor outside or matched ones
inside. -/
theorem factor_cases {r : m.Position} {r' : m'.Position} (hr : r' ∈ P r) :
    (∃ s, r = c.factor.symm (.inl s) ∧ r' = c'.factor.symm (.inl s)) ∨
      ∃ s s', r = c.factor.symm (.inr s) ∧ r' = c'.factor.symm (.inr s') ∧ S s s' := by
  obtain ⟨s | s, rfl⟩ := c.factor.symm.surjective r
  · exact .inl ⟨s, rfl, Option.mem_unique hr (h.factor₀ s)⟩
  · obtain ⟨s' | s', rfl⟩ := c'.factor.symm.surjective r'
    · exact .inl ⟨s', P.inj hr (h.factor₀ s'), rfl⟩
    · exact .inr ⟨s, s', rfl, rfl, (h.factor₁ s s').1 hr⟩

/-- A map that is the identity on matched factors keeps the outside. -/
theorem keepsOutside {p : ZMod 2} {i : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : DiscMatching.IsOutsideLinear ⟨m, m', P, τ⟩ n p i f) : c.KeepsOutside c' f where
  map_mark x v := hf.1 _ _ (h.mark₀ x) v
  map_replaceGen r x v := by
    have e : m.kind (c.factor.symm (.inl r)) = m'.kind (c'.factor.symm (.inl r)) := by
      rw [c.kind₀, c'.kind₀]
    refine (hf.2 _ _ (h.factor₀ r) e _ _ v).trans ?_
    have h₁ : paritySign 0 = 1 := rfl
    rw [ClosureDatum.genEquiv_symm_cast_inl e, CharTwo.add_self_eq_zero, sub_self, mul_zero,
      mul_zero, h₁, Int.negOnePow_zero, Units.val_one, mul_one, one_smul]

/-- The part inside of an outside linear map is a map of that kind. -/
theorem isOutsideLinear_inside {p : ZMod 2} {i : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : DiscMatching.IsOutsideLinear ⟨m, m', P, τ⟩ n p i f) (γ : MirrorIndex n D₀) :
    IsLinearOver R n (c.inside c' γ f) ∧
      ∀ r s, S r s → IsIdentityAt n p i (c.inside c' γ f) r s :=
  ⟨fun _ _ hxy => ClosureDatum.inside_X_smul (hf.1 _ _ ((h.mark₁ _ _).2 hxy)) γ,
    fun _ _ hrs => ClosureDatum.isIdentityAt_inside (hf.2 _ _ ((h.factor₁ _ _).2 hrs)) γ⟩

/-- The extension of a map that is the identity on matched factors is outside linear. -/
theorem isOutsideLinear_of_extends {p : ZMod 2} {i : ℤ} {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : c.Extends c' g f) (h₁ : IsLinearOver R n g)
    (h₂ : ∀ r s, S r s → IsIdentityAt n p i g r s)
    (hg : ∀ ρ v, g (gradingChain ρ v) = paritySign (koszul ρ (p, i)) • gradingChain ρ (g v)) :
    DiscMatching.IsOutsideLinear ⟨m, m', P, τ⟩ n p i f := by
  constructor
  · intro x x' hx v
    obtain ⟨y, rfl, rfl⟩ | ⟨y, y', rfl, rfl, hR⟩ := h.mark_cases hx
    · exact hf.map_mark₀ y v
    · exact hf.map_mark₁ (h₁ _ _ hR) v
  · intro r r' hr
    obtain ⟨s, rfl, rfl⟩ | ⟨s, s', rfl, rfl, hS⟩ := h.factor_cases hr
    · exact hf.isLinkIdentityAt_inl hg s
    · exact hf.isLinkIdentityAt_inr (h₂ _ _ hS)

/-- End points are matched with themselves. -/
theorem boundaryMark (p : Fin a ⊕ Fin b) : R (D₁.marking.boundaryMark D₁.orientation p)
    (D₁'.marking.boundaryMark D₁'.orientation p) := by
  rw [← h.mark₁, ← c.mark_boundaryMark, ← c'.mark_boundaryMark]
  exact h.mark₀ _

/-- The matching of the first union with itself with the same outside. -/
theorem source : MatchesInside c c (fun x x' => x = x' ∧ ∃ y, R x y)
    (fun r r' => r = r' ∧ ∃ s, S r s) (P.trans P.symm) (τ.trans τ.symm) where
  mark₀ x := (PEquiv.mem_trans _ _ _ _).2 ⟨_, h.mark₀ x, τ.mem_iff_mem.2 (h.mark₀ x)⟩
  mark₁ x x' := by
    rw [PEquiv.mem_trans]
    constructor
    · rintro ⟨z, hz, hz'⟩
      have e := c.mark₁_injective (τ.inj hz (τ.mem_iff_mem.1 hz'))
      subst e
      refine ⟨rfl, ?_⟩
      obtain ⟨y, hy, rfl⟩ | ⟨y, y', hy, rfl, hR⟩ := h.mark_cases hz
      · obtain ⟨p, rfl, rfl⟩ := (c.mark_eq_iff _ _).1 hy.symm
        refine ⟨D₁'.marking.boundaryMark D₁'.orientation p, (h.mark₁ _ _).1 ?_⟩
        rwa [← c'.mark_boundaryMark]
      · exact ⟨y', c.mark₁_injective hy ▸ hR⟩
    · rintro ⟨rfl, y, hy⟩
      exact ⟨_, (h.mark₁ _ _).2 hy, τ.mem_iff_mem.2 ((h.mark₁ _ _).2 hy)⟩
  factor₀ r := (PEquiv.mem_trans _ _ _ _).2 ⟨_, h.factor₀ r, P.mem_iff_mem.2 (h.factor₀ r)⟩
  factor₁ r r' := by
    rw [PEquiv.mem_trans]
    constructor
    · rintro ⟨z, hz, hz'⟩
      have e := Sum.inr.inj (c.factor.symm.injective (P.inj hz (P.mem_iff_mem.1 hz')))
      subst e
      refine ⟨rfl, ?_⟩
      obtain ⟨s, hs, -⟩ | ⟨s, s', hs, -, hS⟩ := h.factor_cases hz
      · exact absurd (c.factor.symm.injective hs) (by simp)
      · exact ⟨s', Sum.inr.inj (c.factor.symm.injective hs) ▸ hS⟩
    · rintro ⟨rfl, s, hs⟩
      exact ⟨_, (h.factor₁ _ _).2 hs, P.mem_iff_mem.2 ((h.factor₁ _ _).2 hs)⟩

end MatchesInside

/-- A matching of marks that is the identity outside matches the factors outside identically and
those inside whose marks are matched. -/
theorem matchesInside_matchEnds {c : ClosureDatum D₀ D₁ m} {c' : ClosureDatum D₀ D₁' m'}
    {R : D₁.Mark → D₁'.Mark → Prop} {τ : m.MarkVar ≃. m'.MarkVar}
    (h₀ : ∀ x, c'.mark₀ x ∈ τ (c.mark₀ x)) (h₁ : ∀ x y, c'.mark₁ y ∈ τ (c.mark₁ x) ↔ R x y)
    (hD₀ : ∀ r : D₀.Position, D₀.ends r ≠ []) :
    MatchesInside c c' R (AreOutside R) (matchEnds τ) τ where
  mark₀ := h₀
  mark₁ := h₁
  factor₀ r := by
    rw [mem_matchEnds, c.ends₀, c'.ends₀]
    refine ⟨?_, by simpa using hD₀ r⟩
    rw [List.forall₂_reverse_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun x _ => h₀ x
  factor₁ r s := by
    rw [mem_matchEnds, c.ends₁, c'.ends₁, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    simp only [h₁, ne_eq, List.map_eq_nil_iff]
    exact and_comm

end FurtherTheorems.TangleCobordism
