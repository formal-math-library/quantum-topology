import Canon.Lemmas.FurtherTheorems.TangleCobordism.AssignedMap
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OutsideEdges

/-!
# The maps of births and deaths of a tangle and of its closure

The basis elements `1` of a closed diagram are those of the inside times those of the outside, up to
one sign.  So the unit and the trace inside give those of the closed diagrams, and conversely.

## Main results

* `FurtherTheorems.TangleCobordism.exists_sign_of_isBase`: the basis elements `1`.
* `FurtherTheorems.TangleCobordism.MatchesInside.isUnitMap_inside`,
  `FurtherTheorems.TangleCobordism.MatchesInside.isUnitMap_of_extends`: births.
* `FurtherTheorems.TangleCobordism.MatchesInside.isTraceMap_inside`,
  `FurtherTheorems.TangleCobordism.MatchesInside.isTraceMap_of_extends`: deaths.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X X' : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ D₁' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking X'}

/-- The basis element `1` of a factor: that of the oriented resolution at a crossing, `1` on an
arc. -/
def IsBaseGen (n : ℕ) : ∀ k : Bool ⊕ (Unit ⊕ Unit), FactorGen n k → Prop
  | .inl _, g => (show Bool × (Fin 2 ⊕ Fin 2) from g) = (false, Sum.inl 0)
  | .inr (.inl _), g => (show Fin 2 from g) = 0
  | .inr (.inr _), _ => True

/-- The basis elements `1` of a marked tangle diagram, factor by factor. -/
theorem isBase_iff {γ : D₁.Index n} : D₁.IsBase n γ ↔ ∀ r, IsBaseGen n (D₁.kind r) (γ r) :=
  ⟨fun h => fun
    | .inl c => h.1 c
    | .inr (.inl j) => h.2 j
    | .inr (.inr _) => trivial, fun h => ⟨fun c => h (.inl c), fun j => h (.inr (.inl j))⟩⟩

/-- The basis elements `1` of a marked link diagram, factor by factor. -/
theorem isBase_link_iff {γ : m.Index n} : m.IsBase n γ ↔ ∀ r, IsBaseGen n (m.kind r) (γ r) :=
  ⟨fun h => fun
    | .inl c => h.1 c
    | .inr (.inl j) => h.2 j
    | .inr (.inr _) => trivial, fun h => ⟨fun c => h (.inl c), fun j => h (.inr (.inl j))⟩⟩

/-- Without circles there is one choice of basis elements `1`. -/
theorem existsUnique_isBaseGen {P : Type} {κ : P → Bool ⊕ (Unit ⊕ Unit)}
    (h : ∀ r, κ r ≠ .inr (.inr ())) :
    ∃! γ : ∀ r, FactorGen n (κ r), ∀ r, IsBaseGen n (κ r) (γ r) := by
  have key : ∀ k : Bool ⊕ (Unit ⊕ Unit), k ≠ .inr (.inr ()) → ∃! g, IsBaseGen n k g
    | .inl _, _ => ⟨(false, Sum.inl 0), rfl, fun _ h => h⟩
    | .inr (.inl _), _ => ⟨(0 : Fin 2), rfl, fun _ h => h⟩
    | .inr (.inr _), h => absurd rfl h
  choose γ h₁ h₂ using fun r => key (κ r) (h r)
  exact ⟨γ, h₁, fun γ' h' => funext fun r => h₂ r _ (h' r)⟩

namespace ClosureDatum

variable {c : ClosureDatum D₀ D₁ m} {c' : ClosureDatum D₀ D₁' m'}

/-- The basis elements `1` of the union are those of the outside and of the inside. -/
theorem isBase_indexEquiv_symm_iff (γ₀ : MirrorIndex n D₀) (γ₁ : D₁.Index n) :
    m.IsBase n ((c.indexEquiv n).symm (joinIndex γ₀ γ₁)) ↔
      (∀ r, IsBaseGen n (mirrorKind (D₀.kind r)) (γ₀ r)) ∧ D₁.IsBase n γ₁ := by
  have key : ∀ (k k' : Bool ⊕ (Unit ⊕ Unit)) (e : k = k') (x : FactorGen n k'),
      IsBaseGen n k ((Equiv.cast (congrArg (FactorGen n) e)).symm x) ↔ IsBaseGen n k' x := by
    rintro k _ rfl x
    rfl
  rw [isBase_link_iff, isBase_iff, ← c.factor.symm.forall_congr_right, Sum.forall]
  refine and_congr (forall_congr' fun r => ?_) (forall_congr' fun r => ?_)
  · rw [indexEquiv, matchIndex_symm_apply]
    exact key _ _ (c.kind_symm (.inl r)) _
  · rw [indexEquiv, matchIndex_symm_apply]
    exact key _ _ (c.kind_symm (.inr r)) _

/-- A basis element of the union is a product up to sign. -/
theorem single_indexEquiv_symm (γ₀ : MirrorIndex n D₀) (γ₁ : D₁.Index n)
    (p : MvPolynomial D₁.Mark ℚ) :
    Finsupp.single ((c.indexEquiv n).symm (joinIndex γ₀ γ₁)) (rename c.mark₁ p) =
      c.sign n (joinIndex γ₀ γ₁) • c.glue γ₀ 1 (Finsupp.single γ₁ p) := by
  classical
  refine (c.chainEquiv n).injective (funext fun δ => ?_)
  rw [map_zsmul, glue_single, LinearEquiv.apply_symm_apply, map_one, one_mul, chainEquiv_apply,
    Pi.smul_apply, Pi.single_apply, Finsupp.single_apply]
  by_cases h : δ = joinIndex γ₀ γ₁
  · rw [if_pos h, if_pos (by rw [h]), h]
  · rw [if_neg h, if_neg fun e => h ((c.indexEquiv n).symm.injective e).symm, smul_zero, smul_zero]

/-- An arc inside is an arc of the union. -/
theorem exists_linkArc (c : ClosureDatum D₀ D₁ m) (j : Fin D₁.arcs.length) :
    ∃ i : Fin m.linkArcs.length, c.factor.symm (.inr (.inr (.inl j))) = .inr (.inl i) ∧
      m.linkArcs.get i = (c.mark₁ (D₁.arcs.get j).1, c.mark₁ (D₁.arcs.get j).2) := by
  have hk := c.kind₁ (.inr (.inl j))
  have he := c.ends₁ (.inr (.inl j))
  generalize c.factor.symm (.inr (.inr (.inl j))) = r at hk he
  obtain r | i | r := r
  · simp at hk
  · refine ⟨i, rfl, ?_⟩
    simp only [LinkMarking.ends, MarkedCode.ends, List.map_cons, List.map_nil, List.cons.injEq,
      and_true] at he
    exact Prod.ext he.1 he.2
  · simp at hk

/-- The odd generator of an arc inside, on a product. -/
theorem arcUp_glue {i : Fin m.linkArcs.length} {j : Fin D₁.arcs.length}
    (h : c.factor.symm (.inr (.inr (.inl j))) = .inr (.inl i)) (γ : MirrorIndex n D₀)
    (q : MvPolynomial D₀.Mark ℚ) (v : D₁.Chain n) :
    m.arcUp n i (c.glue γ q v) = c.glue γ q (D₁.arcUp n j v) := by
  have key : ∀ (r : m.Position) (_ : r = .inr (.inl i)) (e : m.kind r = .inr (.inl ())),
      m.replaceGen n r ((Equiv.cast (congrArg (FactorGen n) e)).symm (0 : Fin 2))
        ((Equiv.cast (congrArg (FactorGen n) e)).symm (1 : Fin 2)) = m.arcUp n i := by
    rintro _ rfl e
    rfl
  rw [← key _ h (c.kind_symm (.inr (.inr (.inl j))))]
  exact replaceGen_glue (.inr (.inl j)) (0 : Fin 2) (1 : Fin 2) γ q v

/-- The odd generator of an arc inside, on the part of a chain. -/
theorem part_arcUp {i : Fin m.linkArcs.length} {j : Fin D₁.arcs.length}
    (h : c.factor.symm (.inr (.inr (.inl j))) = .inr (.inl i)) (γ : MirrorIndex n D₀)
    (v : m.Chain n) : c.part γ (m.arcUp n i v) = D₁.arcUp n j (c.part γ v) := by
  have key : ∀ (r : m.Position) (_ : r = .inr (.inl i)) (e : m.kind r = .inr (.inl ())),
      m.replaceGen n r ((Equiv.cast (congrArg (FactorGen n) e)).symm (0 : Fin 2))
        ((Equiv.cast (congrArg (FactorGen n) e)).symm (1 : Fin 2)) = m.arcUp n i := by
    rintro _ rfl e
    rfl
  rw [← key _ h (c.kind_symm (.inr (.inr (.inl j))))]
  exact c.part_replaceGen γ (.inr (.inl j)) (0 : Fin 2) (1 : Fin 2) v

end ClosureDatum

/-- A factor with end marks is no circle without marks. -/
theorem kind_ne_of_ends_ne_nil (D : MarkedCode ε) {r : D.Position} (h : D.ends r ≠ []) :
    D.kind r ≠ .inr (.inr ()) := by
  obtain r | r | r := r
  · simp
  · simp
  · exact absurd rfl h

/-- The basis element `1` of the outside. -/
theorem existsUnique_mirrorBase (hD₀ : ∀ r : D₀.Position, D₀.ends r ≠ []) :
    ∃! γ : MirrorIndex n D₀, ∀ r, IsBaseGen n (mirrorKind (D₀.kind r)) (γ r) := by
  refine existsUnique_isBaseGen (κ := fun r => mirrorKind (D₀.kind r)) fun r h => ?_
  have h' := kind_ne_of_ends_ne_nil D₀ (hD₀ r)
  generalize D₀.kind r = k at h h'
  obtain s | s | s := k
  · simp at h
  · simp at h
  · exact h' rfl

/-- The basis elements `1` outside and inside are one of the union. -/
theorem exists_isBase (c : ClosureDatum D₀ D₁ m) {γ₀ : MirrorIndex n D₀}
    (h₀ : ∀ r, IsBaseGen n (mirrorKind (D₀.kind r)) (γ₀ r)) {γ₁ : D₁.Index n}
    (h₁ : D₁.IsBase n γ₁) : ∃ γ, m.IsBase n γ :=
  ⟨_, (c.isBase_indexEquiv_symm_iff γ₀ γ₁).2 ⟨h₀, h₁⟩⟩

/-- The basis elements `1` of the union are those of the inside times that of the outside, up to one
sign. -/
theorem exists_sign_of_isBase (c : ClosureDatum D₀ D₁ m) (hD₁ : ∀ r : D₁.Position, D₁.ends r ≠ [])
    (hD₀ : ∀ r : D₀.Position, D₀.ends r ≠ []) {γ₀ : MirrorIndex n D₀}
    (h₀ : ∀ r, IsBaseGen n (mirrorKind (D₀.kind r)) (γ₀ r)) :
    ∃ s : ℤ, s * s = 1 ∧ ∀ γ γ₁, m.IsBase n γ → D₁.IsBase n γ₁ → ∀ p : MvPolynomial D₁.Mark ℚ,
      (Finsupp.single γ (rename c.mark₁ p) : m.Chain n) =
        s • c.glue γ₀ 1 (Finsupp.single γ₁ p) := by
  obtain ⟨δ, hδ, h₁⟩ := existsUnique_isBaseGen (n := n) (κ := D₁.kind)
    fun r => kind_ne_of_ends_ne_nil D₁ (hD₁ r)
  refine ⟨c.sign n (joinIndex γ₀ δ), c.sign_mul_self n _, fun γ γ₁ hγ hγ₁ p => ?_⟩
  obtain rfl := h₁ γ₁ (isBase_iff.1 hγ₁)
  obtain ⟨x, rfl⟩ := (c.indexEquiv n).symm.surjective γ
  obtain ⟨⟨x₀, x₁⟩, rfl⟩ := (Equiv.sumPiEquivProdPi _).symm.surjective x
  obtain ⟨hx₀, hx₁⟩ := (ClosureDatum.isBase_indexEquiv_symm_iff x₀ x₁).1 hγ
  obtain rfl := (existsUnique_mirrorBase hD₀).unique hx₀ h₀
  obtain rfl := h₁ x₁ (isBase_iff.1 hx₁)
  exact ClosureDatum.single_indexEquiv_symm x₀ x₁ p

/-- A diagram without markless circles has a basis element `1`. -/
theorem exists_isBase_tangle (hD₁ : ∀ r : D₁.Position, D₁.ends r ≠ []) : ∃ γ, D₁.IsBase n γ := by
  obtain ⟨γ, hγ, -⟩ := existsUnique_isBaseGen (n := n) (κ := D₁.kind)
    fun r => kind_ne_of_ends_ne_nil D₁ (hD₁ r)
  exact ⟨γ, isBase_iff.2 hγ⟩

/-- Signs times plus or minus one are plus or minus one. -/
theorem sign_mul_eq {s s' : ℤ} (hs : s * s = 1) (hs' : s' * s' = 1) {k : ℚ} (hk : k = 1 ∨ k = -1) :
    ((s * s' : ℤ) : ℚ) * k = 1 ∨ ((s * s' : ℤ) : ℚ) * k = -1 := by
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;>
    rcases mul_self_eq_one_iff.1 hs' with rfl | rfl <;> rcases hk with rfl | rfl <;> simp

/-- Signs in an equation, moved to one side. -/
theorem eq_smul_of_smul_eq {M : Type} [AddCommGroup M] [Module ℚ M] {s s' : ℤ} (hs : s * s = 1)
    {k : ℚ} {v w : M} (h : s • v = k • s' • w) : v = (((s * s' : ℤ) : ℚ) * k) • w := by
  have e := congrArg (fun v => s • v) h
  simp only [smul_smul, hs, one_smul] at e
  rw [e, ← Int.cast_smul_eq_zsmul ℚ s, ← Int.cast_smul_eq_zsmul ℚ s', smul_smul, smul_smul]
  congr 1
  push_cast
  ring

namespace MatchesInside

variable {c : ClosureDatum D₀ D₁ m} {c' : ClosureDatum D₀ D₁' m'} {R : D₁.Mark → D₁'.Mark → Prop}
  {S : D₁.Position → D₁'.Position → Prop} {P : m.Position ≃. m'.Position}
  {τ : m.MarkVar ≃. m'.MarkVar}

/-- An arc of the second union that is matched with nothing lies inside. -/
theorem exists_arc (h : MatchesInside c c' R S P τ) {i : Fin m'.linkArcs.length}
    (hi : P.symm (.inr (.inl i)) = none) :
    ∃ j, c'.factor.symm (.inr (.inr (.inl j))) = .inr (.inl i) := by
  obtain ⟨r | r, hr⟩ := c'.factor.symm.surjective (.inr (.inl i))
  · have e := P.mem_iff_mem.2 (h.factor₀ r)
    rw [hr, hi] at e
    cases e
  · have hk := c'.kind₁ r
    rw [hr] at hk
    obtain r | j | r := r
    · simp at hk
    · exact ⟨j, hr⟩
    · simp at hk

/-- A mark of the second union that is matched with nothing lies inside. -/
theorem exists_mark (h : MatchesInside c c' R S P τ) {x : m'.MarkVar} (hx : τ.symm x = none) :
    ∃ y, c'.mark₁ y = x ∧ ∀ z, ¬ R z y := by
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := c'.exists_mark x
  · have e := τ.mem_iff_mem.2 (h.mark₀ y)
    rw [hx] at e
    cases e
  · refine ⟨y, rfl, fun z hz => ?_⟩
    have e := τ.mem_iff_mem.2 ((h.mark₁ _ _).2 hz)
    rw [hx] at e
    cases e

/-- A mark inside that is related to none is matched with nothing. -/
theorem mark_eq_none (h : MatchesInside c c' R S P τ) {y : D₁'.Mark} (hy : ∀ z, ¬ R z y) :
    τ.symm (c'.mark₁ y) = none := by
  refine Option.eq_none_iff_forall_not_mem.2 fun x hx => ?_
  obtain ⟨z, rfl, hz⟩ | ⟨z, z', rfl, hz, hR⟩ := h.mark_cases (τ.mem_iff_mem.1 hx)
  · obtain ⟨p, rfl, rfl⟩ := (c'.mark_eq_iff _ _).1 hz.symm
    exact hy _ (h.boundaryMark p)
  · exact hy z (c'.mark₁_injective hz ▸ hR)

/-- A factor inside that is matched with none is one of the union that is matched with nothing. -/
theorem factor_eq_none (h : MatchesInside c c' R S P τ) {s : D₁'.Position} (hs : ∀ r, ¬ S r s) :
    P.symm (c'.factor.symm (.inr s)) = none := by
  refine Option.eq_none_iff_forall_not_mem.2 fun x hx => ?_
  obtain ⟨z, rfl, hz⟩ | ⟨z, z', rfl, hz, hS⟩ := h.factor_cases (P.mem_iff_mem.1 hx)
  · simpa using c'.factor.symm.injective hz
  · obtain rfl := Sum.inr.inj (c'.factor.symm.injective hz)
    exact hs z hS

/-- The part of the unit is that of the tangle. -/
theorem isUnitMap_inside (h : MatchesInside c c' R S P τ) (hD₀ : ∀ r : D₀.Position, D₀.ends r ≠ [])
    (hD₁ : ∀ r : D₁.Position, D₁.ends r ≠ []) (hD₁' : ∀ r : D₁'.Position, D₁'.ends r ≠ [])
    {γ₀ : MirrorIndex n D₀} (h₀ : ∀ r, IsBaseGen n (mirrorKind (D₀.kind r)) (γ₀ r))
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : DiscMatching.IsUnitMap ⟨m, m', P, τ⟩ n f) :
    TangleMovie.IsUnitMap R n (c.inside c' γ₀ f) := by
  obtain ⟨-, i, x, k, hi, hx, hix, hk, hf⟩ := hf
  obtain ⟨s, hs, hb⟩ := exists_sign_of_isBase c hD₁ hD₀ h₀
  obtain ⟨s', hs', hb'⟩ := exists_sign_of_isBase c' hD₁' hD₀ h₀
  obtain ⟨j, hj⟩ := h.exists_arc hi
  obtain ⟨y, rfl, hy⟩ := h.exists_mark hx
  refine ⟨j, y, ((s * s' : ℤ) : ℚ) * k, hy, ?_, ?_, fun γ₁ γ₁' hγ₁ hγ₁' => ?_⟩
  · obtain ⟨i', hi', he⟩ := ClosureDatum.exists_linkArc c' j
    obtain rfl := Sum.inl.inj (Sum.inr.inj (hj.symm.trans hi'))
    have e := hix.symm.trans he
    rw [Prod.mk.injEq] at e
    exact Prod.ext (c'.mark₁_injective e.1).symm (c'.mark₁_injective e.2).symm
  · exact sign_mul_eq hs hs' hk
  · obtain ⟨γ, hγ⟩ := exists_isBase c h₀ hγ₁
    obtain ⟨γ', hγ'⟩ := exists_isBase c' h₀ hγ₁'
    have e₁ := hb γ γ₁ hγ hγ₁ 1
    have e₂ := hb' γ' γ₁' hγ' hγ₁' 1
    rw [map_one] at e₁ e₂
    have e := hf γ γ' hγ hγ'
    rw [e₁, e₂] at e
    have e' := congrArg (c'.part γ₀) e
    rw [map_zsmul, map_zsmul, map_smul, map_zsmul, map_zsmul, ClosureDatum.part_arcUp hj,
      ClosureDatum.part_glue_one] at e'
    exact eq_smul_of_smul_eq hs e'

/-- The extension of the unit is that of the closures. -/
theorem isUnitMap_of_extends (h : MatchesInside c c' R (AreOutside R) P τ)
    (hD₀ : ∀ r : D₀.Position, D₀.ends r ≠ []) (hD₁ : ∀ r : D₁.Position, D₁.ends r ≠ [])
    (hD₁' : ∀ r : D₁'.Position, D₁'.ends r ≠ []) {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : c.Extends c' g f)
    (hl : DiscMatching.IsOutsideLinear ⟨m, m', P, τ⟩ n 1 0 f) (hg : TangleMovie.IsUnitMap R n g) :
    DiscMatching.IsUnitMap ⟨m, m', P, τ⟩ n f := by
  obtain ⟨j, y, k, hy, hj, hk, hg⟩ := hg
  obtain ⟨γ₀, h₀⟩ := (existsUnique_mirrorBase (n := n) hD₀).exists
  obtain ⟨s, hs, hb⟩ := exists_sign_of_isBase c hD₁ hD₀ h₀
  obtain ⟨s', hs', hb'⟩ := exists_sign_of_isBase c' hD₁' hD₀ h₀
  obtain ⟨i, hi, he⟩ := ClosureDatum.exists_linkArc c' j
  refine ⟨hl, i, c'.mark₁ y, ((s * s' : ℤ) : ℚ) * k, ?_, h.mark_eq_none hy, ?_,
    sign_mul_eq hs hs' hk, fun γ γ' hγ hγ' => ?_⟩
  · refine hi ▸ h.factor_eq_none fun r hr => ?_
    have hr' : List.Forall₂ R (D₁.ends r) [(D₁'.arcs.get j).1, (D₁'.arcs.get j).2] := hr.2
    rw [hj] at hr'
    obtain ⟨x, l, hx, -, -⟩ := List.forall₂_cons_right_iff.1 hr'
    exact hy x hx
  · rw [hj] at he
    exact he
  · obtain ⟨γ₁, hγ₁⟩ := exists_isBase_tangle (n := n) hD₁
    obtain ⟨γ₁', hγ₁'⟩ := exists_isBase_tangle (n := n) hD₁'
    have e₁ := hb γ γ₁ hγ hγ₁ 1
    have e₂ := hb' γ' γ₁' hγ' hγ₁' 1
    rw [map_one] at e₁ e₂
    have e := hf γ₀ 1 (Finsupp.single γ₁ 1)
    rw [hg γ₁ γ₁' hγ₁ hγ₁', map_smul, ← ClosureDatum.arcUp_glue hi] at e
    refine eq_smul_of_smul_eq hs ?_
    show s • f (Finsupp.single γ 1) = k • s' • m'.arcUp n i (Finsupp.single γ' 1)
    rw [e₁, e₂, map_zsmul, map_zsmul, smul_smul, hs, one_smul, smul_smul s', hs', one_smul, e]

/-- Signs times a number with product plus or minus one. -/
theorem sign_mul_mul_eq {s s' : ℤ} (hs : s * s = 1) (hs' : s' * s' = 1) {k d : ℚ}
    (hk : k * d = 1 ∨ k * d = -1) :
    ((s * s' : ℤ) : ℚ) * k * d = 1 ∨ ((s * s' : ℤ) : ℚ) * k * d = -1 := by
  rw [mul_assoc]
  exact sign_mul_eq hs hs' hk

/-- The part of the trace is that of the tangle. -/
theorem isTraceMap_inside (h : MatchesInside c c' R S P τ) (hD₀ : ∀ r : D₀.Position, D₀.ends r ≠ [])
    (hD₁ : ∀ r : D₁.Position, D₁.ends r ≠ []) (hD₁' : ∀ r : D₁'.Position, D₁'.ends r ≠ [])
    {γ₀ : MirrorIndex n D₀} (h₀ : ∀ r, IsBaseGen n (mirrorKind (D₀.kind r)) (γ₀ r))
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : DiscMatching.IsTraceMap ⟨m, m', P, τ⟩ n f) :
    TangleMovie.IsTraceMap R n (c.inside c' γ₀ f) := by
  obtain ⟨-, i, x, ζ, hi, hx, hix, hζ, hf⟩ := hf
  obtain ⟨s, hs, hb⟩ := exists_sign_of_isBase c hD₁ hD₀ h₀
  obtain ⟨s', hs', hb'⟩ := exists_sign_of_isBase c' hD₁' hD₀ h₀
  obtain ⟨j, hj⟩ := h.symm.exists_arc hi
  obtain ⟨y, rfl, hy⟩ := h.symm.exists_mark hx
  refine ⟨j, y, ((s * s' : ℤ) : ℚ) * ζ, hy, ?_, sign_mul_mul_eq hs hs' hζ,
    fun γ₁ γ₁' hγ₁ hγ₁' k => ?_⟩
  · obtain ⟨i', hi', he⟩ := ClosureDatum.exists_linkArc c j
    obtain rfl := Sum.inl.inj (Sum.inr.inj (hj.symm.trans hi'))
    have e := hix.symm.trans he
    rw [Prod.mk.injEq] at e
    exact Prod.ext (c.mark₁_injective e.1).symm (c.mark₁_injective e.2).symm
  · obtain ⟨γ, hγ⟩ := exists_isBase c h₀ hγ₁
    obtain ⟨γ', hγ'⟩ := exists_isBase c' h₀ hγ₁'
    have e₁ := hb γ γ₁ hγ hγ₁ (MvPolynomial.X y ^ k)
    have e₂ := hb' γ' γ₁' hγ' hγ₁' 1
    rw [map_one] at e₂
    rw [map_pow, rename_X] at e₁
    obtain ⟨e, e'⟩ := hf γ γ' hγ hγ' k
    rw [e₁] at e e'
    have k₁ := congrArg (fun v => s • c'.part γ₀ v) e
    have k₂ := congrArg (c'.part γ₀) e'
    rw [map_zsmul, ClosureDatum.arcUp_glue hj, map_zsmul, map_zsmul] at k₂
    simp only [map_zsmul, smul_smul, hs, one_smul, map_zero, smul_zero] at k₁
    refine ⟨k₁, ?_⟩
    split_ifs at k₂ ⊢
    · rw [e₂, map_smul, map_zsmul, ClosureDatum.part_glue_one] at k₂
      exact eq_smul_of_smul_eq hs k₂
    · have k₃ := congrArg (fun v => s • v) k₂
      simp only [smul_smul, hs, one_smul, map_zero, smul_zero] at k₃
      exact k₃

/-- The extension of the trace is that of the closures. -/
theorem isTraceMap_of_extends (h : MatchesInside c c' R (AreOutside R) P τ)
    (hD₀ : ∀ r : D₀.Position, D₀.ends r ≠ []) (hD₁ : ∀ r : D₁.Position, D₁.ends r ≠ [])
    (hD₁' : ∀ r : D₁'.Position, D₁'.ends r ≠ []) {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : c.Extends c' g f)
    (hl : DiscMatching.IsOutsideLinear ⟨m, m', P, τ⟩ n 1 0 f) (hg : TangleMovie.IsTraceMap R n g) :
    DiscMatching.IsTraceMap ⟨m, m', P, τ⟩ n f := by
  obtain ⟨j, y, ζ, hy, hj, hζ, hg⟩ := hg
  obtain ⟨γ₀, h₀⟩ := (existsUnique_mirrorBase (n := n) hD₀).exists
  obtain ⟨s, hs, hb⟩ := exists_sign_of_isBase c hD₁ hD₀ h₀
  obtain ⟨s', hs', hb'⟩ := exists_sign_of_isBase c' hD₁' hD₀ h₀
  obtain ⟨i, hi, he⟩ := ClosureDatum.exists_linkArc c j
  refine ⟨hl, i, c.mark₁ y, ((s * s' : ℤ) : ℚ) * ζ, ?_, h.symm.mark_eq_none hy, ?_,
    sign_mul_mul_eq hs hs' hζ, fun γ γ' hγ hγ' k => ?_⟩
  · refine hi ▸ h.symm.factor_eq_none fun r hr => ?_
    have hr' : List.Forall₂ R [(D₁.arcs.get j).1, (D₁.arcs.get j).2] (D₁'.ends r) := hr.2
    rw [hj] at hr'
    obtain ⟨x, l, hx, -, -⟩ := List.forall₂_cons_left_iff.1 hr'
    exact hy x hx
  · rw [hj] at he
    exact he
  · obtain ⟨γ₁, hγ₁⟩ := exists_isBase_tangle (n := n) hD₁
    obtain ⟨γ₁', hγ₁'⟩ := exists_isBase_tangle (n := n) hD₁'
    have e₁ := hb γ γ₁ hγ hγ₁ (MvPolynomial.X y ^ k)
    have e₂ := hb' γ' γ₁' hγ' hγ₁' 1
    rw [map_one] at e₂
    rw [map_pow, rename_X] at e₁
    obtain ⟨k₁, k₂⟩ := hg γ₁ γ₁' hγ₁ hγ₁' k
    show f (Finsupp.single γ (MvPolynomial.X (c.mark₁ y) ^ k)) = 0 ∧
      f (m.arcUp n i (Finsupp.single γ (MvPolynomial.X (c.mark₁ y) ^ k))) =
        if k + 1 = n then (((s * s' : ℤ) : ℚ) * ζ) • Finsupp.single γ' 1 else 0
    rw [e₁, map_zsmul, map_zsmul, map_zsmul, ClosureDatum.arcUp_glue hi, hf, hf, k₁, k₂, map_zero,
      smul_zero]
    refine ⟨rfl, ?_⟩
    split_ifs
    · refine eq_smul_of_smul_eq hs ?_
      rw [e₂, map_smul, smul_smul, hs, one_smul, smul_smul s', hs', one_smul]
    · rw [map_zero, smul_zero]

end MatchesInside

end FurtherTheorems.TangleCobordism
