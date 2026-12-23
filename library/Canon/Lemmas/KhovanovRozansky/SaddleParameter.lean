import Canon.Lemmas.KhovanovRozansky.DiscComposition
import Canon.Lemmas.KhovanovRozansky.DifferentialEntries
import Canon.Lemmas.KhovanovRozansky.ReplaceGen

/-!
# The polynomial in the map of a saddle

The differential of the factorizations anticommutes with putting in the odd generator of an arc up
to the difference of the two marks of the arc.  So the map `η` of a saddle for any polynomial `r`
differs on cycles from one for `r = 0` by boundaries, and the two give one map of homology.

## Main results

* `KhovanovRozansky.LinkMarking.factorDifferential_arcUp`: the anticommutator.
* `KhovanovRozansky.DiscMatching.IsSaddleMap.exists_zero`: passing to `r = 0`.
-/

noncomputable section

open MatrixFactorization MvPolynomial

namespace KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

namespace LinkMarking

variable (m : LinkMarking X)

/-- The parities of the chosen elements in the factors before `r`, added up. -/
def parityBefore (r : m.Position) (γ : m.Index n) : ZMod 2 :=
  ∑ s, if m.positionEquiv s < m.positionEquiv r then genParity n (m.kind s) (γ s) else 0

open Classical in
/-- Changing the choice in a factor changes the parities before another by that change, if the
changed factor comes first. -/
theorem parityBefore_update (r s : m.Position) (γ : m.Index n) (g : FactorGen n (m.kind s)) :
    m.parityBefore r (Function.update γ s g) = m.parityBefore r γ +
      if m.positionEquiv s < m.positionEquiv r then
        genParity n (m.kind s) g + genParity n (m.kind s) (γ s) else 0 := by
  rw [parityBefore, parityBefore, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    ← Finset.add_sum_erase (f := fun t => if m.positionEquiv t < m.positionEquiv r then
      genParity n (m.kind t) (γ t) else 0) _ (Finset.mem_univ s),
    Finset.sum_congr (g := fun t => if m.positionEquiv t < m.positionEquiv r then
      genParity n (m.kind t) (γ t) else 0) rfl
      fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)],
    Function.update_self]
  split_ifs
  · have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination (-(genParity n (m.kind s) (γ s))) * h2
  · ring

open Classical in
/-- The coefficient of a choice in a chain with the odd generator of an arc put in. -/
theorem arcUp_apply (a : Fin m.linkArcs.length) (v : m.Chain n) (γ : m.Index n) :
    m.arcUp n a v γ = if γ (.inr (.inl a)) = (1 : Fin 2) then
      paritySign (m.parityBefore (.inr (.inl a)) γ) •
        v (Function.update γ (.inr (.inl a)) (0 : Fin 2)) else 0 := by
  rw [arcUp, replaceGen_apply]
  split_ifs with h1
  swap
  · rfl
  have h : genParity n (m.kind (.inr (.inl a))) (0 : Fin 2) +
      genParity n (m.kind (.inr (.inl a))) (1 : Fin 2) = 1 := by
    show ((0 : ℕ) : ZMod 2) + ((1 : ℕ) : ZMod 2) = 1
    decide
  rw [passSign, h]
  simp [genHeight, parityBefore]

/-- An entry of the differential of a factor changes the parity. -/
theorem dEntry_parity : ∀ (r : m.Position) (b a : FactorGen n (m.kind r)), m.dEntry n r b a ≠ 0 →
    genParity n (m.kind r) a + genParity n (m.kind r) b = 1
  | .inl c, (bb, zb), (ba, za), h => by
    by_cases e : bb = ba
    · subst e
      have hne : resolutionBlocks n bb _ _ _ _ zb za ≠ 0 := fun e0 =>
        h (show (if _ then _ else _) = _ from (if_pos rfl).trans e0)
      rcases za with x | x <;> rcases zb with y | y
      · cases bb <;> exact absurd rfl hne
      · show (0 : ZMod 2) + 1 = 1
        rfl
      · show (1 : ZMod 2) + 0 = 1
        rfl
      · cases bb <;> exact absurd rfl hne
    · exact absurd (show (if _ then _ else _) = (0 : MvPolynomial m.MarkVar ℚ) from if_neg e) h
  | .inr (.inl a'), b, a, h => by
    have key : ∀ (M : Matrix (Fin 2) (Fin 2) (MvPolynomial m.MarkVar ℚ)), M 0 0 = 0 → M 1 1 = 0 →
        ∀ i j : Fin 2, M i j ≠ 0 → ((j : ℕ) : ZMod 2) + ((i : ℕ) : ZMod 2) = 1 := by
      intro M h0 h1 i j hne
      rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) i with rfl | rfl <;>
        rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) j with rfl | rfl <;>
        first
          | decide
          | exact absurd h0 hne
          | exact absurd h1 hne
    exact key _ rfl rfl b a h
  | .inr (.inr _), _, _, h => absurd rfl h

open Classical in
/-- The differential of the factorizations anticommutes with putting in the odd generator of an
arc up to the difference of the marks at the ends of the arc. -/
theorem factorDifferential_arcUp (a : Fin m.linkArcs.length) (v : m.Chain n) :
    m.factorDifferential n (m.arcUp n a v) + m.arcUp n a (m.factorDifferential n v) =
      (MvPolynomial.X (m.linkArcs.get a).2 - MvPolynomial.X (m.linkArcs.get a).1 :
        MvPolynomial m.MarkVar ℚ) • v := by
  set ra : m.Position := .inr (.inl a) with hra
  ext1 γ
  rw [Finsupp.add_apply, factorDifferential_apply, arcUp_apply, factorDifferential_apply,
    Finsupp.smul_apply, smul_eq_mul]
  change (∑ r, paritySign (m.parityBefore r γ) •
      ∑ h ∈ genFinset n (m.kind r), m.dEntry n r (γ r) h * m.arcUp n a v (Function.update γ r h)) +
    (if γ ra = (1 : Fin 2) then paritySign (m.parityBefore ra γ) •
      ∑ r, paritySign (m.parityBefore r (Function.update γ ra (0 : Fin 2))) •
        ∑ h ∈ genFinset n (m.kind r), m.dEntry n r (Function.update γ ra (0 : Fin 2) r) h *
          v (Function.update (Function.update γ ra (0 : Fin 2)) r h) else 0) = _
  have h01 : ∀ u : Fin 2, u = 0 ∨ u = 1 := by decide
  have gp : ∀ u : Fin 2, genParity n (m.kind ra) u = (u : ℕ) := fun _ => rfl
  -- the factors other than the arc cancel
  have off : ∀ r, r ≠ ra → ∀ h,
      paritySign (m.parityBefore r γ) •
          (m.dEntry n r (γ r) h * m.arcUp n a v (Function.update γ r h)) +
        (if γ ra = (1 : Fin 2) then paritySign (m.parityBefore ra γ) •
          paritySign (m.parityBefore r (Function.update γ ra (0 : Fin 2))) •
            (m.dEntry n r (Function.update γ ra (0 : Fin 2) r) h *
              v (Function.update (Function.update γ ra (0 : Fin 2)) r h)) else 0) = 0 := by
    intro r hr h
    rw [Function.update_of_ne hr, arcUp_apply, Function.update_of_ne (Ne.symm hr)]
    by_cases h1 : γ ra = (1 : Fin 2)
    · rw [if_pos h1, if_pos h1]
      by_cases h0 : m.dEntry n r (γ r) h = 0
      · simp [h0]
      · rw [parityBefore_update, parityBefore_update, dEntry_parity m r _ _ h0,
          Function.update_comm hr, mul_smul_comm, smul_smul, smul_smul, h1, gp, gp,
          DiscMatching.paritySign_add, DiscMatching.paritySign_add, ← add_smul]
        refine smul_eq_zero_of_left ?_ _
        have hne : m.positionEquiv r ≠ m.positionEquiv ra :=
          fun e => hr (m.positionEquiv.injective e)
        have s₁ : paritySign (((0 : Fin 2) : ℕ) + ((1 : Fin 2) : ℕ) : ZMod 2) = -1 := rfl
        have s₁' : paritySign (1 : ZMod 2) = -1 := rfl
        have s₀ : paritySign (0 : ZMod 2) = 1 := rfl
        rcases lt_or_gt_of_ne hne with e | e
        · rw [if_pos e, if_neg e.not_gt, s₁', s₀]; ring
        · rw [if_neg e.not_gt, if_pos e, s₁, s₀]; ring
    · rw [if_neg h1, if_neg h1, mul_zero, smul_zero, add_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ra)]
  rcases h01 (γ ra) with e | e
  · have hne : γ ra ≠ (1 : Fin 2) := by rw [e]; exact show (0 : Fin 2) ≠ 1 by decide
    rw [if_neg hne, add_zero,
      Finset.sum_eq_zero (s := Finset.univ.erase ra) fun r hr => ?_, add_zero]
    · rw [Finset.sum_eq_single (1 : Fin 2)]
      · rw [arcUp_apply, Function.update_self, if_pos rfl, parityBefore_update, if_neg
          (lt_irrefl _), add_zero, Function.update_idem, ← e, Function.update_eq_self,
          mul_smul_comm, smul_smul, paritySign_mul_self, one_smul, e]
        rfl
      · intro b _ hb
        rw [arcUp_apply, Function.update_self, if_neg hb, mul_zero]
      · exact fun hb => absurd (mem_genFinset n _) hb
    · rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun h _ => ?_
      have := off r (Finset.ne_of_mem_erase hr) h
      rwa [if_neg hne, add_zero] at this
  · have h1 : γ ra = (1 : Fin 2) := e
    rw [if_pos h1, ← Finset.add_sum_erase (Finset.univ : Finset m.Position) (fun r =>
      paritySign (m.parityBefore r (Function.update γ ra (0 : Fin 2))) •
        ∑ h ∈ genFinset n (m.kind r), m.dEntry n r (Function.update γ ra (0 : Fin 2) r) h *
          v (Function.update (Function.update γ ra (0 : Fin 2)) r h)) (Finset.mem_univ ra),
      smul_add, add_add_add_comm, Finset.smul_sum (s := Finset.univ.erase ra),
      ← Finset.sum_add_distrib, Finset.sum_eq_zero (s := Finset.univ.erase ra) fun r hr => ?_,
      add_zero]
    · rw [Finset.sum_eq_zero (s := genFinset n (m.kind ra)) fun b _ => ?_, smul_zero, zero_add,
        parityBefore_update, if_neg (lt_irrefl _), add_zero, smul_smul, paritySign_mul_self,
        one_smul, Finset.sum_eq_single (1 : Fin 2)]
      · rw [Function.update_self, Function.update_idem, ← h1, Function.update_eq_self, h1]
        rfl
      · intro b _ hb
        rcases h01 b with rfl | rfl
        · rw [Function.update_self]; exact zero_mul _
        · exact absurd rfl hb
      · exact fun hb => absurd (mem_genFinset n _) hb
      · rw [arcUp_apply, Function.update_self]
        rcases h01 b with rfl | rfl
        · rw [if_neg (show (0 : Fin 2) ≠ 1 by decide), mul_zero]
        · rw [e]; exact zero_mul _
    · rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun h _ => ?_
      have := off r (Finset.ne_of_mem_erase hr) h
      rwa [if_pos h1] at this

open Classical in
/-- Putting in the odd generator of an arc passes an exchange in another factor with the sign of
the parity of the exchange. -/
theorem arcUp_replaceGen (a : Fin m.linkArcs.length) {r : m.Position} (hr : r ≠ .inr (.inl a))
    (x y : FactorGen n (m.kind r)) (v : m.Chain n) :
    m.arcUp n a (m.replaceGen n r x y v) =
      paritySign (genParity n (m.kind r) x + genParity n (m.kind r) y) •
        m.replaceGen n r x y (m.arcUp n a v) := by
  ext1 γ
  rw [Finsupp.smul_apply, arcUp_apply, replaceGen_apply, replaceGen_apply, arcUp_apply,
    Function.update_of_ne hr, Function.update_of_ne hr.symm]
  by_cases h1 : γ (.inr (.inl a)) = (1 : Fin 2)
  · by_cases h2 : γ r = y
    · rw [if_pos h1, if_pos h2, if_pos h2, if_pos h1, smul_smul, smul_smul, smul_smul,
        Function.update_comm hr, parityBefore_update, h2]
      refine congrArg (· • _) ?_
      have hh : ∀ (δ : m.Index n), m.passSign n r δ
          (genParity n (m.kind r) x + genParity n (m.kind r) y)
          (genHeight n (m.kind r) y - genHeight n (m.kind r) x) =
        paritySign ((genParity n (m.kind r) x + genParity n (m.kind r) y) * m.parityBefore r δ) *
          ((genHeight n (m.kind r) y - genHeight n (m.kind r) x) * ∑ s,
            if m.positionEquiv s < m.positionEquiv r then genHeight n (m.kind s) (δ s) else
              0).negOnePow := fun _ => rfl
      have hs : (∑ s, if m.positionEquiv s < m.positionEquiv r then genHeight n (m.kind s)
          (Function.update γ (.inr (.inl a)) (0 : Fin 2) s) else 0) =
          ∑ s, if m.positionEquiv s < m.positionEquiv r then genHeight n (m.kind s) (γ s) else
            0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases he : s = .inr (.inl a)
        · subst he
          simp [genHeight]
        · rw [Function.update_of_ne he]
      rw [hh, hh, hs, parityBefore_update, h1]
      have g01 : genParity n (m.kind (.inr (.inl a))) (0 : Fin 2) +
          genParity n (m.kind (.inr (.inl a))) (1 : Fin 2) = 1 := by
        show ((0 : ℕ) : ZMod 2) + ((1 : ℕ) : ZMod 2) = 1
        decide
      rw [g01]
      set P := genParity n (m.kind r) x + genParity n (m.kind r) y with hP
      have hne : m.positionEquiv r ≠ m.positionEquiv (.inr (.inl a)) :=
        fun e => hr (m.positionEquiv.injective e)
      simp only [mul_add, DiscMatching.paritySign_add]
      rcases lt_or_gt_of_ne hne with e | e
      · rw [if_pos e, if_neg e.not_gt, mul_zero, show paritySign (0 : ZMod 2) = 1 from rfl]
        linear_combination -(paritySign (m.parityBefore (.inr (.inl a)) γ) *
          paritySign (P * m.parityBefore r γ) *
          (((genHeight n (m.kind r) y - genHeight n (m.kind r) x) * ∑ s,
            if m.positionEquiv s < m.positionEquiv r then genHeight n (m.kind s) (γ s) else
              0).negOnePow : ℤ)) * paritySign_mul_self P
      · rw [if_neg e.not_gt, if_pos e, mul_one, show paritySign (0 : ZMod 2) = 1 from rfl]
        ring
    · simp [h1, h2]
  · simp [h1]

end LinkMarking

namespace DiscMatching

variable {L : DiscMatching X Y} {p : ZMod 2} {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

/-- A map linear over the outside after the odd generator of an arc inside is put in. -/
theorem isOutsideLinear_comp_arcUp (hf : L.IsOutsideLinear n p 0 f)
    {a : Fin L.marking.linkArcs.length} (ha : L.positions (.inr (.inl a)) = none) :
    L.IsOutsideLinear n (p + 1) 0 (f ∘ₗ (L.marking.arcUp n a).restrictScalars ℚ) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr e b c v => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul, hf.1 x x' hx]
  · have hne : r ≠ .inr (.inl a) := by
      rintro rfl
      rw [hr] at ha
      exact Option.some_ne_none _ ha
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      L.marking.arcUp_replaceGen a hne, map_zsmul, hf.2 r r' hr e, smul_smul, zero_mul,
      Int.negOnePow_zero, Units.val_one, mul_one]
    rw [← paritySign_add, add_mul, one_mul, add_comm]

/-- A map linear over the outside followed by putting in the odd generator of an arc inside. -/
theorem isOutsideLinear_arcUp_comp (hf : L.IsOutsideLinear n p 0 f)
    {a : Fin L.marking'.linkArcs.length} (ha : L.positions.symm (.inr (.inl a)) = none) :
    L.IsOutsideLinear n (p + 1) 0 ((L.marking'.arcUp n a).restrictScalars ℚ ∘ₗ f) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr e b c v => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul, hf.1 x x' hx]
  · have hne : r' ≠ .inr (.inl a) := by
      rintro rfl
      rw [(PEquiv.mem_iff_mem _).2 hr] at ha
      exact Option.some_ne_none _ ha
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hf.2 r r' hr e, map_zsmul,
      L.marking'.arcUp_replaceGen a hne, smul_smul, zero_mul, Int.negOnePow_zero, Units.val_one,
      mul_one, (genParity_cast e _).1]
    rw [← paritySign_add, add_mul, one_mul]

/-- A polynomial multiple of a map linear over the outside is one. -/
theorem isOutsideLinear_polySMul {h : ℤ} (hf : L.IsOutsideLinear n p h f)
    (q : MvPolynomial L.marking'.MarkVar ℚ) : L.IsOutsideLinear n p h (q • f) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.1 x x' hx v, smul_comm]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.2 r r' hr e a b v, map_smul, smul_comm]

/-- The map of a saddle for a polynomial `r` agrees on cycles, up to boundaries, with one for
`r = 0`: for `b₂` put in after the map and `a₁`, `a₂` before it, `r b₂ η a₂ a₁` is the homotopy. -/
theorem IsSaddleMap.exists_zero {r : MvPolynomial (Fin 4) ℚ} (hf : L.IsSaddleMap n r f)
    (hd : ∀ v, L.marking'.factorDifferential n (f v) =
      paritySign (1 : ZMod 2) • f (L.marking.factorDifferential n v)) :
    ∃ g, L.IsSaddleMap n 0 g ∧ ∀ v, L.marking.factorDifferential n v = 0 →
      f v - g v ∈ LinearMap.range (L.marking'.factorDifferential n) := by
  classical
  obtain ⟨hl, j₁, j₂, j₁', j₂', x, x', c, hc, hj, hj', hp₁, hp₂, hq₁, hq₂, hx, e₁, e₂, e₁', e₂',
    hv⟩ := hf
  let A₁ : L.marking.Chain n →ₗ[ℚ] L.marking.Chain n :=
    (L.marking.arcUp n j₁).restrictScalars ℚ
  let A₂ : L.marking.Chain n →ₗ[ℚ] L.marking.Chain n :=
    (L.marking.arcUp n j₂).restrictScalars ℚ
  let B : L.marking'.Chain n →ₗ[ℚ] L.marking'.Chain n :=
    (L.marking'.arcUp n j₂').restrictScalars ℚ
  let l (i k : Fin 4) : MvPolynomial L.marking'.MarkVar ℚ :=
    MvPolynomial.X (x' i) - MvPolynomial.X (x' k)
  let r' := MvPolynomial.rename x' r
  let δ : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n :=
    r' • (l 2 3 • ((f ∘ₗ A₂) ∘ₗ A₁) + l 2 1 • (B ∘ₗ (f ∘ₗ A₁)) +
      (-l 0 3) • (B ∘ₗ (f ∘ₗ A₂)))
  have hl' : L.IsOutsideLinear n 1 0 δ := by
    have t₁ : L.IsOutsideLinear n 1 0 ((f ∘ₗ A₂) ∘ₗ A₁) :=
      isOutsideLinear_comp_arcUp (isOutsideLinear_comp_arcUp hl hp₂) hp₁
    have t₂ : L.IsOutsideLinear n 1 0 (B ∘ₗ (f ∘ₗ A₁)) :=
      isOutsideLinear_arcUp_comp (isOutsideLinear_comp_arcUp hl hp₁) hq₂
    have t₃ : L.IsOutsideLinear n 1 0 (B ∘ₗ (f ∘ₗ A₂)) :=
      isOutsideLinear_arcUp_comp (isOutsideLinear_comp_arcUp hl hp₂) hq₂
    exact isOutsideLinear_polySMul (isOutsideLinear_add (isOutsideLinear_add
      (isOutsideLinear_polySMul t₁ _) (isOutsideLinear_polySMul t₂ _))
      (isOutsideLinear_polySMul t₃ _)) _
  have δ_apply : ∀ v, δ v = r' • (l 2 3 • f (A₂ (A₁ v)) + l 2 1 • B (f (A₁ v)) +
      (-l 0 3) • B (f (A₂ v))) := fun _ => rfl
  refine ⟨f + δ, ⟨isOutsideLinear_add hl hl', j₁, j₂, j₁', j₂', x, x', c, hc, hj, hj', hp₁, hp₂,
    hq₁, hq₂, hx, e₁, e₂, e₁', e₂', fun γ γ' hγ hγ' => ?_⟩, fun v hdv => ?_⟩
  · obtain ⟨v₁, v₂, v₃, v₄⟩ := hv γ γ' hγ hγ'
    have sq : ∀ (Z : Σ P : Diagram.PD, P.Orientation) (μ : LinkMarking Z)
        (a : Fin μ.linkArcs.length) (u : μ.Chain n), μ.arcUp n a (μ.arcUp n a u) = 0 := by
      intro Z μ a u
      ext1 δ'
      rw [LinkMarking.arcUp_apply, LinkMarking.arcUp_apply, Function.update_self,
        if_neg (show (0 : Fin 2) ≠ 1 by decide), smul_zero, ite_self, Finsupp.zero_apply]
    set u : L.marking.Chain n := Finsupp.single γ 1
    set w : L.marking'.Chain n := Finsupp.single γ' 1
    have z₁ : ∀ t, A₁ (A₁ t) = 0 := sq _ _ _
    have z₂ : ∀ t, A₂ (A₂ t) = 0 := sq _ _ _
    have zB : ∀ t, B (B t) = 0 := sq _ _ _
    have hA : A₁ (A₂ u) = -A₂ (A₁ u) :=
      (LinkMarking.arcUp_replaceGen L.marking j₁ (r := .inr (.inl j₂))
        (by simpa using hj.symm) (0 : Fin 2) (1 : Fin 2) u).trans (neg_one_zsmul _)
    have hA' : ∀ (q : MvPolynomial L.marking'.MarkVar ℚ) (t : L.marking'.Chain n),
        B (q • t) = q • B t := fun q t => map_smul (L.marking'.arcUp n j₂') q t
    have hB' : ∀ (q : ℚ) (t : L.marking'.Chain n), B (q • t) = q • B t :=
      fun q t => map_smul B q t
    have k₁ : f (A₁ u) = c • ((-1 : MvPolynomial L.marking'.MarkVar ℚ) • w +
        MvPolynomial.rename x' ((saddleMatrices n r).2 1 0) •
          B (L.marking'.arcUp n j₁' w)) := by
      refine v₃.trans ?_
      simp [saddleMatrices, B]
    have k₂ : f (A₂ u) = c • ((1 : MvPolynomial L.marking'.MarkVar ℚ) • w +
        MvPolynomial.rename x' ((saddleMatrices n r).2 1 1) •
          B (L.marking'.arcUp n j₁' w)) := by
      refine v₄.trans ?_
      simp [saddleMatrices, B]
    have k₁₂ : f (A₂ (A₁ u)) = c • (L.marking'.arcUp n j₁' w + B w) := by
      refine v₂.trans ?_
      simp [saddleMatrices, B]
    have k₀ : f u = c • (MvPolynomial.rename x' ((saddleMatrices n r).1 0 0) •
        L.marking'.arcUp n j₁' w + MvPolynomial.rename x' ((saddleMatrices n r).1 1 0) • B w) := v₁
    show (f + δ) u = _ ∧ (f + δ) (A₂ (A₁ u)) = _ ∧ (f + δ) (A₁ u) = _ ∧ (f + δ) (A₂ u) = _
    have hA2 : A₁ (A₂ (A₁ u)) = 0 := by
      have h : ∀ t, A₁ (-t) = -A₁ t := map_neg A₁
      rw [← neg_eq_iff_eq_neg.2 hA, h, z₁, neg_zero]
    simp only [LinearMap.add_apply, δ_apply, z₁, z₂, hA, hA2, map_zero, map_neg, k₀, k₁, k₂,
      k₁₂, hA', hB', map_add, smul_zero, zB, l, r']
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [saddleMatrices, B, map_add, map_sub, map_neg, map_mul] <;>
      module
  · refine ⟨-(r' • B (f (A₂ (A₁ v)))), ?_⟩
    have hneg : ∀ t, L.marking'.factorDifferential n (f t) =
        -f (L.marking.factorDifferential n t) := fun t => by
      rw [hd, show paritySign (1 : ZMod 2) = -1 from rfl, neg_one_zsmul]
    have hB := L.marking'.factorDifferential_arcUp j₂' (f (A₂ (A₁ v)))
    have h₁ := L.marking.factorDifferential_arcUp j₁ v
    have h₂ := L.marking.factorDifferential_arcUp j₂ (A₁ v)
    rw [hdv, map_zero, add_zero] at h₁
    rw [← eq_sub_iff_add_eq] at hB h₂
    have hpoly : ∀ i k t, f ((MvPolynomial.X (x i) - MvPolynomial.X (x k) :
        MvPolynomial L.marking.MarkVar ℚ) • t) = l i k • f t := fun i k t => by
      rw [sub_smul, map_sub, hl.1 _ _ (hx i), hl.1 _ _ (hx k), ← sub_smul]
    show L.marking'.factorDifferential n (-(r' • B (f (A₂ (A₁ v))))) = f v - (f v + δ v)
    change L.marking'.factorDifferential n (L.marking'.arcUp n j₂' _) = _ at hB
    change L.marking.factorDifferential n (L.marking.arcUp n j₂ _) = _ at h₂
    change L.marking.factorDifferential n (L.marking.arcUp n j₁ v) = _ at h₁
    have h₁' : L.marking.factorDifferential n (A₁ v) = _ := h₁
    have h₂' : L.marking.factorDifferential n (A₂ (A₁ v)) = _ := h₂
    have hB₀ : L.marking'.factorDifferential n (B (f (A₂ (A₁ v)))) = _ := hB
    rw [map_neg, map_smul, hB₀, hneg, h₂', h₁', map_smul, e₂', e₁, e₂, δ_apply, sub_add_cancel_left]
    refine congrArg Neg.neg (congrArg (r' • ·) ?_)
    rw [map_sub, hpoly, hpoly, map_neg, map_sub]
    change l 2 3 • f (A₂ (A₁ v)) - (-(B (l 2 1 • f (A₁ v)) - B (l 0 3 • f (A₂ v)))) = _
    simp only [show ∀ (q : MvPolynomial L.marking'.MarkVar ℚ) t, B (q • t) = q • B t from
      fun q t => map_smul (L.marking'.arcUp n j₂') q t]
    module

end DiscMatching

end KhovanovRozansky

end
