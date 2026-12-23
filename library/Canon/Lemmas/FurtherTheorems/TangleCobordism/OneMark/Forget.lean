import Canon.Lemmas.KhovanovRozansky.ForgetChains
import Canon.Lemmas.KhovanovRozansky.MorseUnique
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OutsideLinear

/-!
# Erasing one mark and then the others

Of two markings of one link diagram the first has one mark more, next to an arc that does not close
a component.  A map of chains that erases this mark is compatible with erasing all marks but one on
every segment, up to a factor.

## Main results

* `FurtherTheorems.TangleCobordism.exists_forget_eq_smul`.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky KhovanovRozansky.LinkMarking

namespace FurtherTheorems.TangleCobordism

/-- A function on choices that does not depend on any single one is constant. -/
theorem eq_of_update_eq {ι A : Type*} {B : ι → Type*} [Finite ι] [DecidableEq ι]
    (F : (∀ i, B i) → A) (h : ∀ γ i b, F (Function.update γ i b) = F γ) (γ δ : ∀ i, B i) :
    F γ = F δ := by
  have := Fintype.ofFinite ι
  suffices H : ∀ (S : Finset ι) (γ : ∀ i, B i), (∀ i ∉ S, γ i = δ i) → F γ = F δ from
    H Finset.univ γ fun i hi => absurd (Finset.mem_univ i) hi
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun γ h => congrArg F (funext fun i => h i (Finset.notMem_empty i))
  | insert i S _ ih =>
    intro γ hγ
    rw [← h γ i (δ i)]
    refine ih _ fun j hj => ?_
    by_cases e : j = i
    · subst e; rw [Function.update_self]
    · rw [Function.update_of_ne e, hγ j (by simp [hj, e])]

variable {X : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {m m' : LinkMarking X}
  {g : m.Chain n →ₗ[ℚ] m'.Chain n}

/-- The sign of passing the factors before one is its own inverse. -/
theorem passSign_mul_self (r : m.Position) (γ : m.Index n) (p : ZMod 2) (h : ℤ) :
    m.passSign n r γ p h * m.passSign n r γ p h = 1 := by
  rw [passSign, mul_mul_mul_comm, MatrixFactorization.paritySign_mul_self, one_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one]

/-- The sign of passing the factors before a crossing depends on the crossings alone. -/
theorem passSign_crossing {γ : m.Index n} {δ : m'.Index n}
    (h : ∀ c, (γ (.inl c) : Bool × (Fin 2 ⊕ Fin 2)) = δ (.inl c)) (c : X.1.Crossing) (p : ZMod 2)
    (i : ℤ) : m.passSign n (.inl c) γ p i = m'.passSign n (.inl c) δ p i := by
  have e₁ := sum_before_crossing m (fun s => genParity n (m.kind s) (γ s)) c
  have e₁' := sum_before_crossing m' (fun s => genParity n (m'.kind s) (δ s)) c
  have e₂ := sum_before_crossing m (fun s => genHeight n (m.kind s) (γ s)) c
  have e₂' := sum_before_crossing m' (fun s => genHeight n (m'.kind s) (δ s)) c
  rw [passSign, passSign, e₁, e₁', e₂, e₂']
  simp only [h]

/-- A map that is the identity of two factors keeps the basis elements there. -/
theorem apply_single_eq_zero {r : m.Position} {s : m'.Position} (h : IsLinkIdentityAt 0 0 g r s)
    (e : m.kind r = m'.kind s) {γ : m.Index n} {δ : m'.Index n}
    (hne : δ s ≠ (e ▸ γ r : FactorGen n (m'.kind s))) : g (Finsupp.single γ 1) δ = 0 := by
  classical
  have h1 := h e (γ r) (γ r) (Finsupp.single γ 1)
  rw [m.replaceGen_single r _ _ γ rfl, Function.update_eq_self, map_zsmul] at h1
  have h2 := congrArg (fun v => m.passSign n r γ (genParity n (m.kind r) (γ r) +
    genParity n (m.kind r) (γ r)) (genHeight n (m.kind r) (γ r) - genHeight n (m.kind r) (γ r)) • v)
    h1
  simp only [smul_smul, passSign_mul_self, one_smul] at h2
  rw [h2, Finsupp.smul_apply, replaceGen_apply, if_neg hne, smul_zero]

/-- A map that takes the odd generator of an arc to zero. -/
theorem apply_single_eq_zero_of_arcUp {j : Fin m.linkArcs.length} (h : ∀ v, g (m.arcUp n j v) = 0)
    {γ : m.Index n} (hγ : γ (.inr (.inl j)) ≠ (0 : Fin 2)) : g (Finsupp.single γ 1) = 0 := by
  classical
  have h1 : γ (.inr (.inl j)) = (1 : Fin 2) :=
    (show ∀ x : Fin 2, x ≠ 0 → x = 1 by decide) _ hγ
  have h2 := h (Finsupp.single (Function.update γ (.inr (.inl j)) (0 : Fin 2)) 1)
  rw [arcUp, m.replaceGen_single _ _ _ _ (Function.update_self _ _ _), Function.update_idem, ← h1,
    Function.update_eq_self, map_zsmul] at h2
  rw [← one_smul ℤ (g _), ← passSign_mul_self (.inr (.inl j)), mul_smul, h2, smul_zero]

open Classical in
/-- A map that is the identity of a crossing has one coefficient for all basis elements there. -/
theorem apply_single_update {c : X.1.Crossing}
    (h : IsLinkIdentityAt 0 0 g (.inl c : m.Position) (.inl c : m'.Position)) {γ : m.Index n}
    {δ : m'.Index n} (hγ : ∀ c, (γ (.inl c) : Bool × (Fin 2 ⊕ Fin 2)) = δ (.inl c))
    (a : Bool × (Fin 2 ⊕ Fin 2)) :
    g (Finsupp.single (Function.update γ (.inl c) a) 1) (Function.update δ (.inl c) a) =
      g (Finsupp.single γ 1) δ := by
  have h1 := congrArg (fun v : m'.Chain n => v (Function.update δ (.inl c) a))
    (h rfl (γ (.inl c)) a (Finsupp.single γ 1))
  simp only [m.replaceGen_single _ _ _ γ rfl, map_zsmul, Finsupp.smul_apply, replaceGen_apply,
    zero_mul, Int.negOnePow_zero, Units.val_one, mul_one] at h1
  rw [if_pos (Function.update_self _ _ _), show paritySign 0 = 1 from rfl, one_smul,
    passSign_update, Function.update_idem, passSign_crossing hγ, hγ c,
    Function.update_eq_self] at h1
  have h2 := congrArg (m'.passSign n (.inl c) δ
    (genParity n (m.kind (.inl c)) (δ (.inl c)) + genParity n (m.kind (.inl c)) a)
    (genHeight n (m.kind (.inl c)) a - genHeight n (m.kind (.inl c)) (δ (.inl c))) • ·) h1
  simp only [smul_smul] at h2
  erw [passSign_mul_self, one_smul, one_smul] at h2
  exact h2

open Classical in
/-- The survivors over two choices that differ at one crossing. -/
theorem survivor_update (hm : ∀ l, 0 < m.loopMarks l) (μ : (minimalMarking X).Index n)
    (c : X.1.Crossing) (a : Bool × (Fin 2 ⊕ Fin 2)) :
    m.survivor n hm (Function.update μ (.inl c) a) =
      Function.update (m.survivor n hm μ) (.inl c) a := by
  funext r
  rcases r with c' | b | q
  · by_cases e : c' = c
    · subst e
      rw [Function.update_self]
      exact Function.update_self (f := μ) _ _
    · rw [Function.update_of_ne (by simpa using e)]
      exact Function.update_of_ne (f := μ) (by simpa using e) _
  · rw [Function.update_of_ne (by simp)]
    rfl
  · exact (isEmpty_marklessLoops hm).elim q

/-- Erasing all marks but one on every segment, after marks have been moved on their segments. -/
theorem collapse_rename {ρ : m.MarkVar → m'.MarkVar}
    (hρ : ∀ x, m'.markLocation (ρ x) = m.markLocation x) (q : MvPolynomial m.MarkVar ℚ) :
    m'.collapse (MvPolynomial.rename ρ q) = m.collapse q := by
  refine AlgHom.congr_fun (φ₁ := m'.collapse.comp (MvPolynomial.rename ρ)) (φ₂ := m.collapse)
    (MvPolynomial.algHom_ext fun x => ?_) q
  rw [AlgHom.comp_apply, MvPolynomial.rename_X]
  have h := hρ x
  generalize ρ x = y at h
  rcases x with x | ⟨⟨d | p, hd⟩, r⟩ | ⟨l, r⟩
  · exact isEmptyElim x
  · rcases y with y | ⟨⟨d' | p', hd'⟩, r'⟩ | ⟨l', r'⟩
    · exact isEmptyElim y
    · obtain rfl := Sum.inl.inj h
      simp [collapse]
    · exact (IsEmpty.false (α := Fin 0 ⊕ Fin 0) p').elim
    · cases h
  · exact (IsEmpty.false (α := Fin 0 ⊕ Fin 0) p).elim
  · rcases y with y | ⟨⟨d' | p', hd'⟩, r'⟩ | ⟨l', r'⟩
    · exact isEmptyElim y
    · cases h
    · exact (IsEmpty.false (α := Fin 0 ⊕ Fin 0) p').elim
    · obtain rfl := Sum.inr.inj h
      simp [collapse]

/-- The coefficient of a surviving basis element in the image of one, for a map of degree zero, is a
number. -/
theorem eq_C_apply_survivor (hm : ∀ l, 0 < m.loopMarks l) (hm' : ∀ l, 0 < m'.loopMarks l)
    (hd : ∀ ε i j v, m.HasTridegree n ε i j v → m'.HasTridegree n ε i j (g v))
    (μ : (minimalMarking X).Index n) :
    g (Finsupp.single (m.survivor n hm μ) 1) (m'.survivor n hm' μ) =
      MvPolynomial.C (MvPolynomial.coeff 0
        (g (Finsupp.single (m.survivor n hm μ) 1) (m'.survivor n hm' μ))) := by
  classical
  have h3 := (degrees_survivor hm μ).2.2
  have h3' := (degrees_survivor hm' μ).2.2
  have h : m.HasTridegree n _ _ _ (Finsupp.single (m.survivor n hm μ) 1) := fun γ a ha => by
    have e : γ = m.survivor n hm μ := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at ha
      simp at ha
    subst e
    rw [Finsupp.single_eq_same, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at ha
    obtain rfl : 0 = a := by_contra fun hne => ha (if_neg hne)
    exact ⟨rfl, rfl, rfl⟩
  refine MvPolynomial.ext _ _ fun a => ?_
  rw [MvPolynomial.coeff_C]
  split_ifs with h0
  · rw [h0]
  · by_contra ha
    have h1 := (hd _ _ _ _ h _ a (MvPolynomial.mem_support_iff.2 ha)).2.2
    have h2 : a.degree = 0 := by
      have e := h3'.trans h3.symm
      simp only [pieceDeg] at e
      simp only [map_zero, Nat.cast_zero, mul_zero, add_zero] at h1
      omega
    exact h0 ((Finsupp.degree_eq_zero_iff a).1 h2).symm

/-- **Erasing a mark** on a segment is compatible with erasing all marks but one on every segment,
up to a factor. -/
theorem exists_forget_eq_smul (hm : ∀ l, 0 < m.loopMarks l) (hm' : ∀ l, 0 < m'.loopMarks l)
    {ρ : m.MarkVar → m'.MarkVar} (hρ : ∀ x, m'.markLocation (ρ x) = m.markLocation x)
    (hX : ∀ (q : MvPolynomial m.MarkVar ℚ) v, g (q • v) = MvPolynomial.rename ρ q • g v)
    (hd : ∀ ε i j v, m.HasTridegree n ε i j v → m'.HasTridegree n ε i j (g v))
    (hc : ∀ c, IsLinkIdentityAt 0 0 g (.inl c : m.Position) (.inl c : m'.Position))
    {j : Fin m.linkArcs.length} (hj : ¬ m.IsClosingArc j) (hup : ∀ v, g (m.arcUp n j v) = 0)
    (ha : ∀ a, a ≠ j → ∃ a', IsLinkIdentityAt 0 0 g (.inr (.inl a)) (.inr (.inl a')) ∧
      (m.IsClosingArc a ↔ m'.IsClosingArc a')) :
    ∃ ε : ℚ, ∀ v, m'.forget n (g v) = ε • m.forget n v := by
  classical
  rcases isEmpty_or_nonempty ((minimalMarking X).Index n) with h0 | ⟨⟨μ₀⟩⟩
  · exact ⟨0, fun v => Subsingleton.elim _ _⟩
  -- the coefficient of a survivor does not depend on the survivor
  let F : (minimalMarking X).Index n → MvPolynomial m'.MarkVar ℚ := fun μ =>
    g (Finsupp.single (m.survivor n hm μ) 1) (m'.survivor n hm' μ)
  have hF : ∀ μ, F μ = F μ₀ := fun μ => by
    refine eq_of_update_eq F (fun μ r b => ?_) μ μ₀
    rcases r with c | a | q
    · show g (Finsupp.single (m.survivor n hm _) 1) (m'.survivor n hm' _) = _
      rw [survivor_update, survivor_update]
      exact apply_single_update (hc c) (fun _ => rfl) b
    · exact isEmptyElim a
    · have e : ∀ (k : LinkMarking X) (hk : ∀ l, 0 < k.loopMarks l),
          k.survivor n hk (Function.update μ (.inr (.inr q)) b) = k.survivor n hk μ := by
        intro k hk
        funext r
        rcases r with c | a | q'
        · exact Function.update_of_ne (f := μ) (by simp) _
        · rfl
        · exact (isEmpty_marklessLoops hk).elim q'
      show g (Finsupp.single (m.survivor n hm _) 1) (m'.survivor n hm' _) = _
      rw [e, e]
  refine ⟨MvPolynomial.coeff 0 (F μ₀), fun v => Finsupp.ext fun μ => ?_⟩
  -- the other basis elements do not contribute
  have key : g v (m'.survivor n hm' μ) = MvPolynomial.C (MvPolynomial.coeff 0 (F μ₀)) *
      MvPolynomial.rename ρ (v (m.survivor n hm μ)) := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, map_add, mul_add]
    | single γ q =>
      rw [← mul_one q, ← smul_eq_mul, ← Finsupp.smul_single, hX, Finsupp.smul_apply,
        Finsupp.smul_apply]
      by_cases hγ : γ = m.survivor n hm μ
      · subst hγ
        rw [Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_comm,
          ← eq_C_apply_survivor hm hm' hd μ₀]
        exact congrArg (· * _) (hF μ)
      · obtain ⟨r, hr⟩ := Function.ne_iff.1 hγ
        have h0 : g (Finsupp.single γ 1) (m'.survivor n hm' μ) = 0 := by
          rcases r with c | a | q'
          · exact apply_single_eq_zero (hc c) rfl hr.symm
          · by_cases haj : a = j
            · subst haj
              rw [apply_single_eq_zero_of_arcUp hup fun h => hr (h.trans (if_neg hj).symm)]
              rfl
            · obtain ⟨a', h1, h2⟩ := ha a haj
              refine apply_single_eq_zero h1 rfl fun h => hr (h.symm.trans ?_)
              exact if_congr h2.symm rfl rfl
          · exact (isEmpty_marklessLoops hm).elim q'
        rw [h0, Finsupp.single_eq_of_ne (Ne.symm hγ), smul_zero, smul_zero, map_zero, mul_zero]
  rw [forget_apply hm', key, Finsupp.smul_apply, forget_apply hm, map_mul, collapse_rename hρ,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def, MvPolynomial.coeff_smul]

/-- A morphism of marked complexes that is compatible with erasing the marks, up to a factor,
induces this multiple of the identity. -/
theorem induces_smul_id_of_forget_eq (hg : m.IsChainMap n m' 0 0 0 g) {ε : ℚ}
    (h : ∀ v, m'.forget n (g v) = ε • m.forget n v) :
    DiscMatching.Induces (X := X) (Y := X) ⟨m, m', ⊥, ⊥⟩ n 0 0 0 g (ε • LinearMap.id) := by
  refine DiscMatching.induces_zero_iff.2 ⟨hg, fun p i j v z hv => ?_⟩
  rw [add_zero j, add_zero p]
  refine ⟨ε • z, by rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul], ?_⟩
  exact (h v).symm ▸ hv.2.2.2.smul ε

end FurtherTheorems.TangleCobordism
