/-
A crossing passes the passage of a pair of labels n, 0.
-/
import Canon.Lemmas.FoamCategories.Complexes.Conjugation
import Canon.Lemmas.FoamCategories.Invariance.CrossingHoms
import Canon.Lemmas.FoamCategories.Invariance.TurnExchange
import Canon.Lemmas.FoamCategories.Invariance.TurnTerms

/-!
# Crossings pass passages of pairs

A passage word `U` moves a pair of labels `n`, `0` leftwards across two labels `a`, `b` at a node
`c`.  Each term of the complex of a crossing at `c` slides through it onto the term at `c + 2`, so
when opposite Rickard complexes at the two nodes are inverse the crossing at `c` followed by the
passage is the passage followed by the crossing at `c + 2`.

## Main results

* `FoamCat.PassageWord.nonempty_killed_cancel`, `FoamCat.PassageWord.nonempty_killed_inverse`:
  passages are invertible.
* `FoamCat.nonempty_killedCrossing_passage`, `FoamCat.nonempty_killedCrossing_passage'`: the
  slide, in either direction.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex KacMoody QuantumGroup

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- A passage leads from the weight of its source to that of its target. -/
theorem PassageWord.weight_eq {w : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ} (h : PassageWord n w l l')
    (hl : l.length = m) (hb : ∀ c ∈ l, c ≤ n) :
    labelsWeight m l + Udot.wtDiv (glRoot m) (nodeWord m w) = labelsWeight m l' :=
  (weight_of_wordLabels hl (h.wordLabels_eq hb)).1.symm

/-- A crossing exchanges the two labels at its node. -/
theorem glReflect_labelsWeight (A B : List ℕ) (a b : ℕ) {i : Fin (m - 1)} (hi : A.length = i) :
    glReflect i (labelsWeight m (A ++ a :: b :: B)) = labelsWeight m (A ++ b :: a :: B) := by
  have h₀ := labelsWeight_append (m := m) A a (b :: B) (by omega)
  have h₁ := labelsWeight_append_succ (m := m) A a b B (by omega)
  funext j
  rw [glReflect, sub_eq_add_neg, ← neg_smul,
    coroot_apply_gl _ i (x := ⟨A.length, by omega⟩) (y := ⟨A.length + 1, by omega⟩) hi (by
      simp [hi]), h₀, h₁]
  by_cases hj : (j : ℕ) = i
  · rw [add_zsmul_glRoot_apply_left _ _ hj,
      show j = ⟨A.length, by omega⟩ from Fin.ext (by simp [hj, hi]), h₀,
      labelsWeight_append (m := m) A b (a :: B) (by omega)]
    ring
  by_cases hj' : (j : ℕ) = i + 1
  · rw [add_zsmul_glRoot_apply_right _ _ hj',
      show j = ⟨A.length + 1, by omega⟩ from Fin.ext (by simp [hj', hi]), h₁,
      labelsWeight_append_succ (m := m) A b a B (by omega)]
    ring
  rw [add_zsmul_glRoot_apply_of_ne _ _ hj hj']
  change ((List.getD _ _ 0 : ℕ) : ℤ) = ((List.getD _ _ 0 : ℕ) : ℤ)
  simp only [List.getD_eq_getElem?_getD]
  rcases lt_or_ge (j : ℕ) A.length with h | h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · obtain ⟨r, hr⟩ : ∃ r, (j : ℕ) = A.length + (r + 2) := ⟨j - A.length - 2, by omega⟩
    rw [hr, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    simp

/-- Composing a complex without unbounded weights with the identity changes nothing. -/
theorem nonempty_hcompComplex_killedIdentity {lam mu : Fin m → ℤ}
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)) :
    Nonempty (HomotopyEquiv
        (hcompComplex K (identityComplex (killedWeight (k := k) n mu))).1 K.1) :=
  ⟨(HomotopyEquiv.ofIso (hcompComplexSingleIso K (𝟙 (killedWeight n mu)))).trans (.ofIso
    ((NatIso.mapHomologicalComplex
      (NatIso.ofComponents (fun W => ρ_ W) fun η => rightUnitor_naturality η) _).app _ ≪≫
        (Functor.mapHomologicalComplexIdIso _ _).app _))⟩

/-- The empty product is the identity. -/
theorem nonempty_killedDividedPower_nil (lam : Fin m → ℤ)
    (h : lam + Udot.wtDiv (glRoot m) ([] : List (ℤˣ × Fin (m - 1) × ℕ)) = lam) :
    Nonempty (killedDividedPower k n [] lam lam h ≅ 𝟙 (killedWeight n lam)) := by
  rw [← killedWord_nil]
  exact nonempty_killed_iso_of_wordMultiplicity (k := k)
    (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m) (C := glCartan m)
    (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
    (hQ := glQ_isWeightedHomogeneous k) {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) [] h fun _ => by
      simpa [HasFactorialMultiplicity, nodeWord, plainWord] using
        hasFactorialMultiplicity_nil (k := k) n lam

/-- Passages in opposite directions cancel. -/
theorem PassageWord.nonempty_killed_cancel {w v : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ}
    (h : PassageWord n w l l') (h' : PassageWord n v l' l) (hn : 0 < n) (hl : l.length = m)
    (hb : ∀ c ∈ l, c ≤ n) {lam mu : Fin m → ℤ} (hlam : labelsWeight m l = lam)
    (hw : lam + Udot.wtDiv (glRoot m) (nodeWord m w) = mu)
    (hv : mu + Udot.wtDiv (glRoot m) (nodeWord m v) = lam) :
    Nonempty (HomotopyEquiv (hcompComplex
        (singleComplex (killedDividedPower k n (nodeWord m w) lam mu hw))
        (singleComplex (killedDividedPower k n (nodeWord m v) mu lam hv))).1
      (identityComplex (killedWeight (k := k) n lam)).1) := by
  have e : LabelsIso k n m l (v ++ w) [] := PassageWord.labelsIso hn (h.append h') (.nil l) hl hb
  have hvw : lam + Udot.wtDiv (glRoot m) (nodeWord m v ++ nodeWord m w) = lam := by
    rw [wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot m) _), ← add_assoc, hw, hv]
  unfold LabelsIso at e
  rw [nodeWord_append, hlam] at e
  obtain ⟨a⟩ := nonempty_hcompComplex_singleComplex
    (killedDividedPower k n (nodeWord m w) lam mu hw) (killedDividedPower k n
        (nodeWord m v) mu lam hv)
  obtain ⟨c⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) _ _ hw hv hvw
  obtain ⟨f⟩ := e.nonempty_iso hvw (by simp [nodeWord, Udot.wtDiv])
  obtain ⟨g⟩ := nonempty_killedDividedPower_nil (k := k) (n := n) lam (by simp [Udot.wtDiv])
  exact ⟨a.trans (singleComplexEquiv (c ≪≫ f ≪≫ g))⟩

/-- **Passages are invertible.** -/
theorem PassageWord.nonempty_killed_inverse {w : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ}
    (h : PassageWord n w l l') (hn : 0 < n) (hl : l.length = m) (hb : ∀ c ∈ l, c ≤ n) :
    ∃ (v : List (ℤˣ × ℕ × ℕ))
      (hv : labelsWeight m l' + Udot.wtDiv (glRoot m) (nodeWord m v) = labelsWeight m l),
      Nonempty (HomotopyEquiv (hcompComplex
          (singleComplex (killedDividedPower k n (nodeWord m w) _ _ (h.weight_eq hl hb)))
          (singleComplex (killedDividedPower k n (nodeWord m v) _ _ hv))).1
        (identityComplex (killedWeight (k := k) n (labelsWeight m l))).1) ∧
      Nonempty (HomotopyEquiv (hcompComplex
          (singleComplex (killedDividedPower k n (nodeWord m v) _ _ hv))
          (singleComplex (killedDividedPower k n (nodeWord m w) _ _ (h.weight_eq hl hb)))).1
        (identityComplex (killedWeight (k := k) n (labelsWeight m l'))).1) := by
  have hl' : l'.length = m := h.perm.length_eq.trans hl
  have hb' : ∀ c ∈ l', c ≤ n := fun c hc => hb c (h.perm.mem_iff.1 hc)
  obtain ⟨v, hv, -⟩ := h.exists_inverse (k := k) hl hb
  exact ⟨v, hv.weight_eq hl' hb', h.nonempty_killed_cancel hv hn hl hb rfl _ _,
    hv.nonempty_killed_cancel h hn hl' hb' rfl _ _⟩

/-- A shifted product through an unbounded weight is zero. -/
theorem isZero_killed_twoBlock {i : Fin (m - 1)} {lam mu : Fin m → ℤ} {σ : ℤˣ} {p q : ℕ}
    (h : glReflect i lam = mu) (hw : lam + Udot.wtDiv (glRoot m) (twoBlock σ i p q) = mu)
    (hab : (σ : ℤ) * (ReductiveDatum.gl m).coroot i lam = (q : ℤ) - p) (t : ℤ)
    (hbad : ¬ IsBounded n (lam + (-((q : ℤ) * (σ : ℤ))) • glRoot m i)) :
    IsZero ((toKilled (k := k) n lam mu).obj (glDivPowObj (twoBlock σ i p q) lam mu hw t)) := by
  subst h
  refine (IsZero.iff_id_eq_zero _).2 (id_killedFunctor_blocksObj_eq_zero hab t (r := q) le_rfl ?_)
  show ¬ IsBounded n _
  rw [wordAct_replicate]
  simpa [mul_smul, neg_smul, smul_neg] using hbad

section Slide

variable (A X Y B : List ℕ) {a b : ℕ} {U U' : List (ℤˣ × ℕ × ℕ)}
  (hn : 0 < n)
  (hU : PassageWord n U (A ++ X ++ a :: b :: Y ++ n :: 0 :: B)
    (A ++ n :: 0 :: X ++ a :: b :: Y ++ B))
  (hU' : PassageWord n U' (A ++ X ++ b :: a :: Y ++ n :: 0 :: B)
    (A ++ n :: 0 :: X ++ b :: a :: Y ++ B))
  (hl : (A ++ X ++ a :: b :: Y ++ n :: 0 :: B).length = m)
  (hb : ∀ c ∈ A ++ X ++ a :: b :: Y ++ n :: 0 :: B, c ≤ n)
include hn hU hU' hl hb

/-- **A term slides through the passage.** -/
theorem nonempty_slide_twoBlock {i i' : Fin (m - 1)} (hi : A.length + X.length = i)
    (hi' : A.length + X.length + 2 = i') {σ : ℤˣ} {p q : ℕ}
    (hab : (σ : ℤ) * ((a : ℤ) - b) = (q : ℤ) - p) (t : ℤ)
    {lam mu lam' mu' : Fin m → ℤ}
    (hlam : labelsWeight m (A ++ X ++ a :: b :: Y ++ n :: 0 :: B) = lam)
    (hmu : labelsWeight m (A ++ X ++ b :: a :: Y ++ n :: 0 :: B) = mu)
    (hlam' : labelsWeight m (A ++ n :: 0 :: X ++ a :: b :: Y ++ B) = lam')
    (hmu' : labelsWeight m (A ++ n :: 0 :: X ++ b :: a :: Y ++ B) = mu')
    (hw : lam + Udot.wtDiv (glRoot m) (twoBlock σ i p q) = mu)
    (hw' : lam' + Udot.wtDiv (glRoot m) (twoBlock σ i' p q) = mu')
    (hu : lam + Udot.wtDiv (glRoot m) (nodeWord m U) = lam')
    (hu' : mu + Udot.wtDiv (glRoot m) (nodeWord m U') = mu') :
    Nonempty ((toKilled (k := k) n lam mu).obj (glDivPowObj (twoBlock σ i p q) lam mu hw t) ≫
        killedDividedPower k n (nodeWord m U') mu mu' hu' ≅
      killedDividedPower k n (nodeWord m U) lam lam' hu ≫
        (toKilled (k := k) n lam' mu').obj (glDivPowObj (twoBlock σ i' p q) lam' mu' hw' t)) := by
  have := hi
  have := hi'
  have hee : (σ : ℤ) * σ = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have e₀ : A ++ X ++ a :: b :: Y ++ n :: 0 :: B = (A ++ X) ++ a :: b :: (Y ++ n :: 0 :: B) := by
    simp
  have e₀' : A ++ n :: 0 :: X ++ a :: b :: Y ++ B = (A ++ n :: 0 :: X) ++ a :: b :: (Y ++ B) := by
    simp
  have key : ∀ {j : Fin (m - 1)} {P Q : List ℕ}, P.length = j → (P ++ a :: b :: Q).length = m →
      (labelsWeight m (P ++ a :: b :: Q) + (-((q : ℤ) * (σ : ℤ))) • glRoot m j) ⟨j, by omega⟩ =
          (a : ℤ) - q * σ ∧
      (labelsWeight m (P ++ a :: b :: Q) + (-((q : ℤ) * (σ : ℤ))) • glRoot m j)
          ⟨(j : ℕ) + 1, by omega⟩ = (b : ℤ) + q * σ := by
    intro j P Q hj hlen
    obtain ⟨j, hjm⟩ := j
    obtain rfl : P.length = j := hj
    rw [add_zsmul_glRoot_apply_left _ _ rfl, add_zsmul_glRoot_apply_right _ _ rfl,
      labelsWeight_append, labelsWeight_append_succ]
    constructor <;> ring
  obtain ⟨a₁, ha₁, ha₁'⟩ | hbad : (∃ a₁ : ℕ, (a₁ : ℤ) = a - q * σ ∧ a₁ ≤ n) ∨
      ((a : ℤ) - q * σ < 0 ∨ (n : ℤ) < a - q * σ) := by
    by_cases h : 0 ≤ (a : ℤ) - q * σ ∧ (a : ℤ) - q * σ ≤ n
    · exact .inl ⟨((a : ℤ) - q * σ).toNat, Int.toNat_of_nonneg h.1, by omega⟩
    · exact .inr (by omega)
  obtain ⟨b₁, hb₁, hb₁'⟩ | hbad' : (∃ b₁ : ℕ, (b₁ : ℤ) = b + q * σ ∧ b₁ ≤ n) ∨
      ((b : ℤ) + q * σ < 0 ∨ (n : ℤ) < b + q * σ) := by
    by_cases h : 0 ≤ (b : ℤ) + q * σ ∧ (b : ℤ) + q * σ ≤ n
    · exact .inl ⟨((b : ℤ) + q * σ).toNat, Int.toNat_of_nonneg h.1, by omega⟩
    · exact .inr (by omega)
  · -- the intermediate labels are bounded
    set l := A ++ X ++ a :: b :: Y ++ n :: 0 :: B with hldef
    set l₁ := A ++ X ++ a₁ :: b₁ :: Y ++ n :: 0 :: B with hl₁def
    have hl₁ : l₁.length = m := by simpa [hl₁def, hldef] using hl
    have hbl₁ : ∀ c ∈ l₁, c ≤ n := by
      intro c hc
      simp only [hl₁def, List.mem_append, List.mem_cons] at hc
      rcases hc with ((hc | hc) | rfl | rfl | hc) | rfl | rfl | hc
      all_goals first
        | exact ha₁'
        | exact hb₁'
        | exact le_rfl
        | exact Nat.zero_le _
        | exact hb c (by simp [hldef, hc])
    have hU₁ : PassageWord n
        (leftwardWord 0 (A.length + 1) (X ++ a₁ :: b₁ :: Y) ++
          leftwardWord n A.length (X ++ a₁ :: b₁ :: Y))
        l₁ (A ++ n :: 0 :: X ++ a₁ :: b₁ :: Y ++ B) := by
      have h₁ := PassageWord.leftward (n := n) (.inr rfl) A (X ++ a₁ :: b₁ :: Y) (0 :: B)
      have h₂ := PassageWord.leftward (n := n) (.inl rfl) (A ++ [n]) (X ++ a₁ :: b₁ :: Y) B
      simpa [hl₁def] using (by simpa using h₁ : PassageWord n _
        (A ++ X ++ a₁ :: b₁ :: Y ++ n :: 0 :: B)
        (A ++ n :: X ++ a₁ :: b₁ :: Y ++ 0 :: B)).append (by simpa using h₂)
    have s₁ := labelsIso_slide_pair (k := k) hn (-σ) q (a' := a₁) (b' := b₁) A X Y B hU hU₁ hl hb
      ha₁' hb₁' (by rw [ha₁, Units.val_neg]; ring) (by rw [hb₁, Units.val_neg]; ring)
    have s₂ := labelsIso_slide_pair (k := k) hn σ p (a' := b) (b' := a) A X Y B hU₁ hU' hl₁ hbl₁
      (hb b (by simp [hldef])) (hb a (by simp [hldef]))
      (by rw [ha₁]; linear_combination -(σ : ℤ) * hab + ((a : ℤ) - b) * hee)
      (by rw [hb₁]; linear_combination (σ : ℤ) * hab - ((a : ℤ) - b) * hee)
    have hR : wordLabels n [(-σ, A.length + X.length, q)] l = some l₁ := by
      simpa [hldef, hl₁def] using wordLabels_rung (-σ) q (A ++ X) (Y ++ n :: 0 :: B)
        (a := a) (b := b) ha₁' hb₁' (by rw [ha₁, Units.val_neg]; ring)
        (by rw [hb₁, Units.val_neg]; ring)
    have g₁ := LabelsIso.congr (u := [(σ, A.length + X.length + 2, p)]) (v := []) hl
      (wordLabels_nil _) s₁
    have g₂ := LabelsIso.congr (u := []) hl hR s₂
    have g : LabelsIso k n m l ([(σ, A.length + X.length + 2, p),
        (-σ, A.length + X.length + 2, q)] ++ U)
        (U' ++ [(σ, A.length + X.length, p), (-σ, A.length + X.length, q)]) :=
      LabelsIso.trans (by simpa using g₁) (by simpa using g₂)
    unfold LabelsIso at g
    rw [nodeWord_append, nodeWord_append, hlam] at g
    have nodes : ∀ {c : ℕ} {j : Fin (m - 1)}, c = j →
        nodeWord m [(σ, c, p), (-σ, c, q)] = twoBlock σ j p q := by
      intro c j hc
      obtain ⟨j, hj⟩ := j
      obtain rfl := hc
      simp [nodeWord, twoBlock, hj]
    rw [nodes hi, nodes hi'] at g
    have h₁ : lam + Udot.wtDiv (glRoot m) (twoBlock σ i' p q ++ nodeWord m U) = mu' := by
      rw [wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot m) _), ← add_assoc, hu, hw']
    have h₂ : lam + Udot.wtDiv (glRoot m) (nodeWord m U' ++ twoBlock σ i p q) = mu' := by
      rw [wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot m) _), ← add_assoc, hw, hu']
    obtain ⟨e⟩ := g.nonempty_iso h₁ h₂
    obtain ⟨c₁⟩ := nonempty_toKilled_divPow_comp (k := k) (n := n) (twoBlock σ i p q)
      (nodeWord m U') lam mu mu' hw hu' h₂ t 0
    obtain ⟨c₂⟩ := nonempty_toKilled_divPow_comp (k := k) (n := n) (nodeWord m U)
      (twoBlock σ i' p q) lam lam' mu' hu hw' h₁ 0 t
    obtain ⟨u'⟩ : Nonempty (killedDividedPower k n (nodeWord m U') mu mu' hu' ≅
        (toKilled (k := k) n mu mu').obj (glDivPowObj (k := k) (nodeWord m U') mu mu' hu' 0)) :=
      ⟨(toKilled (k := k) n mu mu').mapIso (eqToIso (glDividedPower_eq_glDivPowObj _ _ _ _))⟩
    obtain ⟨u⟩ : Nonempty (killedDividedPower k n (nodeWord m U) lam lam' hu ≅
        (toKilled (k := k) n lam lam').obj (glDivPowObj (k := k) (nodeWord m U) lam lam' hu 0)) :=
      ⟨(toKilled (k := k) n lam lam').mapIso (eqToIso (glDividedPower_eq_glDivPowObj _ _ _ _))⟩
    obtain ⟨d₁⟩ := nonempty_killedShift_divPow (k := k) (n := n) _ lam mu' h₂ 0 t
    obtain ⟨d₂⟩ := nonempty_killedShift_divPow (k := k) (n := n) _ lam mu' h₁ 0 t
    let e' := (killedShiftFunctor (k := k) n lam mu' t).mapIso
      (((toKilled (k := k) n lam mu').mapIso
          (eqToIso (glDividedPower_eq_glDivPowObj _ lam mu' h₂))).symm ≪≫ e.symm ≪≫
        (toKilled (k := k) n lam mu').mapIso
          (eqToIso (glDividedPower_eq_glDivPowObj _ lam mu' h₁)))
    exact ⟨whiskerLeftIso _ u' ≪≫ c₁ ≪≫ d₁.symm ≪≫ e' ≪≫ d₂ ≪≫
      eqToIso (by rw [add_zero, zero_add]) ≪≫ c₂.symm ≪≫ whiskerRightIso u.symm _⟩
  all_goals
    -- the intermediate labels are not bounded, so both sides are zero
    have hz : IsZero ((toKilled (k := k) n lam mu).obj
        (glDivPowObj (k := k) (twoBlock σ i p q) lam mu hw t)) := by
      refine isZero_killed_twoBlock ?_ hw ?_ t ?_
      · rw [← hlam, ← hmu, e₀, glReflect_labelsWeight _ _ _ _ (by simpa using hi)]
        simp
      · rw [← hlam, e₀, coroot_apply_gl _ i (x := ⟨i, by omega⟩) (y := ⟨(i : ℕ) + 1, by omega⟩)
          rfl rfl]
        obtain ⟨i, hi₀⟩ := i
        obtain rfl : (A ++ X).length = i := by simpa using hi
        rw [labelsWeight_append, labelsWeight_append_succ]
        exact hab
      · intro hbd
        obtain ⟨k₁, k₂⟩ := key (j := i) (P := A ++ X) (Q := Y ++ n :: 0 :: B)
          (by simpa using hi) (by simpa [add_assoc] using hl)
        have := hbd ⟨i, by omega⟩
        have := hbd ⟨(i : ℕ) + 1, by omega⟩
        rw [← hlam, e₀] at *
        omega
    have hz' : IsZero ((toKilled (k := k) n lam' mu').obj
        (glDivPowObj (k := k) (twoBlock σ i' p q) lam' mu' hw' t)) := by
      refine isZero_killed_twoBlock ?_ hw' ?_ t ?_
      · rw [← hlam', ← hmu', e₀', glReflect_labelsWeight _ _ _ _ (by simp; omega)]
        simp
      · rw [← hlam', e₀', coroot_apply_gl _ i' (x := ⟨i', by omega⟩) (y := ⟨(i' : ℕ) + 1, by omega⟩)
          rfl rfl]
        obtain ⟨i', hi₀⟩ := i'
        obtain rfl : (A ++ n :: 0 :: X).length = i' := by simp at hi' ⊢; omega
        rw [labelsWeight_append, labelsWeight_append_succ]
        exact hab
      · intro hbd
        obtain ⟨k₁, k₂⟩ := key (j := i') (P := A ++ n :: 0 :: X) (Q := Y ++ B)
          (by simp; omega) (by simp at hl ⊢; omega)
        have := hbd ⟨i', by omega⟩
        have := hbd ⟨(i' : ℕ) + 1, by omega⟩
        rw [← hlam', e₀'] at *
        omega
    have := precomposing_additive (killedWeight (k := k) n lam) (killedWeight n mu)
      (killedWeight n mu')
    have : ∀ f, ((precomposing (killedWeight (k := k) n lam) (killedWeight n lam')
      (killedWeight n mu')).obj f).Additive := precomposing_obj_additive _ _ _
    exact ⟨IsZero.iso
      (((postcomposing (killedWeight (k := k) n lam) (killedWeight n mu)
        (killedWeight n mu')).obj (killedDividedPower k n (nodeWord m U') mu mu' hu')).map_isZero
          hz)
      (((precomposing (killedWeight (k := k) n lam) (killedWeight n lam')
        (killedWeight n mu')).obj (killedDividedPower k n (nodeWord m U) lam lam' hu)).map_isZero
          hz')⟩

/-- **A crossing passes the passage of a pair.**  If opposite Rickard complexes at the two nodes
are inverse at the weights concerned, the crossing at `c` followed by the passage is the passage
followed by the crossing at `c + 2`. -/
theorem nonempty_killedCrossing_passage {N : ℕ} (x y : Strand N) (over : Bool)
    {i i' : Fin (m - 1)} (hi : A.length + X.length = i) (hi' : A.length + X.length + 2 = i')
    {lam mu lam' mu' : Fin m → ℤ}
    (hlam : labelsWeight m (A ++ X ++ a :: b :: Y ++ n :: 0 :: B) = lam)
    (hmu : labelsWeight m (A ++ X ++ b :: a :: Y ++ n :: 0 :: B) = mu)
    (hlam' : labelsWeight m (A ++ n :: 0 :: X ++ a :: b :: Y ++ B) = lam')
    (hmu' : labelsWeight m (A ++ n :: 0 :: X ++ b :: a :: Y ++ B) = mu')
    (h : glReflect i lam = mu) (h' : glReflect i' lam' = mu')
    (hu : lam + Udot.wtDiv (glRoot m) (nodeWord m U) = lam')
    (hu' : mu + Udot.wtDiv (glRoot m) (nodeWord m U') = mu')
    (hpair : ∀ (j : Fin (m - 1)) (nu : Fin m → ℤ) (inverse : Bool),
      (j = i ∧ (nu = lam ∧ inverse = over ∨ nu = mu ∧ inverse = !over) ∨
        j = i' ∧ (nu = lam' ∧ inverse = over ∨ nu = mu' ∧ inverse = !over)) →
      Nonempty (HomotopyEquiv (killedCrossingPair k n j inverse nu).1
        (identityComplex (killedWeight n nu)).1)) :
    Nonempty (HomotopyEquiv (hcompComplex (killedCrossing k n x y over i lam mu h)
        (singleComplex (killedDividedPower k n (nodeWord m U') mu mu' hu'))).1
      (hcompComplex (singleComplex (killedDividedPower k n (nodeWord m U) lam lam' hu))
        (killedCrossing k n x y over i' lam' mu' h')).1) := by
  set l := A ++ X ++ a :: b :: Y ++ n :: 0 :: B with hldef
  set l₂ := A ++ X ++ b :: a :: Y ++ n :: 0 :: B with hl₂def
  have hl₂ : l₂.length = m := by simpa [hl₂def, hldef] using hl
  have hb₂ : ∀ c ∈ l₂, c ≤ n := by
    intro c hc
    refine hb c ?_
    simp only [hl₂def, hldef, List.mem_append, List.mem_cons] at hc ⊢
    tauto
  obtain ⟨V, hV, ⟨eY⟩, ⟨eY'⟩⟩ := hU.nonempty_killed_inverse (k := k) hn hl hb
  obtain ⟨V', hV', ⟨eX⟩, ⟨eX'⟩⟩ := hU'.nonempty_killed_inverse (k := k) hn hl₂ hb₂
  subst hlam hmu hlam' hmu'
  have hr : glReflect i (labelsWeight m l₂) = labelsWeight m l := by
    rw [← h, glReflect_glReflect]
  have hr' : glReflect i' (labelsWeight m (A ++ n :: 0 :: X ++ b :: a :: Y ++ B)) =
      labelsWeight m (A ++ n :: 0 :: X ++ a :: b :: Y ++ B) := by
    rw [← h', glReflect_glReflect]
  obtain ⟨eT⟩ := nonempty_killedCrossing_inverse (k := k) (n := n) x y over h hr
    (hpair _ _ _ (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩))
  obtain ⟨eTi⟩ := nonempty_killedCrossing_inverse (k := k) (n := n) y x (!over) hr h
    (hpair _ _ _ (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩))
  obtain ⟨eT'⟩ := nonempty_killedCrossing_inverse (k := k) (n := n) x y over h' hr'
    (hpair _ _ _ (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩))
  obtain ⟨eTi'⟩ := nonempty_killedCrossing_inverse (k := k) (n := n) y x (!over) hr' h'
    (hpair _ _ _ (.inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩))
  simp only [Bool.not_not] at eTi eTi'
  refine nonempty_homotopyEquiv_of_slide (k := k) eX eX' eY eY' eT eTi eT' eTi' (fun p => ?_)
    eq_zero_or_eq_id_killedWeight (eq_zero_killedCrossing_back x y over h')
    (exists_smul_killedCrossing_next x y over h')
  have hc : (ReductiveDatum.gl m).coroot i (labelsWeight m l) = (a : ℤ) - b ∧
      (ReductiveDatum.gl m).coroot i'
        (labelsWeight m (A ++ n :: 0 :: X ++ a :: b :: Y ++ B)) = (a : ℤ) - b := by
    obtain ⟨i, _⟩ := i
    obtain ⟨i', _⟩ := i'
    have hi₀ : (A ++ X).length = i := by simpa using hi
    have hi₀' : (A ++ n :: 0 :: X).length = i' := by simp at hi' ⊢; omega
    subst hi₀ hi₀'
    have key : ∀ (P Q : List ℕ) (hj : P.length < m - 1),
        (ReductiveDatum.gl m).coroot ⟨P.length, hj⟩ (labelsWeight m (P ++ a :: b :: Q)) =
          (a : ℤ) - b := fun P Q hj => by
      rw [coroot_apply_gl _ _ (x := ⟨P.length, by omega⟩) (y := ⟨P.length + 1, by omega⟩) rfl rfl,
        labelsWeight_append, labelsWeight_append_succ]
    refine ⟨?_, ?_⟩
    · rw [show l = (A ++ X) ++ a :: b :: (Y ++ n :: 0 :: B) by simp [hldef]]
      exact key _ _ _
    · rw [show A ++ n :: 0 :: X ++ a :: b :: Y ++ B = (A ++ n :: 0 :: X) ++ a :: b :: (Y ++ B) by
        simp]
      exact key _ _ _
  -- the shapes at the two nodes differ by the node alone
  have hshape : (glCrossingShape k x y over i (labelsWeight m l)).live p ↔
      (glCrossingShape k x y over i'
        (labelsWeight m (A ++ n :: 0 :: X ++ a :: b :: Y ++ B))).live p := by
    cases over <;> simp [glCrossingShape, BlockShape.shift, glRickardShape, rickardShape,
      rickardInvShape]
  by_cases hp : (glCrossingShape k x y over i (labelsWeight m l)).live p
  · obtain ⟨hw, ⟨e⟩⟩ := nonempty_killedCrossing_X (n := n) x y over h hp
    obtain ⟨hw', ⟨e'⟩⟩ := nonempty_killedCrossing_X (n := n) x y over h' (hshape.1 hp)
    obtain ⟨f⟩ : Nonempty ((toKilled (k := k) n _ _).obj (glDivPowObj
        ((glCrossingShape k x y over i (labelsWeight m l)).word p) _ _ hw
          ((glCrossingShape k x y over i (labelsWeight m l)).qShift p)) ≫
        killedDividedPower k n (nodeWord m U') _ _ hu' ≅
      killedDividedPower k n (nodeWord m U) _ _ hu ≫ (toKilled (k := k) n _ _).obj (glDivPowObj
        ((glCrossingShape k x y over i'
          (labelsWeight m (A ++ n :: 0 :: X ++ a :: b :: Y ++ B))).word p) _ _ hw'
          ((glCrossingShape k x y over i'
            (labelsWeight m (A ++ n :: 0 :: X ++ a :: b :: Y ++ B))).qShift p))) := by
      cases over <;>
        simp only [glCrossingShape, BlockShape.shift, glRickardShape, rickardShape,
          rickardInvShape, hc.1, hc.2] at hw hw' ⊢
      · exact nonempty_slide_twoBlock A X Y B hn hU hU' hl hb hi hi' (rickardSign_mul _ _)
          _ rfl rfl rfl rfl hw hw' hu hu'
      · exact nonempty_slide_twoBlock A X Y B hn hU hU' hl hb hi hi' (rickardInvSign_mul _ _)
          _ rfl rfl rfl rfl hw hw' hu hu'
    obtain ⟨g⟩ := nonempty_hcompComplex_singleComplex
      ((killedCrossing k n x y over i _ _ h).1.X p) (killedDividedPower k n (nodeWord m U') _ _ hu')
    obtain ⟨g'⟩ := nonempty_hcompComplex_singleComplex
      (killedDividedPower k n (nodeWord m U) _ _ hu) ((killedCrossing k n x y over i' _ _ h').1.X p)
    exact ⟨g.trans ((singleComplexEquiv
      (whiskerRightIso e _ ≪≫ f ≪≫ whiskerLeftIso _ e'.symm)).trans g'.symm)⟩
  · have hz := isZero_killedCrossing_X (n := n) x y over h hp
    have hz' := isZero_killedCrossing_X (n := n) x y over h' fun hq => hp (hshape.2 hq)
    obtain ⟨g⟩ := nonempty_hcompComplex_singleComplex
      ((killedCrossing k n x y over i _ _ h).1.X p) (killedDividedPower k n (nodeWord m U') _ _ hu')
    obtain ⟨g'⟩ := nonempty_hcompComplex_singleComplex
      (killedDividedPower k n (nodeWord m U) _ _ hu) ((killedCrossing k n x y over i' _ _ h').1.X p)
    have := precomposing_additive (killedWeight (k := k) n (labelsWeight m l))
      (killedWeight n (labelsWeight m l₂))
      (killedWeight n (labelsWeight m (A ++ n :: 0 :: X ++ b :: a :: Y ++ B)))
    have : ∀ f, ((precomposing (killedWeight (k := k) n (labelsWeight m l))
      (killedWeight n (labelsWeight m (A ++ n :: 0 :: X ++ a :: b :: Y ++ B)))
      (killedWeight n (labelsWeight m (A ++ n :: 0 :: X ++ b :: a :: Y ++ B)))).obj f).Additive :=
      precomposing_obj_additive _ _ _
    exact ⟨g.trans ((singleComplexEquiv (IsZero.iso
      (((postcomposing _ _ _).obj (killedDividedPower k n (nodeWord m U') _ _ hu')).map_isZero hz)
      (((precomposing _ _ _).obj (killedDividedPower k n (nodeWord m U) _ _ hu)).map_isZero
        hz'))).trans g'.symm)⟩

/-- **A crossing passes the passage back.**  The passages the other way carry the crossing at
`c + 2` to the crossing at `c`. -/
theorem nonempty_killedCrossing_passage' {N : ℕ} (x y : Strand N) (over : Bool)
    {V V' : List (ℤˣ × ℕ × ℕ)}
    (hV : PassageWord n V (A ++ n :: 0 :: X ++ a :: b :: Y ++ B)
      (A ++ X ++ a :: b :: Y ++ n :: 0 :: B))
    (hV' : PassageWord n V' (A ++ n :: 0 :: X ++ b :: a :: Y ++ B)
      (A ++ X ++ b :: a :: Y ++ n :: 0 :: B))
    {i i' : Fin (m - 1)} (hi : A.length + X.length = i) (hi' : A.length + X.length + 2 = i')
    {lam mu lam' mu' : Fin m → ℤ}
    (hlam : labelsWeight m (A ++ X ++ a :: b :: Y ++ n :: 0 :: B) = lam)
    (hmu : labelsWeight m (A ++ X ++ b :: a :: Y ++ n :: 0 :: B) = mu)
    (hlam' : labelsWeight m (A ++ n :: 0 :: X ++ a :: b :: Y ++ B) = lam')
    (hmu' : labelsWeight m (A ++ n :: 0 :: X ++ b :: a :: Y ++ B) = mu')
    (h : glReflect i lam = mu) (h' : glReflect i' lam' = mu')
    (hv : lam' + Udot.wtDiv (glRoot m) (nodeWord m V) = lam)
    (hv' : mu' + Udot.wtDiv (glRoot m) (nodeWord m V') = mu)
    (hpair : ∀ (j : Fin (m - 1)) (nu : Fin m → ℤ) (inverse : Bool),
      (j = i ∧ (nu = lam ∧ inverse = over ∨ nu = mu ∧ inverse = !over) ∨
        j = i' ∧ (nu = lam' ∧ inverse = over ∨ nu = mu' ∧ inverse = !over)) →
      Nonempty (HomotopyEquiv (killedCrossingPair k n j inverse nu).1
        (identityComplex (killedWeight n nu)).1)) :
    Nonempty (HomotopyEquiv (hcompComplex
        (singleComplex (killedDividedPower k n (nodeWord m V) lam' lam hv))
        (killedCrossing k n x y over i lam mu h)).1
      (hcompComplex (killedCrossing k n x y over i' lam' mu' h')
        (singleComplex (killedDividedPower k n (nodeWord m V') mu' mu hv'))).1) := by
  have hl₂ : (A ++ X ++ b :: a :: Y ++ n :: 0 :: B).length = m := by simpa using hl
  have hb₂ : ∀ c ∈ A ++ X ++ b :: a :: Y ++ n :: 0 :: B, c ≤ n := by
    intro c hc
    refine hb c ?_
    simp only [List.mem_append, List.mem_cons] at hc ⊢
    tauto
  have hu : lam + Udot.wtDiv (glRoot m) (nodeWord m U) = lam' := by
    rw [← hlam, ← hlam']
    exact hU.weight_eq hl hb
  have hu' : mu + Udot.wtDiv (glRoot m) (nodeWord m U') = mu' := by
    rw [← hmu, ← hmu']
    exact hU'.weight_eq hl₂ hb₂
  obtain ⟨e⟩ := nonempty_killedCrossing_passage A X Y B hn hU hU' hl hb x y over hi hi' hlam hmu
    hlam' hmu' h h' hu hu' hpair
  obtain ⟨c⟩ := hV.nonempty_killed_cancel (k := k) hU hn (hU.perm.length_eq.trans hl)
    (fun c hc => hb c (hU.perm.mem_iff.1 hc)) hlam' hv hu
  obtain ⟨c'⟩ := hU'.nonempty_killed_cancel (k := k) hV' hn hl₂ hb₂ hmu hu' hv'
  -- insert `U' V'` after the crossing, slide, cancel `V U`
  refine ⟨(hcompComplexHomotopyEquiv (.refl _)
    ((nonempty_hcompComplex_killedIdentity _).some.symm.trans
      (hcompComplexHomotopyEquiv (.refl _) c'.symm))).trans ?_⟩
  refine (hcompComplexHomotopyEquiv (.refl _) ((HomotopyEquiv.ofIso
    (hcompComplexAssociator _ _ _).symm).trans
      ((hcompComplexHomotopyEquiv e (.refl _)).trans
        (.ofIso (hcompComplexAssociator _ _ _))))).trans ?_
  exact (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans
    ((hcompComplexHomotopyEquiv c (.refl _)).trans (.ofIso (hcompComplexLeftUnitor _)))

end Slide

end FoamCat

end
