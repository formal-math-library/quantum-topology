/-
Ladders of generators at bounded weights and the relations between their composites.
-/
import Canon.Lemmas.FoamCategories.SkewHowe.SerreWords

/-!
# Composites of ladders of generators

* `FoamCat.exists_ladderRung_eq`, `FoamCat.exists_ladderRung_comp_eq`: at a bounded weight a
  ladder of a generator, or a composite starting with one, is the morphism of its list of rungs.
* `FoamCat.ladderRung_commutator`, `FoamCat.ladderRung_commute_of_lt`, `FoamCat.ladderRung_serre`:
  the defining relations of `U̇_q(gl_m)` between ladders.
-/

open CategoryTheory PresentedBicategory QuantumGroup Skein Skein.CKM
  Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace FoamCat

variable {m : ℕ}

/-- The simple root of a node, with a sign. -/
abbrev signedRoot (e : ℤˣ) (i : Fin (m - 1)) : Fin m → ℤ :=
  (e : ℤ) • (ReductiveDatum.gl m).root i

/-- The entries of a signed simple root. -/
theorem signedRoot_apply (e : ℤˣ) (i : Fin (m - 1)) (a : Fin m) :
    signedRoot e i a =
      if (a : ℕ) = i then (e : ℤ) else if (a : ℕ) = i + 1 then -(e : ℤ) else 0 := by
  simp only [signedRoot, ReductiveDatum.gl, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
    smul_eq_mul, Fin.ext_iff]
  split_ifs <;> omega

/-- An entry of the list of labels. -/
theorem getElem_labels (lam : Fin m → ℤ) (p : ℕ) (h : p < m) :
    (labels lam)[p]'(by simpa [labels] using h) = (lam ⟨p, h⟩).toNat := by
  simp [labels]

/-- The default-valued entry of the list of labels. -/
theorem getD_labels (lam : Fin m → ℤ) (p : ℕ) (h : p < m) :
    (labels lam).getD p 0 = (lam ⟨p, h⟩).toNat := by
  simp [labels, h]

/-- Two rungs on three neighbouring entries. -/
theorem labels_eq_cut₃ (lam : Fin m → ℤ) (p : ℕ) (h : p + 2 < m) :
    labels lam = (labels lam).take p ++ (lam ⟨p, by omega⟩).toNat :: (lam ⟨p + 1, by omega⟩).toNat
        ::
      (lam ⟨p + 2, h⟩).toNat :: (labels lam).drop (p + 3) := by
  have hl : (labels lam).length = m := by simp [labels]
  conv_lhs => rw [← List.take_append_drop p (labels lam),
    List.drop_eq_getElem_cons (show p < (labels lam).length by omega),
    List.drop_eq_getElem_cons (show p + 1 < (labels lam).length by omega),
    List.drop_eq_getElem_cons (show p + 2 < (labels lam).length by omega)]
  simp [labels]

/-- The entries around one node. -/
theorem labels_eq_cut₂ (lam : Fin m → ℤ) (p : ℕ) (h : p + 1 < m) :
    labels lam = (labels lam).take p ++ (lam ⟨p, by omega⟩).toNat :: (lam ⟨p + 1, h⟩).toNat ::
      (labels lam).drop (p + 2) := by
  simpa using labels_eq_cut lam (a := ⟨p, by omega⟩) (b := ⟨p + 1, h⟩) rfl

/-- Weights that agree below a position have the same first labels. -/
theorem take_labels_congr {lam mu : Fin m → ℤ} {p : ℕ}
    (h : ∀ a : Fin m, (a : ℕ) < p → mu a = lam a) :
    (labels mu).take p = (labels lam).take p := by
  apply List.ext_getElem
  · simp [labels]
  · intro j h₁ _
    simp only [labels, List.length_take, List.length_ofFn] at h₁
    simp [labels, h ⟨j, by omega⟩ (show j < p by omega)]

/-- Weights that agree from a position on have the same last labels. -/
theorem drop_labels_congr {lam mu : Fin m → ℤ} {p : ℕ}
    (h : ∀ a : Fin m, p ≤ (a : ℕ) → mu a = lam a) :
    (labels mu).drop p = (labels lam).drop p := by
  apply List.ext_getElem
  · simp [labels]
  · intro j h₁ _
    simp only [labels, List.length_drop, List.length_ofFn] at h₁
    simp [labels, h ⟨p + j, by omega⟩ (show p ≤ p + j by omega)]

variable (n : ℕ)

/-- From a bounded weight a rung moves the labels as it moves the weight. -/
theorem labels_add {lam mu : Fin m → ℤ} (hl : IsBounded n lam) {e : ℤˣ} {i : Fin (m - 1)}
    (h : lam + signedRoot e i = mu) :
    labels mu = shiftAt e i (labels lam) := by
  have hi := i.isLt
  have val : ∀ a, mu a = lam a + signedRoot e i a := fun a => by rw [← h]; rfl
  conv_lhs => rw [labels_eq_cut₂ mu i (by omega)]
  rw [take_labels_congr (lam := lam) fun a ha => by
      rw [val, signedRoot_apply, if_neg (by omega), if_neg (by omega), add_zero],
    drop_labels_congr (lam := lam) fun a ha => by
      rw [val, signedRoot_apply, if_neg (by omega), if_neg (by omega), add_zero],
    val, val, signedRoot_apply, signedRoot_apply, if_pos rfl, if_neg (by simp), if_pos rfl,
    shiftAt, getD_labels _ _ (by omega), getD_labels _ _ (by omega)]
  have := hl ⟨i, by omega⟩; have := hl ⟨i + 1, by omega⟩
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [if_pos rfl]
    simp only [List.append_assoc, List.cons_append, List.nil_append, Units.val_one]
    congr 2
    · omega
    · congr 1; omega
  · rw [if_neg (by decide)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, Units.val_neg, Units.val_one]
    congr 2
    · omega
    · congr 1; omega

/-- A rung at a bounded weight that leaves the bound is zero. -/
theorem rungAt_eq_zero {lam mu : Fin m → ℤ} (hl : IsBounded n lam) (hm : ¬ IsBounded n mu)
    {e : ℤˣ} {i : Fin (m - 1)} (h : lam + signedRoot e i = mu) :
    rungAt n (RatFunc ℚ) e i (labels lam) = 0 := by
  have hi := i.isLt
  obtain ⟨a, ha⟩ : ∃ a, ¬ (0 ≤ mu a ∧ mu a ≤ (n : ℤ)) := by
    by_contra hc
    exact hm fun a => by_contra fun ha => hc ⟨a, ha⟩
  have val : mu a = lam a + signedRoot e i a := by rw [← h]; rfl
  rw [signedRoot_apply] at val
  have := hl a
  have p₀ : (i : ℕ) < m := by omega
  have p₁ : (i : ℕ) + 1 < m := by omega
  rw [rungAt, getD_labels _ _ p₀, getD_labels _ _ p₁]
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp only [Units.val_one] at val
    rw [if_pos rfl, rungE_eq_zero_of_lt, map_zero]
    split_ifs at val with h₁ h₂
    · obtain rfl : a = ⟨i, p₀⟩ := Fin.ext h₁
      omega
    · obtain rfl : a = ⟨i + 1, p₁⟩ := Fin.ext h₂
      omega
    · omega
  · simp only [Units.val_neg, Units.val_one] at val
    rw [if_neg (by decide), rungF_eq_zero_of_lt, map_zero]
    split_ifs at val with h₁ h₂
    · obtain rfl : a = ⟨i, p₀⟩ := Fin.ext h₁
      omega
    · obtain rfl : a = ⟨i + 1, p₁⟩ := Fin.ext h₂
      omega
    · omega

/-- At a bounded weight the ladder of a generator is the morphism of its rung. -/
theorem exists_ladderRung_eq {lam mu : Fin m → ℤ} (hl : IsBounded n lam) (e : ℤˣ)
    (i : Fin (m - 1)) (h : lam + signedRoot e i = mu) :
    ∃ hm, ladderRung n e i lam mu h =
      homMk (s := weightObj n lam) (t := weightObj n mu) (rungsDiagram n (RatFunc ℚ) [(e, (i : ℕ))]
          (labels lam))
        hm := by
  have he : rungsDiagram n (RatFunc ℚ) [(e, (i : ℕ))] (labels lam) = rungAt n (RatFunc ℚ) e i
      (labels lam) := mul_one _
  rw [he]
  by_cases hm : IsBounded n mu
  · have hd : rungDiagram n 1 e i lam = rungAt n (RatFunc ℚ) e i (labels lam) := by
      have hi := i.isLt
      rw [rungDiagram, rungAt, getD_labels _ _ (by omega), getD_labels _ _ (by omega)]
      rfl
    refine ⟨hd ▸ rungDiagram_mem n 1 e i (by simpa using h) hl hm, ?_⟩
    rw [ladderRung, ladderPower, dif_pos ⟨hl, hm⟩]
    exact homMk_congr hd
  · refine ⟨by rw [rungAt_eq_zero n hl hm h]; exact zero_mem _, ?_⟩
    rw [ladderRung, ladderPower, dif_neg fun hb => hm hb.2]
    exact (Hom₂.mk_zero (R := allRelations (relations n Udot.indeterminate))).symm.trans
      (homMk_congr (rungAt_eq_zero n hl hm h).symm)

/-- The composite of the ladder of a generator and a morphism given by a diagram. -/
theorem exists_ladderRung_comp_eq {lam mu nu : Fin m → ℤ} (hl : IsBounded n lam) (e : ℤˣ)
    (i : Fin (m - 1)) (h : lam + signedRoot e i = mu) (w : List (ℤˣ × ℕ))
    (f : weightObj n mu ⟶ weightObj n nu)
    (hf : IsBounded n mu → ∃ hd, f = homMk (rungsDiagram n (RatFunc ℚ) w (labels mu)) hd) :
    ∃ hm, ladderRung n e i lam mu h ≫ f =
      homMk (s := weightObj n lam) (t := weightObj n nu)
        (rungsDiagram n (RatFunc ℚ) ((e, (i : ℕ)) :: w) (labels lam)) hm := by
  obtain ⟨hm₁, e₁⟩ := exists_ladderRung_eq n hl e i h
  have he : rungsDiagram n (RatFunc ℚ) [(e, (i : ℕ))] (labels lam) = rungAt n (RatFunc ℚ) e i
      (labels lam) := mul_one _
  by_cases hm : IsBounded n mu
  · obtain ⟨hd, rfl⟩ := hf hm
    have hw : rungsDiagram n (RatFunc ℚ) ((e, (i : ℕ)) :: w) (labels lam) =
        rungsDiagram n (RatFunc ℚ) [(e, (i : ℕ))] (labels lam) * rungsDiagram n (RatFunc ℚ) w
            (labels mu) := by
      rw [he, labels_add n hl h]
      rfl
    refine ⟨hw ▸ mul_mem_cells hm₁ hd, ?_⟩
    rw [e₁]
    exact (homMk_congr hw).symm
  · have hz : rungsDiagram n (RatFunc ℚ) ((e, (i : ℕ)) :: w) (labels lam) = 0 := by
      change rungAt n (RatFunc ℚ) e i (labels lam) * _ = 0
      rw [rungAt_eq_zero n hl hm h, zero_mul]
    refine ⟨by rw [hz]; exact zero_mem _, ?_⟩
    rw [ladderRung, ladderPower, dif_neg fun hb => hm hb.2, Limits.zero_comp]
    exact (Hom₂.mk_zero (R := allRelations (relations n Udot.indeterminate))).symm.trans
        (homMk_congr hz.symm)

/-- Two ladders of generators in a row. -/
theorem exists_ladderRung_two {lam mu nu : Fin m → ℤ} (hl : IsBounded n lam) {e e' : ℤˣ}
    {i i' : Fin (m - 1)} (h : lam + signedRoot e i = mu) (h' : mu + signedRoot e' i' = nu) :
    ∃ hm, ladderRung n e i lam mu h ≫ ladderRung n e' i' mu nu h' =
      homMk (s := weightObj n lam) (t := weightObj n nu)
        (rungsDiagram n (RatFunc ℚ) [(e, (i : ℕ)), (e', (i' : ℕ))] (labels lam)) hm :=
  exists_ladderRung_comp_eq n hl e i h _ _ fun hm => exists_ladderRung_eq n hm e' i' h'

/-- Three ladders of generators in a row. -/
theorem exists_ladderRung_three {lam mu nu xi : Fin m → ℤ} (hl : IsBounded n lam)
    {e e' e'' : ℤˣ} {i i' i'' : Fin (m - 1)} (h : lam + signedRoot e i = mu)
    (h' : mu + signedRoot e' i' = nu) (h'' : nu + signedRoot e'' i'' = xi) :
    ∃ hm, ladderRung n e i lam mu h ≫ ladderRung n e' i' mu nu h' ≫
        ladderRung n e'' i'' nu xi h'' =
      homMk (s := weightObj n lam) (t := weightObj n xi)
        (rungsDiagram n (RatFunc ℚ) [(e, (i : ℕ)), (e', (i' : ℕ)), (e'', (i'' : ℕ))] (labels lam))
            hm :=
  exists_ladderRung_comp_eq n hl e i h _ _ fun hm => exists_ladderRung_two n hm h' h''

/-- Diagrams that give the same web give the same morphism between weights. -/
theorem homMk_eq_of_diagEq {lam nu : Fin m → ℤ} {x y : List (signature n).Colour}
    {d d' : (signature n).Diagram (RatFunc ℚ)} (hx : labelWord n (labels lam) = x)
    (hy : labelWord n (labels nu) = y) (h : DiagEq (relations n Udot.indeterminate) x y d d') {hd
        hd'} :
    (homMk d hd : weightObj n lam ⟶ weightObj n nu) = homMk d' hd' := by
  subst hx hy
  exact h.mk_eq

/-- `(E_i F_i - F_i E_i) 1_lam = [⟨h_i, lam⟩] 1_lam` on ladders. -/
theorem ladderRung_commutator {lam mu mu' : Fin m → ℤ} (hl : IsBounded n lam)
    (i : Fin (m - 1)) (h₁ : lam + signedRoot (-1) i = mu) (h₁' : mu + signedRoot 1 i = lam)
    (h₂ : lam + signedRoot 1 i = mu') (h₂' : mu' + signedRoot (-1) i = lam) :
    ladderRung n (-1) i lam mu h₁ ≫ ladderRung n 1 i mu lam h₁' -
        ladderRung n 1 i lam mu' h₂ ≫ ladderRung n (-1) i mu' lam h₂' =
      qInt Udot.indeterminate ((ReductiveDatum.gl m).coroot i lam) • 𝟙 (weightObj n lam) := by
  obtain ⟨m₁, e₁⟩ := exists_ladderRung_two n hl h₁ h₁'
  obtain ⟨m₂, e₂⟩ := exists_ladderRung_two n hl h₂ h₂'
  rw [e₁, e₂, sub_eq_iff_eq_add']
  have hi := i.isLt
  have ha := hl ⟨i, by omega⟩
  have hb := hl ⟨i + 1, by omega⟩
  have hc := labels_eq_cut₂ lam i (by omega)
  have hP : ((labels lam).take i).length = i := by simp [labels]; omega
  have key := rungsDiagram_switch Udot.indeterminate (n := n) (K := (RatFunc ℚ)) ((labels lam).take
      i)
    ((labels lam).drop (i + 2)) (a := (lam ⟨i, by omega⟩).toNat)
    (b := (lam ⟨i + 1, by omega⟩).toNat) (by omega) (by omega)
  rw [hP, ← hc] at key
  have hv : ((lam ⟨i, by omega⟩).toNat : ℤ) - (lam ⟨i + 1, by omega⟩).toNat =
      (ReductiveDatum.gl m).coroot i lam := by
    simp [ReductiveDatum.gl, ha.1, hb.1]
  rw [hv] at key
  exact homMk_eq_of_diagEq n rfl rfl key (hd' := add_mem m₂ (Submodule.smul_mem _ _
    (one_mem_webSpan rfl)))

/-- The labels of the weight of a path of two rungs that stays bounded. -/
theorem labels_two {lam mu nu : Fin m → ℤ} (hl : IsBounded n lam) (hm : IsBounded n mu)
    {e e' : ℤˣ} {i i' : Fin (m - 1)} (h : lam + signedRoot e i = mu)
    (h' : mu + signedRoot e' i' = nu) :
    labels nu = shiftWord [(e, (i : ℕ)), (e', (i' : ℕ))] (labels lam) := by
  simp only [shiftWord, ← labels_add n hl h, ← labels_add n hm h']

/-- An intermediate weight of two rungs that do not work against each other is bounded. -/
theorem isBounded_mid {lam mu nu : Fin m → ℤ} (hl : IsBounded n lam) (hn : IsBounded n nu)
    {e e' : ℤˣ} {i i' : Fin (m - 1)} (h : lam + signedRoot e i = mu)
    (h' : mu + signedRoot e' i' = nu)
    (hsign : ∀ a, 0 ≤ signedRoot e i a * signedRoot e' i' a) : IsBounded n mu := fun a => by
  have h1 : mu a = lam a + signedRoot e i a := by rw [← h]; rfl
  have h2 : nu a = mu a + signedRoot e' i' a := by rw [← h']; rfl
  have := hl a
  have := hn a
  rcases mul_nonneg_iff.1 (hsign a) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- Rungs at different nodes of opposite signs, or at separated nodes, commute. -/
theorem ladderRung_commute_of_lt {lam mu mu' nu : Fin m → ℤ} (hl : IsBounded n lam)
    {e e' : ℤˣ} {i i' : Fin (m - 1)} (hlt : (i : ℕ) < i')
    (hee : (i' : ℕ) = i + 1 → e' = -e) (h₁ : lam + signedRoot e i = mu)
    (h₁' : mu + signedRoot e' i' = nu) (h₂ : lam + signedRoot e' i' = mu')
    (h₂' : mu' + signedRoot e i = nu) :
    ladderRung n e i lam mu h₁ ≫ ladderRung n e' i' mu nu h₁' =
      ladderRung n e' i' lam mu' h₂ ≫ ladderRung n e i mu' nu h₂' := by
  by_cases hn : IsBounded n nu
  swap
  · simp [ladderRung, ladderPower, hn]
  obtain ⟨m₁, e₁⟩ := exists_ladderRung_two n hl h₁ h₁'
  obtain ⟨m₂, e₂⟩ := exists_ladderRung_two n hl h₂ h₂'
  have hi' := i'.isLt
  have hsign : ∀ a, 0 ≤ signedRoot e i a * signedRoot e' i' a := fun a => by
    rw [signedRoot_apply, signedRoot_apply]
    split_ifs with h h' h'' <;> try omega
    all_goals rcases Int.units_eq_one_or e with rfl | rfl <;>
      simp [hee (by omega)]
  have hb := isBounded_mid n hl hn h₁ h₁' hsign
  have hb' := isBounded_mid n hl hn h₂ h₂' fun a => by rw [mul_comm]; exact hsign a
  rw [e₁, e₂]
  by_cases hj : (i' : ℕ) = i + 1
  · obtain rfl := hee hj
    have hP : ((labels lam).take i).length = i := by simp [labels]; omega
    have key := rungsDiagram_commute_near Udot.indeterminate (n := n) (K := (RatFunc ℚ)) ((labels
        lam).take i)
      ((labels lam).drop (i + 3)) (a := (lam ⟨i, by omega⟩).toNat)
      (b := (lam ⟨i + 1, by omega⟩).toNat) (c := (lam ⟨i + 2, by omega⟩).toNat)
      (by have := hl ⟨i + 1, by omega⟩; omega) e
    rw [hP, ← labels_eq_cut₃ lam i (by omega)] at key
    simp only [hj] at m₁ m₂ ⊢
    refine (homMk_eq_of_diagEq n rfl ?_ key).symm
    rw [labels_two n hl hb' h₂ h₂', hj]
  · have hP : ((labels lam).take i).length = i := by simp [labels]; omega
    obtain ⟨Q, hQ, hcut⟩ : ∃ Q : List ℕ, (i : ℕ) + 2 + Q.length = i' ∧
        labels lam = (labels lam).take i ++ (lam ⟨i, by omega⟩).toNat ::
          (lam ⟨i + 1, by omega⟩).toNat :: (Q ++ (lam ⟨i', by omega⟩).toNat ::
            (lam ⟨i' + 1, by omega⟩).toNat :: (labels lam).drop (i' + 2)) := by
      refine ⟨((labels lam).drop (i + 2)).take (i' - (i + 2)), by simp [labels]; omega, ?_⟩
      have hd : ((labels lam).drop (i + 2)).drop (i' - (i + 2)) =
          (lam ⟨i', by omega⟩).toNat :: (lam ⟨i' + 1, by omega⟩).toNat ::
            (labels lam).drop (i' + 2) := by
        have hl' : (labels lam).length = m := by simp [labels]
        rw [List.drop_drop, show (i : ℕ) + 2 + (i' - (i + 2)) = i' by omega,
          List.drop_eq_getElem_cons (show (i' : ℕ) < (labels lam).length by omega),
          List.drop_eq_getElem_cons (show (i' : ℕ) + 1 < (labels lam).length by omega)]
        simp [labels]
      rw [← hd, List.take_append_drop]
      exact labels_eq_cut₂ lam i (by omega)
    have key := rungsDiagram_commute_far Udot.indeterminate (n := n) (K := (RatFunc ℚ)) ((labels
        lam).take i) Q
      ((labels lam).drop (i' + 2)) e e' (lam ⟨i, by omega⟩).toNat (lam ⟨i + 1, by omega⟩).toNat
      (lam ⟨i', by omega⟩).toNat (lam ⟨i' + 1, by omega⟩).toNat
    rw [hP, hQ, ← hcut] at key
    exact homMk_eq_of_diagEq n rfl (by rw [labels_two n hl hb h₁ h₁']) key

/-- The quantum Serre relation of neighbouring nodes on ladders. -/
theorem ladderRung_serre {lam nu μ₁ ν₁ μ₂ ν₂ μ₃ ν₃ : Fin m → ℤ} (hl : IsBounded n lam) {e : ℤˣ}
    {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1)
    (a₁ : lam + signedRoot e j = μ₁) (b₁ : μ₁ + signedRoot e i = ν₁)
    (c₁ : ν₁ + signedRoot e i = nu)
    (a₂ : lam + signedRoot e i = μ₂) (b₂ : μ₂ + signedRoot e j = ν₂)
    (c₂ : ν₂ + signedRoot e i = nu)
    (a₃ : lam + signedRoot e i = μ₃) (b₃ : μ₃ + signedRoot e i = ν₃)
    (c₃ : ν₃ + signedRoot e j = nu) :
    ladderRung n e j lam μ₁ a₁ ≫ ladderRung n e i μ₁ ν₁ b₁ ≫ ladderRung n e i ν₁ nu c₁ +
        ladderRung n e i lam μ₃ a₃ ≫ ladderRung n e i μ₃ ν₃ b₃ ≫ ladderRung n e j ν₃ nu c₃ -
        qInt Udot.indeterminate 2 • (ladderRung n e i lam μ₂ a₂ ≫ ladderRung n e j μ₂ ν₂ b₂ ≫
          ladderRung n e i ν₂ nu c₂) = 0 := by
  by_cases hn : IsBounded n nu
  swap
  · have hz : ∀ (f : ℤˣ) (k : Fin (m - 1)) (x : Fin m → ℤ) (h : x + signedRoot f k = nu),
        ladderRung n f k x nu h = 0 := fun f k x h => dif_neg fun hb => hn hb.2
    simp [hz]
  obtain ⟨m₁, e₁⟩ := exists_ladderRung_three n hl a₁ b₁ c₁
  obtain ⟨m₂, e₂⟩ := exists_ladderRung_three n hl a₂ b₂ c₂
  obtain ⟨m₃, e₃⟩ := exists_ladderRung_three n hl a₃ b₃ c₃
  rw [e₁, e₂, e₃]
  have hi := i.isLt
  have hj := j.isLt
  have val : ∀ a, nu a = lam a + signedRoot e j a + signedRoot e i a + signedRoot e i a :=
    fun a => by rw [← c₁, ← b₁, ← a₁]; rfl
  simp only [signedRoot_apply] at val
  rcases hij with hji | hij
  · have hP : ((labels lam).take i).length = i := by simp [labels]; omega
    have key := rungsDiagram_serre_left Udot.indeterminate (n := n) (K := (RatFunc ℚ)) ((labels
        lam).take i)
      ((labels lam).drop (i + 3)) (a := (lam ⟨i, by omega⟩).toNat)
      (b := (lam ⟨i + 1, by omega⟩).toNat) (c := (lam ⟨i + 2, by omega⟩).toNat)
      (by have := hl ⟨i, by omega⟩; omega) (by have := hl ⟨i + 1, by omega⟩; omega) e
    rw [hP, ← labels_eq_cut₃ lam i (by omega)] at key
    simp only [hji] at m₁ m₂ m₃ ⊢
    refine (homMk_eq_of_diagEq n rfl ?_ key (hd := Submodule.sub_mem _ (add_mem m₁ m₃)
      (Submodule.smul_mem _ _ m₂)) (hd' := zero_mem _)).trans Hom₂.mk_zero
    congr 1
    rw [labels_eq_cut₃ nu i (by omega),
      take_labels_congr (lam := lam) fun a ha => by rw [val]; split_ifs <;> omega,
      drop_labels_congr (lam := lam) fun a ha => by rw [val]; split_ifs <;> omega]
    have h0 := val ⟨i, by omega⟩
    have h1 := val ⟨i + 1, by omega⟩
    have h2 := val ⟨i + 2, by omega⟩
    simp only [hji] at h0 h1 h2
    have := hl ⟨i, by omega⟩; have := hl ⟨i + 1, by omega⟩; have := hl ⟨i + 2, by omega⟩
    have := hn ⟨i, by omega⟩; have := hn ⟨i + 1, by omega⟩; have := hn ⟨i + 2, by omega⟩
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp at h0 h1 h2 ⊢ <;> omega
  · have hP : ((labels lam).take j).length = j := by simp [labels]; omega
    have key := rungsDiagram_serre_right Udot.indeterminate (n := n) (K := (RatFunc ℚ)) ((labels
        lam).take j)
      ((labels lam).drop (j + 3)) (a := (lam ⟨j, by omega⟩).toNat)
      (b := (lam ⟨j + 1, by omega⟩).toNat) (c := (lam ⟨j + 2, by omega⟩).toNat)
      (by
        have := hl ⟨j + 1, by omega⟩
        have h1 := val ⟨j + 1, by omega⟩
        have h0 := val ⟨j, by omega⟩
        have h2 := val ⟨j + 2, by omega⟩
        have := hn ⟨j + 2, by omega⟩
        have := hl ⟨j + 2, by omega⟩
        simp only [hij] at h2
        rcases Int.units_eq_one_or e with rfl | rfl <;> simp at h2 <;> omega)
      (by have := hl ⟨j + 1, by omega⟩; omega) (by have := hl ⟨j + 2, by omega⟩; omega) e
    rw [hP, ← labels_eq_cut₃ lam j (by omega)] at key
    simp only [hij] at m₁ m₂ m₃ ⊢
    refine (homMk_eq_of_diagEq n rfl ?_ key (hd := Submodule.sub_mem _ (add_mem m₁ m₃)
      (Submodule.smul_mem _ _ m₂)) (hd' := zero_mem _)).trans Hom₂.mk_zero
    congr 1
    rw [labels_eq_cut₃ nu j (by omega),
      take_labels_congr (lam := lam) fun a ha => by rw [val]; split_ifs <;> omega,
      drop_labels_congr (lam := lam) fun a ha => by rw [val]; split_ifs <;> omega]
    have h0 := val ⟨j, by omega⟩
    have h1 := val ⟨j + 1, by omega⟩
    have h2 := val ⟨j + 2, by omega⟩
    simp only [hij] at h0 h1 h2
    have := hl ⟨j, by omega⟩; have := hl ⟨j + 1, by omega⟩; have := hl ⟨j + 2, by omega⟩
    have := hn ⟨j, by omega⟩; have := hn ⟨j + 1, by omega⟩; have := hn ⟨j + 2, by omega⟩
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp at h0 h1 h2 ⊢ <;> omega

end FoamCat
