/-
Isomorphic words of divided powers in gl_m without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.CompletedComposition
import Canon.Lemmas.FoamCategories.Invariance.FarExchange
import Canon.Lemmas.FoamCategories.Invariance.GlExtremal
import Canon.Lemmas.FoamCategories.Invariance.KilledGl
import Canon.Lemmas.FoamCategories.Invariance.RungSlide
import Canon.Lemmas.FoamCategories.Invariance.WebTerms

/-!
# Words of divided powers up to isomorphism

Two words of divided powers of gl_m are related at a weight if their products there are
isomorphic once the weights that are not `n`-bounded are killed.  The relation is a congruence,
letters at distant nodes commute, a letter that undoes an extremal one cancels with it, and a rung
slides through two extremal transpositions.

## Main results

* `FoamCat.WordsIso`: the relation; `FoamCat.WordsIso.congr`: it is a congruence.
* `FoamCat.wordsIso_distant`: words at distant nodes commute.
* `FoamCat.wordsIso_pair`, `FoamCat.wordsIso_zero`: pairs and letters of exponent zero cancel.
* `FoamCat.wordsIso_slide_same`, `FoamCat.wordsIso_slide_opp`: the two slides of a rung.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace FoamCat

variable (k : Type u) [Field k] (n : ℕ) {m : ℕ}

/-- The product of divided powers of a word, without unbounded weights. -/
abbrev killedDividedPower (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + Udot.wtDiv (glRoot m) w = mu) :
    killedWeight (k := k) n lam ⟶ killedWeight n mu :=
  (toKilled (k := k) n lam mu).obj (glDividedPower w lam mu hw)

/-- The words `w` and `w'` change the weight `λ` in the same way and their products of divided
powers at `λ` are isomorphic without unbounded weights. -/
def WordsIso (lam : Fin m → ℤ) (w w' : List (ℤˣ × Fin (m - 1) × ℕ)) : Prop :=
  ∃ (mu : Fin m → ℤ) (hw : lam + Udot.wtDiv (glRoot m) w = mu)
    (hw' : lam + Udot.wtDiv (glRoot m) w' = mu),
    Nonempty (killedDividedPower k n w lam mu hw ≅ killedDividedPower k n w' lam mu hw')

variable {k n} {lam nu : Fin m → ℤ} {w w' w'' : List (ℤˣ × Fin (m - 1) × ℕ)}

/-- The weight changed by a concatenation. -/
theorem wtDiv_append_gl (u v : List (ℤˣ × Fin (m - 1) × ℕ)) :
    Udot.wtDiv (glRoot m) (u ++ v) = Udot.wtDiv (glRoot m) u + Udot.wtDiv (glRoot m) v := by
  simp [Udot.wtDiv]

namespace WordsIso

/-- A word is isomorphic to itself. -/
theorem refl (lam : Fin m → ℤ) (w : List (ℤˣ × Fin (m - 1) × ℕ)) : WordsIso k n lam w w :=
  ⟨_, rfl, rfl, ⟨Iso.refl _⟩⟩

/-- The relation is symmetric. -/
theorem symm : WordsIso k n lam w w' → WordsIso k n lam w' w :=
  fun ⟨mu, hw, hw', ⟨e⟩⟩ => ⟨mu, hw', hw, ⟨e.symm⟩⟩

/-- The isomorphism to any target weight. -/
theorem nonempty_iso (h : WordsIso k n lam w w') {mu : Fin m → ℤ}
    (hw : lam + Udot.wtDiv (glRoot m) w = mu) (hw' : lam + Udot.wtDiv (glRoot m) w' = mu) :
    Nonempty (killedDividedPower k n w lam mu hw ≅ killedDividedPower k n w' lam mu hw') := by
  obtain ⟨mu', hw₁, hw₁', e⟩ := h
  obtain rfl : mu' = mu := hw₁.symm.trans hw
  exact e

/-- Isomorphic words change the weight in the same way. -/
theorem wtDiv_eq (h : WordsIso k n lam w w') :
    Udot.wtDiv (glRoot m) w = Udot.wtDiv (glRoot m) w' := by
  obtain ⟨mu, hw, hw', -⟩ := h
  exact add_left_cancel (hw.trans hw'.symm)

/-- The relation is transitive. -/
theorem trans (h : WordsIso k n lam w w') (h' : WordsIso k n lam w' w'') :
    WordsIso k n lam w w'' := by
  obtain ⟨mu, hw, hw', ⟨e⟩⟩ := h
  have hw'' : lam + Udot.wtDiv (glRoot m) w'' = mu := by rw [← h'.wtDiv_eq]; exact hw'
  obtain ⟨e'⟩ := h'.nonempty_iso hw' hw''
  exact ⟨mu, hw, hw'', ⟨e ≪≫ e'⟩⟩

instance : @Trans (List (ℤˣ × Fin (m - 1) × ℕ)) _ _ (WordsIso k n lam) (WordsIso k n lam)
    (WordsIso k n lam) := ⟨trans⟩

end WordsIso

/-- The composite of two products is the product of the concatenation. -/
theorem nonempty_killedDividedPower_comp (w v : List (ℤˣ × Fin (m - 1) × ℕ))
    {lam mu nu : Fin m → ℤ} (hv : lam + Udot.wtDiv (glRoot m) v = mu)
    (hw : mu + Udot.wtDiv (glRoot m) w = nu) (hwv : lam + Udot.wtDiv (glRoot m) (w ++ v) = nu) :
    Nonempty (killedDividedPower k n v lam mu hv ≫ killedDividedPower k n w mu nu hw ≅
      killedDividedPower k n (w ++ v) lam nu hwv) :=
  (nonempty_glDividedPower_comp (k := k) w v hv hw hwv).map (toKilled (k := k) n lam nu).mapIso

/-- **Congruence.**  Isomorphic words may be exchanged inside a word. -/
theorem WordsIso.congr {u v : List (ℤˣ × Fin (m - 1) × ℕ)}
    (hnu : lam + Udot.wtDiv (glRoot m) v = nu) (h : WordsIso k n nu w w') :
    WordsIso k n lam (u ++ (w ++ v)) (u ++ (w' ++ v)) := by
  obtain ⟨kap, hw, hw', ⟨e⟩⟩ := h
  have hwv : ∀ {x : List (ℤˣ × Fin (m - 1) × ℕ)}, nu + Udot.wtDiv (glRoot m) x = kap →
      lam + Udot.wtDiv (glRoot m) (x ++ v) = kap := fun hx => by
    rw [wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot m) _), ← add_assoc, hnu, hx]
  have huv : ∀ {x : List (ℤˣ × Fin (m - 1) × ℕ)}, nu + Udot.wtDiv (glRoot m) x = kap →
      lam + Udot.wtDiv (glRoot m) (u ++ (x ++ v)) = kap + Udot.wtDiv (glRoot m) u := fun hx => by
    rw [wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot m) u), ← add_assoc, hwv hx]
  obtain ⟨a⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) w v hnu hw (hwv hw)
  obtain ⟨a'⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) w' v hnu hw' (hwv hw')
  obtain ⟨b⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) u (w ++ v) (hwv hw) rfl (huv hw)
  obtain ⟨b'⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) u (w' ++ v) (hwv hw') rfl
    (huv hw')
  exact ⟨_, huv hw, huv hw',
    ⟨b.symm ≪≫ whiskerRightIso (a.symm ≪≫ whiskerLeftIso _ e ≪≫ a') _ ≪≫ b'⟩⟩

/-- **Words at distant nodes commute.** -/
theorem wordsIso_distant (lam : Fin m → ℤ) (W V : List (ℤˣ × Fin (m - 1) × ℕ))
    (hWV : ∀ s ∈ W, ∀ t ∈ V, (s.2.1 : ℕ) + 2 ≤ t.2.1 ∨ (t.2.1 : ℕ) + 2 ≤ s.2.1) :
    WordsIso k n lam (V ++ W) (W ++ V) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  have hd : IsDistantSeq (glQ k m) (glCartan m) W V := by
    intro s hs t ht
    have h := hWV s hs t ht
    have hne : s.2.1 ≠ t.2.1 := fun e => by rw [e] at h; omega
    have h₁ : ¬ (t.2.1 : ℕ) = s.2.1 + 1 := by omega
    have h₂ : ¬ (s.2.1 : ℕ) = t.2.1 + 1 := by omega
    have hc : ∀ i j : Fin (m - 1), ¬ (j : ℕ) = i + 1 → ¬ (i : ℕ) = j + 1 → i ≠ j →
        (glCartan m).cartan i j = 0 := fun i j a b c => by
      simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply, c]
      omega
    exact ⟨⟨hne, by simp [glQ, glScalar, hne, h₁, h₂], by simp [glQ, glScalar, hne.symm, h₁, h₂]⟩,
      hc _ _ h₁ h₂ hne, hc _ _ h₂ h₁ hne.symm⟩
  set mu := lam + Udot.wtDiv (glRoot m) W with hmu
  set mu' := lam + Udot.wtDiv (glRoot m) V with hmu'
  set kap := mu + Udot.wtDiv (glRoot m) V with hkap
  have hW' : mu' + Udot.wtDiv (glRoot m) W = kap := by rw [hkap, hmu, hmu']; abel
  have hVW : lam + Udot.wtDiv (glRoot m) (V ++ W) = kap := by
    rw [wtDiv_append_gl, hkap, hmu]; abel
  have hWV' : lam + Udot.wtDiv (glRoot m) (W ++ V) = kap := by
    rw [wtDiv_append_gl, hkap, hmu]; abel
  obtain ⟨a⟩ := nonempty_glDividedPower_comp (k := k) V W hmu.symm hkap.symm hVW
  obtain ⟨b⟩ := nonempty_glDividedPower_comp (k := k) W V hmu'.symm hW' hWV'
  have hk : ∀ {ν : Fin m → ℤ} (P : GlCompletedHom (k := k) lam ν)
      (R : GlCompletedHom (k := k) ν kap),
      karoubiHComp P R = karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P R := fun P R =>
    Idempotents.Karoubi.ext rfl ((Category.comp_id _).trans
      ((hcomp₂_eq_matCompMap (k := k) _ _).trans (Category.id_comp _).symm))
  have e := farExchangeIso (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k) hd hmu.symm hkap.symm hmu'.symm hW' 0 0
    (c := glBubble k m)
  refine ⟨kap, hVW, hWV', ⟨(toKilled (k := k) n lam kap).mapIso (a.symm ≪≫ ?_ ≪≫ b)⟩⟩
  rw [hk, hk]
  exact eqToIso (congrArg₂ (karComp (B := Shifted (CategorifiedGl.Diagrams k m)))
      (U.dividedPower_eq_divPowObj _ _ _ _ W lam mu hmu.symm)
      (U.dividedPower_eq_divPowObj _ _ _ _ V mu kap hkap.symm)) ≪≫ e ≪≫
    eqToIso (congrArg₂ (karComp (B := Shifted (CategorifiedGl.Diagrams k m)))
      (U.dividedPower_eq_divPowObj _ _ _ _ V lam mu' hmu'.symm).symm
      (U.dividedPower_eq_divPowObj _ _ _ _ W mu' kap hW').symm)

/-- The weights that are killed. -/
abbrev unboundedWeights (n m : ℕ) : Set (Fin m → ℤ) := {nu | ¬ IsBounded n nu}

/-- A weight with a coordinate outside `0, …, n` is killed. -/
theorem mem_unboundedWeights {nu : Fin m → ℤ} (j : Fin m) (h : nu j < 0 ∨ (n : ℤ) < nu j) :
    nu ∈ unboundedWeights n m := fun hb => by
  have := hb j
  omega

/-- An isomorphism of unshifted products without unbounded weights relates the words. -/
theorem wordsIso_of_killed {mu : Fin m → ℤ}
    (hw : lam + Udot.wtDiv (glRoot m) w = mu) (hw' : lam + Udot.wtDiv (glRoot m) w' = mu)
    (e : Nonempty ((toKilled (k := k) n lam mu).obj (glDivPowObj (k := k) w lam mu hw 0) ≅
      (toKilled (k := k) n lam mu).obj (glDivPowObj (k := k) w' lam mu hw' 0))) :
    WordsIso k n lam w w' :=
  ⟨mu, hw, hw', e.map fun e => (toKilled (k := k) n lam mu).mapIso
      (eqToIso (glDividedPower_eq_glDivPowObj w lam mu hw)) ≪≫ e ≪≫
    (toKilled (k := k) n lam mu).mapIso
      (eqToIso (glDividedPower_eq_glDivPowObj w' lam mu hw').symm)⟩

/-- A word at a weight that is the identity by its multiplicity is the empty word. -/
theorem wordsIso_nil_of_multiplicity (w : List (ℤˣ × Fin (m - 1) × ℕ))
    (hw : lam + Udot.wtDiv (glRoot m) w = lam)
    (hmult : UnitSurvives k n lam →
      letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
        (glQ_isWeightedHomogeneous k)
      WordMultiplicity (glKilledUnit k n lam) (plainWord w)
        (w.map fun l => qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod) :
    WordsIso k n lam w [] := by
  have h₀ : lam + Udot.wtDiv (glRoot m) ([] : List (ℤˣ × Fin (m - 1) × ℕ)) = lam := by
    simp [Udot.wtDiv]
  obtain ⟨e⟩ := nonempty_killed_iso_of_wordMultiplicity (k := k)
    (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m) (C := glCartan m)
    (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
    (hQ := glQ_isWeightedHomogeneous k) (unboundedWeights n m) (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) w hw hmult
  obtain ⟨e'⟩ := nonempty_killed_iso_of_wordMultiplicity (k := k)
    (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m) (C := glCartan m)
    (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
    (hQ := glQ_isWeightedHomogeneous k) (unboundedWeights n m) (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) [] h₀ fun _ => by
      simpa [plainWord] using WordMultiplicity.nil (glKilledUnit k n lam)
  exact wordsIso_of_killed hw h₀ ⟨e ≪≫ e'.symm⟩

/-- **A letter of exponent zero is the empty word.** -/
theorem wordsIso_zero (lam : Fin m → ℤ) (e : ℤˣ) (i : Fin (m - 1)) :
    WordsIso k n lam [(e, i, 0)] [] :=
  wordsIso_nil_of_multiplicity _ (by simp [Udot.wtDiv]) fun _ => by
    simpa [plainWord, qFactorial] using WordMultiplicity.nil (glKilledUnit k n lam)

/-- **A pair cancels.**  If `ε ⟨h_i, λ⟩ = r` and `λ + ε α_i` is killed, then the pair
`E_{εi}^(r) E_{-εi}^(r)` is the empty word at `λ`. -/
theorem wordsIso_pair (e : ℤˣ) (i : Fin (m - 1)) (r : ℕ)
    (hr : (e : ℤ) * (ReductiveDatum.gl m).coroot i lam = r)
    (hbad : lam + (e : ℤ) • glRoot m i ∈ unboundedWeights n m) :
    WordsIso k n lam [(e, i, r), (-e, i, r)] [] := by
  refine wordsIso_nil_of_multiplicity _ (by simp [Udot.wtDiv]) fun h0 => ?_
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  let _ := completedLinear (k := k) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
    (c := glBubble k m) (C := glCartan m) (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (hQ0 := fun i => glQ_self k i) (hQ := glQ_isWeightedHomogeneous k) lam lam
  have := wordMultiplicity_replicate (glKilledUnit k n lam)
    (isTriangular_killed (k := k) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
      (c := glBubble k m) (C := glCartan m)
      (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
      (hQ := glQ_isWeightedHomogeneous k) (lam := lam) {nu | ¬ IsBounded n nu}
      (glQ_eq_rename_swap k) (isUnit_coeff_glQ k)) h0 e i
    (fun u hu s => by
      rw [mul_zero]
      refine HasMultiplicity.of_id_eq_zero (id_objectQuotient_eq_zero
        ⟨_, s, ⟨u, [(e, i)], rfl, ?_⟩, rfl⟩)
      simpa [wordAct_cons, act] using hbad) r
  rw [hr, prod_qInt_mul_qInt_sub] at this
  simpa [plainWord] using this

/-- The upper coordinate of a weight moved along a root grows. -/
theorem add_zsmul_glRoot_apply_left (lam : Fin m → ℤ) (a : ℤ) {i : Fin (m - 1)} {j : Fin m}
    (h : (j : ℕ) = i) : (lam + a • glRoot m i) j = lam j + a := by
  simp [glRoot, ReductiveDatum.gl, Pi.single_apply, Fin.ext_iff, h]

/-- The lower coordinate of a weight moved along a root falls. -/
theorem add_zsmul_glRoot_apply_right (lam : Fin m → ℤ) (a : ℤ) {i : Fin (m - 1)} {j : Fin m}
    (h : (j : ℕ) = i + 1) : (lam + a • glRoot m i) j = lam j - a := by
  simp [glRoot, ReductiveDatum.gl, Pi.single_apply, Fin.ext_iff, h, sub_eq_add_neg]

/-- The other coordinates of a weight moved along a root stay. -/
theorem add_zsmul_glRoot_apply_of_ne (lam : Fin m → ℤ) (a : ℤ) {i : Fin (m - 1)} {j : Fin m}
    (h : (j : ℕ) ≠ i) (h' : (j : ℕ) ≠ i + 1) : (lam + a • glRoot m i) j = lam j := by
  simp [glRoot, ReductiveDatum.gl, Fin.ext_iff, h, h']

/-- The height of a weight at a node is the difference of its two coordinates. -/
theorem coroot_apply_gl (lam : Fin m → ℤ) (i : Fin (m - 1)) {x y : Fin m} (hx : (x : ℕ) = i)
    (hy : (y : ℕ) = i + 1) : (ReductiveDatum.gl m).coroot i lam = lam x - lam y := by
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  simp only at hx hy
  subst hx hy
  simp [ReductiveDatum.gl]

/-- **A rung slides past two transpositions, towards the label.**  At a weight with the
coordinates `z + ε A`, `z + ε (b + r)`, `z` at three uprights, `z - ε` outside `0, …, n`, the
rung `E_{εQ}^(r)` after the passage of `z` is the passage after the rung `E_{εP}^(r)`. -/
theorem wordsIso_slide_same (e : ℤˣ) {p q : Fin (m - 1)} (hq : (q : ℕ) = p + 1) {z : ℤ}
    (hz : z - e < 0 ∨ (n : ℤ) < z - e) (A b r : ℕ)
    (h₀ : lam ⟨p, by omega⟩ = z + e * A) (h₁ : lam ⟨q, by omega⟩ = z + e * (b + r : ℕ))
    (h₂ : lam ⟨(q : ℕ) + 1, by omega⟩ = z) :
    WordsIso k n lam [(e, q, r), (-e, p, A), (-e, q, b + r)]
      [(-e, p, A + r), (-e, q, b), (e, p, r)] := by
  have hee : (e : ℤ) * e = 1 := by rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  have hh₂ : (e : ℤ) * (ReductiveDatum.gl m).coroot q lam = (b : ℤ) + r := by
    rw [coroot_apply_gl lam q (x := ⟨q, by omega⟩) (y := ⟨(q : ℕ) + 1, by omega⟩) rfl rfl, h₁, h₂]
    push_cast
    linear_combination ((b : ℤ) + r) * hee
  have hh₁ : (e : ℤ) * (ReductiveDatum.gl m).coroot p lam = (A : ℤ) - b - r := by
    rw [coroot_apply_gl lam p (x := ⟨p, by omega⟩) (y := ⟨q, by omega⟩) rfl hq, h₀, h₁]
    push_cast
    linear_combination ((A : ℤ) - b - r) * hee
  have hC : (glCartan m).cartan p q = -1 ∧ (glCartan m).cartan q p = -1 := by
    constructor <;>
      simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply,
        Fin.ext_iff, hq]
  set w := [(e, q, b), (e, p, A + r), (e, q, r), (-e, p, A), (-e, q, b + r)] with hw
  have hwt : Udot.wtDiv (glRoot m) w = Udot.wtDiv (glRoot m) [(e, p, r)] := by
    ext j
    simp [hw, Udot.wtDiv]
    ring
  have main : WordsIso k n lam w [(e, p, r)] := by
    have hw' : lam + Udot.wtDiv (glRoot m) w = lam + Udot.wtDiv (glRoot m) [(e, p, r)] := by
      rw [hwt]
    refine wordsIso_of_killed hw' rfl ?_
    refine nonempty_killed_iso_slide (k := k) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
      (c := glBubble k m) (C := glCartan m)
      (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
      (hQ := glQ_isWeightedHomogeneous k) (unboundedWeights n m) (glQ_eq_rename_swap k)
      (isUnit_coeff_glQ k) hC.1 hC.2 hh₂ hh₁ ?_ ?_ ?_ rfl hw'
    · refine mem_unboundedWeights ⟨(q : ℕ) + 1, by omega⟩ ?_
      rw [add_zsmul_glRoot_apply_right _ _ rfl, h₂]
      exact hz
    · refine mem_unboundedWeights ⟨(q : ℕ) + 1, by omega⟩ ?_
      rw [add_zsmul_glRoot_apply_right _ _ rfl,
        add_zsmul_glRoot_apply_of_ne _ _ (by simp; omega) (by simp; omega), h₂]
      exact hz
    · refine mem_unboundedWeights ⟨q, by omega⟩ ?_
      rw [sub_eq_add_neg, ← neg_smul, add_zsmul_glRoot_apply_right _ _ hq,
        add_zsmul_glRoot_apply_left _ _ rfl, h₁]
      rw [show z + (e : ℤ) * ((b + r : ℕ) : ℤ) + -((b : ℤ) * e) - ((r : ℤ) + 1) * e = z - e by
        push_cast; ring]
      exact hz
  set nu := lam + Udot.wtDiv (glRoot m) [(e, q, r), (-e, p, A), (-e, q, b + r)] with hnu
  have hν : nu = lam + (-((b : ℤ) * e)) • glRoot m q + (-((A : ℤ) * e)) • glRoot m p := by
    ext j
    simp [hnu, Udot.wtDiv]
    ring
  have c₁ : nu ⟨p, by omega⟩ = z := by
    rw [hν, add_zsmul_glRoot_apply_left _ _ rfl,
      add_zsmul_glRoot_apply_of_ne _ _ (by simp; omega) (by simp; omega), h₀]
    ring
  have c₂ : nu ⟨q, by omega⟩ = z + e * ((A + r : ℕ) : ℤ) := by
    rw [hν, add_zsmul_glRoot_apply_right _ _ hq, add_zsmul_glRoot_apply_left _ _ rfl, h₁]
    push_cast
    ring
  have c₃ : nu ⟨(q : ℕ) + 1, by omega⟩ = z + e * (b : ℤ) := by
    rw [hν, add_zsmul_glRoot_apply_of_ne _ _ (by simp; omega) (by simp; omega),
      add_zsmul_glRoot_apply_right _ _ rfl, h₂]
    ring
  -- the passage back and forth
  have back : WordsIso k n nu [(-e, p, A + r), (-e, q, b), (e, q, b), (e, p, A + r)] [] := by
    have inner : WordsIso k n (nu + Udot.wtDiv (glRoot m) [(e, p, A + r)])
        [(-e, q, b), (e, q, b)] [] := by
      have hμ : nu + Udot.wtDiv (glRoot m) [(e, p, A + r)] =
          nu + (((A + r : ℕ) : ℤ) * e) • glRoot m p := by
        simp [Udot.wtDiv]
      have d₂ : (nu + (((A + r : ℕ) : ℤ) * e) • glRoot m p) ⟨q, by omega⟩ = z := by
        rw [add_zsmul_glRoot_apply_right _ _ hq, c₂]
        ring
      have d₃ : (nu + (((A + r : ℕ) : ℤ) * e) • glRoot m p) ⟨(q : ℕ) + 1, by omega⟩ =
          z + e * (b : ℤ) := by
        rw [add_zsmul_glRoot_apply_of_ne _ _ (by simp; omega) (by simp; omega), c₃]
      rw [hμ]
      have := wordsIso_pair (k := k) (n := n)
        (lam := nu + (((A + r : ℕ) : ℤ) * e) • glRoot m p) (-e) q b ?_ ?_
      · simpa using this
      · rw [coroot_apply_gl _ q (x := ⟨q, by omega⟩) (y := ⟨(q : ℕ) + 1, by omega⟩) rfl rfl, d₂,
          d₃, Units.val_neg]
        linear_combination (b : ℤ) * hee
      · refine mem_unboundedWeights ⟨q, by omega⟩ ?_
        rw [add_zsmul_glRoot_apply_left _ _ rfl, d₂, Units.val_neg, ← sub_eq_add_neg]
        exact hz
    have outer : WordsIso k n nu [(-e, p, A + r), (e, p, A + r)] [] := by
      have := wordsIso_pair (k := k) (n := n) (lam := nu) (-e) p (A + r) ?_ ?_
      · simpa using this
      · rw [coroot_apply_gl _ p (x := ⟨p, by omega⟩) (y := ⟨q, by omega⟩) rfl hq, c₁, c₂,
          Units.val_neg]
        linear_combination ((A + r : ℕ) : ℤ) * hee
      · refine mem_unboundedWeights ⟨p, by omega⟩ ?_
        rw [add_zsmul_glRoot_apply_left _ _ rfl, c₁, Units.val_neg, ← sub_eq_add_neg]
        exact hz
    exact (WordsIso.congr (u := [(-e, p, A + r)]) (v := [(e, p, A + r)]) rfl inner).trans
      (by simpa using outer)
  calc [(e, q, r), (-e, p, A), (-e, q, b + r)]
    _ = [] ++ ([] ++ [(e, q, r), (-e, p, A), (-e, q, b + r)]) := rfl
    WordsIso k n lam _ ([] ++ ([(-e, p, A + r), (-e, q, b), (e, q, b), (e, p, A + r)] ++
        [(e, q, r), (-e, p, A), (-e, q, b + r)])) := WordsIso.congr hnu.symm back.symm
    _ = [(-e, p, A + r), (-e, q, b)] ++ (w ++ []) := by simp [hw]
    WordsIso k n lam _ ([(-e, p, A + r), (-e, q, b)] ++ ([(e, p, r)] ++ [])) :=
      WordsIso.congr (by simp [Udot.wtDiv]) main
    _ = [(-e, p, A + r), (-e, q, b), (e, p, r)] := rfl

/-- **A rung slides past two transpositions, away from the label.**  At a weight with the
coordinates `z + ε (a + r)`, `z + ε B`, `z` at three uprights, `z - ε` outside `0, …, n`, the rung
`E_{-εQ}^(r)` after the passage of `z` is the passage after the rung `E_{-εP}^(r)`. -/
theorem wordsIso_slide_opp (e : ℤˣ) {p q : Fin (m - 1)} (hq : (q : ℕ) = p + 1) {z : ℤ}
    (hz : z - e < 0 ∨ (n : ℤ) < z - e) (a B r : ℕ)
    (h₀ : lam ⟨p, by omega⟩ = z + e * (a + r : ℕ)) (h₁ : lam ⟨q, by omega⟩ = z + e * B)
    (h₂ : lam ⟨(q : ℕ) + 1, by omega⟩ = z) :
    WordsIso k n lam [(-e, q, r), (-e, p, a + r), (-e, q, B)]
      [(-e, p, a), (-e, q, B + r), (-e, p, r)] := by
  have hee : (e : ℤ) * e = 1 := by rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  set mu := lam + Udot.wtDiv (glRoot m) [(-e, p, a + r), (-e, q, B)] with hmu
  have hμ : mu = lam + (-((B : ℤ) * e)) • glRoot m q + (-(((a + r : ℕ) : ℤ) * e)) • glRoot m p := by
    ext j
    simp [hmu, Udot.wtDiv]
    ring
  have c₁ : mu ⟨p, by omega⟩ = z := by
    rw [hμ, add_zsmul_glRoot_apply_left _ _ rfl,
      add_zsmul_glRoot_apply_of_ne _ _ (by simp; omega) (by simp; omega), h₀]
    ring
  have c₂ : mu ⟨q, by omega⟩ = z + e * ((a + r : ℕ) : ℤ) := by
    rw [hμ, add_zsmul_glRoot_apply_right _ _ hq, add_zsmul_glRoot_apply_left _ _ rfl, h₁]
    ring
  have c₃ : mu ⟨(q : ℕ) + 1, by omega⟩ = z + e * (B : ℤ) := by
    rw [hμ, add_zsmul_glRoot_apply_of_ne _ _ (by simp; omega) (by simp; omega),
      add_zsmul_glRoot_apply_right _ _ rfl, h₂]
    ring
  have hh₂ : ((-e : ℤˣ) : ℤ) * (ReductiveDatum.gl m).coroot p mu = (a : ℤ) + r := by
    rw [coroot_apply_gl mu p (x := ⟨p, by omega⟩) (y := ⟨q, by omega⟩) rfl hq, c₁, c₂,
      Units.val_neg]
    push_cast
    linear_combination ((a : ℤ) + r) * hee
  have hh₁ : ((-e : ℤˣ) : ℤ) * (ReductiveDatum.gl m).coroot q mu = (B : ℤ) - a - r := by
    rw [coroot_apply_gl mu q (x := ⟨q, by omega⟩) (y := ⟨(q : ℕ) + 1, by omega⟩) rfl rfl, c₂, c₃,
      Units.val_neg]
    push_cast
    linear_combination ((B : ℤ) - a - r) * hee
  have hC : (glCartan m).cartan q p = -1 ∧ (glCartan m).cartan p q = -1 := by
    constructor <;>
      simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply,
        Fin.ext_iff, hq]
  set w := [(-e, p, a), (-e, q, B + r), (-e, p, r), (e, q, B), (e, p, a + r)] with hw
  have main : WordsIso k n mu w [(-e, q, r)] := by
    have hwt : mu + Udot.wtDiv (glRoot m) w = mu + Udot.wtDiv (glRoot m) [(-e, q, r)] := by
      ext j
      simp [hw, Udot.wtDiv]
      ring
    refine wordsIso_of_killed hwt rfl ?_
    have key := nonempty_killed_iso_slide (k := k) (h := (ReductiveDatum.gl m).coroot)
      (Q := glQ k m) (c := glBubble k m) (C := glCartan m) (e := -e) (a := B) (b := a) (r := r)
      (lam := mu) (mu := mu + Udot.wtDiv (glRoot m) [(-e, q, r)])
      (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
      (hQ := glQ_isWeightedHomogeneous k) (unboundedWeights n m) (glQ_eq_rename_swap k)
      (isUnit_coeff_glQ k) hC.1 hC.2 hh₂ hh₁ ?_ ?_ ?_ rfl (by simpa [hw] using hwt)
    · simp only [neg_neg] at key
      exact key
    · refine mem_unboundedWeights ⟨p, by omega⟩ ?_
      rw [add_zsmul_glRoot_apply_left _ _ rfl, c₁, Units.val_neg, ← sub_eq_add_neg]
      exact hz
    · refine mem_unboundedWeights ⟨p, by omega⟩ ?_
      rw [add_zsmul_glRoot_apply_left _ _ rfl,
        add_zsmul_glRoot_apply_of_ne _ _ (by simp; omega) (by simp; omega), c₁, Units.val_neg,
        ← sub_eq_add_neg]
      exact hz
    · refine mem_unboundedWeights ⟨q, by omega⟩ ?_
      rw [sub_eq_add_neg, ← neg_smul, add_zsmul_glRoot_apply_left _ _ rfl,
        add_zsmul_glRoot_apply_right _ _ hq, c₂, Units.val_neg]
      rw [show z + (e : ℤ) * ((a + r : ℕ) : ℤ) - -((a : ℤ) * -(e : ℤ)) +
        ((r : ℤ) + 1) * -(e : ℤ) = z - e by push_cast; ring]
      exact hz
  -- the passage and back
  have back : WordsIso k n lam
      [(e, q, B), (e, p, a + r), (-e, p, a + r), (-e, q, B)] [] := by
    have inner : WordsIso k n (lam + Udot.wtDiv (glRoot m) [(-e, q, B)])
        [(e, p, a + r), (-e, p, a + r)] [] := by
      have hν : lam + Udot.wtDiv (glRoot m) [(-e, q, B)] =
          lam + (-((B : ℤ) * e)) • glRoot m q := by
        simp [Udot.wtDiv]
      have d₁ : (lam + (-((B : ℤ) * e)) • glRoot m q) ⟨q, by omega⟩ = z := by
        rw [add_zsmul_glRoot_apply_left _ _ rfl, h₁]
        ring
      rw [hν]
      refine wordsIso_pair e p (a + r) ?_ ?_
      · rw [coroot_apply_gl _ p (x := ⟨p, by omega⟩) (y := ⟨q, by omega⟩) rfl hq, d₁,
          add_zsmul_glRoot_apply_of_ne _ _ (by simp; omega) (by simp; omega), h₀]
        linear_combination ((a + r : ℕ) : ℤ) * hee
      · refine mem_unboundedWeights ⟨q, by omega⟩ ?_
        rw [add_zsmul_glRoot_apply_right _ _ hq, d₁]
        exact hz
    have outer : WordsIso k n lam [(e, q, B), (-e, q, B)] [] := by
      refine wordsIso_pair e q B ?_ ?_
      · rw [coroot_apply_gl lam q (x := ⟨q, by omega⟩) (y := ⟨(q : ℕ) + 1, by omega⟩) rfl rfl,
          h₁, h₂]
        linear_combination (B : ℤ) * hee
      · refine mem_unboundedWeights ⟨(q : ℕ) + 1, by omega⟩ ?_
        rw [add_zsmul_glRoot_apply_right _ _ rfl, h₂]
        exact hz
    exact (WordsIso.congr (u := [(e, q, B)]) (v := [(-e, q, B)]) rfl inner).trans
      (by simpa using outer)
  calc [(-e, q, r), (-e, p, a + r), (-e, q, B)]
    _ = [] ++ ([(-e, q, r)] ++ [(-e, p, a + r), (-e, q, B)]) := rfl
    WordsIso k n lam _ ([] ++ (w ++ [(-e, p, a + r), (-e, q, B)])) :=
      WordsIso.congr hmu.symm main.symm
    _ = [(-e, p, a), (-e, q, B + r), (-e, p, r)] ++
        ([(e, q, B), (e, p, a + r), (-e, p, a + r), (-e, q, B)] ++ []) := by simp [hw]
    WordsIso k n lam _ ([(-e, p, a), (-e, q, B + r), (-e, p, r)] ++ ([] ++ [])) :=
      WordsIso.congr (by simp [Udot.wtDiv]) back
    _ = [(-e, p, a), (-e, q, B + r), (-e, p, r)] := rfl

end FoamCat

end
