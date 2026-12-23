import Canon.Lemmas.GarsideBaxter.DualArtin.SignedLift

/-!
# The lift of a reflection at a panel

A panel of a positive root `β` is a pair `(q, a)` with `q e_a = β`. A half cone is generic for `β`
when it contains `β` and `-β` and has exactly one of the two signs of every other root. Then the
conjugate of the generator of `a` by the lift of `q` is the same at every panel of `β`.

* `GarsideBaxter.HalfCone.IsGeneric`: generic half cones.
* `GarsideBaxter.panelLift`, `GarsideBaxter.rootLift`: the lift at a panel and of a root.
* `GarsideBaxter.rootLift_eq`: it does not depend on the panel.
* `GarsideBaxter.rootLift_simple_apply`: the effect of a generator.
-/

namespace GarsideBaxter

open CoxeterMatrix CoxeterSystem

/-- Adding the next letter to an alternating word. -/
theorem altWord_concat {B : Type*} (p q : B) (k : ℕ) :
    altWord p q (k + 1) = altWord p q k ++ [altLetter p q k] := by
  induction k generalizing p q with
  | zero => simp [altWord]
  | succ k ih => rw [altWord, ih, altWord, altLetter_succ]; rfl

/-- The letters of the reversed sequence. -/
theorem altLetter_altLetter {B : Type*} (x y : B) (k : ℕ) :
    altLetter (altLetter x y k) (altLetter y x k) k = x := by
  by_cases h : Even k <;> simp [altLetter, h]

variable {B : Type*} (M : CoxeterMatrix B)

/-- The inverse of the product of an alternating word is that of the reversed word. -/
theorem wordProd_altWord_inv (t a : B) (k : ℕ) :
    (M.toCoxeterSystem.wordProd (altWord t a k))⁻¹ =
      M.toCoxeterSystem.wordProd (altWord (altLetter a t k) (altLetter t a k) k) := by
  induction k generalizing t a with
  | zero => simp [altWord]
  | succ k ih =>
    rw [altWord_concat (altLetter a t (k + 1)), wordProd_append, altLetter_succ, altLetter_succ,
      ← ih, altWord, wordProd_cons, mul_inv_rev, M.toCoxeterSystem.inv_simple, wordProd_singleton,
      altLetter_altLetter]

namespace HalfCone

variable {M} [Fintype B] [DecidableEq B]

/-- A half cone is generic for `β` when it contains `β` and `-β` and exactly one of the two signs
of every other root. -/
structure IsGeneric (M : CoxeterMatrix B) (P : HalfCone B) (β : B → ℝ) : Prop where
  /-- The root belongs. -/
  mem : β ∈ P
  /-- The negative of the root belongs. -/
  neg_mem : -β ∈ P
  /-- The other roots are sided. -/
  sided : ∀ γ, IsRoot M γ → γ ≠ β → γ ≠ -β → P.Sided γ

/-- A generic half cone, moved. -/
theorem IsGeneric.moveCone {P : HalfCone B} {β : B → ℝ} (h : P.IsGeneric M β) (w : M.Group) :
    (GarsideBaxter.moveCone M w P).IsGeneric M (M.titsRepresentation w⁻¹ β) := by
  refine ⟨by simp [GarsideBaxter.moveCone, h.mem],
    by simp [GarsideBaxter.moveCone, h.neg_mem], fun γ hγ h1 h2 => ?_⟩
  rw [GarsideBaxter.moveCone, sided_pullback]
  refine h.sided _ (hγ.apply w) (fun e => h1 ?_) fun e => h2 ?_
  · rw [← e, Representation.inv_self_apply]
  · rw [← map_neg, ← e, Representation.inv_self_apply]

/-- The roots that the inverse of `q` makes negative are sided for a half cone generic for a root
that stays positive. -/
theorem IsGeneric.sided_of_nonpos {P : HalfCone B} {β γ : B → ℝ} (h : P.IsGeneric M β)
    (hβ : IsRoot M β) (hβ0 : 0 ≤ β) {q : M.Group} (hq : 0 ≤ M.titsRepresentation q⁻¹ β)
    (hγ : IsRoot M γ) (hγ0 : 0 ≤ γ) (hn : M.titsRepresentation q⁻¹ γ ≤ 0) : P.Sided γ := by
  refine h.sided γ hγ ?_ ?_
  · rintro rfl
    exact (hγ.apply q⁻¹).not_nonpos hq hn
  · rintro rfl
    exact hβ.not_nonpos hβ0 (neg_nonneg.1 hγ0)

end HalfCone

variable [Fintype B] [DecidableEq B]

/-- The lift at a panel `(q, a)`. -/
noncomputable def panelLift (P : HalfCone B) (q : M.Group) (a : B) : M.BraidGroup :=
  signedLift M P q * M.braidGenerator a * (signedLift M P q)⁻¹

open Classical in
/-- The lift of the reflection in a root, at a chosen panel. -/
noncomputable def rootLift (P : HalfCone B) (β : B → ℝ) : M.BraidGroup :=
  if h : IsRoot M β then panelLift M P h.choose h.choose_spec.choose else 1

variable {M}

/-- The lift of a word all of whose steps cross sided roots. -/
theorem signedLift_wordProd_of_sided (l : List B) (P : HalfCone B)
    (h : ∀ i : Fin l.length, P.Sided
      (M.titsRepresentation (M.toCoxeterSystem.wordProd (l.take i)) (Pi.single l[i] 1))) :
    signedLift M P (M.toCoxeterSystem.wordProd l) = signedWordLift M l P := by
  induction l generalizing P with
  | nil => simp [signedWordLift]
  | cons s l ih =>
    rw [wordProd_cons, M.toCoxeterSystem_simple,
      signedLift_simple_mul _ (by simpa using h ⟨0, by simp⟩), signedWordLift, ih]
    intro i
    have := h ⟨i + 1, by simp⟩
    simpa [moveCone, HalfCone.sided_pullback, wordProd_cons] using this

omit [Fintype B] [DecidableEq B] in
/-- The letters in the positions of an alternating word. -/
theorem getElem_altWord (p q : B) {k i : ℕ} (hi : i < (altWord p q k).length) :
    (altWord p q k)[i] = altLetter p q i ∧ (altWord p q k).take i = altWord p q i := by
  induction i generalizing p q k with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by rw [length_altWord] at hi; omega⟩
    simp [altWord]
  | succ i ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by rw [length_altWord] at hi; omega⟩
    have hi' : i < (altWord q p k).length := by simpa [altWord] using hi
    simp [altWord, altLetter_succ, ih q p hi']

/-- The move across a dihedral flat between two panels. -/
theorem panelLift_altWord {P : HalfCone B} {p q : B} (hpq : p ≠ q) {k : ℕ} (hk : k + 1 = M p q)
    (hP : P.IsGeneric M (Pi.single q 1)) :
    panelLift M P (M.toCoxeterSystem.wordProd (altWord p q k)) (altLetter p q k) =
      M.braidGenerator q := by
  have hne : ∀ i < k, dihedralRoot M p q i ≠ Pi.single q 1 ∧
      dihedralRoot M p q i ≠ -Pi.single q 1 := fun i hi => by
    have := dihedralCoeff_pos (M := M) hpq (n := i + 1) (by omega) (Or.inr (by omega))
    constructor <;> intro e <;> have he := congrFun e p <;>
      simp [dihedralRoot, hpq] at he <;> linarith
  have hroot : ∀ i, IsRoot M (dihedralRoot M p q i) := fun i => by
    rw [← titsRepresentation_altWord_single hpq]
    exact (isRoot_single M _).apply _
  have hmem : ∀ i < k, (dihedralRoot M p q i ∈ P ↔ Pi.single p 1 ∈ P) := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [dihedralRoot_zero hpq]
    have hb := dihedralCoeff_pos (M := M) hpq (n := i + 1) (by omega) (Or.inr (by omega))
    have hc := dihedralCoeff_pos (M := M) hpq hi0 (Or.inr (by omega))
    by_cases hp : Pi.single p 1 ∈ P
    · exact (P.add_smul_mem_iff hb hc (iff_of_true hp hP.mem))
    · refine iff_of_false (fun hγ => hp ((P.smul_mem_iff hb).1 ?_)) hp
      have := P.add_mem hγ (P.smul_mem hc hP.neg_mem)
      convert this using 1
      rw [dihedralRoot]; module
  have hsided : ∀ i : Fin (altWord p q k).length, P.Sided (M.titsRepresentation
      (M.toCoxeterSystem.wordProd ((altWord p q k).take i)) (Pi.single (altWord p q k)[i] 1)) := by
    rintro ⟨i, hi⟩
    simp only [Fin.getElem_fin, (getElem_altWord p q hi).1, (getElem_altWord p q hi).2,
      titsRepresentation_altWord_single hpq]
    rw [length_altWord] at hi
    exact hP.sided _ (hroot i) (hne i hi).1 (hne i hi).2
  have hrel := altProd_braidGenerator_comm M p q
  rw [← hk] at hrel
  have key := altProd_eq hrel
  rw [panelLift, signedLift_wordProd_of_sided _ P hsided, map_altLetter M.braidGenerator]
  set x := M.braidGenerator p
  set y := M.braidGenerator q
  by_cases hp : Pi.single p 1 ∈ P
  · rw [signedWordLift_altWord M M.braidGenerator M.braidGenerator p q P le_rfl fun i hi => by
      rw [if_pos hi, signedGenerator, if_pos]
      rw [moveCone, HalfCone.mem_pullback, titsRepresentation_altWord_single hpq]
      exact (hmem i hi).2 hp]
    simp only [Nat.sub_self, altProd_zero, mul_one]
    rw [mul_inv_eq_iff_eq_mul]
    have h1 : altProd x y 0 k * altLetter x y k = altProd x y 0 (k + 1) := by
      rw [altProd_succ_right, Nat.zero_add]
    have h2 : y * altProd x y 0 k = altProd x y 1 (k + 1) := by
      rw [altProd, altLetter_one, altProd_congr x y (i := 1 + 1) (j := 0) (by norm_num)]
    rw [h1, h2, key 0 1]
  · rw [signedWordLift_altWord M (fun a => (M.braidGenerator a)⁻¹)
      (fun a => (M.braidGenerator a)⁻¹) p q P le_rfl fun i hi => by
      rw [if_pos hi, signedGenerator, if_neg]
      rw [moveCone, HalfCone.mem_pullback, titsRepresentation_altWord_single hpq]
      exact mt (hmem i hi).1 hp]
    simp only [Nat.sub_self, altProd_zero, mul_one]
    rw [altProd_inv, inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul, Nat.zero_add]
    have h1 : altLetter x y k * altProd x y (k + 1) k = altProd x y k (k + 1) := by rw [altProd]
    have h2 : altProd x y (k + 1) k * y = altProd x y (k + 1) (k + 1) := by
      rw [altProd_succ_right, altLetter_congr x y (i := k + 1 + k) (j := 1) (by omega),
        altLetter_one]
    rw [h1, h2, key k (k + 1)]

/-- The lift at a panel of a basis vector is the generator. -/
theorem panelLift_eq_braidGenerator {z : M.Group} {a a' : B} {P : HalfCone B}
    (hz : M.titsRepresentation z (Pi.single a 1) = Pi.single a' 1)
    (hP : P.IsGeneric M (Pi.single a' 1)) :
    panelLift M P z a = M.braidGenerator a' := by
  induction hn : M.toCoxeterSystem.length z using Nat.strong_induction_on generalizing z a P with
  | _ n ih =>
    by_cases hz1 : z = 1
    · subst hz1
      have : a = a' := by
        by_contra hne
        simpa [hne] using congrFun hz a
      simp [panelLift, this]
    obtain ⟨t, ht⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one (inv_ne_one.2 hz1)
    have ha : ¬M.toCoxeterSystem.IsLeftDescent z⁻¹ a := fun h => by
      have := M.root_nonpos _ _ h a'
      simp [CoxeterMatrix.root, hz] at this
      linarith
    have hta : t ≠ a := fun h => ha (h ▸ ht)
    obtain ⟨k, w', hw, hlen, hw't, hw'a⟩ := M.exists_altWord_prefix z⁻¹ t a ha
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [altWord, wordProd_nil, one_mul] at hw
      exact hw't (hw ▸ ht)
    have hkm : M a t = 0 ∨ k < M a t := by
      by_contra hc
      obtain ⟨h0, hle⟩ := not_or.1 hc
      exact ha (M.isLeftDescent_of_altWord_prefix _ w' a t k h0 (not_lt.1 hle) hw hlen)
    set p := altLetter a t k with hp
    set q := altLetter t a k with hq
    have hpq : p ≠ q := by
      by_cases he : Even k <;> simp [hp, hq, altLetter, he, hta, hta.symm]
    have hM : M p q = M a t := by
      by_cases he : Even k <;> simp [hp, hq, altLetter, he, M.symmetric t a]
    have hlast : altLetter p q k = a := altLetter_altLetter a t k
    have hz' : z = w'⁻¹ * M.toCoxeterSystem.wordProd (altWord p q k) := by
      rw [← inv_inv z, hw, mul_inv_rev, wordProd_altWord_inv]
    rw [← hM] at hkm
    have hu : 0 ≤ M.titsRepresentation w'⁻¹ (Pi.single p 1) ∧
        0 ≤ M.titsRepresentation w'⁻¹ (Pi.single q 1) := by
      by_cases he : Even k <;> simp only [hp, hq, altLetter, he, if_true, if_false] <;>
        constructor <;> exact M.root_nonneg w' _ (by assumption)
    have hroot := titsRepresentation_altWord_single (M := M) hpq k
    rw [hlast] at hroot
    rw [hz', map_mul, Module.End.mul_apply, hroot, dihedralRoot, map_add, map_smul,
      map_smul] at hz
    have hbk := dihedralCoeff_pos (M := M) hpq (Nat.pos_of_ne_zero hk0) hkm
    have hmk : k + 1 = M p q := by
      by_contra hne
      have hb := dihedralCoeff_pos (M := M) hpq (n := k + 1) (by omega) (by omega)
      have hzero : ∀ r ≠ a', M.titsRepresentation w'⁻¹ (Pi.single p 1) r = 0 ∧
          M.titsRepresentation w'⁻¹ (Pi.single q 1) r = 0 := fun r hr => by
        have h := congrFun hz r
        simp [hr] at h
        have h1 := mul_nonneg hb.le (hu.1 r)
        have h2 := mul_nonneg hbk.le (hu.2 r)
        exact ⟨(mul_eq_zero_iff_left hb.ne').1 (by linarith),
          (mul_eq_zero_iff_left hbk.ne').1 (by linarith)⟩
      have heq : ∀ r, (∀ i ≠ a', M.titsRepresentation w'⁻¹ (Pi.single r 1) i = 0) →
          0 ≤ M.titsRepresentation w'⁻¹ (Pi.single r 1) →
          M.titsRepresentation w'⁻¹ (Pi.single r 1) = Pi.single a' 1 := fun r h0 h1 => by
        have hv : M.titsRepresentation w'⁻¹ (Pi.single r 1) =
            M.titsRepresentation w'⁻¹ (Pi.single r 1) a' • Pi.single a' 1 := funext fun i => by
          by_cases hi : i = a'
          · subst hi; simp
          · simp [h0 i hi, hi]
        refine ((isRoot_single M a').eq_or_eq_neg_of_smul ((isRoot_single M r).apply _)
          hv).resolve_right fun e => ?_
        have := h1 a'
        simp [e] at this
        linarith
      have := (heq p (fun i hi => (hzero i hi).1) hu.1).trans
        (heq q (fun i hi => (hzero i hi).2) hu.2).symm
      have := congrArg (M.titsRepresentation w') this
      simp only [Representation.self_inv_apply] at this
      simpa [hpq] using congrFun this p
    have hb0 : dihedralCoeff M p q (k + 1) = 0 := by
      have := dihedralCoeff_sub (M := M) (s := p) (t := q) (by omega) (n := 0) (by omega)
      rwa [Nat.sub_zero, dihedralCoeff_zero, ← hmk] at this
    have hb1 : dihedralCoeff M p q k = 1 := by
      have := dihedralCoeff_sub (M := M) (s := p) (t := q) (by omega) (n := 1) (by omega)
      rwa [dihedralCoeff_one hpq, ← hmk, Nat.add_sub_cancel] at this
    rw [hb0, hb1, zero_smul, zero_add, one_smul] at hz
    have hlt : M.toCoxeterSystem.length w'⁻¹ < n := by
      rw [← hn, ← M.toCoxeterSystem.length_inv z, M.toCoxeterSystem.length_inv w', hlen]
      omega
    have hP' : (moveCone M w'⁻¹ P).IsGeneric M (Pi.single q 1) := by
      convert hP.moveCone w'⁻¹ using 1
      rw [← hz, inv_inv, Representation.self_inv_apply]
    have hmul : signedLift M P z = signedLift M P w'⁻¹ *
        signedLift M (moveCone M w'⁻¹ P) (M.toCoxeterSystem.wordProd (altWord p q k)) := by
      rw [hz']
      refine signedLift_mul _ fun γ hγ h0 hneg =>
        hP.sided_of_nonpos (isRoot_single M a') (by simp [Pi.single_nonneg]) ?_ hγ h0 hneg
      rw [← hz, Representation.inv_self_apply]
      simp [Pi.single_nonneg]
    rw [← ih _ hlt hz hP rfl, panelLift, panelLift, ← panelLift_altWord hpq hmk hP', panelLift,
      hlast, hmul]
    group

/-- **The lift of a root does not depend on the panel.** -/
theorem rootLift_eq {P : HalfCone B} {β : B → ℝ} (hP : P.IsGeneric M β) (hβ0 : 0 ≤ β)
    {q : M.Group} {a : B} (h : M.titsRepresentation q (Pi.single a 1) = β) :
    rootLift M P β = panelLift M P q a := by
  have hβ : IsRoot M β := ⟨q, a, h⟩
  rw [rootLift, dif_pos hβ]
  obtain ⟨q', a', hq', e⟩ : ∃ q' a', M.titsRepresentation q' (Pi.single a' 1) = β ∧
      panelLift M P hβ.choose hβ.choose_spec.choose = panelLift M P q' a' :=
    ⟨_, _, hβ.choose_spec.choose_spec, rfl⟩
  rw [e]
  have hz : M.titsRepresentation (q⁻¹ * q') (Pi.single a' 1) = Pi.single a 1 := by
    rw [map_mul, Module.End.mul_apply, hq', ← h, Representation.inv_self_apply]
  have hq : M.titsRepresentation q⁻¹ β = Pi.single a 1 := by
    rw [← h, Representation.inv_self_apply]
  have hgen := panelLift_eq_braidGenerator hz (hq ▸ hP.moveCone q)
  have hmul := signedLift_mul (P := P) (u := q) (q⁻¹ * q') fun γ hγ h0 hneg =>
    hP.sided_of_nonpos hβ hβ0 (by simp [hq, Pi.single_nonneg]) hγ h0 hneg
  rw [mul_inv_cancel_left] at hmul
  rw [panelLift, panelLift, ← hgen, panelLift, hmul]
  group

/-- The lift of a basis vector. -/
theorem rootLift_single {P : HalfCone B} {a : B} (hP : P.IsGeneric M (Pi.single a 1)) :
    rootLift M P (Pi.single a 1) = M.braidGenerator a := by
  rw [rootLift_eq hP (by simp [Pi.single_nonneg]) (q := 1) (a := a) (by simp)]
  simp [panelLift]

/-- A generator other than the reflection itself conjugates the lift of a root. -/
theorem rootLift_simple_apply {P : HalfCone B} {β : B → ℝ} {s : B} (hP : P.IsGeneric M β)
    (hβ : IsRoot M β) (hβ0 : 0 ≤ β) (hs : β ≠ Pi.single s 1) :
    rootLift M P β = signedGenerator M P s *
      rootLift M (moveCone M (M.simple s) P) (M.titsRepresentation (M.simple s) β) *
        (signedGenerator M P s)⁻¹ := by
  have hinv : (M.simple s)⁻¹ = M.simple s := by simpa using M.toCoxeterSystem.inv_simple s
  obtain ⟨q, a, hqa⟩ := hβ.apply (M.simple s)
  have hsided : P.Sided (Pi.single s 1) :=
    hP.sided _ (isRoot_single M s) (Ne.symm hs) fun e => by
      have := hβ0 s
      rw [← neg_eq_iff_eq_neg.2 e, Pi.neg_apply, Pi.single_eq_same, Pi.zero_apply] at this
      linarith
  have hq : M.titsRepresentation (M.simple s * q) (Pi.single a 1) = β := by
    rw [map_mul, Module.End.mul_apply, hqa]
    simpa [hinv] using M.titsRepresentation.self_inv_apply (M.simple s) β
  have hP' : (moveCone M (M.simple s) P).IsGeneric M (M.titsRepresentation (M.simple s) β) := by
    simpa only [hinv] using hP.moveCone (M.simple s)
  rw [rootLift_eq hP hβ0 hq, rootLift_eq hP' (hβ.nonneg_simple_apply hβ0 hs) hqa, panelLift,
    panelLift, signedLift_simple_mul q hsided]
  group

end GarsideBaxter
