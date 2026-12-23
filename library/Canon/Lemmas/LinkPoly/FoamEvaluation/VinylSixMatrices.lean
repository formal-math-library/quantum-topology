/-
The local coefficients of the six-valent maps.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylPlaced

/-!
# Coefficients of the six-valent maps

At one kind of choice with equal colours the six-valent maps have no coefficients: there the
value of an image is its value at a choice with an equal letter, where invariant elements vanish.
So the coefficients describe the maps on invariant elements only, still below any letters.

* `GlFoam.Vinyl.HasClosedMatrix`, `GlFoam.Vinyl.HasClosedMatrix.hasValueMatrix`,
  `GlFoam.Vinyl.Placed.hasClosedMatrix`: such coefficients.
* `GlFoam.Vinyl.sixMatrix`, `GlFoam.Vinyl.hasClosedMatrix_braid`,
  `GlFoam.Vinyl.hasClosedMatrix_braidBack`: those of the six-valent maps.
-/

open MvPolynomial

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace Vinyl

variable {N k : ℕ} {v v' : List ℕ}

/-- At every choice without equal letters the value of an image is given by the coefficients, or
it is the value at a choice with an equal letter and the coefficients vanish. -/
def HasClosedMatrix (f : bottSamelson k v →ₗ[Sides k] bottSamelson k v')
    (L : (Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)) :
    Prop :=
  ∀ (y : Fin k → Fin N) (bs' : List Bool), bs'.length = v'.length → ¬ HasEqualLetter v' y bs' →
    (∀ m, wordEval v' (levelPoint y) bs' (f m) =
      ∑ bs ∈ boolLists v.length, L y bs' bs * wordEval v (levelPoint y) bs m) ∨
    (∀ bs, L y bs' bs = 0) ∧ ∃ bs'', HasEqualLetter v' y bs'' ∧
      ∀ m, wordEval v' (levelPoint y) bs' (f m) = wordEval v' (levelPoint y) bs'' (f m)

namespace HasClosedMatrix

variable {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'}
  {L : (Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)}

/-- On invariant elements the coefficients give the values. -/
theorem hasValueMatrix (hf : HasClosedMatrix f L) : HasValueMatrix f L := by
  intro y bs' hlen hne m
  rcases hf y bs' hlen hne with h | ⟨hL, bs'', he, hval⟩
  · exact h m.1
  · rw [hval, wordEval_eq_zero_of_mem_invariants v' _ bs''
      (.inr ((hasEqualLetter_levelPoint v' y bs'').2 he)) (map_mem_invariants f m.2)]
    simp [hL]

/-- The coefficients pass below one more letter. -/
theorem cons {a : ℕ} (h : a + 1 < k) (hf : HasClosedMatrix f L) :
    HasClosedMatrix (consMap h f) (consMatrix a L) := by
  intro y bs' hlen hne
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  simp only [HasEqualLetter, List.headD_cons, List.tail_cons, not_or] at hne
  rcases hf _ t (by simpa using hlen) hne.2 with hf' | ⟨hL, t', he, hval⟩
  · refine .inl fun m => ?_
    rw [wordEval_consMap h, List.length_cons, sum_boolLists_succ, Fintype.sum_bool]
    simp only [thickEval_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      List.headD_cons, List.tail_cons, levelPoint_crossLevel, hf', consMatrix,
      wordEval_cons v h, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bs _ => ?_
    cases b <;> simp <;> ring
  · refine .inr ⟨fun bs => ?_, b :: t', .inr (by simpa using he), fun m => ?_⟩
    · simp [consMatrix, hL]
    · simp only [wordEval_consMap h, List.headD_cons, List.tail_cons, levelPoint_crossLevel,
        thickEval_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hval]

end HasClosedMatrix

/-- A placed map has the coefficients below the letters above it. -/
theorem Placed.hasClosedMatrix {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'}
    {w w' : List ℕ} {g : bottSamelson k w →ₗ[Sides k] bottSamelson k w'} (hg : Placed f g)
    {L : (Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hf : HasClosedMatrix f L) {u : List ℕ} (hu : w = u ++ v) :
    HasClosedMatrix g (prefixMatrix u L) := by
  induction hg generalizing u with
  | here =>
    obtain rfl : u = [] := by simpa using hu
    exact hf
  | @cons a h w w' g hg' ih =>
    obtain ⟨u', hu', -⟩ := hg'.exists_prefix (N := N)
    obtain rfl : u = a :: u' := List.append_cancel_right (hu.symm.trans (by rw [hu']; rfl))
    exact (ih hu').cons h

/-- The coefficients of a six-valent map from those at the choices with a straight middle edge. -/
noncomputable def sixMatrix (A B : (Fin k → Fin N) → FractionRing (MvPolynomial (Fin N) ℚ))
    (y : Fin k → Fin N) :
    List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)
  | false :: false :: false :: t, bs | true :: false :: true :: t, bs =>
    (if bs = false :: false :: false :: t then A y else 0) -
      if bs = true :: false :: true :: t then B y else 0
  | false :: true :: false :: t, bs =>
    (if bs = false :: false :: true :: t then A y else 0) -
      if bs = true :: false :: false :: t then B y else 0
  | true :: false :: false :: t, bs | false :: false :: true :: t, bs =>
    if bs = false :: true :: false :: t then 1 else 0
  | true :: true :: false :: t, bs => if bs = false :: true :: true :: t then 1 else 0
  | false :: true :: true :: t, bs => if bs = true :: true :: false :: t then 1 else 0
  | true :: true :: true :: t, bs => if bs = true :: true :: true :: t then 1 else 0
  | _, _ => 0

section

variable {i j l : Fin k} {M : Bimodule k} {K : Type*} [CommRing K] [Algebra ℚ K] {φ : M →+ K}
  {y z : Fin k → K}

/-- The image of the six-valent map has one value where the outer letters are alike and the
middle one is straight. -/
theorem thickEval_braid_outer_eq (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hφ : IsPointEval φ y z) (m : thick i j (thick j l (thick i j M))) :
    thickEval j l y (thickEval i j (y ∘ Equiv.swap j l) (thickEval j l (y ∘ Equiv.swap j l) φ))
        (braidMap i j l M hij hjl hil m) =
      thickEval j l y (thickEval i j y (thickEval j l y φ)) (braidMap i j l M hij hjl hil m) := by
  simp only [braidMap, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
    thick.fst_mk, thick.snd_mk, map_add, map_sub, map_neg, hφ _ _, aeval_X, Sum.elim_inl,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij hil]
  ring

omit [Algebra ℚ K] in
/-- So has the image of the map back. -/
theorem thickEval_braidBack_outer_eq (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (m : thick j l (thick i j (thick j l M))) :
    thickEval i j y (thickEval j l (y ∘ Equiv.swap i j) (thickEval i j (y ∘ Equiv.swap i j) φ))
        (braidMapBack i j l M hij hjl hil m) =
      thickEval i j y (thickEval j l y (thickEval i j y φ))
        (braidMapBack i j l M hij hjl hil m) := by
  simp only [braidMapBack, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
    thick.fst_mk, thick.snd_mk, map_add, map_sub, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

end

/-- The product of three exchanges of neighbours in the two orders. -/
theorem comp_swap_braid {K : Type*} {i j l : Fin k} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (y : Fin k → K) :
    y ∘ Equiv.swap j l ∘ Equiv.swap i j ∘ Equiv.swap j l =
      y ∘ Equiv.swap i j ∘ Equiv.swap j l ∘ Equiv.swap i j := by
  funext p
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

section

variable {K : Type*} [CommRing K] [Algebra ℚ K] {a : ℕ} (h : a + 1 + 1 < k) (v : List ℕ)

/-- The values of the image of the six-valent map at the eight choices of its three letters. -/
theorem wordEval_braid (z : Fin k → K) (t : List Bool)
    (m : bottSamelson k (a :: (a + 1) :: a :: v)) :
    let f := (consEquiv₃ v h (by omega) h).symm.toLinearMap.comp
      ((braidMap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson k v)
        (by simp) (by simp) (by simp; omega)).comp
        (consEquiv₃ (a := a) (b := a + 1) v (by omega) h (by omega)).toLinearMap)
    let E := fun b₀ b₁ b₂ => wordEval ((a + 1) :: a :: (a + 1) :: v) z (b₀ :: b₁ :: b₂ :: t) (f m)
    let S := fun b₀ b₁ b₂ => wordEval (a :: (a + 1) :: a :: v) z (b₀ :: b₁ :: b₂ :: t) m
    let d := z ⟨a, by omega⟩ - z ⟨a + 1, by omega⟩
    let α := z ⟨a, by omega⟩ - z ⟨a + 1 + 1, h⟩
    let β := z ⟨a + 1, by omega⟩ - z ⟨a + 1 + 1, h⟩
    (d * E false false false = α * S false false false - β * S true false true) ∧
      E true false true = E false false false ∧
      (d * E false true false = α * S false false true - β * S true false false) ∧
      E true false false = S false true false ∧ E false false true = S false true false ∧
      E true true false = S false true true ∧ E false true true = S true true false ∧
      E true true true = S true true true := by
  have ha : a + 1 < k := by omega
  have hij : (⟨a, by omega⟩ : Fin k) ≠ ⟨a + 1, ha⟩ := letter_ne ha
  have hjl : (⟨a + 1, ha⟩ : Fin k) ≠ ⟨a + 1 + 1, h⟩ := letter_ne h
  have hil : (⟨a, by omega⟩ : Fin k) ≠ ⟨a + 1 + 1, h⟩ := by simp; omega
  have hσ : ∀ (p q : Fin k) (x : Fin k → K), (x ∘ Equiv.swap p q) ∘ Equiv.swap p q = x :=
    fun p q x => funext fun r => congrArg x (Equiv.swap_apply_self p q r)
  have hφ := fun x : Fin k → K => isPointEval_wordEval v x t
  have hE : ∀ (b₀ b₁ b₂ : Bool) x, wordEval ((a + 1) :: a :: (a + 1) :: v) z
      (b₀ :: b₁ :: b₂ :: t) ((consEquiv₃ v h ha h).symm x) =
      thickEval ⟨a + 1, ha⟩ ⟨a + 1 + 1, h⟩ z
        (thickEval ⟨a, by omega⟩ ⟨a + 1, ha⟩ (crossLevel (a + 1) b₀ z)
          (thickEval ⟨a + 1, ha⟩ ⟨a + 1 + 1, h⟩ (crossLevel a b₁ (crossLevel (a + 1) b₀ z))
            (wordEval v (crossLevel (a + 1) b₂ (crossLevel a b₁ (crossLevel (a + 1) b₀ z))) t)))
        x := fun b₀ b₁ b₂ x => by
    rw [wordEval_cons₃ v h ha h, LinearEquiv.apply_symm_apply]
    rfl
  have hS : ∀ (b₀ b₁ b₂ : Bool), wordEval (a :: (a + 1) :: a :: v) z
      (b₀ :: b₁ :: b₂ :: t) m =
      thickEval ⟨a, by omega⟩ ⟨a + 1, ha⟩ z
        (thickEval ⟨a + 1, ha⟩ ⟨a + 1 + 1, h⟩ (crossLevel a b₀ z)
          (thickEval ⟨a, by omega⟩ ⟨a + 1, ha⟩ (crossLevel (a + 1) b₁ (crossLevel a b₀ z))
            (wordEval v (crossLevel a b₂ (crossLevel (a + 1) b₁ (crossLevel a b₀ z))) t)))
        (consEquiv₃ v ha h ha m) := fun b₀ b₁ b₂ => by
    rw [wordEval_cons₃ v ha h ha]
    rfl
  intro f E S d α β
  simp only [E, S, f, d, α, β, LinearMap.comp_apply, LinearEquiv.coe_coe]
  generalize consEquiv₃ v ha h ha m = u at hS ⊢
  simp only [hE, hS]
  simp only [crossLevel, h, ha, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, hσ]
  refine ⟨(thickEval_braid_id hij hjl hil u (hφ z)).1,
    thickEval_braid_outer_eq hij hjl hil (hφ z) u,
    thickEval_braid_middle hij hjl hil u (hφ (z ∘ Equiv.swap _ _)),
    (thickEval_braid_outer hij hjl hil u (hφ (z ∘ Equiv.swap _ _))).1,
    (thickEval_braid_outer hij hjl hil u (hφ (z ∘ Equiv.swap _ _))).2, ?_, ?_, ?_⟩
  all_goals simp only [Function.comp_assoc]
  · exact thickEval_braid_first hij hjl hil u (hφ (z ∘ Equiv.swap _ _ ∘ Equiv.swap _ _))
  · exact thickEval_braid_last hij hjl hil u (hφ (z ∘ Equiv.swap _ _ ∘ Equiv.swap _ _))
  · rw [← comp_swap_braid hij hjl hil z]
    exact thickEval_braid_all hij hjl hil u
      (hφ (z ∘ Equiv.swap _ _ ∘ Equiv.swap _ _ ∘ Equiv.swap _ _))

/-- The values of the image of the map back at the eight choices of its three letters. -/
theorem wordEval_braidBack (z : Fin k → K) (t : List Bool)
    (m : bottSamelson k ((a + 1) :: a :: (a + 1) :: v)) :
    let f := (consEquiv₃ v (by omega) h (by omega)).symm.toLinearMap.comp
      ((braidMapBack ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson k v)
        (by simp) (by simp) (by simp; omega)).comp
        (consEquiv₃ (a := a + 1) (b := a) v h (by omega) h).toLinearMap)
    let E := fun b₀ b₁ b₂ => wordEval (a :: (a + 1) :: a :: v) z (b₀ :: b₁ :: b₂ :: t) (f m)
    let S := fun b₀ b₁ b₂ => wordEval ((a + 1) :: a :: (a + 1) :: v) z (b₀ :: b₁ :: b₂ :: t) m
    let d := z ⟨a + 1, by omega⟩ - z ⟨a + 1 + 1, h⟩
    let α := z ⟨a, by omega⟩ - z ⟨a + 1 + 1, h⟩
    let β := z ⟨a, by omega⟩ - z ⟨a + 1, by omega⟩
    (d * E false false false = α * S false false false - β * S true false true) ∧
      E true false true = E false false false ∧
      (d * E false true false = α * S false false true - β * S true false false) ∧
      E true false false = S false true false ∧ E false false true = S false true false ∧
      E true true false = S false true true ∧ E false true true = S true true false ∧
      E true true true = S true true true := by
  have ha : a + 1 < k := by omega
  have hij : (⟨a, by omega⟩ : Fin k) ≠ ⟨a + 1, ha⟩ := letter_ne ha
  have hjl : (⟨a + 1, ha⟩ : Fin k) ≠ ⟨a + 1 + 1, h⟩ := letter_ne h
  have hil : (⟨a, by omega⟩ : Fin k) ≠ ⟨a + 1 + 1, h⟩ := by simp; omega
  have hσ : ∀ (p q : Fin k) (x : Fin k → K), (x ∘ Equiv.swap p q) ∘ Equiv.swap p q = x :=
    fun p q x => funext fun r => congrArg x (Equiv.swap_apply_self p q r)
  have hE : ∀ (b₀ b₁ b₂ : Bool) x, wordEval (a :: (a + 1) :: a :: v) z
      (b₀ :: b₁ :: b₂ :: t) ((consEquiv₃ v ha h ha).symm x) =
      thickEval ⟨a, by omega⟩ ⟨a + 1, ha⟩ z
        (thickEval ⟨a + 1, ha⟩ ⟨a + 1 + 1, h⟩ (crossLevel a b₀ z)
          (thickEval ⟨a, by omega⟩ ⟨a + 1, ha⟩ (crossLevel (a + 1) b₁ (crossLevel a b₀ z))
            (wordEval v (crossLevel a b₂ (crossLevel (a + 1) b₁ (crossLevel a b₀ z))) t)))
        x := fun b₀ b₁ b₂ x => by
    rw [wordEval_cons₃ v ha h ha, LinearEquiv.apply_symm_apply]
    rfl
  have hS : ∀ (b₀ b₁ b₂ : Bool), wordEval ((a + 1) :: a :: (a + 1) :: v) z
      (b₀ :: b₁ :: b₂ :: t) m =
      thickEval ⟨a + 1, ha⟩ ⟨a + 1 + 1, h⟩ z
        (thickEval ⟨a, by omega⟩ ⟨a + 1, ha⟩ (crossLevel (a + 1) b₀ z)
          (thickEval ⟨a + 1, ha⟩ ⟨a + 1 + 1, h⟩ (crossLevel a b₁ (crossLevel (a + 1) b₀ z))
            (wordEval v (crossLevel (a + 1) b₂ (crossLevel a b₁ (crossLevel (a + 1) b₀ z))) t)))
        (consEquiv₃ v h ha h m) := fun b₀ b₁ b₂ => by
    rw [wordEval_cons₃ v h ha h]
    rfl
  intro f E S d α β
  simp only [E, S, f, d, α, β, LinearMap.comp_apply, LinearEquiv.coe_coe]
  generalize consEquiv₃ v h ha h m = u at hS ⊢
  simp only [hE, hS]
  simp only [crossLevel, h, ha, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, hσ]
  refine ⟨(thickEval_braidBack_id hij hjl hil u).1, thickEval_braidBack_outer_eq hij hjl hil u,
    thickEval_braidBack_middle hij hjl hil u, (thickEval_braidBack_outer hij hjl hil u).1,
    (thickEval_braidBack_outer hij hjl hil u).2, ?_, ?_, ?_⟩
  all_goals simp only [Function.comp_assoc]
  · exact thickEval_braidBack_first hij hjl hil u
  · exact thickEval_braidBack_last hij hjl hil u
  · rw [comp_swap_braid hij hjl hil z]
    exact thickEval_braidBack_all hij hjl hil u

end

/-- Values at the eight choices of three letters as coefficients: where the divisor vanishes the
choices with straight outer edges have equal letters. -/
theorem hasClosedMatrix_of_values {s₀ s₁ s₂ t₀ t₁ t₂ : ℕ}
    {f : bottSamelson k (s₀ :: s₁ :: s₂ :: v) →ₗ[Sides k] bottSamelson k (t₀ :: t₁ :: t₂ :: v)}
    {α β d : (Fin k → Fin N) → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hf : ∀ (y : Fin k → Fin N) (t : List Bool) m,
      let E := fun b₀ b₁ b₂ =>
        wordEval (t₀ :: t₁ :: t₂ :: v) (levelPoint y) (b₀ :: b₁ :: b₂ :: t) (f m)
      let S := fun b₀ b₁ b₂ =>
        wordEval (s₀ :: s₁ :: s₂ :: v) (levelPoint y) (b₀ :: b₁ :: b₂ :: t) m
      (d y * E false false false = α y * S false false false - β y * S true false true) ∧
        E true false true = E false false false ∧
        (d y * E false true false = α y * S false false true - β y * S true false false) ∧
        E true false false = S false true false ∧ E false false true = S false true false ∧
        E true true false = S false true true ∧ E false true true = S true true false ∧
        E true true true = S true true true)
    (h₀ : ∀ y b t, d y = 0 →
      HasEqualLetter (t₀ :: t₁ :: t₂ :: v) y (false :: b :: false :: t)) :
    HasClosedMatrix f (sixMatrix (fun y => α y / d y) fun y => β y / d y) := by
  intro y bs' hlen hne
  obtain ⟨b₀, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  obtain ⟨b₁, t, rfl⟩ := List.exists_cons_of_length_eq_add_one (Nat.succ.inj hlen)
  obtain ⟨b₂, t, rfl⟩ := List.exists_cons_of_length_eq_add_one (Nat.succ.inj (Nat.succ.inj hlen))
  have ht : t.length = v.length := by simpa using hlen
  by_cases hdeg : d y = 0 ∧ b₀ = true ∧ b₁ = false ∧ b₂ = true
  · obtain ⟨he, rfl, rfl, rfl⟩ := hdeg
    exact .inr ⟨fun bs => by simp [sixMatrix, he], _, h₀ y false t he, fun m => (hf y t m).2.1⟩
  have hd : b₁ = false ∧ b₀ = b₂ ∨ b₁ = true ∧ b₀ = false ∧ b₂ = false → d y ≠ 0 := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) e
    · cases b₀
      · exact hne (h₀ y _ t e)
      · exact hdeg ⟨e, rfl, rfl, rfl⟩
    · exact hne (h₀ y _ t e)
  have hsum : ∀ (c : List Bool) (x : FractionRing (MvPolynomial (Fin N) ℚ)) m,
      c.length = v.length + 3 → (∑ bs ∈ boolLists (s₀ :: s₁ :: s₂ :: v).length,
        (if bs = c then x else 0) * wordEval (s₀ :: s₁ :: s₂ :: v) (levelPoint y) bs m) =
          x * wordEval (s₀ :: s₁ :: s₂ :: v) (levelPoint y) c m := fun c x m hc => by
    rw [Finset.sum_eq_single_of_mem c (mem_boolLists.2 (by simpa using hc))
      fun bs _ hb => by rw [if_neg hb, zero_mul], if_pos rfl]
  refine .inl fun m => ?_
  have hv := hf y t m
  dsimp only at hv
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := hv
  cases b₀ <;> cases b₁ <;> cases b₂ <;>
    simp (disch := simp [ht]) only [sixMatrix, sub_mul, Finset.sum_sub_distrib, hsum, one_mul]
  · refine mul_left_cancel₀ (hd (.inl ⟨rfl, rfl⟩)) (e₁.trans ?_)
    have := hd (.inl ⟨rfl, rfl⟩)
    field_simp
  · exact e₅
  · refine mul_left_cancel₀ (hd (.inr ⟨rfl, rfl, rfl⟩)) (e₃.trans ?_)
    have := hd (.inr ⟨rfl, rfl, rfl⟩)
    field_simp
  · exact e₇
  · exact e₄
  · rw [e₂]
    refine mul_left_cancel₀ (hd (.inl ⟨rfl, rfl⟩)) (e₁.trans ?_)
    have := hd (.inl ⟨rfl, rfl⟩)
    field_simp
  · exact e₆
  · exact e₈

/-- **The six-valent map as coefficients.** -/
theorem hasClosedMatrix_braid {a : ℕ} (h : a + 1 + 1 < k) (v : List ℕ) :
    HasClosedMatrix (N := N)
      ((consEquiv₃ v h (by omega) h).symm.toLinearMap.comp
        ((braidMap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson k v)
          (by simp) (by simp) (by simp; omega)).comp
          (consEquiv₃ (a := a) (b := a + 1) v (by omega) h (by omega)).toLinearMap))
      (sixMatrix
        (fun y => (levelPoint y ⟨a, by omega⟩ - levelPoint y ⟨a + 1 + 1, h⟩) /
          (levelPoint y ⟨a, by omega⟩ - levelPoint y ⟨a + 1, by omega⟩))
        fun y => (levelPoint y ⟨a + 1, by omega⟩ - levelPoint y ⟨a + 1 + 1, h⟩) /
          (levelPoint y ⟨a, by omega⟩ - levelPoint y ⟨a + 1, by omega⟩)) :=
  hasClosedMatrix_of_values (fun y t m => wordEval_braid h v (levelPoint y) t m) fun y b t e => by
    rw [sub_eq_zero, levelPoint_eq_iff] at e
    simp only [HasEqualLetter, List.headD_cons, List.tail_cons]
    exact .inr (.inl ⟨by omega, by simpa [crossLevel] using e⟩)

/-- **The map back as coefficients.** -/
theorem hasClosedMatrix_braidBack {a : ℕ} (h : a + 1 + 1 < k) (v : List ℕ) :
    HasClosedMatrix (N := N)
      ((consEquiv₃ v (by omega) h (by omega)).symm.toLinearMap.comp
        ((braidMapBack ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson k v)
          (by simp) (by simp) (by simp; omega)).comp
          (consEquiv₃ (a := a + 1) (b := a) v h (by omega) h).toLinearMap))
      (sixMatrix
        (fun y => (levelPoint y ⟨a, by omega⟩ - levelPoint y ⟨a + 1 + 1, h⟩) /
          (levelPoint y ⟨a + 1, by omega⟩ - levelPoint y ⟨a + 1 + 1, h⟩))
        fun y => (levelPoint y ⟨a, by omega⟩ - levelPoint y ⟨a + 1, by omega⟩) /
          (levelPoint y ⟨a + 1, by omega⟩ - levelPoint y ⟨a + 1 + 1, h⟩)) :=
  hasClosedMatrix_of_values (fun y t m => wordEval_braidBack h v (levelPoint y) t m)
    fun y b t e => by
      rw [sub_eq_zero, levelPoint_eq_iff] at e
      simp only [HasEqualLetter, List.headD_cons, List.tail_cons]
      exact .inr (.inl ⟨h, by simpa [crossLevel] using e⟩)

end Vinyl

end GlFoam
