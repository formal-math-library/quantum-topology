/-
The matrices of the elementary maps along the levels of a web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylElementary
import Mathlib.GroupTheory.Perm.Support

/-!
# Matrices of the elementary maps

At a choice at the letters of the target, the value of an elementary map is a combination of the
values at choices at the letters of the source with the same point at the top and, below the
letters that change, the same levels.  These are the localised matrices with which the colour
matrices of the foams are compared.  Where the matrix has a denominator, the difference of the
values at the two strands that it divides by is multiplied out.

* `GlFoam.Vinyl.wordEval_unit`, `GlFoam.Vinyl.wordEval_counit`, `GlFoam.Vinyl.wordEval_split`,
  `GlFoam.Vinyl.wordEval_merge`, `GlFoam.Vinyl.wordEval_exchange`.
* `GlFoam.Vinyl.thickEval_braid_first` and its companions: the six-valent maps.
* `GlFoam.Vinyl.wordEval_consMap`: a map below one more letter.
-/

open MvPolynomial

namespace GlFoam

namespace Vinyl

variable {k : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The value along two letters in front. -/
theorem wordEval_cons₂ {a b : ℕ} (v : List ℕ) (ha : a + 1 < k) (hb : b + 1 < k) (y : Fin k → K)
    (bs : List Bool) (m : bottSamelson k (a :: b :: v)) :
    wordEval (a :: b :: v) y bs m = thickEval ⟨a, by omega⟩ ⟨a + 1, ha⟩ y
      (thickEval ⟨b, by omega⟩ ⟨b + 1, hb⟩ (crossLevel a (bs.headD false) y)
        (wordEval v (crossLevel b (bs.tail.headD false) (crossLevel a (bs.headD false) y))
          bs.tail.tail)) (consEquiv₂ v ha hb m) := by
  rw [wordEval_cons (b :: v) ha, thickEval_apply, wordEval_cons v hb, wordEval_cons v hb]
  simp [consEquiv₂, thickCongr, thickMap]

/-- The value along three letters in front. -/
theorem wordEval_cons₃ {a b c : ℕ} (v : List ℕ) (ha : a + 1 < k) (hb : b + 1 < k)
    (hc : c + 1 < k) (y : Fin k → K) (bs : List Bool) (m : bottSamelson k (a :: b :: c :: v)) :
    wordEval (a :: b :: c :: v) y bs m = thickEval ⟨a, by omega⟩ ⟨a + 1, ha⟩ y
      (thickEval ⟨b, by omega⟩ ⟨b + 1, hb⟩ (crossLevel a (bs.headD false) y)
        (thickEval ⟨c, by omega⟩ ⟨c + 1, hc⟩
          (crossLevel b (bs.tail.headD false) (crossLevel a (bs.headD false) y))
          (wordEval v (crossLevel c (bs.tail.tail.headD false)
            (crossLevel b (bs.tail.headD false) (crossLevel a (bs.headD false) y)))
            bs.tail.tail.tail))) (consEquiv₃ v ha hb hc m) := by
  rw [wordEval_cons (b :: c :: v) ha, thickEval_apply, wordEval_cons₂ v hb hc,
    wordEval_cons₂ v hb hc]
  simp [consEquiv₃, thickCongr, thickMap]

section Braid

variable {i j l : Fin k} {M : Bimodule k} {φ : M →+ K} {y z : Fin k → K}

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (m : thick i j (thick j l (thick i j M)))

/-- The six-valent map where the outer letters go straight or both cross and the middle one is
straight: two choices below. -/
theorem thickEval_braid_id (hφ : IsPointEval φ y z) :
    (y i - y j) * thickEval j l y (thickEval i j y (thickEval j l y φ))
        (braidMap i j l M hij hjl hil m) =
      (y i - y l) * thickEval i j y (thickEval j l y (thickEval i j y φ)) m -
        (y j - y l) * thickEval i j y (thickEval j l (y ∘ Equiv.swap i j)
            (thickEval i j (y ∘ Equiv.swap i j) φ)) m ∧
    (y i - y j) * thickEval j l y (thickEval i j (y ∘ Equiv.swap j l)
        (thickEval j l (y ∘ Equiv.swap j l) φ))
        (braidMap i j l M hij hjl hil m) =
      (y i - y l) * thickEval i j y (thickEval j l y (thickEval i j y φ)) m -
        (y j - y l) * thickEval i j y (thickEval j l (y ∘ Equiv.swap i j)
            (thickEval i j (y ∘ Equiv.swap i j) φ)) m := by
  constructor <;>
    simp only [braidMap, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
      thick.fst_mk, thick.snd_mk, map_add, map_sub, map_neg, hφ _ _, aeval_X, Sum.elim_inl,
      Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hij hil] <;>
    ring

/-- The six-valent map where only the middle letter crosses. -/
theorem thickEval_braid_middle (hφ : IsPointEval φ (y ∘ Equiv.swap i j) z) :
    (y i - y j) * thickEval j l y (thickEval i j y (thickEval j l (y ∘ Equiv.swap i j) φ))
        (braidMap i j l M hij hjl hil m) =
      (y i - y l) * thickEval i j y (thickEval j l y (thickEval i j y φ)) m -
        (y j - y l) * thickEval i j y (thickEval j l (y ∘ Equiv.swap i j)
            (thickEval i j (y ∘ Equiv.swap i j) φ)) m := by
  simp only [braidMap, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
      thick.fst_mk, thick.snd_mk, map_add, map_sub, map_neg, hφ _ _, aeval_X, Sum.elim_inl,
      Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  ring

/-- The six-valent map where one outer letter alone crosses: the middle letter below crosses. -/
theorem thickEval_braid_outer (hφ : IsPointEval φ (y ∘ Equiv.swap j l) z) :
    thickEval j l y (thickEval i j (y ∘ Equiv.swap j l) (thickEval j l (y ∘ Equiv.swap j l) φ))
        (braidMap i j l M hij hjl hil m) =
      thickEval i j y (thickEval j l y (thickEval i j (y ∘ Equiv.swap j l) φ)) m ∧
    thickEval j l y (thickEval i j y (thickEval j l y φ))
        (braidMap i j l M hij hjl hil m) =
      thickEval i j y (thickEval j l y (thickEval i j (y ∘ Equiv.swap j l) φ)) m := by
  constructor <;>
    simp only [braidMap, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
      thick.fst_mk, thick.snd_mk, map_add, map_sub, map_neg, hφ _ _, aeval_X, Sum.elim_inl,
      Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hij hil] <;>
    ring

/-- The six-valent map where the first two letters cross and the third does not. -/
theorem thickEval_braid_first (hφ : IsPointEval φ (y ∘ Equiv.swap j l ∘ Equiv.swap i j) z) :
    thickEval j l y (thickEval i j (y ∘ Equiv.swap j l)
        (thickEval j l (y ∘ Equiv.swap j l ∘ Equiv.swap i j) φ))
        (braidMap i j l M hij hjl hil m) =
      thickEval i j y (thickEval j l y (thickEval i j (y ∘ Equiv.swap j l) φ)) m := by
  simp only [braidMap, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
      thick.fst_mk, thick.snd_mk, map_add, map_sub, map_neg, hφ _ _, aeval_X, Sum.elim_inl,
      Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm, Equiv.swap_apply_of_ne_of_ne hij hil]
  ring

/-- The six-valent map where the last two letters cross and the first does not. -/
theorem thickEval_braid_last (hφ : IsPointEval φ (y ∘ Equiv.swap i j ∘ Equiv.swap j l) z) :
    thickEval j l y (thickEval i j y (thickEval j l (y ∘ Equiv.swap i j) φ))
        (braidMap i j l M hij hjl hil m) =
      thickEval i j y (thickEval j l (y ∘ Equiv.swap i j)
          (thickEval i j (y ∘ Equiv.swap i j ∘ Equiv.swap j l) φ)) m := by
  simp only [braidMap, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
      thick.fst_mk, thick.snd_mk, map_add, map_sub, map_neg, hφ _ _, aeval_X, Sum.elim_inl,
      Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hij hil]
  ring

/-- The six-valent map where all three letters cross. -/
theorem thickEval_braid_all (hφ : IsPointEval φ
    (y ∘ Equiv.swap j l ∘ Equiv.swap i j ∘ Equiv.swap j l) z) :
    thickEval j l y (thickEval i j (y ∘ Equiv.swap j l)
        (thickEval j l (y ∘ Equiv.swap j l ∘ Equiv.swap i j) φ))
        (braidMap i j l M hij hjl hil m) =
      thickEval i j y (thickEval j l (y ∘ Equiv.swap i j)
          (thickEval i j (y ∘ Equiv.swap i j ∘ Equiv.swap j l) φ)) m := by
  simp only [braidMap, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
      thick.fst_mk, thick.snd_mk, map_add, map_sub, map_neg, hφ _ _, aeval_X, Sum.elim_inl,
      Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hij hil]
  ring

variable (m' : thick j l (thick i j (thick j l M)))

omit [Algebra ℚ K] in
/-- The reverse six-valent map where the outer letters go straight or both cross and the middle
one is straight: two choices below. -/
theorem thickEval_braidBack_id :
    (y j - y l) * thickEval i j y (thickEval j l y (thickEval i j y φ))
        (braidMapBack i j l M hij hjl hil m') =
      (y i - y l) * thickEval j l y (thickEval i j y (thickEval j l y φ)) m' -
        (y i - y j) * thickEval j l y (thickEval i j (y ∘ Equiv.swap j l)
            (thickEval j l (y ∘ Equiv.swap j l) φ)) m' ∧
    (y j - y l) * thickEval i j y (thickEval j l (y ∘ Equiv.swap i j)
        (thickEval i j (y ∘ Equiv.swap i j) φ))
        (braidMapBack i j l M hij hjl hil m') =
      (y i - y l) * thickEval j l y (thickEval i j y (thickEval j l y φ)) m' -
        (y i - y j) * thickEval j l y (thickEval i j (y ∘ Equiv.swap j l)
            (thickEval j l (y ∘ Equiv.swap j l) φ)) m' := by
  constructor <;> simp only [braidMapBack, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃,
    thickEval_apply,
    thick.fst_mk, thick.snd_mk, map_add, map_sub,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hij hil] <;> ring

omit [Algebra ℚ K] in
/-- The reverse six-valent map where only the middle letter crosses. -/
theorem thickEval_braidBack_middle :
    (y j - y l) * thickEval i j y (thickEval j l y (thickEval i j (y ∘ Equiv.swap j l) φ))
        (braidMapBack i j l M hij hjl hil m') =
      (y i - y l) * thickEval j l y (thickEval i j y (thickEval j l y φ)) m' -
        (y i - y j) * thickEval j l y (thickEval i j (y ∘ Equiv.swap j l)
            (thickEval j l (y ∘ Equiv.swap j l) φ)) m' := by
  simp only [braidMapBack, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
    thick.fst_mk, thick.snd_mk, map_add, map_sub,
    Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hij hil]
  ring

omit [Algebra ℚ K] in
/-- The reverse six-valent map where one outer letter alone crosses: the middle letter below
crosses. -/
theorem thickEval_braidBack_outer :
    thickEval i j y (thickEval j l (y ∘ Equiv.swap i j) (thickEval i j (y ∘ Equiv.swap i j) φ))
        (braidMapBack i j l M hij hjl hil m') =
      thickEval j l y (thickEval i j y (thickEval j l (y ∘ Equiv.swap i j) φ)) m' ∧
    thickEval i j y (thickEval j l y (thickEval i j y φ))
        (braidMapBack i j l M hij hjl hil m') =
      thickEval j l y (thickEval i j y (thickEval j l (y ∘ Equiv.swap i j) φ)) m' := by
  constructor <;> simp only [braidMapBack, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃,
    thickEval_apply,
    thick.fst_mk, thick.snd_mk, map_add, map_sub,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right
] <;> ring

omit [Algebra ℚ K] in
/-- The reverse six-valent map where the first two letters cross and the third does not. -/
theorem thickEval_braidBack_first :
    thickEval i j y (thickEval j l (y ∘ Equiv.swap i j)
        (thickEval i j (y ∘ Equiv.swap i j ∘ Equiv.swap j l) φ))
        (braidMapBack i j l M hij hjl hil m') =
      thickEval j l y (thickEval i j y (thickEval j l (y ∘ Equiv.swap i j) φ)) m' := by
  simp only [braidMapBack, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
    thick.fst_mk, thick.snd_mk, map_add, map_sub,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hij hil]
  ring

omit [Algebra ℚ K] in
/-- The reverse six-valent map where the last two letters cross and the first does not. -/
theorem thickEval_braidBack_last :
    thickEval i j y (thickEval j l y (thickEval i j (y ∘ Equiv.swap j l) φ))
        (braidMapBack i j l M hij hjl hil m') =
      thickEval j l y (thickEval i j (y ∘ Equiv.swap j l)
          (thickEval j l (y ∘ Equiv.swap j l ∘ Equiv.swap i j) φ)) m' := by
  simp only [braidMapBack, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
    thick.fst_mk, thick.snd_mk, map_add, map_sub,
    Function.comp_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hij hil]
  ring

omit [Algebra ℚ K] in
/-- The reverse six-valent map where all three letters cross. -/
theorem thickEval_braidBack_all :
    thickEval i j y (thickEval j l (y ∘ Equiv.swap i j)
        (thickEval i j (y ∘ Equiv.swap i j ∘ Equiv.swap j l) φ))
        (braidMapBack i j l M hij hjl hil m') =
      thickEval j l y (thickEval i j (y ∘ Equiv.swap j l)
          (thickEval j l (y ∘ Equiv.swap j l ∘ Equiv.swap i j) φ)) m' := by
  simp only [braidMapBack, ofVariables_apply, AddMonoidHom.mk'_apply, mk₃, thickEval_apply,
    thick.fst_mk, thick.snd_mk, map_add, map_sub,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hij hil]
  ring

end Braid

omit [Algebra ℚ K] in
/-- Two distant edges change places: the values are those at the same levels. -/
theorem thickEval_thickComm {i j p q : Fin k} (hij : i ≠ j) (hpq : p ≠ q) (hip : i ≠ p)
    (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) {M : Bimodule k} (φ : M →+ K) {y y' y'' : Fin k → K}
    (h' : y' i = y i) (h'' : y'' p = y p) (m : thick i j (thick p q M)) :
    thickEval p q y (thickEval i j y' φ) (thickCommEquiv hij hpq hip hiq hjp hjq M m) =
      thickEval i j y (thickEval p q y'' φ) m := by
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ u, thick.mk i j _ u = m := ⟨_, thick.mk_fst_snd m⟩
  obtain ⟨⟨a₀, a₁⟩, rfl⟩ : ∃ u, thick.mk p q M u = a := ⟨_, thick.mk_fst_snd a⟩
  obtain ⟨⟨b₀, b₁⟩, rfl⟩ : ∃ u, thick.mk p q M u = b := ⟨_, thick.mk_fst_snd b⟩
  have e : thickCommEquiv hij hpq hip hiq hjp hjq M
      (thick.mk i j _ (thick.mk p q M (a₀, a₁), thick.mk p q M (b₀, b₁))) =
      thick.mk p q _ (thick.mk i j M (a₀, b₀), thick.mk i j M (a₁, b₁)) := rfl
  rw [e]
  simp only [thickEval_apply, thick.fst_mk, thick.snd_mk, h', h'']
  ring

/-! ### Words -/

/-- A map below one more letter acts on the values below it. -/
theorem wordEval_consMap {a : ℕ} (h : a + 1 < k) {v v' : List ℕ}
    (f : bottSamelson k v →ₗ[Sides k] bottSamelson k v') (y : Fin k → K) (bs : List Bool)
    (m : bottSamelson k (a :: v)) :
    wordEval (a :: v') y bs (consMap h f m) =
      thickEval ⟨a, by omega⟩ ⟨a + 1, h⟩ y
        ((wordEval v' (crossLevel a (bs.headD false) y) bs.tail).comp f.toAddMonoidHom)
        (consEquiv v h m) := by
  rw [wordEval_cons v' h, consMap]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact thickEval_thickMap _ _ _ _

/-- The unit has the value `x_a - x_{a+1}` at a straight edge and `0` at a crossed one. -/
theorem wordEval_unit {a : ℕ} (h : a + 1 < k) (v : List ℕ) (y : Fin k → K) (b : Bool)
    (bs : List Bool) (m : bottSamelson k v) :
    wordEval (a :: v) y (b :: bs)
        ((consEquiv v h).symm (unitMap _ _ (bottSamelson k v) (letter_ne h) m)) =
      if b then 0 else (y ⟨a, by omega⟩ - y ⟨a + 1, h⟩) * wordEval v y bs m := by
  rw [wordEval_cons v h, LinearEquiv.apply_symm_apply]
  refine (thickEval_unit (isPointEval_wordEval v _ _) m).trans ?_
  cases b <;> simp [crossLevel, h]

/-- The counit reads the straight edge. -/
theorem wordEval_counit {a : ℕ} (h : a + 1 < k) (v : List ℕ) (y : Fin k → K) (bs : List Bool)
    (m : bottSamelson k (a :: v)) :
    wordEval v y bs (counitMap _ _ (bottSamelson k v) (letter_ne h) (consEquiv v h m)) =
      wordEval (a :: v) y (false :: bs) m := by
  rw [wordEval_cons v h]
  simp only [List.headD_cons, List.tail_cons]
  rw [show crossLevel a false y = y by simp [crossLevel]]
  exact eval_counit (isPointEval_wordEval v y bs) _

/-- Splitting copies the value: two letters count with the sum of their crossings. -/
theorem wordEval_split {a : ℕ} (h : a + 1 < k) (v : List ℕ) (y : Fin k → K) (b b' : Bool)
    (bs : List Bool) (m : bottSamelson k (a :: v)) :
    wordEval (a :: a :: v) y (b :: b' :: bs)
        ((consEquiv₂ v h h).symm
          (splitMap _ _ (bottSamelson k v) (letter_ne h) (consEquiv v h m))) =
      wordEval (a :: v) y (xor b b' :: bs) m := by
  rw [wordEval_cons₂ v h h, LinearEquiv.apply_symm_apply, wordEval_cons v h]
  have hy : crossLevel a b' (crossLevel a b y) = crossLevel a (xor b b') y := by
    unfold crossLevel
    cases b <;> cases b' <;> simp [h, Function.comp_assoc]
    · ext; simp
  simp only [List.headD_cons, List.tail_cons, hy]
  simp [splitMap]

/-- Merging takes the difference of the two choices between the merged edges, divided by
`x_a - x_{a+1}`. -/
theorem wordEval_merge {a : ℕ} (h : a + 1 < k) (v : List ℕ) (y : Fin k → K) (b : Bool)
    (bs : List Bool) (m : bottSamelson k (a :: a :: v)) :
    (y ⟨a, by omega⟩ - y ⟨a + 1, h⟩) * wordEval (a :: v) y (b :: bs)
        ((consEquiv v h).symm
          (mergeMap _ _ (bottSamelson k v) (letter_ne h) (consEquiv₂ v h h m))) =
      wordEval (a :: a :: v) y (false :: b :: bs) m -
        wordEval (a :: a :: v) y (true :: (!b) :: bs) m := by
  rw [wordEval_cons v h, LinearEquiv.apply_symm_apply, wordEval_cons₂ v h h,
    wordEval_cons₂ v h h]
  have h₁ : crossLevel a b (crossLevel a false y) = crossLevel a b y := by simp [crossLevel]
  have h₂ : crossLevel a (!b) (crossLevel a true y) = crossLevel a b y := by
    unfold crossLevel
    cases b <;> simp [h, Function.comp_assoc]
    · ext; simp
  simp only [List.headD_cons, List.tail_cons, h₁, h₂]
  rw [show crossLevel a false y = y by simp [crossLevel],
    show crossLevel a true y = y ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, h⟩ by simp [crossLevel, h]]
  exact thickEval_merge y _ _

/-- Exchanging distant letters exchanges their choices. -/
theorem wordEval_exchange {a b : ℕ} (ha : a + 1 < k) (hb : b + 1 < k)
    (hab : a + 1 < b ∨ b + 1 < a) (v : List ℕ) (y : Fin k → K) (c c' : Bool) (bs : List Bool)
    (m : bottSamelson k (a :: b :: v)) :
    wordEval (b :: a :: v) y (c :: c' :: bs) ((consEquiv₂ v hb ha).symm
      (thickCommEquiv (letter_ne ha) (letter_ne hb) (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega) (bottSamelson k v) (consEquiv₂ v ha hb m))) =
      wordEval (a :: b :: v) y (c' :: c :: bs) m := by
  rw [wordEval_cons₂ v hb ha, LinearEquiv.apply_symm_apply, wordEval_cons₂ v ha hb]
  have hy : crossLevel a c' (crossLevel b c y) = crossLevel b c (crossLevel a c' y) := by
    have hcomm := congrArg (fun σ : Equiv.Perm (Fin k) => y ∘ (σ : Fin k → Fin k))
      (show Equiv.swap (⟨b, by omega⟩ : Fin k) ⟨b + 1, hb⟩ *
          Equiv.swap (⟨a, by omega⟩ : Fin k) ⟨a + 1, ha⟩ =
        Equiv.swap (⟨a, by omega⟩ : Fin k) ⟨a + 1, ha⟩ *
          Equiv.swap (⟨b, by omega⟩ : Fin k) ⟨b + 1, hb⟩ from
        (Equiv.Perm.disjoint_swap_swap (by simp; omega)).commute.eq)
    cases c <;> cases c' <;> simp [crossLevel, ha, hb, Function.comp_assoc]
    simpa [Function.comp_assoc] using hcomm
  have hval : ∀ {a b : ℕ} (ha : a + 1 < k), (a + 1 < b ∨ b + 1 < a) → ∀ (d : Bool),
      crossLevel b d y ⟨a, by omega⟩ = y ⟨a, by omega⟩ := fun {a b} ha hab d => by
    unfold crossLevel
    split_ifs
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne] <;> simp <;> omega
    all_goals rfl
  simp only [List.headD_cons, List.tail_cons, hy]
  exact thickEval_thickComm _ _ _ _ _ _ _ (hval ha hab c) (hval hb hab.symm c') _

end Vinyl

end GlFoam
