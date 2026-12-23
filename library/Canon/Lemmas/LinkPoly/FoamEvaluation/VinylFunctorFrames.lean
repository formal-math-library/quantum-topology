/-
Rows from the levels of a word, and matrices from local coefficients.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctor
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylMatrices
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylGeneratedDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylCountChoices

/-!
# Frames of a word

A frame of a word is a web whose colourings are the closed choices at the letters, with a gauge.
The row of an invariant element has at each colouring the gauge times the value of the element at
the levels of the choice.  A map acts on all values by local coefficients, and as an invariant
element vanishes at the choices that do not close up, a matrix of a degree whose entries are the
local coefficients corrected by the gauges realises it.

* `GlFoam.Vinyl.ClosedChoice`, `GlFoam.Vinyl.WordFrame`: frames, with
  `GlFoam.Vinyl.WordFrame.rows`.
* `GlFoam.Vinyl.HasLocalMatrix`: local coefficients, with those of the elementary maps and
  `GlFoam.Vinyl.HasLocalMatrix.cons`.
* `GlFoam.Vinyl.HasValueMatrix`: coefficients on invariant elements alone.
* `GlFoam.Vinyl.WordFrame.isRealised_of_localMatrix`: the criterion.
-/

open MvPolynomial

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace Vinyl

variable {N k : ℕ} {v v' : List ℕ}

/-- The rational functions of the colours at a level. -/
noncomputable def levelPoint (y : Fin k → Fin N) :
    Fin k → FractionRing (MvPolynomial (Fin N) ℚ) :=
  (fun i => algebraMap (MvPolynomial (Fin N) ℚ) _ (X i)) ∘ y

/-- Two colours have different variables. -/
theorem levelPoint_eq_iff (y : Fin k → Fin N) (p q : Fin k) :
    levelPoint y p = levelPoint y q ↔ y p = y q :=
  ((IsFractionRing.injective (MvPolynomial (Fin N) ℚ) _).eq_iff).trans X_injective.eq_iff

/-- A crossing commutes with taking variables. -/
theorem levelPoint_crossLevel (a : ℕ) (b : Bool) (y : Fin k → Fin N) :
    crossLevel a b (levelPoint y) = levelPoint (crossLevel a b y) :=
  comp_crossLevel _ _ _ _

/-- Equal colours at a letter are equal variables. -/
theorem hasEqualLetter_levelPoint :
    ∀ (v : List ℕ) (y : Fin k → Fin N) (bs : List Bool),
      HasEqualLetter v (levelPoint y) bs ↔ HasEqualLetter v y bs
  | [], _, _ => Iff.rfl
  | a :: v, y, bs => by
    simp only [HasEqualLetter, levelPoint_crossLevel, levelPoint_eq_iff,
      hasEqualLetter_levelPoint v]

/-- The lists of bits of one length. -/
noncomputable def boolLists (n : ℕ) : Finset (List Bool) :=
  (List.finite_length_eq Bool n).toFinset

/-- The lists of `n` bits are those of length `n`. -/
@[simp]
theorem mem_boolLists {n : ℕ} {bs : List Bool} : bs ∈ boolLists n ↔ bs.length = n := by
  simp [boolLists]

/-- A sum over lists of bits by the first bit. -/
theorem sum_boolLists_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (g : List Bool → M) :
    ∑ bs ∈ boolLists (n + 1), g bs = ∑ b : Bool, ∑ bs ∈ boolLists n, g (b :: bs) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun bs => (bs.headD false, bs.tail)) (fun p => p.1 :: p.2) ?_ ?_ ?_ ?_ ?_
  · intro bs hbs
    simp_all
  · intro p hp
    simp_all
  all_goals intro bs hbs
  · obtain ⟨b, t, rfl⟩ := List.exists_cons_of_length_eq_add_one (mem_boolLists.1 hbs)
    rfl
  · rfl
  · obtain ⟨b, t, rfl⟩ := List.exists_cons_of_length_eq_add_one (mem_boolLists.1 hbs)
    rfl

/-! ### Local coefficients -/

/-- At every choice without equal letters the value of an image is this combination of the values
at the choices of the source with the same level at the top. -/
def HasLocalMatrix (f : bottSamelson k v →ₗ[Sides k] bottSamelson k v')
    (L : (Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)) :
    Prop :=
  ∀ (y : Fin k → Fin N) (bs' : List Bool), bs'.length = v'.length → ¬ HasEqualLetter v' y bs' →
    ∀ m, wordEval v' (levelPoint y) bs' (f m) =
      ∑ bs ∈ boolLists v.length, L y bs' bs * wordEval v (levelPoint y) bs m

/-- At every choice without equal letters the value of the image of an invariant element is this
combination of its values at the choices with the same level at the top. -/
def HasValueMatrix (f : bottSamelson k v →ₗ[Sides k] bottSamelson k v')
    (L : (Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)) :
    Prop :=
  ∀ (y : Fin k → Fin N) (bs' : List Bool), bs'.length = v'.length → ¬ HasEqualLetter v' y bs' →
    ∀ m : invariants (bottSamelson k v), wordEval v' (levelPoint y) bs' (f m.1) =
      ∑ bs ∈ boolLists v.length, L y bs' bs * wordEval v (levelPoint y) bs m.1

/-- Local coefficients are coefficients on invariant elements. -/
theorem HasLocalMatrix.hasValueMatrix {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'}
    {L : (Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hf : HasLocalMatrix f L) : HasValueMatrix f L :=
  fun y bs hlen hne m => hf y bs hlen hne m.1

/-- The coefficients below one more letter. -/
noncomputable def consMatrix (a : ℕ)
    (L : (Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ))
    (y : Fin k → Fin N) (bs' bs : List Bool) : FractionRing (MvPolynomial (Fin N) ℚ) :=
  if bs.headD false = bs'.headD false then
    L (crossLevel a (bs'.headD false) y) bs'.tail bs.tail
  else 0

/-- Local coefficients pass below one more letter. -/
theorem HasLocalMatrix.cons {a : ℕ} (h : a + 1 < k)
    {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'}
    {L : (Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hf : HasLocalMatrix f L) : HasLocalMatrix (consMap h f) (consMatrix a L) := by
  intro y bs' hlen hne m
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  simp only [HasEqualLetter, List.headD_cons, List.tail_cons, not_or] at hne
  have hf' := hf _ t (by simpa using hlen) hne.2
  rw [wordEval_consMap h, List.length_cons, sum_boolLists_succ, Fintype.sum_bool]
  simp only [thickEval_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    List.headD_cons, List.tail_cons, levelPoint_crossLevel, hf', consMatrix,
    wordEval_cons v h, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun bs _ => ?_
  cases b <;> simp <;> ring

/-- The coefficients of a thick edge that appears. -/
theorem hasLocalMatrix_unit {a : ℕ} (h : a + 1 < k) (v : List ℕ) :
    HasLocalMatrix (N := N)
      ((consEquiv v h).symm.toLinearMap.comp (unitMap _ _ (bottSamelson k v) (letter_ne h)))
      fun y bs' bs =>
        if bs'.headD false = false ∧ bs = bs'.tail then
          levelPoint y ⟨a, by omega⟩ - levelPoint y ⟨a + 1, h⟩
        else 0 :=
  fun y bs' hlen _ m => by
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, wordEval_unit h]
    cases b <;> simp_all

/-- The coefficients of a thick edge that disappears. -/
theorem hasLocalMatrix_counit {a : ℕ} (h : a + 1 < k) (v : List ℕ) :
    HasLocalMatrix (N := N)
      ((counitMap _ _ (bottSamelson k v) (letter_ne h)).comp (consEquiv v h).toLinearMap)
      fun _ bs' bs => if bs = false :: bs' then 1 else 0 :=
  fun y bs' hlen _ m => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, wordEval_counit h v _ bs']
    simp [hlen]

/-- The coefficients of a thick edge that splits. -/
theorem hasLocalMatrix_split {a : ℕ} (h : a + 1 < k) (v : List ℕ) :
    HasLocalMatrix (N := N)
      ((consEquiv₂ v h h).symm.toLinearMap.comp
        ((splitMap _ _ (bottSamelson k v) (letter_ne h)).comp (consEquiv v h).toLinearMap))
      fun _ bs' bs =>
        if bs = xor (bs'.headD false) (bs'.tail.headD false) :: bs'.tail.tail then 1 else 0 :=
  fun y bs' hlen _ m => by
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain ⟨b', t, rfl⟩ := List.exists_cons_of_length_eq_add_one (Nat.succ.inj hlen)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      wordEval_split h]
    simp_all

/-- The coefficients of two thick edges that merge. -/
theorem hasLocalMatrix_merge {a : ℕ} (h : a + 1 < k) (v : List ℕ) :
    HasLocalMatrix (N := N)
      ((consEquiv v h).symm.toLinearMap.comp
        ((mergeMap _ _ (bottSamelson k v) (letter_ne h)).comp (consEquiv₂ v h h).toLinearMap))
      fun y bs' bs =>
        ((if bs = false :: bs' then 1 else 0) -
          (if bs = true :: (!bs'.headD false) :: bs'.tail then 1 else 0)) /
          (levelPoint y ⟨a, by omega⟩ - levelPoint y ⟨a + 1, h⟩) :=
  fun y bs' hlen hne m => by
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    simp only [HasEqualLetter, not_or, not_exists] at hne
    have hd : levelPoint y ⟨a, by omega⟩ - levelPoint y ⟨a + 1, h⟩ ≠ 0 :=
      sub_ne_zero.2 fun e => hne.1 h ((levelPoint_eq_iff y _ _).1 e)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe]
    refine mul_left_cancel₀ hd ?_
    dsimp only [List.headD_cons, List.tail_cons]
    simp only [wordEval_merge h, Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ hd, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_boolLists,
      List.length_cons]
    rw [if_pos (by simpa using hlen), Finset.sum_eq_single_of_mem (true :: (!b) :: t)
      (mem_boolLists.2 (by simpa using hlen)) fun x _ hx => by simp [hx]]
    simp

/-- The coefficients of two distant thick edges that change places. -/
theorem hasLocalMatrix_exchange {a b : ℕ} (ha : a + 1 < k) (hb : b + 1 < k)
    (hab : a + 1 < b ∨ b + 1 < a) (v : List ℕ) :
    HasLocalMatrix (N := N)
      ((consEquiv₂ v hb ha).symm.toLinearMap.comp
        ((thickCommEquiv (letter_ne ha) (letter_ne hb) (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega) (bottSamelson k v)).toLinearMap.comp
          (consEquiv₂ v ha hb).toLinearMap))
      fun _ bs' bs =>
        if bs = bs'.tail.headD false :: bs'.headD false :: bs'.tail.tail then 1 else 0 :=
  fun y bs' hlen _ m => by
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain ⟨c', t, rfl⟩ := List.exists_cons_of_length_eq_add_one (Nat.succ.inj hlen)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [wordEval_exchange ha hb hab]
    simp_all

/-! ### Frames -/

/-- A top level and choices at the letters that close up and meet no equal colours. -/
abbrev ClosedChoice (N k : ℕ) (v : List ℕ) : Type :=
  {p : (Fin k → Fin N) × List Bool //
    p.2.length = v.length ∧ bottomLevel v p.1 p.2 = p.1 ∧ ¬ HasEqualLetter v p.1 p.2}

/-- A web whose colourings are the closed choices of a word, with a gauge. -/
structure WordFrame (N k : ℕ) (v : List ℕ) where
  /-- The web. -/
  web : PlaneWeb
  /-- It has dual families. -/
  hasDualFamilies : HasDualFamilies N web
  /-- The choice of a colouring. -/
  choice : {γ // γ ∈ web.colourings N} ≃ ClosedChoice N k v
  /-- The gauge. -/
  gauge : {γ // γ ∈ web.colourings N} → FractionRing (MvPolynomial (Fin N) ℚ)

namespace WordFrame

/-- The rows of a frame: the gauge times the values at the levels of the choices. -/
noncomputable def rows (Φ : WordFrame N k v) : WordRows N k v where
  web := Φ.web
  hasDualFamilies := Φ.hasDualFamilies
  row :=
    { toFun := fun m γ =>
        Φ.gauge γ * wordEval v (levelPoint (Φ.choice γ).1.1) (Φ.choice γ).1.2 m.1
      map_add' := fun m m' => funext fun γ => by simp [mul_add]
      map_smul' := fun q m => funext fun γ => by
        rw [RingHom.id_apply, Pi.smul_apply, SetLike.val_smul_of_tower, map_rat_smul,
          mul_smul_comm] }

/-- The row of an element is, at a colouring, the gauge times its value at the levels. -/
@[simp]
theorem rows_row_apply (Φ : WordFrame N k v) (m : invariants (bottSamelson k v))
    (γ : {γ // γ ∈ Φ.web.colourings N}) :
    Φ.rows.row m γ =
      Φ.gauge γ * wordEval v (levelPoint (Φ.choice γ).1.1) (Φ.choice γ).1.2 m.1 := rfl

/-- The colourings of a frame are as many as counted. -/
theorem card_colourings (Φ : WordFrame N k v) (hv : ∀ x ∈ v, x + 1 < k) :
    (Φ.web.colourings N).card = vinylCount N k v := by
  rw [← card_closedChoices v hv, ← Nat.card_congr Φ.choice, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- A matrix whose entries are the coefficients of a map between equal top levels, corrected
by the gauges, acts on the rows as the map. -/
theorem row_invariantsMap_of_valueMatrix {Φ : WordFrame N k v} {Φ' : WordFrame N k v'}
    {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'}
    {L : (Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hf : HasValueMatrix f L)
    {M : Matrix {γ // γ ∈ Φ.web.colourings N} {γ // γ ∈ Φ'.web.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ))}
    (hentry : ∀ γ γ', M γ γ' * Φ.gauge γ =
      if (Φ.choice γ).1.1 = (Φ'.choice γ').1.1 then
        Φ'.gauge γ' * L (Φ'.choice γ').1.1 (Φ'.choice γ').1.2 (Φ.choice γ).1.2
      else 0)
    (m : invariants (bottSamelson k v)) :
    Φ'.rows.row (invariantsMap f m) = Matrix.vecMul (Φ.rows.row m) M := by
  refine funext fun (γ' : {γ // γ ∈ Φ'.web.colourings N}) => ?_
  show Φ'.gauge γ' * wordEval v' (levelPoint (Φ'.choice γ').1.1) (Φ'.choice γ').1.2 (f m.1) =
    ∑ γ : {γ // γ ∈ Φ.web.colourings N}, Φ.gauge γ *
      wordEval v (levelPoint (Φ.choice γ).1.1) (Φ.choice γ).1.2 m.1 * M γ γ'
  obtain ⟨hlen, -, hne⟩ := (Φ'.choice γ').2
  have hterm : ∀ γ, Φ.gauge γ *
      wordEval v (levelPoint (Φ.choice γ).1.1) (Φ.choice γ).1.2 m.1 * M γ γ' =
      if (Φ.choice γ).1.1 = (Φ'.choice γ').1.1 then
        Φ'.gauge γ' * (L (Φ'.choice γ').1.1 (Φ'.choice γ').1.2 (Φ.choice γ).1.2 *
          wordEval v (levelPoint (Φ'.choice γ').1.1) (Φ.choice γ).1.2 m.1)
      else 0 := fun γ => by
    rw [mul_right_comm, mul_comm (Φ.gauge γ), hentry]
    split_ifs with e
    · rw [e, mul_assoc]
    · rw [zero_mul]
  rw [hf _ _ hlen hne m, Finset.mul_sum,
    Finset.sum_congr rfl fun γ _ => hterm γ, ← Finset.sum_filter]
  refine (Finset.sum_bij_ne_zero (fun γ _ _ => (Φ.choice γ).1.2) (fun γ _ _ => ?_) ?_ ?_
    fun γ _ _ => rfl).symm
  · simpa using (Φ.choice γ).2.1
  · intro γ hγ _ δ hδ _ e
    refine Φ.choice.injective (Subtype.ext (Prod.ext ?_ e))
    rw [(Finset.mem_filter.1 hγ).2, (Finset.mem_filter.1 hδ).2]
  · intro bs hbs hbne
    have hclosed : bottomLevel v (Φ'.choice γ').1.1 bs = (Φ'.choice γ').1.1 ∧
        ¬ HasEqualLetter v (Φ'.choice γ').1.1 bs := by
      by_contra hc
      refine hbne (mul_eq_zero_of_right _ (mul_eq_zero_of_right _
        (wordEval_eq_zero_of_mem_invariants v _ bs ?_ m.2)))
      rw [hasEqualLetter_levelPoint, show bottomLevel v (levelPoint (Φ'.choice γ').1.1) bs =
        levelPoint (bottomLevel v (Φ'.choice γ').1.1 bs) from comp_bottomLevel _ v _ bs]
      refine (not_and_or.1 hc).imp (fun hb e => hb (funext fun p => ?_)) not_not.1
      exact X_injective (IsFractionRing.injective (MvPolynomial (Fin N) ℚ) _ (congrFun e p))
    refine ⟨Φ.choice.symm ⟨((Φ'.choice γ').1.1, bs), mem_boolLists.1 hbs, hclosed⟩, ?_⟩
    simpa using hbne

/-- **The criterion.**  Such a matrix of the degree of the map realises it. -/
theorem isRealised_of_localMatrix {Φ : WordFrame N k v} {Φ' : WordFrame N k v'}
    {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'}
    {L : (Fin k → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hf : HasLocalMatrix f L) {s : ℤ}
    (hs : ∀ D, ∀ m ∈ homogeneousPart v D, f m ∈ homogeneousPart v' (D + s))
    {M : Matrix {γ // γ ∈ Φ.web.colourings N} {γ // γ ∈ Φ'.web.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ))}
    (hM : IsMatrixOfDegree s M)
    (hentry : ∀ γ γ', M γ γ' * Φ.gauge γ =
      if (Φ.choice γ).1.1 = (Φ'.choice γ').1.1 then
        Φ'.gauge γ' * L (Φ'.choice γ').1.1 (Φ'.choice γ').1.2 (Φ.choice γ).1.2
      else 0) :
    Φ.rows.IsRealised Φ'.rows f s :=
  ⟨hs, M, hM, row_invariantsMap_of_valueMatrix hf.hasValueMatrix hentry⟩

end WordFrame

end Vinyl

end GlFoam
