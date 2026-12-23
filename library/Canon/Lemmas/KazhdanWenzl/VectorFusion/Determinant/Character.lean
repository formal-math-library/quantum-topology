/-
Lines that tangles keep.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Count

/-!
# Characters of the algebra of Birman, Wenzl and Murakami

* `BWMAlgebra.character_ext`: two characters that kill a cup over a cap and agree on a crossing are
  equal.
* `TubaWenzl.Tower.IsTangleLine`: a morphism into a power whose line is kept by the tangles.
* `TubaWenzl.Tower.IsTangleLine.exists_smul_smul`: two such lines, in two categories, with the same
  value of the first crossing have the same character.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl TensorCat Module

namespace BWMAlgebra

variable {k : Type*} [Field k] {lam : kˣ} {δ z : k} {n : ℕ}

/-- A property of the generators that passes to the neighbours holds for all or for none. -/
private theorem forall_of_neighbours {Q : Fin (n - 1) → Prop}
    (h : ∀ i j : Fin (n - 1), i.val + 1 = j.val → (Q i ↔ Q j)) {i : Fin (n - 1)} (hi : Q i)
    (j : Fin (n - 1)) : Q j := by
  have h1 : ∀ (d : ℕ) (i j : Fin (n - 1)), i.val + d = j.val → (Q i ↔ Q j) := by
    intro d
    induction d with
    | zero => exact fun i j hij => by rw [Fin.ext (by omega : i.val = j.val)]
    | succ d ih =>
      exact fun i j hij => (ih i ⟨i.val + d, by omega⟩ rfl).trans (h _ _ (by simp only; omega))
  rcases le_total i.val j.val with hij | hij
  · exact (h1 (j.val - i.val) i j (by omega)).1 hi
  · exact (h1 (i.val - j.val) j i (by omega)).2 hi

/-- A character that kills one cup over a cap kills all. -/
theorem character_e (χ : BWMAlgebra k lam δ z n →ₐ[k] k) {i : Fin (n - 1)}
    (hi : χ (e lam δ z i) = 0) (j : Fin (n - 1)) : χ (e lam δ z j) = 0 := by
  refine forall_of_neighbours (Q := fun j => χ (e lam δ z j) = 0) (fun i j hij => ?_) hi j
  have h1 := congrArg χ ((relations (lam := lam) (δ := δ) (z := z)).e_e_e i j
    (by rw [Nat.dist]; omega))
  have h2 := congrArg χ ((relations (lam := lam) (δ := δ) (z := z)).e_e_e j i
    (by rw [Nat.dist]; omega))
  rw [map_mul, map_mul] at h1 h2
  exact ⟨fun h => by rw [← h2, h, mul_zero, zero_mul], fun h => by rw [← h1, h, mul_zero, zero_mul]⟩

/-- A character has one value at all crossings. -/
theorem character_g (χ : BWMAlgebra k lam δ z n →ₐ[k] k) (i j : Fin (n - 1)) :
    χ (g lam δ z j : BWMAlgebra k lam δ z n) = χ (g lam δ z i : BWMAlgebra k lam δ z n) := by
  refine forall_of_neighbours (Q := fun j => χ (g lam δ z j : BWMAlgebra k lam δ z n) =
    χ (g lam δ z i : BWMAlgebra k lam δ z n)) (fun a b hab => ?_) rfl j
  have h0 : ∀ a : Fin (n - 1), χ (g lam δ z a : BWMAlgebra k lam δ z n) ≠ 0 := fun a h => by
    have h1 := congrArg χ (g lam δ z a : (BWMAlgebra k lam δ z n)ˣ).mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have h1 := congrArg χ ((relations (lam := lam) (δ := δ) (z := z)).braid a b hab)
  simp only [map_mul] at h1
  have h2 : χ (g lam δ z a : BWMAlgebra k lam δ z n) = χ (g lam δ z b : BWMAlgebra k lam δ z n) :=
    mul_left_cancel₀ (mul_ne_zero (h0 a) (h0 b)) (by rw [h1]; ring)
  rw [h2]

/-- Two characters that kill a cup over a cap and agree on a crossing are equal. -/
theorem character_ext {χ χ' : BWMAlgebra k lam δ z n →ₐ[k] k} {i j : Fin (n - 1)}
    (he : χ (e lam δ z i) = 0) (he' : χ' (e lam δ z i) = 0)
    (hg : χ (g lam δ z j : BWMAlgebra k lam δ z n) = χ' (g lam δ z j : BWMAlgebra k lam δ z n)) :
    χ = χ' :=
  algHom_ext (fun a => (character_g χ j a).trans (hg.trans (character_g χ' j a).symm))
    fun a => by rw [character_e χ he, character_e χ' he']

end BWMAlgebra

namespace TubaWenzl.Tower

universe w v u v' u'

variable {k : Type w} [Field k] {P : Param k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {X : C} (T : Tower P fun n => End (lpow X n))

/-- A morphism whose line is kept by all tangles gives a character. -/
theorem exists_character {S : C} {m : ℕ} {f : S ⟶ lpow X m} (hf : f ≠ 0)
    (h : ∀ x, ∃ c : k, T.act f x = c • f) :
    ∃ χ : BWMAlgebra k P.r P.d (-P.eta) m →ₐ[k] k, ∀ x, f ≫ T.genHom m x = χ x • f := by
  choose c hc using h
  have hc' (x) : f ≫ T.genHom m x = c x • f := hc x
  have hinj {a b : k} (h : a • f = b • f) : a = b := smul_left_injective k hf h
  refine ⟨AlgHom.ofLinearMap
    { toFun := c
      map_add' := fun x y => hinj ?_
      map_smul' := fun a x => hinj ?_ } (hinj ?_) fun x y => hinj ?_, hc'⟩
  · rw [← hc', map_add, Preadditive.comp_add, hc', hc', add_smul]
  · rw [← hc', map_smul, Linear.comp_smul, hc', smul_smul]
    rfl
  · change c 1 • f = _
    rw [← hc', map_one, one_smul]
    exact Category.comp_id f
  · change c (x * y) • f = (c x * c y) • f
    rw [← hc', map_mul]
    change f ≫ T.genHom m y ≫ T.genHom m x = _
    rw [← Category.assoc, hc', Linear.smul_comp, hc', smul_smul, mul_comm]

/-- A morphism into a power whose line is kept by all tangles, with the value `c` of the first
crossing, and killed by the last cap. -/
structure IsTangleLine (p : ExactPairing X X) {S : C} {m : ℕ} (f : S ⟶ lpow X (m + 2)) (c : k) :
    Prop where
  /-- The morphism spans a line. -/
  ne_zero : f ≠ 0
  /-- Tangles keep the line. -/
  exists_smul : ∀ x, ∃ t : k, T.act f x = t • f
  /-- The last cap kills it. -/
  comp_lastCap : f ≫ lastCap p m = 0
  /-- The value of the first crossing. -/
  comp_gAt : f ≫ (T.gAt (m + 2) 0 : End (lpow X (m + 2))) = c • f

/-- A morphism that spans the morphisms into a power, without morphisms to two strands fewer. -/
theorem isTangleLine_of_finrank (p : ExactPairing X X) {S : C} {m : ℕ} {f : S ⟶ lpow X (m + 2)}
    {c : k} (hf : f ≠ 0) (h : finrank k (S ⟶ lpow X (m + 2)) = 1) (h0 : ∀ g : S ⟶ lpow X m, g = 0)
    (hg : f ≫ (T.gAt (m + 2) 0 : End (lpow X (m + 2))) = c • f) : T.IsTangleLine p f c where
  ne_zero := hf
  exists_smul x := by
    obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one h hf (T.act f x)
    exact ⟨t, ht.symm⟩
  comp_lastCap := h0 _
  comp_gAt := hg

namespace IsTangleLine

variable [BraidedCategory C] {γ : k} {p : ExactPairing X X} {T : Tower P fun n => End (lpow X n)}
  {O : Type u'} [Category.{v'} O] [Preadditive O] [Linear k O] [MonoidalCategory O]
  [BraidedCategory O] {V : O} {p' : ExactPairing V V} {T' : Tower P fun n => End (lpow V n)}
  {S : C} {D : O} {m : ℕ} {f : S ⟶ lpow X (m + 2)} {i : D ⟶ lpow V (m + 2)} {c : k}

/-- The character of the line kills the last cup over a cap. -/
theorem character_eLast (hf : T.IsTangleLine p f c) (hT : T.IsPowerTower p γ)
    {χ : BWMAlgebra k P.r P.d (-P.eta) (m + 2) →ₐ[k] k}
    (hχ : ∀ x, f ≫ T.genHom (m + 2) x = χ x • f) :
    χ (BWMAlgebra.eLast P.r P.d (-P.eta) m) = 0 := by
  refine (smul_eq_zero.1 ?_).resolve_right hf.ne_zero
  rw [← hχ, T.genHom_eLast, hT.e_eq_lastCap_comp_lastCup, Linear.comp_smul, ← Category.assoc,
    hf.comp_lastCap, zero_comp, smul_zero]

/-- **One character.** Two lines with the same value of the first crossing have one character. -/
theorem exists_smul_smul (hf : T.IsTangleLine p f c) (hT : T.IsPowerTower p γ)
    (hi : T'.IsTangleLine p' i c) (hT' : T'.IsPowerTower p' γ)
    (x : BWMAlgebra k P.r P.d (-P.eta) (m + 2)) :
    ∃ t : k, f ≫ T.genHom (m + 2) x = t • f ∧ i ≫ T'.genHom (m + 2) x = t • i := by
  obtain ⟨χ, hχ⟩ := T.exists_character hf.ne_zero hf.exists_smul
  obtain ⟨χ', hχ'⟩ := T'.exists_character hi.ne_zero hi.exists_smul
  have h1 := T.genHom_g (m + 2) ⟨0, by omega⟩
  have h2 := T'.genHom_g (m + 2) ⟨0, by omega⟩
  have h3 : χ = χ' := BWMAlgebra.character_ext (hf.character_eLast hT hχ)
    (hi.character_eLast hT' hχ') (j := ⟨0, by omega⟩) <|
      (smul_left_injective k hf.ne_zero
        ((hχ _).symm.trans ((congrArg (f ≫ ·) h1).trans hf.comp_gAt))).trans
      (smul_left_injective k hi.ne_zero
        ((hχ' _).symm.trans ((congrArg (i ≫ ·) h2).trans hi.comp_gAt))).symm
  exact ⟨χ x, hχ x, h3 ▸ hχ' x⟩

end IsTangleLine

end TubaWenzl.Tower
