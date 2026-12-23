import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Twist

/-!
# The free algebra on some of the letters

The free algebra on the letters with a property embeds into the free algebra on all letters, with
the map killing the other letters as a retraction.  Scalings, strings of a braiding and skew
derivations restrict along the embedding.

## Main definitions

* `FurtherTheorems.PointedHopf.incl`: the embedding.
* `FurtherTheorems.PointedHopf.restr`: the retraction.

## Main statements

* `FurtherTheorems.PointedHopf.restr_incl`, `incl_restr`: the two composites.
* `FurtherTheorems.PointedHopf.exists_incl_eq`: homogeneous elements of a degree with the property.
* `FurtherTheorems.PointedHopf.leftD_incl`, `rightD_incl`: skew derivations at letters with the
  property; the others vanish by `leftD_incl_eq_zero`, `rightD_incl_eq_zero`.
-/

noncomputable section

open FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

variable {k ι : Type*} [Field k] {p : ι → Prop}

/-- Words in the letters with a property are words in all letters. -/
def incl : FreeAlgebra k {i // p i} →ₐ[k] FreeAlgebra k ι :=
  lift k fun i => FreeAlgebra.ι k (i : ι)

@[simp]
theorem incl_ι (i : {i // p i}) : incl (FreeAlgebra.ι k i) = FreeAlgebra.ι k (i : ι) :=
  lift_ι_apply _ _

/-- A scaling restricts to the words in the letters with the property. -/
theorem scaleHom_incl (c : ι → k) (u : FreeAlgebra k {i // p i}) :
    scaleHom c (incl u) = incl (scaleHom (fun i : {i // p i} => c i) u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 j => simp
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The strings of a braiding between letters with the property. -/
theorem incl_adString {q : ι → ι → k} {q' : {i // p i} → {i // p i} → k}
    (h : ∀ a b, q' a b = q a b) (a b : {i // p i}) (n : ℕ) :
    incl (adString q' a b n) = adString q (a : ι) b n := by
  induction n with
  | zero => exact incl_ι b
  | succ n ih =>
    rw [adString, adString, adL_apply, adL_apply, map_sub, map_mul, map_mul, incl_ι, ← ih,
      scaleHom_incl, funext (h a)]

section Degree

/-- A twist restricts to the words in the letters with a property. -/
theorem twist_incl (δ : ι → ι → k) (u : FreeAlgebra k {i // p i}) :
    twist δ (incl u) = incl (twist (fun a b : {i // p i} => δ a b) u) := by
  induction u using induction_left with
  | one => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]
  | mul i v hv => rw [map_mul, incl_ι, twist_ι_mul, hv, scaleHom_incl, twist_ι_mul, map_mul, incl_ι]

variable [DecidableEq ι]

/-- The degree of a word in the letters with a property. -/
theorem wordDegree_map_val (w : List {i // p i}) (i : {i // p i}) :
    wordDegree (w.map Subtype.val) (i : ι) = wordDegree w i := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.map_cons, wordDegree_cons, wordDegree_cons, Pi.add_apply, Pi.add_apply, ih,
      Pi.single_apply, Pi.single_apply]
    exact congrArg (· + _) (if_congr Subtype.coe_inj rfl rfl)

/-- Homogeneous elements in the letters with a property are homogeneous in all letters. -/
theorem incl_mem_freePiece {v : ι → ℤ} (hv : ∀ i, ¬p i → v i = 0) {u : FreeAlgebra k {i // p i}}
    (hu : u ∈ freePiece k fun i : {i // p i} => v i) : incl u ∈ freePiece k v := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    refine Submodule.subset_span ⟨w.map Subtype.val, funext fun i => ?_, ?_⟩
    · by_cases hi : p i
      · exact (wordDegree_map_val w ⟨i, hi⟩).trans (congrFun hw ⟨i, hi⟩)
      · rw [hv i hi]
        exact Nat.cast_eq_zero.2 (List.count_eq_zero.2 (by simp [hi]))
    · simp [wordProd, map_list_prod, Function.comp_def]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- A homogeneous element whose degree has the property is one in the letters with it. -/
theorem exists_incl_eq {v : ι → ℤ} (hv : ∀ i, ¬p i → v i = 0) {x : FreeAlgebra k ι}
    (hx : x ∈ freePiece k v) : ∃ u ∈ freePiece k (fun i : {i // p i} => v i), incl u = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    have hw : ∀ i ∈ w, p i := fun i hi => of_not_not fun h =>
      (List.count_pos_iff.2 hi).ne' (Nat.cast_eq_zero.1 (hv i h))
    obtain ⟨u, rfl⟩ : ∃ u : List {i // p i}, u.map Subtype.val = w :=
      ⟨w.attachWith p hw, List.attachWith_map_subtype_val hw⟩
    refine ⟨wordProd u, Submodule.subset_span
      ⟨u, funext fun i => (wordDegree_map_val u i).symm, rfl⟩, ?_⟩
    simp [wordProd, map_list_prod, Function.comp_def]
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨r • a, Submodule.smul_mem _ r ha, map_smul _ _ _⟩

end Degree

section Restriction

variable [DecidablePred p]

/-- The letters without the property are sent to zero. -/
def restr : FreeAlgebra k ι →ₐ[k] FreeAlgebra k {i // p i} :=
  lift k fun i => if h : p i then FreeAlgebra.ι k ⟨i, h⟩ else 0

@[simp]
theorem restr_ι (i : ι) : restr (p := p) (FreeAlgebra.ι k i) =
    if h : p i then FreeAlgebra.ι k ⟨i, h⟩ else 0 :=
  lift_ι_apply _ _

/-- The restriction is a retraction of the embedding. -/
theorem restr_incl (u : FreeAlgebra k {i // p i}) : restr (incl u) = u := by
  refine DFunLike.congr_fun (f := restr.comp incl) (g := AlgHom.id k _) ?_ u
  exact FreeAlgebra.hom_ext (funext fun i => by simp [i.2])

/-- The other composite kills the letters without the property. -/
theorem incl_restr (u : FreeAlgebra k ι) :
    incl (restr (p := p) u) = scaleHom (fun i => if p i then 1 else 0) u := by
  refine DFunLike.congr_fun (f := incl.comp restr) ?_ u
  exact FreeAlgebra.hom_ext (funext fun i => by by_cases h : p i <;> simp [h])

end Restriction

section Derivations

variable [DecidableEq ι] {q : ι → ι → k} {q' : {i // p i} → {i // p i} → k}

/-- A left derivation at a letter with the property restricts. -/
theorem leftD_incl (h : ∀ a b, q' a b = q a b) (i : {i // p i}) (u : FreeAlgebra k {i // p i}) :
    leftD q i (incl u) = incl (leftD q' i u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, leftD_algebraMap, map_zero]
  | grade1 j => by_cases hj : j = i <;> simp [hj, Subtype.coe_inj]
  | mul a b ha hb => simp only [map_mul, leftD_mul, ha, hb, scaleHom_incl, map_add, h]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- A left derivation at a letter without the property vanishes. -/
theorem leftD_incl_eq_zero {i : ι} (hi : ¬p i) (u : FreeAlgebra k {i // p i}) :
    leftD q i (incl u) = 0 := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, leftD_algebraMap]
  | grade1 j => simp [show (j : ι) ≠ i from fun e => hi (e ▸ j.2)]
  | mul a b ha hb => rw [map_mul, leftD_mul, ha, hb, zero_mul, mul_zero, add_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-- A right derivation at a letter with the property restricts. -/
theorem rightD_incl (h : ∀ a b, q' a b = q a b) (i : {i // p i}) (u : FreeAlgebra k {i // p i}) :
    rightD q i (incl u) = incl (rightD q' i u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, rightD_algebraMap, map_zero]
  | grade1 j => by_cases hj : j = i <;> simp [hj, Subtype.coe_inj]
  | mul a b ha hb => simp only [map_mul, rightD_mul, ha, hb, scaleHom_incl, map_add, ← h]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- A right derivation at a letter without the property vanishes. -/
theorem rightD_incl_eq_zero {i : ι} (hi : ¬p i) (u : FreeAlgebra k {i // p i}) :
    rightD q i (incl u) = 0 := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, rightD_algebraMap]
  | grade1 j => simp [show (j : ι) ≠ i from fun e => hi (e ▸ j.2)]
  | mul a b ha hb => rw [map_mul, rightD_mul, ha, hb, zero_mul, mul_zero, add_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

end Derivations

end FurtherTheorems.PointedHopf
