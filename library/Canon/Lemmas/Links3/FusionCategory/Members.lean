import Canon.Lemmas.FSymbol.TransferChosen
import Canon.Published3.FusionCategory.StandardBases

/-!
# The members of an object with a given label

An object of the fusion category of a system of F-symbols is a finite family of labels. It is the
direct sum of the objects `[a]` of its members, and the matrix of a morphism consists of its
coefficients between these summands.
-/

universe v u

noncomputable section

open CategoryTheory

namespace FusionMat

variable {k : Type v} [CommRing k] {S : Type u}

open Classical in
/-- The projections onto the members of an object, followed by the inclusions, add up to the
identity. -/
theorem sum_sum_proj_incl [Fintype S] (Y : Obj k S) [Fintype Y.1] :
    ∑ a, ∑ i : {i : Y.1 // Y.2.2 i = some a}, proj Y i.2 ≫ incl Y i.2 = 𝟙 Y := by
  let e : {i : Y.1 // Y.2.2 i ≠ none} ≃ Σ a, {i : Y.1 // Y.2.2 i = some a} :=
    { toFun := fun i => ⟨liveLabel Y i, i.1, liveLabel_spec Y i⟩
      invFun := fun p => ⟨p.2.1, fun h => Option.some_ne_none p.1 (p.2.2.symm.trans h)⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨a, i, hi⟩ => by
        have key : ∀ b (hb : Y.2.2 i = some b),
            (⟨b, i, hb⟩ : Σ a, {i : Y.1 // Y.2.2 i = some a}) = ⟨a, i, hi⟩ := by
          intro b hb
          obtain rfl := Option.some.inj (hb.symm.trans hi)
          rfl
        exact key _ _ }
  rw [← sum_proj_incl Y, ← Fintype.sum_sigma' fun a (i : {i : Y.1 // Y.2.2 i = some a}) =>
    proj Y i.2 ≫ incl Y i.2, ← Equiv.sum_comp e]
  refine Finset.sum_congr ?_ fun i _ => rfl
  ext
  simp

/-- The entries of a matrix followed by the projection onto a member. -/
theorem comp_proj_val {Y Z : Obj k S} (f : Y ⟶ Z) {a : S} (i : Y.1) {j : Z.1}
    (hj : Z.2.2 j = some a) : (f ≫ proj Z hj).1 i (star a) = f.1 i j := by
  classical
  let _ : Fintype Z.1 := Z.2.1
  rw [comp_val, Finset.sum_eq_single j]
  · simp [proj]
  · intro l _ hl
    simp [proj, hl]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- An entry of a matrix is its coefficient between the two members. -/
theorem incl_comp_proj_val {Y Z : Obj k S} (f : Y ⟶ Z) {a : S} {i : Y.1} {j : Z.1}
    (hi : Y.2.2 i = some a) (hj : Z.2.2 j = some a) :
    (incl Y hi ≫ f ≫ proj Z hj).1 (star a) (star a) = f.1 i j := by
  classical
  let _ : Fintype Y.1 := Y.2.1
  rw [comp_val, Finset.sum_eq_single i]
  · rw [comp_proj_val]
    simp [incl]
  · intro l _ hl
    simp [incl, hl]
  · exact fun h => absurd (Finset.mem_univ i) h

open Classical in
/-- The basis vector of a splitting space includes the summand `c` of the product of two members. -/
theorem vec_comp_tensorHom_incl_val [Fintype S] [DecidableEq S] (N : S → S → S → Prop)
    [∀ s t u, Decidable (N s t u)] {Y Z : Obj k S} {a b c : S} (hN : N a b c) {i : Y.1} {j : Z.1}
    (hi : Y.2.2 i = some a) (hj : Z.2.2 j = some b) (l : (tensorObj N Y Z).1) :
    (vec (k := k) N a b c ≫ tensorHom N (incl Y hi) (incl Z hj)).1 (star c) l =
      if l = (i, j, c) then 1 else 0 := by
  obtain ⟨i', j', c'⟩ := l
  rw [comp_tensor_val, Finset.sum_eq_single c]
  · refine (congrArg (_ * ·) (tensorHom_tidx N (incl Y hi) (incl Z hj) _ _ _ i' j' c')).trans ?_
    have h : tensorLabel N ((unitObj (k := k) a).2.2 (star a))
        ((unitObj (k := k) b).2.2 (star b)) c ≠ none := by
      simp [tensorLabel, unitObj_lbl, hN]
    rw [vec_val, if_pos ⟨rfl, hN⟩, one_mul]
    by_cases h1 : c' = c
    · subst h1
      rw [if_pos ⟨rfl, h⟩]
      by_cases h2 : i' = i <;> by_cases h3 : j' = j <;> simp [incl, h2, h3]
    · rw [if_neg fun h' => h1 h'.1.symm,
        if_neg fun h' => h1 (Prod.ext_iff.1 (Prod.ext_iff.1 h').2).2]
  · intro c' _ hc'
    rw [vec_val, if_neg fun h => hc' h.1, zero_mul]
  · exact fun h => absurd (Finset.mem_univ c) h

end FusionMat

namespace Published3.FSymbolSystem

variable {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S] {T : FSymbolSystem k S}

/-- The members of an object with a given label. -/
def Members (X : T.MatrixCat) (a : S) : Type u :=
  {i : X.1 // X.2.2 i = some a}

instance (X : T.MatrixCat) (a : S) : DecidableEq (Members X a) :=
  Classical.decEq _

instance (X : T.MatrixCat) (a : S) : Fintype (Members X a) :=
  @Subtype.fintype X.1 (fun i => X.2.2 i = some a) (fun _ => Classical.propDecidable _) X.2.1

/-- An object is the direct sum of the objects `[a]` of its members. -/
def memberDecomp (Y : T.MatrixCat) : FSymbol.Realization.Decomp (C := T.MatrixCat)
    T.standardBases.toRealization (Members Y) Y where
  ι _ i := FusionMat.incl Y i.2
  π _ i := FusionMat.proj Y i.2
  ι_π _ i := FusionMat.incl_proj Y i.2
  ι_π_of_ne _ i j h := FusionMat.incl_proj_of_ne Y i.2 j.2 fun h' => h (Subtype.ext h')
  sum_π_ι := by
    let _ : Fintype Y.1 := Y.2.1
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (FusionMat.sum_sum_proj_incl (k := k) Y)
    exact Finset.sum_congr (congrArg (fun I => @Finset.univ _ I) (Subsingleton.elim _ _))
      fun i _ => rfl

/-- The coefficients of a morphism between the members of two objects are the entries of its
matrix. -/
theorem entry_memberDecomp {Y Z : T.MatrixCat} (f : Y ⟶ Z) (a : S) (i : Members Y a)
    (j : Members Z a) :
    (memberDecomp Y).entry (memberDecomp Z) f a i j = f.1 i.1 j.1 :=
  FusionMat.incl_comp_proj_val f i.2 j.2

open MonoidalCategory Classical in
/-- The summand `c` of the product of two members is a member of the product of the objects. -/
theorem entry_tensor_memberDecomp (Y Z : T.MatrixCat) {a b c : S} (hN : T.N a b c) (i : Members Y a)
    (j : Members Z b) (l : Members (Y ⊗ Z) c) :
    ((memberDecomp Y).tensor (memberDecomp Z)).entry (memberDecomp (Y ⊗ Z)) (𝟙 (Y ⊗ Z)) c
      ⟨⟨(a, b), hN⟩, i, j⟩ l = if l.1 = (i.1, j.1, c) then 1 else 0 := by
  have h1 := FusionMat.vec_comp_tensorHom_incl_val (k := k) T.N hN i.2 j.2 l.1
  have h2 := FusionMat.comp_proj_val (FusionMat.vec (k := k) T.N a b c ≫
    FusionMat.tensorHom T.N (FusionMat.incl Y i.2) (FusionMat.incl Z j.2)) (FusionMat.star c) l.2
  exact Eq.trans (congrArg (fun g => FSymbol.Realization.coeff (C := T.MatrixCat)
    T.standardBases.toRealization c (((memberDecomp Y).tensor (memberDecomp Z)).ι c
      ⟨⟨(a, b), hN⟩, i, j⟩ ≫ g)) (Category.id_comp ((memberDecomp (Y ⊗ Z)).π c l)))
    ((h2.trans h1).trans (if_congr Iff.rfl rfl rfl))

/-- The decomposition of all objects into their members. -/
def memberChoice (T : FSymbolSystem k S) : FSymbol.Realization.DecompChoice (C := T.MatrixCat)
    T.standardBases.toRealization where
  idx := Members
  decomp := memberDecomp

end Published3.FSymbolSystem
