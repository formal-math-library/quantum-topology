import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Lemmas.HigherCat.ZeroLineNerve

/-!
# The 2-category of the line and the zero space is complete

The vector spaces of dimension at most one over the field with two elements, under the tensor
product, are the 1-morphisms of a 2-category with one object, whose 2-morphisms are the linear
maps. In it the only invertible 1-morphism is the line, which is the identity, and the only
invertible 2-morphisms are identities: the zero space is not invertible, and the zero map of the
line is not invertible. So its double nerve, the bar construction of `zeroLineGamma`, is a
complete 2-fold Segal space: an `(∞, 2)`-category that is not a groupoid, in which the zero space
is a 1-morphism that has adjoints and is not invertible.

## Main results

* `HigherCat.isCompleteSegalSpace_zeroLineRow`: the nerve of the category of `m`-tuples is a
  complete Segal space.
* `HigherCat.isCompleteSegalSpace_zeroLineColumn`: so is the nerve of the monoid of the two
  spaces.
* `HigherCat.isCompleteNFoldSegal_deloopingSpace_zeroLineGamma`: the bar construction of
  `zeroLineGamma` is a complete 2-fold Segal space.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

section Rows

variable (m : ℕ)

/-- An invertible map between `m`-tuples of spaces is an identity: a map with a right inverse
and a left inverse has the same source and target, and its components on the lines are not
zero. -/
theorem zeroLineRow.exists_σ_eq_of_isInvertible (e : (zeroLineRow m) _⦋1⦌)
    (h : IsInvertible (zeroLineRow m ⋙ discrete) e) :
    ∃ v, (zeroLineRow m).σ (0 : Fin 1) v = e := by
  obtain ⟨⟨g, ⟨c⟩⟩, ⟨g', ⟨c'⟩⟩⟩ := (isInvertible_comp_discrete_iff_exists_compStruct _ e).1 h
  have hs : ∀ P Q, ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 0 1 =
      ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 0 0 := by
    intro P Q
    have h1 : ((show MonoidChain (ZeroLineChain 2) m from c.simplex).1 P Q).val 0 1 =
        ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 0 1 :=
      congrArg (fun x : (zeroLineRow m) _⦋1⦌ =>
        ((show MonoidChain (ZeroLineChain 1) m from x).1 P Q).val 0 1) c.d₂
    have h2 : ((show MonoidChain (ZeroLineChain 2) m from c.simplex).1 P Q).val 0 2 =
        ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 0 0 :=
      congrArg (fun x : (zeroLineRow m) _⦋1⦌ =>
        ((show MonoidChain (ZeroLineChain 1) m from x).1 P Q).val 0 1) c.d₁
    have h3 := ((show MonoidChain (ZeroLineChain 2) m from c.simplex).1 P Q).and_val 0 1 2
      (by decide) (by decide)
    have h4 := ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).and_val 0 0 1
      (by decide) (by decide)
    rw [h1, h2] at h3
    revert h3 h4
    cases ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 0 1 <;>
      cases ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 0 0 <;> simp
  have ht : ∀ P Q, ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 0 1 =
      ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 1 1 := by
    intro P Q
    have h1 : ((show MonoidChain (ZeroLineChain 2) m from c'.simplex).1 P Q).val 1 2 =
        ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 0 1 :=
      congrArg (fun x : (zeroLineRow m) _⦋1⦌ =>
        ((show MonoidChain (ZeroLineChain 1) m from x).1 P Q).val 0 1) c'.d₀
    have h2 : ((show MonoidChain (ZeroLineChain 2) m from c'.simplex).1 P Q).val 0 2 =
        ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 1 1 :=
      congrArg (fun x : (zeroLineRow m) _⦋1⦌ =>
        ((show MonoidChain (ZeroLineChain 1) m from x).1 P Q).val 0 1) c'.d₁
    have h3 := ((show MonoidChain (ZeroLineChain 2) m from c'.simplex).1 P Q).and_val 0 1 2
      (by decide) (by decide)
    have h4 := ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).and_val 0 1 1
      (by decide) (by decide)
    rw [h1, h2] at h3
    revert h3 h4
    cases ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 0 1 <;>
      cases ((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).val 1 1 <;> simp
  refine ⟨(zeroLineRow m).δ (1 : Fin 2) e, ?_⟩
  refine Subtype.ext (a1 := (show MonoidChain (ZeroLineChain 1) m from
    (zeroLineRow m).σ (0 : Fin 1) ((zeroLineRow m).δ (1 : Fin 2) e)))
    (a2 := (show MonoidChain (ZeroLineChain 1) m from e)) ?_
  funext P Q
  apply ZeroLineChain.ext
  funext a b
  fin_cases a <;> fin_cases b
  · rfl
  · exact (hs P Q).symm
  · exact (hs P Q).symm.trans (((show MonoidChain (ZeroLineChain 1) m from e).1 P Q).symm 0 1)
  · exact (hs P Q).symm.trans (ht P Q)

/-- The nerve of the category of `m`-tuples of spaces, with discrete levels, is a complete Segal
space: the only isomorphisms of that category are its identities. -/
theorem isCompleteSegalSpace_zeroLineRow : IsCompleteSegalSpace (zeroLineRow m ⋙ discrete) :=
  (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible (zeroLineRow m)).2
    ⟨inferInstance, fun e => ⟨zeroLineRow.exists_σ_eq_of_isInvertible m e, by
      rintro ⟨v, rfl⟩
      exact isInvertible_degenerate (X := zeroLineRow m ⋙ discrete) v⟩⟩

end Rows

section Column

/-- The nerve of the monoid of the two spaces under the tensor product: an `a`-simplex is a
chain of `a` composable 1-morphisms of the 2-category with one object, with their tensor
products. -/
def zeroLineColumn : SSet.{0} where
  obj a := MonoidChain (ZeroLineChain 0) a.unop.len
  map θ := ↾(MonoidChain.reindex θ.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The first direction of the bar construction of `zeroLineGamma`, at the level `0` of the
second direction, is the nerve of the monoid of the two spaces, with discrete levels. -/
def zeroLineColumnIso :
    zeroLineColumn ⋙ discrete ≅
      (SegalGamma.ofSimplex ⋙ zeroLineGamma) ⋙
        (evaluation _ _).obj (op fun _ : Fin 1 => ⦋0⦌) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y g
    have h := congrArg (fun φ => φ.app (op fun _ : Fin 1 => ⦋0⦌))
      (ofSimplexCompZeroLineGammaIso.hom.naturality g)
    exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (h.symm.trans (Category.comp_id _))))

/-- The nerve of the monoid of the two spaces is strict Segal. -/
instance zeroLineColumn.isStrictSegal : zeroLineColumn.IsStrictSegal :=
  (isSegalSpace_comp_discrete_iff_isStrictSegal zeroLineColumn).1
    (IsSegalSpace.of_iso zeroLineColumnIso.symm
      (isSymmetricMonoidal_zeroLineGamma.isSegalSpace_ofSimplex_comp_evaluation
        (fun _ _ => discrete_kanComplex _) _))

/-- An invertible 1-morphism of the 2-category of the line and the zero space is the identity:
a tensor product with the zero space is never the line. -/
theorem zeroLineColumn.exists_σ_eq_of_isInvertible (e : zeroLineColumn _⦋1⦌)
    (h : IsInvertible (zeroLineColumn ⋙ discrete) e) :
    ∃ v, zeroLineColumn.σ (0 : Fin 1) v = e := by
  obtain ⟨⟨g, ⟨c⟩⟩, -⟩ := (isInvertible_comp_discrete_iff_exists_compStruct _ e).1 h
  have h1 : (show MonoidChain (ZeroLineChain 0) 2 from c.simplex).1 0 1 =
      (show MonoidChain (ZeroLineChain 0) 1 from e).1 0 1 :=
    congrArg (fun x : zeroLineColumn _⦋1⦌ =>
      (show MonoidChain (ZeroLineChain 0) 1 from x).1 0 1) c.d₂
  have h2 : (show MonoidChain (ZeroLineChain 0) 2 from c.simplex).1 0 2 = 1 :=
    (congrArg (fun x : zeroLineColumn _⦋1⦌ =>
      (show MonoidChain (ZeroLineChain 0) 1 from x).1 0 1) c.d₁).trans
      ((show MonoidChain (ZeroLineChain 0) 0 from
        zeroLineColumn.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e).2.1 0 0 le_rfl)
  have h3 := (show MonoidChain (ZeroLineChain 0) 2 from c.simplex).2.2 0 1 2
    (by decide) (by decide)
  rw [h1, h2] at h3
  have h4 : ((show MonoidChain (ZeroLineChain 0) 1 from e).1 0 1).val 0 0 = true := by
    have h5 := congrArg (fun d : ZeroLineChain 0 => d.val 0 0) h3
    simp only [ZeroLineChain.mul_val, ZeroLineChain.one_val, Bool.and_eq_true] at h5
    exact h5.1
  refine ⟨zeroLineColumn.δ (1 : Fin 2) e, ?_⟩
  refine MonoidChain.ext_one (m := (show MonoidChain (ZeroLineChain 0) 1 from
    zeroLineColumn.σ (0 : Fin 1) (zeroLineColumn.δ (1 : Fin 2) e)))
    (m' := (show MonoidChain (ZeroLineChain 0) 1 from e)) ?_
  apply ZeroLineChain.ext
  funext a b
  obtain rfl : a = 0 := Fin.fin_one_eq_zero a
  obtain rfl : b = 0 := Fin.fin_one_eq_zero b
  refine Eq.trans ?_ h4.symm
  exact congrArg (fun d : ZeroLineChain 0 => d.val 0 0)
    ((show MonoidChain (ZeroLineChain 0) 1 from e).2.1 0 0 le_rfl)

/-- The nerve of the monoid of the two spaces, with discrete levels, is a complete Segal space:
the only invertible element of the monoid is its unit, the line. -/
theorem isCompleteSegalSpace_zeroLineColumn : IsCompleteSegalSpace (zeroLineColumn ⋙ discrete) :=
  (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible zeroLineColumn).2
    ⟨inferInstance, fun e => ⟨zeroLineColumn.exists_σ_eq_of_isInvertible e, by
      rintro ⟨v, rfl⟩
      exact isInvertible_degenerate (X := zeroLineColumn ⋙ discrete) v⟩⟩

end Column

section Complete

/-- The bar construction of the symmetric monoidal category of the line and the zero space, the
double nerve of the 2-category with one object whose 1-morphisms are the two spaces and whose
2-morphisms are the linear maps, is a complete 2-fold Segal space: an `(∞, 2)`-category. The
only invertible 1-morphism is the line and the only invertible 2-morphisms are the identities. -/
theorem isCompleteNFoldSegal_deloopingSpace_zeroLineGamma :
    IsCompleteNFoldSegal (deloopingSpace zeroLineGamma) := by
  refine ⟨isSymmetricMonoidal_zeroLineGamma.isNFoldSegal_deloopingSpace
    (fun _ _ => discrete_kanComplex _), fun _ => discrete_kanComplex _, fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · intro k
    have hK : (fun j : Fin 1 => zeroAfter (0 : Fin 2) k j.succ) = fun _ => ⦋0⦌ := by
      funext j
      exact if_pos (Fin.succ_pos j)
    refine isCompleteSegalSpace_slice_zero_joinFirst (SegalGamma.ofSimplex ⋙ zeroLineGamma)
      (zeroAfter 0 k) ?_
    rw [hK]
    exact isCompleteSegalSpace_zeroLineColumn.of_iso zeroLineColumnIso
  · intro k
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine isCompleteSegalSpace_slice_succ_joinFirst (SegalGamma.ofSimplex ⋙ zeroLineGamma) 0
      (zeroAfter 1 k) ?_
    exact (NUpleSimplicialSpace.ofSimplicial_slice _ _ _).symm ▸
      isCompleteSegalSpace_zeroLineRow _

end Complete

end HigherCat
