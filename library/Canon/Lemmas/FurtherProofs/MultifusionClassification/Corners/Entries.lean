/-
Linear Gray categories and the corners of their monomial matrices.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.DualPair
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.EntryFunctor

/-!
# Entries of monomial matrices

Let `S` be a monoid of maps of a finite set, of which exactly one takes a given element to another
given element, and `D` a linear Gray category with this set of objects.  If its 2-categories of
morphisms are not empty and have finite semisimple categories of 1-morphisms then `D` is weakly
equivalent to the corners of its monomial matrices with shapes in `S`.

## Main results

* `FurtherProofs.MultifusionClassification.exists_entries`
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion Limits

namespace FurtherProofs.MultifusionClassification

open GrayCategories Monomial

section

variable {k : Type w} [Field k] {ι : Type} [Finite ι] {S : Submonoid (Function.End ι)}
  {D : LinearGrayCat.{w, u} k ι} {i j : ι} {m m' : matrices S D} {x x' : D.hom i j}

/-- Matrices of zero 1-morphisms are zero. -/
theorem isZero_hom {σ : S} {a b : ∀ l, D.hom l (σ.1 l)} (F : ∀ l, a l ⟶ b l)
    (hF : ∀ l, IsZero (F l)) : IsZero (hom (S := S) F) :=
  (IsZero.iff_id_eq_zero (hom (S := S) F)).2 (funext fun l => (hF l).eq_of_src _ _)

variable (hS : IsRegular S) (hD : ∀ i j (x y : D.hom i j), HasZeroObject (x ⟶ y))

include hS hD

/-- Every 1-morphism between entries of matrices is the entry of a 1-morphism. -/
theorem exists_isEntryHom [DecidableEq ι] (h : IsEntry i m x) (h' : IsEntry i m' x') (f : x ⟶ x') :
    ∃ F : m ⟶ m', IsEntryHom i F f := by
  cases h with
  | @mk σ a =>
    obtain ⟨τ, b⟩ := m'
    obtain rfl : τ = σ := hS.eq_of_apply_eq h'.apply_eq
    obtain rfl := h'.eq
    choose Z hZ using fun l => (hD _ _ (a l) (b l)).zero
    have h := IsEntryHom.mk (S := S) (i := i) (Function.update Z i f)
    rw [Function.update_self] at h
    exact ⟨_, h⟩

/-- Every 1-morphism between matrices that have entries is isomorphic to one that has an entry. -/
theorem exists_isEntryHom_iso (h : IsEntry i m x) (h' : IsEntry i m' x') (F : m ⟶ m') :
    ∃ (G : m ⟶ m') (g : x ⟶ x'), IsEntryHom i G g ∧ Nonempty (G ≅ F) := by
  cases h with
  | @mk σ a =>
    obtain ⟨τ, b⟩ := m'
    obtain rfl : τ = σ := hS.eq_of_apply_eq h'.apply_eq
    obtain rfl := h'.eq
    cases F with
    | of F => exact ⟨hom F, F i, .mk F, ⟨Iso.refl (hom F)⟩⟩
    | zero =>
      choose Z hZ using fun l => (hD _ _ (a l) (b l)).zero
      exact ⟨hom Z, Z i, .mk Z, ⟨(isZero_hom Z hZ).iso ((IsZero.iff_id_eq_zero _).2 rfl)⟩⟩

end

/-- Members of a family are condensates of sums of it. -/
theorem isCondensate_apply {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {α : Sort*}
    (p : α → B) (a : α) : B.IsCondensate p (p a) :=
  ⟨1, fun _ => a, fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => (λ_ _).inv, fun _ => (λ_ _).hom,
    (Fin.sum_univ_one _).trans (λ_ _).inv_hom_id⟩

variable {k : Type w} [Field k] {ι : Type} [Finite ι] [DecidableEq ι]
  {S : Submonoid (Function.End ι)} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E]

section

variable (hS : IsRegular S) (X : CentralCat.{w, u} k ι E) {i j : ι}

/-- Matrices in a corner have an entry, or are zero there. -/
theorem isEntry_or_isZero (m : (matrixPart S X).hom i j) :
    (∃ x : X.toGrayCat.hom i j, IsEntry i m.1 x) ∨ 𝟙 (𝟙 m) = 0 := by
  obtain ⟨⟨σ, a⟩, hm⟩ := m
  by_cases hj : σ.1 i = j
  · subst hj
    exact .inl ⟨a i, .mk a⟩
  · have h : (if i = i then 𝟙 (𝟙 (a i)) else (0 : 𝟙 (a i) ⟶ 𝟙 (a i))) =
        if σ.1 i = j then 𝟙 (𝟙 (a i)) else 0 :=
      congrFun (Cells.cell_injective ((tensorRight_monomialFrame X i ⟨σ, a⟩).symm.trans
        (hm.trans (tensorLeft_monomialFrame X j ⟨σ, a⟩)))) i
    rw [if_pos rfl, if_neg hj] at h
    have h' := (Submodule.Quotient.mk_eq_zero _).2 ((mem_killed_iff X
      (IsEntryTwo.mk (S := S) (i := i) fun l => 𝟙 (𝟙 (a l)))).2 h)
    exact .inr h'

include hS

variable {X} in
/-- Every object is an entry of a matrix in the corner. -/
theorem exists_isEntry (hN : ∀ i j, Nonempty (X.toGrayCat.hom i j)) (x : X.toGrayCat.hom i j) :
    ∃ m : (matrixPart S X).hom i j, IsEntry i m.1 x := by
  obtain ⟨σ, rfl, -⟩ := hS i j
  let a := Function.update (fun l => (hN l (σ.1 l)).some) i x
  have ha : a i = x := Function.update_self ..
  refine ⟨⟨⟨σ, a⟩, (tensorRight_monomialFrame X i ⟨σ, a⟩).trans (Eq.trans ?_
    (tensorLeft_monomialFrame X (σ.1 i) ⟨σ, a⟩).symm)⟩, ha ▸ IsEntry.mk a⟩
  exact congrArg Cells.cell (congrArg twoHom (funext fun l =>
    if_congr (hS.bijective σ).1.eq_iff.symm rfl rfl))

variable (hX : ∀ i j (x y : X.toGrayCat.hom i j), HasZeroObject (x ⟶ y))

include hX

/-- The pairs of an object and a matrix are weakly equivalent to the objects. -/
theorem isWeakEquivalence_fst_entries (hN : ∀ i j, Nonempty (X.toGrayCat.hom i j)) :
    LinearGrayCat.Functor.IsWeakEquivalence (Related.fst.app (entries S X)).functor := by
  refine (entries S X).isWeakEquivalence_fst (fun {i j a b} f => ?_) fun i j x => ?_
  · obtain ⟨F, hF⟩ := exists_isEntryHom hS hX a.mem b.mem f
    exact ⟨⟨f, F, hF⟩, ⟨Iso.refl _⟩⟩
  · obtain ⟨m, hm⟩ := exists_isEntry hS hN x
    exact isCondensate_apply (fun a : (entries S X).rel.P.Obj i j => a.fst) ⟨x, m, hm⟩

/-- The pairs of an object and a matrix are weakly equivalent to the corners. -/
theorem isWeakEquivalence_snd_entries :
    LinearGrayCat.Functor.IsWeakEquivalence (Related.snd.app (entries S X)).functor := by
  refine (entries S X).isWeakEquivalence_snd (fun {i j a b} f g κ => ?_) (fun {i j a b} f => ?_)
    fun i j m => ?_
  · obtain ⟨Θ⟩ := κ
    obtain ⟨θ, hθ⟩ := f.mem.exists_entry g.mem Θ
    refine ⟨θ, ⟨Θ, rfl, hθ⟩, ?_⟩
    rintro θ' ⟨Θ', h, hθ'⟩
    exact (proj_eq_iff X hθ' hθ).1 h
  · obtain ⟨F, g, h, ⟨e⟩⟩ := exists_isEntryHom_iso hS hX a.mem b.mem f
    exact ⟨⟨g, F, h⟩, ⟨(matrixPart S X).clsIso e⟩⟩
  · rcases isEntry_or_isZero X m with ⟨x, hx⟩ | hm
    · exact isCondensate_apply (fun a : (entries S X).rel.P.Obj i j => a.snd) ⟨x, m, hx⟩
    · exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, hm.symm⟩

/-- The pairs of an object and a matrix have duals if the objects do. -/
theorem hasDuals_entries (hN : ∀ i j, Nonempty (X.toGrayCat.hom i j)) (h : X.toGrayCat.HasDuals) :
    (entries S X).cat.toGrayCat.HasDuals := by
  have hs {i j : ι} (x : X.toGrayCat.hom i j) : ∃ a : (entries S X).rel.P.Obj i j, a.fst = x :=
    (exists_isEntry hS hN x).elim fun m hm => ⟨⟨x, m, hm⟩, rfl⟩
  have hF := (isWeakEquivalence_fst_entries hS X hX hN).isEquivalence
  intro i j a
  obtain ⟨⟨y, hy⟩, z, hz⟩ := h (PairPredicates.Obj.fst a)
  obtain ⟨b, rfl⟩ := hs y
  obtain ⟨c, rfl⟩ := hs z
  exact ⟨⟨b, isDualPair_of_map _ hF hy⟩, c, isDualPair_of_map _ hF hz⟩

end

/-- **The entries of monomial matrices.**  A linear Gray category is weakly equivalent to the
corners of its monomial matrices, by a natural zigzag whose middle term has duals if the given one
has. -/
theorem exists_entries (hS : IsRegular S) :
    ∃ (Z : CentralCat.{w, u} k ι E ⥤ CentralCat.{w, u} k ι E) (p : Z ⟶ 𝟭 _)
      (q : Z ⟶ monomial S ⋙ Framed.corners), ∀ X : CentralCat.{w, u} k ι E,
        (∀ i j (x y : X.toGrayCat.hom i j), Linear.IsFiniteSemisimple k (x ⟶ y)) →
        (∀ i j, Nonempty (X.toGrayCat.hom i j)) →
          LinearGrayCat.Functor.IsWeakEquivalence (p.app X).functor ∧
            LinearGrayCat.Functor.IsWeakEquivalence (q.app X).functor ∧
              (X.toGrayCat.HasDuals → (Z.obj X).toGrayCat.HasDuals) := by
  refine ⟨entriesFunctor S ⋙ Related.total, Functor.whiskerLeft (entriesFunctor S) Related.fst,
    Functor.whiskerLeft (entriesFunctor S) Related.snd, fun X hX hN => ?_⟩
  have hX' i j (x y : X.toGrayCat.hom i j) : HasZeroObject (x ⟶ y) := by
    have := (hX i j x y).1
    exact hasZeroObject_of_hasFiniteBiproducts _
  exact ⟨isWeakEquivalence_fst_entries hS X hX' hN, isWeakEquivalence_snd_entries hS X hX',
    hasDuals_entries hS X hX' hN⟩

end FurtherProofs.MultifusionClassification
