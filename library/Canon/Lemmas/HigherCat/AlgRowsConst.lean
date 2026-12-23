import Canon.HigherCat.PointedMorita
import Canon.Lemmas.HigherCat.AlgUpleImage
import Canon.Lemmas.HigherCat.RowAlgZero
import Canon.Lemmas.HigherCat.RowsAmbient
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Composite algebras in constant rows

In the row at `(0, …, 0)` the composite algebras with their maps in the row are the composite
algebras of that row.  In rows constant at a symmetric monoidal infinity-category `q` the
same holds in every row, so the `Γ`-object of composite algebras in these rows is the
`Γ`-object of composite algebras of `q`, extended by further directions in which it is
constant; with no further direction the two notions agree.  The `Γ`-object of composite
algebras in rows is unique up to natural isomorphism.

## Main results

* `HigherCat.rowAlg_constRows`: the composite algebras with their maps in a constant row.
* `HigherCat.isAlgRows_constRows_iff`: composite algebras in constant rows.
* `HigherCat.isAlgRows_constRows_zero_iff`: with no further direction, the `Γ`-object of
  composite algebras in the rows constant at `q` is that of `q`.
* `HigherCat.isAlgRows_nonempty_iso`: uniqueness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat

open InfinityCat

variable {n m : ℕ} {V : SSet.{u}}

/-- In rows constant at `q`, the composite algebras of the row at `(0, …, 0)` with their maps
in any row are the composite algebras of `q`. -/
theorem rowAlg_constRows (q : V ⟶ NFin.{u}) (n m : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    rowAlg (constRows m q) n k I l = compositeAlg (deltaPower.proj q n k) I :=
  compositeAlg_eq_inf_fullSubcomplex q n k I

/-- In rows constant at `q`, the space of chains of maps in any row between composite algebras
of the row at `(0, …, 0)` is the space of chains of maps of composite algebras of `q`. -/
theorem rowAlgLevel_constRows (q : V ⟶ NFin.{u}) (n m : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) (j : SimplexCategory) :
    rowAlgLevel (constRows m q) n k I l j = algLevel (deltaPower.proj q n k) I j :=
  algLevel_eq_range_core q n k I j

/-- In the row at `(0, …, 0)`, the space of chains of maps between composite algebras of the
row is the space of chains of maps of composite algebras of that row. -/
theorem rowAlgLevel_zeroIndex {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (j : SimplexCategory) :
    rowAlgLevel π n k I (zeroIndex m) j =
      algLevel (deltaPower.proj (π.app (op (zeroIndex m))) n k) I j :=
  congrArg (fun A : ((ihom (NDelta.over.{u} I)).obj
      (deltaPower (π.app (op (zeroIndex m))) n k : SSet.{u})).Subcomplex =>
    Subcomplex.range ((core ((ihom (stdSimplex.{u}.obj j)).obj (A : SSet.{u}))).ι ≫
      (ihom (stdSimplex.{u}.obj j)).map A.ι)) (rowAlg_zeroIndex π n k I)

/-- A functor `Y` is the `Γ`-object of composite algebras in the rows constant at `q` exactly
when it has a natural, levelwise injective map to the `Γ`-object of all maps into the
simplicial sets containing the powers of `q`, extended by `m` constant directions, whose image
at `⟨k⟩` and at a multi-index `K` is the space of chains of maps of composite algebras in the
`k`-th power of `q` at the first `n + 1` entries of `K`. -/
theorem isAlgRows_constRows_iff (q : V ⟶ NFin.{u}) (n m : ℕ)
    (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) :
    IsAlgRows (constRows m q) n Y ↔
      ∃ ι : Y ⟶ gammaAmbient V n ⋙ extendRows (n + 1) m,
        ∀ (k : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory),
          Mono ((ι.app k).app (op K)) ∧
            Subcomplex.range ((ι.app k).app (op K)) =
              (algLevel (deltaPower.proj q n k)
                ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
                ((takeFunctor (n + 1) m).obj K (Fin.last n))).image
                (((algAmbient n).map (deltaPower q n k).ι).app
                  (op ((takeFunctor (n + 1) m).obj K))) := by
  constructor
  · rintro ⟨ι, hι⟩
    refine ⟨ι ≫ (rowsAmbientConstIso V n m).hom, fun k K => ?_⟩
    have h : ((ι ≫ (rowsAmbientConstIso V n m).hom).app k).app (op K) = (ι.app k).app (op K) :=
      Category.comp_id _
    rw [h, ← rowAlgLevel_constRows q n m k _ ((dropFunctor (n + 1) m).obj K)]
    exact hι k K
  · rintro ⟨ι, hι⟩
    refine ⟨ι ≫ (rowsAmbientConstIso V n m).inv, fun k K => ?_⟩
    have h : ((ι ≫ (rowsAmbientConstIso V n m).inv).app k).app (op K) = (ι.app k).app (op K) :=
      Category.comp_id _
    have hK := hι k K
    rw [← rowAlgLevel_constRows q n m k _ ((dropFunctor (n + 1) m).obj K)] at hK
    rw [h]
    exact hK

/-- The `Γ`-object of composite algebras of `q`, extended by `m` directions in which it is
constant, is the `Γ`-object of composite algebras in the rows constant at `q`. -/
theorem isAlgRows_constRows {q : V ⟶ NFin.{u}} {n : ℕ}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsAlgGamma q n Y) (m : ℕ) :
    IsAlgRows (constRows m q) n (Y ⋙ extendRows (n + 1) m) := by
  obtain ⟨ι, hι⟩ := h
  exact (isAlgRows_constRows_iff q n m _).2
    ⟨Functor.whiskerRight ι (extendRows (n + 1) m), fun k K =>
      hι k ((takeFunctor (n + 1) m).obj K)⟩

/-- With no further direction, a functor is the `Γ`-object of composite algebras in the rows
constant at `q` exactly when it is the `Γ`-object of composite algebras of `q`. -/
theorem isAlgRows_constRows_zero_iff (q : V ⟶ NFin.{u}) (n : ℕ)
    (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    IsAlgRows (constRows 0 q) n Y ↔ IsAlgGamma q n Y :=
  isAlgRows_constRows_iff q n 0 Y

/-- Any two `Γ`-objects of composite algebras in the rows `π` are naturally isomorphic. -/
theorem isAlgRows_nonempty_iso {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {Y Y' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (h : IsAlgRows π n Y) (h' : IsAlgRows π n Y') : Nonempty (Y ≅ Y') := by
  obtain ⟨ι, hι⟩ := h
  obtain ⟨ι', hι'⟩ := h'
  obtain ⟨e, -⟩ := exists_iso_of_range_eq ι ι' (fun k K => (hι k K.unop).1)
    (fun k K => (hι' k K.unop).1) (fun k K => (hι k K.unop).2.trans (hι' k K.unop).2.symm)
  exact ⟨e⟩

end HigherCat
