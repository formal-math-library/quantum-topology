import Canon.HigherCat.PointedMorita
import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.AlgRowsConst
import Canon.Lemmas.HigherCat.MoritaRows

/-!
# The row at `(0, …, 0)` inside the composite algebras in rows

The levels of the `Γ`-object of composite algebras in a family of rows whose last `m` entries
are `0` form the `Γ`-object of composite algebras of the row at `(0, …, 0)`.  So the row at
`(0, …, 0)` of rows that present `S` presents the levels of `S` whose last `m` entries are
`0`, and a Morita `Γ`-object of rows completes a `Γ`-object whose levels with last `m` entries
`0` form the `Γ`-object of composite algebras of the row at `(0, …, 0)`.

## Main results

* `HigherCat.rowsAmbient_comp_truncation`: the ambient space of rows, truncated.
* `HigherCat.isAlgGamma_truncation_of_isAlgRows`: the truncation of the `Γ`-object of
  composite algebras in rows.
* `HigherCat.isRowPresentation_truncation`: the row at `(0, …, 0)` presents the truncation.
* `HigherCat.exists_isAlgGamma_of_isMoritaRows`: the `Γ`-object of composite algebras of the
  row at `(0, …, 0)` behind a Morita `Γ`-object of rows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat

open InfinityCat

variable {n m : ℕ}

/-- Appending entries `⦋0⦌` to a multi-index and keeping the first entries gives it back. -/
theorem appendZeroFunctor_comp_takeFunctor (a m : ℕ) :
    appendZeroFunctor a m ⋙ takeFunctor a m = 𝟭 (Fin a → SimplexCategory) :=
  Functor.pi_ext _ _ fun j => appendZeroFunctor_comp_eval_castAdd a m j

/-- Appending entries `⦋0⦌` to a multi-index and keeping the last entries gives the zero
multi-index. -/
theorem appendZeroFunctor_comp_dropFunctor (a m : ℕ) :
    appendZeroFunctor a m ⋙ dropFunctor a m =
      (Functor.const (Fin a → SimplexCategory)).obj (zeroIndex m) :=
  Functor.pi_ext _ _ fun j => appendZeroFunctor_comp_eval_natAdd a m j

/-- Pairing a constant functor with the identity and then uncurrying a functor of two
variables gives the value of that functor at the constant. -/
theorem prod'_const_id_comp_uncurry {A B C : Type*} [Category A] [Category B] [Category C]
    (H : A ⥤ B ⥤ C) (a : A) :
    Functor.prod' ((Functor.const B).obj a) (𝟭 B) ⋙ Functor.uncurry.obj H = H.obj a :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by simp)

/-- At `⟨k⟩`, the levels of the `Γ`-object of all maps into the powers of the rows whose last
`m` entries are `0` form the uple space of all maps into the `k`-th power of the row at
`(0, …, 0)`. -/
theorem truncation_rowsAmbient_obj (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (n : ℕ)
    (k : SegalGamma) :
    (NUpleSimplicialSpace.truncation (n + 1) m).obj ((rowsAmbient 𝒱 n).obj k) =
      (gammaAmbient (𝒱.obj (op (zeroIndex m))) n).obj k := by
  have h1 : (NUpleSimplicialSpace.truncation (n + 1) m).obj ((rowsAmbient 𝒱 n).obj k) =
      Functor.prod' (appendZeroFunctor (n + 1) m ⋙ dropFunctor (n + 1) m).op
          (appendZeroFunctor (n + 1) m ⋙ takeFunctor (n + 1) m).op ⋙
        Functor.uncurry.obj ((𝒱 ⋙ gammaAmbientFunctor n).flip.obj k) := rfl
  rw [h1, appendZeroFunctor_comp_dropFunctor, appendZeroFunctor_comp_takeFunctor]
  exact prod'_const_id_comp_uncurry ((𝒱 ⋙ gammaAmbientFunctor n).flip.obj k) (op (zeroIndex m))

/-- The maps of the `Γ`-object of all maps into the powers, at equal total spaces and equal
multi-indices. -/
theorem gammaAmbient_map_app_eq {V V' : SSet.{u}} (hV : V = V')
    {K K' : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (hK : K = K') {k k' : SegalGamma} (f : k ⟶ k') :
    ((gammaAmbient V n).map f).app K =
      eqToHom (by rw [hV, hK]) ≫ ((gammaAmbient V' n).map f).app K' ≫
        eqToHom (by rw [hV, hK]) := by
  subst hV
  subst hK
  simp

/-- The levels of the `Γ`-object of all maps into the powers of the rows whose last `m`
entries are `0` form the `Γ`-object of all maps into the powers of the row at `(0, …, 0)`. -/
theorem rowsAmbient_comp_truncation (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (n : ℕ) :
    rowsAmbient 𝒱 n ⋙ NUpleSimplicialSpace.truncation (n + 1) m =
      gammaAmbient (𝒱.obj (op (zeroIndex m))) n := by
  refine CategoryTheory.Functor.ext (fun k => truncation_rowsAmbient_obj 𝒱 n k)
    (fun k k' f => ?_)
  ext K : 2
  have hD : (dropFunctor (n + 1) m).obj ((appendZeroFunctor (n + 1) m).obj K.unop) =
      zeroIndex m := Functor.congr_obj (appendZeroFunctor_comp_dropFunctor (n + 1) m) K.unop
  have hT : (takeFunctor (n + 1) m).obj ((appendZeroFunctor (n + 1) m).obj K.unop) =
      K.unop := Functor.congr_obj (appendZeroFunctor_comp_takeFunctor (n + 1) m) K.unop
  have h := gammaAmbient_map_app_eq (n := n)
    (congrArg (fun l => 𝒱.obj (op l)) hD) (congrArg op hT) f
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  exact h

/-- At a multi-index equal to `(0, …, 0)`, the chains of maps between composite algebras of
the row at `(0, …, 0)`, carried along the identification of the ambient spaces, are the chains
of maps of composite algebras of that row. -/
theorem rowAlgLevel_image_eqToHom {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    {l : Fin m → SimplexCategory} (hl : l = zeroIndex m)
    {K K' : Fin (n + 1) → SimplexCategory} (hK : K = K')
    (e : ((algAmbient n).obj ((ihom (gammaUnder.{u}.obj (op k))).obj (𝒱.obj (op l)) ⊗
        NDelta.{u} n)).obj (op K) =
      ((algAmbient n).obj ((ihom (gammaUnder.{u}.obj (op k))).obj (𝒱.obj (op (zeroIndex m))) ⊗
        NDelta.{u} n)).obj (op K')) :
    ((rowAlgLevel π n k ((initFunctor n).obj K) l (K (Fin.last n))).image
        (((algAmbient n).map (deltaPower (π.app (op l)) n k).ι).app (op K))).image (eqToHom e) =
      (algLevel (deltaPower.proj (π.app (op (zeroIndex m))) n k) ((initFunctor n).obj K')
        (K' (Fin.last n))).image
        (((algAmbient n).map (deltaPower (π.app (op (zeroIndex m))) n k).ι).app (op K')) := by
  subst hl
  subst hK
  rw [eqToHom_refl, Subcomplex.image_id, rowAlgLevel_zeroIndex]

/-- The levels of the `Γ`-object of composite algebras in rows whose last `m` entries are `0`
form the `Γ`-object of composite algebras of the row at `(0, …, 0)`. -/
theorem isAlgGamma_truncation_of_isAlgRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (h : IsAlgRows π n Y) :
    IsAlgGamma (π.app (op (zeroIndex m))) n
      (Y ⋙ NUpleSimplicialSpace.truncation (n + 1) m) := by
  obtain ⟨ι, hι⟩ := h
  refine ⟨Functor.whiskerRight ι _ ≫ eqToHom (rowsAmbient_comp_truncation 𝒱 n), fun k K => ?_⟩
  have hD : (dropFunctor (n + 1) m).obj ((appendZeroFunctor (n + 1) m).obj K) =
      zeroIndex m := Functor.congr_obj (appendZeroFunctor_comp_dropFunctor (n + 1) m) K
  have hT : (takeFunctor (n + 1) m).obj ((appendZeroFunctor (n + 1) m).obj K) = K :=
    Functor.congr_obj (appendZeroFunctor_comp_takeFunctor (n + 1) m) K
  have e : ((rowsAmbient 𝒱 n).obj k).obj (op ((appendZeroFunctor (n + 1) m).obj K)) =
      ((gammaAmbient (𝒱.obj (op (zeroIndex m))) n).obj k).obj (op K) :=
    congrArg (fun T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1) => (T.obj k).obj (op K))
      (rowsAmbient_comp_truncation 𝒱 n)
  have hc : ((Functor.whiskerRight ι (NUpleSimplicialSpace.truncation (n + 1) m) ≫
        eqToHom (rowsAmbient_comp_truncation 𝒱 n)).app k).app (op K) =
      (ι.app k).app (op ((appendZeroFunctor (n + 1) m).obj K)) ≫ eqToHom e := by
    rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
    rfl
  have hm := (hι k ((appendZeroFunctor (n + 1) m).obj K)).1
  have h1 : Mono ((ι.app k).app (op ((appendZeroFunctor (n + 1) m).obj K)) ≫ eqToHom e) :=
    @mono_comp _ _ _ _ _ _ hm _ inferInstance
  have h2 : Subcomplex.range
      ((ι.app k).app (op ((appendZeroFunctor (n + 1) m).obj K)) ≫ eqToHom e) =
      (algLevel (deltaPower.proj (π.app (op (zeroIndex m))) n k) ((initFunctor n).obj K)
        (K (Fin.last n))).image
        (((algAmbient n).map (deltaPower (π.app (op (zeroIndex m))) n k).ι).app (op K)) := by
    rw [Subcomplex.range_comp, (hι k ((appendZeroFunctor (n + 1) m).obj K)).2]
    exact rowAlgLevel_image_eqToHom π n k hD hT e
  rw [hc]
  exact ⟨h1, h2⟩

/-- If the rows `π` present `S`, the row at `(0, …, 0)` presents the levels of `S` whose last
`m` entries are `0`: the symmetric monoidal `(∞, 1)`-category of objects and 1-morphisms of
`S`. -/
theorem isRowPresentation_truncation {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)} (h : IsRowPresentation π S) :
    IsRowPresentation (m := 0) (constRows 0 (π.app (op (zeroIndex m))))
      (S ⋙ NUpleSimplicialSpace.truncation (0 + 1) m) := by
  obtain ⟨hπ, Y, B, i, j, hY, hw⟩ := h
  exact ⟨fun _ => hπ _, Y ⋙ NUpleSimplicialSpace.truncation (0 + 1) m,
    B ⋙ NUpleSimplicialSpace.truncation (0 + 1) m, Functor.whiskerRight i _,
    Functor.whiskerRight j _,
    (isAlgRows_constRows_zero_iff _ 0 _).2 (isAlgGamma_truncation_of_isAlgRows hY),
    fun k K => hw k ((appendZeroFunctor (0 + 1) m).op.obj K)⟩

/-- A Morita `Γ`-object of rows comes with the `Γ`-object of composite algebras of the row at
`(0, …, 0)`: the levels, with last `m` entries `0`, of the `Γ`-object of composite algebras
in the rows that it completes. -/
theorem exists_isAlgGamma_of_isMoritaRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (h : IsMoritaRows π n B) :
    ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m))
      (i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B),
      IsAlgGamma (π.app (op (zeroIndex m))) n
          (Y ⋙ NUpleSimplicialSpace.truncation (n + 1) m) ∧
        ∀ k, IsCompletion (i.app k) := by
  obtain ⟨-, Y, i, hY, hi⟩ := h
  exact ⟨Y, i, isAlgGamma_truncation_of_isAlgRows hY, hi⟩

end HigherCat
