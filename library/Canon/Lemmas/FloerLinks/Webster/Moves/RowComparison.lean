/-
Totalisations that compute a functor in one degree.
-/
import Canon.Lemmas.FloerLinks.Webster.FiniteTotalQuasiIso
import Canon.Lemmas.FloerLinks.Webster.Moves.SingleRowTotal

/-!
# Totalisations that compute a functor in one degree

Let `Φ` be a finite complex of functors and `η` a natural map to it from a functor `E` placed in
degree `-t`. The totalisation of `Φ` then receives a natural map from the termwise `E`, shifted by
`t`, and this is a quasi-isomorphism on a complex bounded above on whose terms `η` is one. The
functors `Φ` in view are a finite complex of functors after a functor, or followed by one.

## Main results

* `FloerLinks.Webster.exists_shift_to_finTot`
* `FloerLinks.Webster.exists_finTot_to_shift`: the same with the map in the other direction.
* `FloerLinks.Webster.exists_shift_to_comp_finTot`
* `FloerLinks.Webster.exists_shift_to_finTot_comp`
-/

open CategoryTheory Limits ComplexShape HomologicalComplex₂

noncomputable section

namespace FloerLinks.Webster

universe w v u v' u' v'' u'' r

/-- Three squares in a row make a square. -/
theorem comp_three_squares {𝒜 : Type*} [Category 𝒜] {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : 𝒜}
    {f₀ : A₀ ⟶ B₀} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {c : A₀ ⟶ A₁} {i : A₁ ⟶ A₂}
    {j : A₂ ⟶ A₃} {c' : B₀ ⟶ B₁} {i' : B₁ ⟶ B₂} {j' : B₂ ⟶ B₃} (h₁ : f₀ ≫ c' = c ≫ f₁)
    (h₂ : f₁ ≫ i' = i ≫ f₂) (h₃ : f₂ ≫ j' = j ≫ f₃) :
    f₀ ≫ c' ≫ i' ≫ j' = (c ≫ i ≫ j) ≫ f₃ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type u} [Category.{v} B] [Abelian B]
  {R : Type r} [Ring R] (U : B ⥤ ModuleCat.{w} R) [U.Additive] [U.PreservesHomology]
  [U.ReflectsIsomorphisms] {E : A ⥤ B} [E.Additive] {T : B ⥤ B} [T.Additive] {t : ℤ} (s : Finset ℤ)

/-- The totalisation of a functor placed in one degree exists. -/
theorem hasTotals_placedAt (S : A ⥤ B) [S.Additive] (t : ℤ) : HasTotals (placedAt S t) :=
  haveI := Abelian.hasFiniteBiproducts (C := B)
  ⟨fun X => hasTotal_of_finite _ (finite_of_secondSupport {-t} fun p q hq =>
    HomologicalComplex.isZero_single_obj_X (up ℤ) (-t) (S.obj (X.X p)) q (by simpa using hq))⟩

include U in
/-- A natural map from a functor placed in one degree to a finite complex of functors gives one
from the shifted values to the totalisation. -/
theorem exists_shift_to_finTot {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] [HasTotals Φ]
    (η : placedAt (E ⋙ T) t ⟶ Φ) (hΦ : ∀ (M : A) (q : ℤ), q ∉ s → IsZero ((Φ.obj M).X q)) :
    ∃ ζ : E.mapHomologicalComplex (up ℤ) ⋙ CategoryTheory.shiftFunctor (CochainComplex B ℤ) t ⋙
        T.mapHomologicalComplex (up ℤ) ⟶ finTot Φ,
      ∀ (X : CochainComplex A ℤ) (b : ℤ), (∀ i, b < i → IsZero (X.X i)) →
        (∀ i, QuasiIso (η.app (X.X i))) → QuasiIso (ζ.app X) := by
  have := hasTotals_placedAt (E ⋙ T) t
  let comm := (E.mapHomologicalComplex (up ℤ)).commShiftIso t
  refine ⟨{
      app := fun X => (T.mapHomologicalComplex (up ℤ)).map (comm.inv.app X) ≫
        (singleTotalIso (E ⋙ T) t).inv.app X ≫
          total.map ((NatTrans.mapHomologicalComplex η (up ℤ)).app X) (up ℤ)
      naturality := fun X Y f => ?_ }, fun X b hb hη => ?_⟩
  · have h0 := congrArg (T.mapHomologicalComplex (up ℤ)).map (comm.inv.naturality f)
    simp only [Functor.map_comp] at h0
    have h1 := (singleTotalIso (E ⋙ T) t).inv.naturality f
    have h2 := congrArg (fun φ => total.map φ (up ℤ))
      ((NatTrans.mapHomologicalComplex η (up ℤ)).naturality f)
    simp only [total.map_comp] at h2
    exact comp_three_squares h0 h1 h2
  · have h2 : QuasiIso (total.map ((NatTrans.mapHomologicalComplex η (up ℤ)).app X) (up ℤ)) :=
      quasiIso_finTot_app (Φ := placedAt (E ⋙ T) t) U (insert (-t) s)
        (fun M q hq => HomologicalComplex.isZero_single_obj_X (up ℤ) (-t) _ q
          (fun h => hq (h ▸ Finset.mem_insert_self _ _)))
        (fun M q hq => hΦ M q fun h => hq (Finset.mem_insert_of_mem h)) η X b hb hη
    have h1 : QuasiIso ((singleTotalIso (E ⋙ T) t).inv.app X) := inferInstance
    have h0 : QuasiIso ((T.mapHomologicalComplex (up ℤ)).map (comm.inv.app X)) := inferInstance
    exact quasiIso_comp (hφ := h0) (hφ' := quasiIso_comp (hφ := h1) (hφ' := h2) _ _) _ _

include U in
/-- A natural map from a finite complex of functors to a functor placed in one degree gives one
from the totalisation to the shifted values. -/
theorem exists_finTot_to_shift {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] [HasTotals Φ]
    (η : Φ ⟶ placedAt (E ⋙ T) t) (hΦ : ∀ (M : A) (q : ℤ), q ∉ s → IsZero ((Φ.obj M).X q)) :
    ∃ ζ : finTot Φ ⟶ E.mapHomologicalComplex (up ℤ) ⋙
        CategoryTheory.shiftFunctor (CochainComplex B ℤ) t ⋙ T.mapHomologicalComplex (up ℤ),
      ∀ (X : CochainComplex A ℤ) (b : ℤ), (∀ i, b < i → IsZero (X.X i)) →
        (∀ i, QuasiIso (η.app (X.X i))) → QuasiIso (ζ.app X) := by
  have := hasTotals_placedAt (E ⋙ T) t
  let comm := (E.mapHomologicalComplex (up ℤ)).commShiftIso t
  refine ⟨{
      app := fun X => total.map ((NatTrans.mapHomologicalComplex η (up ℤ)).app X) (up ℤ) ≫
        (singleTotalIso (E ⋙ T) t).hom.app X ≫
          (T.mapHomologicalComplex (up ℤ)).map (comm.hom.app X)
      naturality := fun X Y f => ?_ }, fun X b hb hη => ?_⟩
  · have h0 := congrArg (T.mapHomologicalComplex (up ℤ)).map (comm.hom.naturality f)
    simp only [Functor.map_comp] at h0
    have h1 := (singleTotalIso (E ⋙ T) t).hom.naturality f
    have h2 := congrArg (fun φ => total.map φ (up ℤ))
      ((NatTrans.mapHomologicalComplex η (up ℤ)).naturality f)
    simp only [total.map_comp] at h2
    exact comp_three_squares h2 h1 h0
  · have h2 : QuasiIso (total.map ((NatTrans.mapHomologicalComplex η (up ℤ)).app X) (up ℤ)) :=
      quasiIso_finTot_app (Φ' := placedAt (E ⋙ T) t) U (insert (-t) s)
        (fun M q hq => hΦ M q fun h => hq (Finset.mem_insert_of_mem h))
        (fun M q hq => HomologicalComplex.isZero_single_obj_X (up ℤ) (-t) _ q
          (fun h => hq (h ▸ Finset.mem_insert_self _ _))) η X b hb hη
    have h1 : QuasiIso ((singleTotalIso (E ⋙ T) t).hom.app X) := inferInstance
    have h0 : QuasiIso ((T.mapHomologicalComplex (up ℤ)).map (comm.hom.app X)) := inferInstance
    exact quasiIso_comp (hφ := h2) (hφ' := quasiIso_comp (hφ := h1) (hφ' := h0) _ _) _ _

variable {M : Type u''} [Category.{v''} M] [Abelian M]

include U in
/-- The same for a finite complex of functors after a functor `G`. -/
theorem exists_shift_to_comp_finTot {G : A ⥤ M} [G.Additive] {Ψ : M ⥤ CochainComplex B ℤ}
    [Ψ.Additive] [HasTotals Ψ] (η : placedAt (E ⋙ T) t ⟶ G ⋙ Ψ)
    (hΨ : ∀ (N : M) (q : ℤ), q ∉ s → IsZero ((Ψ.obj N).X q)) :
    ∃ ζ : E.mapHomologicalComplex (up ℤ) ⋙ CategoryTheory.shiftFunctor (CochainComplex B ℤ) t ⋙
        T.mapHomologicalComplex (up ℤ) ⟶ G.mapHomologicalComplex (up ℤ) ⋙ finTot Ψ,
      ∀ (X : CochainComplex A ℤ) (b : ℤ), (∀ i, b < i → IsZero (X.X i)) →
        (∀ i, QuasiIso (η.app (X.X i))) → QuasiIso (ζ.app X) := by
  have : HasTotals (G ⋙ Ψ) :=
    ⟨fun X => HasTotals.hasTotal (Ψ := Ψ) ((G.mapHomologicalComplex (up ℤ)).obj X)⟩
  obtain ⟨ζ, hζ⟩ := exists_shift_to_finTot U s η fun N q hq => hΨ (G.obj N) q hq
  exact ⟨{ app := ζ.app, naturality := fun X Y f => ζ.naturality f }, hζ⟩

include U in
/-- The same for a finite complex of functors followed by a functor `F`. -/
theorem exists_shift_to_finTot_comp {F : M ⥤ B} [F.Additive] {Ψ : A ⥤ CochainComplex M ℤ}
    [Ψ.Additive] [HasTotals Ψ] (η : placedAt (E ⋙ T) t ⟶ Ψ ⋙ F.mapHomologicalComplex (up ℤ))
    (hΨ : ∀ (N : A) (q : ℤ), q ∉ s → IsZero ((Ψ.obj N).X q)) :
    ∃ ζ : E.mapHomologicalComplex (up ℤ) ⋙ CategoryTheory.shiftFunctor (CochainComplex B ℤ) t ⋙
        T.mapHomologicalComplex (up ℤ) ⟶ finTot Ψ ⋙ F.mapHomologicalComplex (up ℤ),
      ∀ (X : CochainComplex A ℤ) (b : ℤ), (∀ i, b < i → IsZero (X.X i)) →
        (∀ i, QuasiIso (η.app (X.X i))) → QuasiIso (ζ.app X) := by
  have := Abelian.hasFiniteBiproducts (C := B)
  have hΨF : ∀ (N : A) (q : ℤ), q ∉ s →
      IsZero (((Ψ ⋙ F.mapHomologicalComplex (up ℤ)).obj N).X q) := fun N q hq =>
    F.map_isZero (hΨ N q hq)
  have hT : HasTotals (Ψ ⋙ F.mapHomologicalComplex (up ℤ)) := ⟨fun X => hasTotal_of_finite _
    (finite_of_secondSupport s fun p q hq => hΨF (X.X p) q hq)⟩
  have hT' : ∀ X : CochainComplex A ℤ,
      HasTotal (mapEntries F ((Ψ.mapHomologicalComplex (up ℤ)).obj X)) (up ℤ) := fun X =>
    HasTotals.hasTotal (Ψ := Ψ ⋙ F.mapHomologicalComplex (up ℤ)) X
  have hiso : ∀ X : CochainComplex A ℤ,
      IsIso (totalMapComparison F ((Ψ.mapHomologicalComplex (up ℤ)).obj X)) := fun X =>
    isIso_totalMapComparison_of_finite _ F
      (finite_of_secondSupport s fun p q hq => hΨ (X.X p) q hq)
  obtain ⟨ζ, hζ⟩ := exists_shift_to_finTot U s η hΨF
  refine ⟨{
      app := fun X => ζ.app X ≫ totalMapComparison F ((Ψ.mapHomologicalComplex (up ℤ)).obj X)
      naturality := fun X Y f => ?_ }, fun X b hb hη => ?_⟩
  · have h3 := totalMapComparison_naturality F _ ((Ψ.mapHomologicalComplex (up ℤ)).map f)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ζ.naturality f)).trans
      ((Category.assoc _ _ _).trans ((congrArg (ζ.app X ≫ ·) h3).trans (Category.assoc _ _ _).symm)))
  · have h3 : QuasiIso (totalMapComparison F ((Ψ.mapHomologicalComplex (up ℤ)).obj X)) :=
      haveI := hiso X
      inferInstance
    exact quasiIso_comp (hφ := hζ X b hb hη) (hφ' := h3) _ _

end FloerLinks.Webster
