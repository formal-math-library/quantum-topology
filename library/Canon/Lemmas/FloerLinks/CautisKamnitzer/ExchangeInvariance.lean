/-
Exchanges of dots along isomorphisms and shifts of kernels.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.ThetaShift
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerExchanges
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformKernelShift

/-!
# Exchanges of dots along isomorphisms and shifts of kernels

Whether the transform of a kernel exchanges two dots at an object depends on the kernel only up to
isomorphism, and is kept when the kernel is shifted, as the dots commute with shifts.  So it is
enough to check exchanges for kernels that are sheaves in degree zero.

## Main results

* `CautisKamnitzer.ExchangesDots.of_iso`, `CautisKamnitzer.ExchangesDots.shift`
* `CautisKamnitzer.exchangesDots_shiftTwist`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable {w : Fin 2 → ℤ} {N n m : ℕ} {hn : n < N} {hm : m < N} {e : Fin n → ℂ} {e' : Fin m → ℂ}
  {A : DerivedCategory (chartDiagram hn.le 2 w).Modules}

/-- The dot of a shift is the shift of the dot, up to the exchange of the shifts. -/
theorem deformedTheta_app_shift {N n : ℕ} (hn : n < N) (c : Fin n → ℂ) (d : ℤ) (w : Fin 2 → ℤ)
    (y : ℤ) (X : DerivedCategory (chartDiagram hn.le d w).Modules) :
    (deformedTheta hn c d w).app (X⟦y⟧) =
      ((deformedTheta hn c d w).app X)⟦y⟧' ≫
        (shiftFunctorComm _ (2 : ℤ) y).hom.app (((chartDiagram hn.le d w).derivedTwist (-d)).obj X) ≫
          (shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)).map
            ((((chartDiagram hn.le d w).derivedTwist (-d)).commShiftIso y).inv.app X) :=
  SquareZeroThickening.Cover.obstruction_shift (deformedThickening hn c d w)
    (deformedFreeCover hn c d w) (deformedThickening hn c d w).T.mapDerivedCategoryFactors y X

/-- **Exchanges do not see isomorphisms of kernels.** -/
theorem ExchangesDots.of_iso
    {K L : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}
    (h : ExchangesDots w hn hm K e e' A) (f : K ≅ L) : ExchangesDots w hn hm L e e' A := by
  let _ := wordOrder n
  let Φ := fourierMukai (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w)
  let τ := fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w)
  have h₁ := (Φ.map f.hom).naturality ((deformedTheta hn e 2 w).app A)
  have h₂ := NatTrans.congr_app (τ.hom.naturality f.hom) A
  have h₃ := (deformedTheta hm e' 2 w).naturality ((Φ.map f.hom).app A)
  dsimp [Φ, τ] at h₁ h₂ h₃
  unfold ExchangesDots kernelTransform at h ⊢
  simp only [Iso.app_hom] at h ⊢
  rw [← cancel_epi (((fourierMukai (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w)).map f.hom).app
    A), ← reassoc_of% h₁, h₂, reassoc_of% h]
  exact h₃.symm

/-- An exchange of natural maps passes to a functor that is a shift of the given one. -/
private theorem exchange_of_shifted {D E : Type*} [Category* D] [Category* E] {F F' : D ⥤ E}
    {T : D ⥤ D} {T' : E ⥤ E} {S : E ⥤ E} (ι : F' ⟶ F ⋙ S) (θ' : 𝟭 E ⟶ T') {A : D}
    [IsIso (ι.app A)] (θ : A ⟶ T.obj A) {η : F.obj (T.obj A) ⟶ T'.obj (F.obj A)}
    {η' : F'.obj (T.obj A) ⟶ T'.obj (F'.obj A)}
    (c : T'.obj (S.obj (F.obj A)) ≅ S.obj (T'.obj (F.obj A)))
    (hc : θ'.app (S.obj (F.obj A)) ≫ c.hom = S.map (θ'.app (F.obj A)))
    (hη : η' ≫ T'.map (ι.app A) ≫ c.hom = ι.app (T.obj A) ≫ S.map η)
    (h : F.map θ ≫ η = θ'.app (F.obj A)) : F'.map θ ≫ η' = θ'.app (F'.obj A) := by
  have hθ' := θ'.naturality (ι.app A)
  dsimp at hθ'
  rw [← cancel_mono (T'.map (ι.app A) ≫ c.hom)]
  simp only [Category.assoc]
  rw [hη, NatTrans.naturality_assoc, ← reassoc_of% hθ', hc, Functor.comp_map, ← Functor.map_comp, h]

/-- **Exchanges are kept by shifts of kernels.** -/
theorem ExchangesDots.shift
    {K : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}
    (h : ExchangesDots w hn hm K e e' A) (y : ℤ) : ExchangesDots w hn hm (K⟦y⟧) e e' A := by
  let _ := wordOrder n
  refine exchange_of_shifted (S := shiftFunctor _ y)
    ((fourierMukaiKernelShiftIso (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w) y).hom.app K)
    (deformedTheta hm e' 2 w) ((deformedTheta hn e 2 w).app A)
    ((shiftFunctor _ (2 : ℤ)).mapIso
      ((((chartDiagram hm.le 2 w).derivedTwist (-2)).commShiftIso y).app _) ≪≫
      (shiftFunctorComm _ y (2 : ℤ)).app _) ?_
    (fourierMukaiKernelShiftIso_exchange (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w) (-2) y
      K A) h
  dsimp
  rw [deformedTheta_app_shift, ← shiftFunctorComm_symm _ (2 : ℤ) y]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Iso.symm_hom]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]

/-- **Exchanges pass to the shifts and twists of a sheaf**, once they hold for the twisted sheaf
in degree zero. -/
theorem exchangesDots_shiftTwist
    {M : ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules} (s t : ℤ)
    (h : ExchangesDots w hn hm ((DerivedCategory.singleFunctor _ 0).obj
      ((((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).twist t).obj M)) e e' A)
    {K : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}
    (f : K ≅ (shiftTwist _ s t).obj ((DerivedCategory.singleFunctor _ 0).obj M)) :
    ExchangesDots w hn hm K e e' A :=
  (h.shift s).of_iso (f ≪≫
    ((((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).derivedTwist t).commShiftIso s).app
      _ ≪≫
    (shiftFunctor _ s).mapIso ((derivedTwistSingleIso _ t 0).app M)).symm

end CautisKamnitzer

end
