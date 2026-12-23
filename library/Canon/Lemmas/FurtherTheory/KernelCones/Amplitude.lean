/-
The degrees of a convolution.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformAmplitude
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.ConvolutionCoherent

/-!
# The degrees of a convolution

Derived pullbacks and tensor products raise no degrees, and a pushforward raises them by at most the
number of charts.  So convolution with a bounded coherent kernel raises degrees by a bounded amount.

## Main results

* `FurtherTheory.EquivariantSheaf.exists_bound_convolution`
-/

open CategoryTheory CategoryTheory.Linear Limits AlgebraicGeometry GradedRingDiagram ComplexShape

open CautisKamnitzer

open DerivedCategory (homologyFunctor singleFunctor)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]

/-- The derived pullback of a sheaf has no cohomology in positive degrees. -/
theorem isZero_homology_derivedPullback_single {X : GradedRingDiagram P} {Y : GradedRingDiagram Q}
    (φ : Map X Y) (M : Y.Modules) {n : ℤ} (hn : 0 < n) :
    IsZero ((homologyFunctor X.Modules n).obj
      ((derivedPullback φ).obj ((singleFunctor Y.Modules 0).obj M))) := by
  obtain ⟨e⟩ := BarOpen.nonempty_derivedPullback_single_iso φ M
  refine IsZero.of_iso ?_ ((homologyFunctor X.Modules n).mapIso ((derivedPullback φ).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ Y.Modules 0).app M) ≪≫ e) ≪≫
      (DerivedCategory.homologyFunctorFactors X.Modules n).app _)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ (RightModule.isZero_bar_X _ _ hn)

/-- The degrees of a derived tensor product are at most the sums of those of the factors. -/
theorem isZero_homology_derivedTensor {X : GradedRingDiagram P} {A B : DerivedCategory X.Modules}
    {a a' b b' : ℤ}
    (hA : ∀ p : ℤ, p < a' ∨ a < p → IsZero ((homologyFunctor X.Modules p).obj A))
    (hB : ∀ p : ℤ, p < b' ∨ b < p → IsZero ((homologyFunctor X.Modules p).obj B)) {j : ℤ}
    (hj : a + b < j) :
    IsZero ((homologyFunctor X.Modules j).obj (((derivedTensor X).obj A).obj B)) := by
  refine isZero_homology_obj_of_homology ((derivedTensor X).obj A) hB fun p _ hp => ?_
  refine isZero_homology_obj_of_homology ((derivedTensor X).flip.obj _) hA fun q _ hq => ?_
  exact DerivedTensorOpen.isZero_homology_of_pos _ _ (by omega)

/-- The pushforward raises degrees by at most the number of charts. -/
theorem isZero_homology_derivedPushforwardSnd {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram R}
    {A : DerivedCategory (X.prod Y).Modules} {a a' : ℤ}
    (hA : ∀ p : ℤ, p < a' ∨ a < p → IsZero ((homologyFunctor _ p).obj A)) {j : ℤ}
    (hj : a + Fintype.card ι < j) :
    IsZero ((homologyFunctor Y.Modules j).obj ((derivedPushforwardSnd X Y).obj A)) := by
  refine isZero_homology_obj_of_homology _ hA fun p _ hp => ?_
  let M := (homologyFunctor (X.prod Y).Modules p).obj A
  refine IsZero.of_iso ?_ ((homologyFunctor Y.Modules (j - p)).mapIso
    ((derivedPushforwardSnd X Y).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ (X.prod Y).Modules 0).app M) ≪≫
        (CochainComplex.descendFactors (pushforwardComplex X Y)).app _) ≪≫
      (DerivedCategory.homologyFunctorFactors Y.Modules (j - p)).app _)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (isZero_totalOn_sndSystem (a := 0) (b := 0) ((HomologicalComplex.single _ (up ℤ) 0).obj M)
      (by omega))

variable {N b : ℕ} (hb : b ≤ N) [LinearOrder (Fin b → Fin 2)] (d : ℤ) (w : Fin 2 → ℤ)
  {X : GradedRingDiagram P} {Z : GradedRingDiagram R} [IsLocalizing X] [IsLocalizing Z]

/-- **Convolution with a bounded coherent kernel raises degrees by a bounded amount.** -/
theorem exists_bound_convolution {k m : ℕ}
    (hX : ∀ U, Algebra.IsPolynomialLocalization ℂ (X.ring U) k)
    (hZ : ∀ U, Algebra.IsPolynomialLocalization ℂ (Z.ring U) m)
    {K : DerivedCategory ((chartDiagram hb d w).prod Z).Modules}
    (hK : isBoundedCoherent ((chartDiagram hb d w).prod Z) K) :
    ∃ c : ℤ, ∀ M : (X.prod (chartDiagram hb d w)).Modules, IsCoherent M → ∀ n j : ℤ, n + c < j →
      IsZero ((homologyFunctor (X.prod Z).Modules j).obj
        (((convolution X (chartDiagram hb d w) Z).obj K).obj ((singleFunctor _ n).obj M))) := by
  obtain ⟨⟨a', a, ha⟩, -⟩ := isBoundedCoherent_derivedPullback_of_isPolynomialLocalization
    (Map.proj₂₃ X (chartDiagram hb d w) Z)
    (isPolynomialLocalization_prod (isPolynomialLocalization_chartDiagram hb d w) hZ) hK
  refine ⟨a + Fintype.card (Fin b → Fin 2), fun M hM n j hj =>
    isZero_homology_obj_single _ ?_⟩
  have hM' := isBoundedCoherent_derivedPullback_of_isPolynomialLocalization
    (Map.proj₁₂ X (chartDiagram hb d w) Z)
    (isPolynomialLocalization_prod hX (isPolynomialLocalization_chartDiagram hb d w))
    (isBoundedCoherent_singleFunctor hM 0)
  obtain ⟨⟨⟨c', c, hc⟩, -⟩, ⟨e', e, he⟩, -⟩ := And.intro hM' (isBoundedCoherent_derivedTensor
    (isPolynomialLocalization_prod (isPolynomialLocalization_chartDiagram hb d w)
      (isPolynomialLocalization_prod hX hZ)) hM'
    (isBoundedCoherent_derivedPullback_of_isPolynomialLocalization _
      (isPolynomialLocalization_prod (isPolynomialLocalization_chartDiagram hb d w) hZ) hK))
  refine isZero_homology_derivedPushforwardSnd (a' := e') (a := a) (fun p hp => ?_) (by omega)
  rcases hp with hp | hp
  · exact he p (Or.inl hp)
  · refine isZero_homology_derivedTensor (a := 0) (a' := c') (fun q hq => ?_) ha (by omega)
    rcases hq with hq | hq
    · exact hc q (Or.inl hq)
    · exact isZero_homology_derivedPullback_single _ M hq

end FurtherTheory.EquivariantSheaf
