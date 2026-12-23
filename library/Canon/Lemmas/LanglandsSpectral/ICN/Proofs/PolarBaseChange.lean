import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BaseChangeGluing
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPartsArtin
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDeformations

/-!
# Connected deformations of polar parts over a chart of bundles

Bundles with a polar part are glued from bundles and from the maps out of the second copy of the
first chart along the polar vertex, each part with one least vertex, so their base change to the
affine of a bundle over a smooth algebra has connected deformations in positive degrees.

## Main results

* `LanglandsSpectral.PoleChart.injectiveOnShift_chartBaseChange_forgetPolarHom`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open SSet (overFibreMap)

namespace LanglandsSpectral.PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (P : PoleChart X) {Z : DerivedGeometry.Prestack k}

/-- **Deformations of polar parts over a bundle are connected in positive degrees.** -/
theorem injectiveOnShift_chartBaseChange_forgetPolarHom (hZ : IsPostnikovLocal Z.obj)
    (hi : ∀ n : ℕ, InjectiveOnShift Z.obj n) (x : DiscretePoint (P.bundleStack Z).proj)
    [Algebra.Smooth k x.R] (n : ℕ) :
    InjectiveOnShift (chartBaseChange x (P.forgetPolarHom (Z := Z))) (n + 1 : ℕ) := by
  let R : ObjectProperty IsPolarVertex.{u}.FullSubcategory := fun w => IsBundleVertex w.obj
  let Q : ObjectProperty IsPolarVertex.{u}.FullSubcategory :=
    fun w => w.obj = .chart₀' ∨ w.obj = .polar
  let e : IsPolarVertex.{u}.FullSubcategory := ⟨.polar, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let L : R.FullSubcategory ⥤ IsBundleVertex.{u}.FullSubcategory :=
    IsBundleVertex.lift (R.ι ⋙ IsPolarVertex.ι) fun w => w.property
  let L' : IsBundleVertex.{u}.FullSubcategory ⥤ R.FullSubcategory :=
    R.lift bundleToPolar fun w => w.property
  have hPQ : ∀ ⦃x y : IsPolarVertex.{u}.FullSubcategory⦄, (x ⟶ y) → ¬ R x → Q y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ f h
    have f' : PoleArrow x y := f.hom
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      cases f' <;> simp_all [R, Q, IsBundleVertex]
  have hQP : ∀ ⦃x y : IsPolarVertex.{u}.FullSubcategory⦄, (x ⟶ y) → ¬ Q x → R y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ f h
    have f' : PoleArrow x y := f.hom
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      cases f' <;> simp_all [R, Q, IsBundleVertex]
  have hK : ∀ w, (R ⊓ Q) w → Nonempty (e ⟶ w) := by
    rintro ⟨w, _⟩ ⟨h₁ : IsBundleVertex w, rfl | rfl⟩
    · simp [IsBundleVertex] at h₁
    · exact ⟨𝟙 _⟩
  have hA : ∀ w, Q w →
      Nonempty
        ((⟨.chart₀', Or.inr (Or.inl rfl)⟩ : IsPolarVertex.{u}.FullSubcategory) ⟶ w) := by
    rintro ⟨w, hw⟩ (rfl | rfl)
    exacts [⟨𝟙 _⟩, ⟨ObjectProperty.homMk PoleArrow.chart₀'_polar⟩]
  have hiK : ∀ m : ℕ,
      InjectiveOnShift (diagramStack ((R ⊓ Q).ι ⋙ P.polarDiagram) Z).obj m :=
    fun m => injectiveOnShift_diagramStack_of_least _ (R ⊓ Q) (v := e)
      ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr rfl⟩ hK (hi m)
  let toR := diagramRestrict (F := P.bundleDiagram) Z L (rfl : _ = R.ι ⋙ P.polarDiagram)
  let ofR := diagramRestrict (F := R.ι ⋙ P.polarDiagram) Z L' (rfl : _ = P.bundleDiagram)
  let toK := diagramRestrict (F := R.ι ⋙ P.polarDiagram) Z
    (ObjectProperty.ιOfLE (inf_le_left : R ⊓ Q ≤ R))
    (rfl : _ = (R ⊓ Q).ι ⋙ P.polarDiagram)
  have hto : ofR ≫ toR = 𝟙 _ :=
    (diagramRestrict_comp Z L' rfl L rfl).trans (diagramRestrict_id Z)
  have hof : toR ≫ ofR = 𝟙 _ :=
    (diagramRestrict_comp Z L rfl L' rfl).trans (diagramRestrict_id Z)
  have hR : P.forgetPolar Z ≫ toR = diagramRestrict (F := P.polarDiagram) Z R.ι rfl :=
    diagramRestrict_comp Z bundleToPolar rfl L rfl
  refine injectiveOnShift_pullback_chartMap x P.forgetPolarHom
    (A := (diagramStack (Q.ι ⋙ P.polarDiagram) Z).obj)
    (K := (diagramStack ((R ⊓ Q).ι ⋙ P.polarDiagram) Z).obj)
    (diagramStack _ Z).property (diagramStack _ Z).property (toR ≫ toK)
    (diagramRestrict (F := P.polarDiagram) Z Q.ι rfl)
    (diagramRestrict (F := Q.ι ⋙ P.polarDiagram) Z
      (ObjectProperty.ιOfLE (inf_le_right : R ⊓ Q ≤ Q)) rfl)
    ?_ (fun s => ?_) (isPostnikovLocal_diagramStack _ hZ) n
    (injectiveOnShift_diagramStack_of_least _ Q (Or.inl rfl) hA (hi (n + 1)))
    (hiK (n + 1)) (hiK n)
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ toK) hR).trans (diagramRestrict_parts P.polarDiagram R Q Z))
  · have hid : ∀ W : Over (animatedAlgebras k : SSet.{u + 1}),
        overFibreMap (𝟙 W) s = 𝟙 _ := fun W =>
      pullback.hom_ext (by simp [overFibreMap, pullback.map])
        (by simp [overFibreMap, pullback.map])
    have h := isHomotopyPullback_fibre_diagramRestrict P.polarDiagram R Q Z hPQ hQP s
    have hα : IsIso (overFibreMap toR s) := ⟨overFibreMap ofR s,
      by rw [← pathFibreProduct.overFibreMap_comp_eq, hof]; exact hid _,
      by rw [← pathFibreProduct.overFibreMap_comp_eq, hto]; exact hid _⟩
    exact (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_of_isIso (𝟙 _)) (HigherCat.isWeakEquivalence_of_isIso
        (overFibreMap toR s)) (HigherCat.isWeakEquivalence_of_isIso (𝟙 _))
      (HigherCat.isWeakEquivalence_of_isIso (𝟙 _))
      ((pathFibreProduct.overFibreMap_comp_eq _ _).symm.trans
        ((congrArg (overFibreMap · s) hR).trans (Category.id_comp _).symm))
      (by simp) (by rw [Category.comp_id, ← pathFibreProduct.overFibreMap_comp_eq])
      (by simp) ((pathFibreProduct.overFibreMap_comp_eq _ _).symm.trans ((congrArg
        (overFibreMap · s) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toK) hR).trans
          (diagramRestrict_parts P.polarDiagram R Q Z)))).trans
        (pathFibreProduct.overFibreMap_comp_eq _ _))) h.w).2 h

end LanglandsSpectral.PoleChart

end
