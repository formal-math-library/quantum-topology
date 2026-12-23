import Canon.Lemmas.InfinityCat.Limits.LimitTransformation
import Canon.Lemmas.InfinityCat.Operators.ProjectionColimit
import Canon.Lemmas.SSet.NerveSquare

/-!
# The projection formula from a generating dualisable object

Call an object of a stable infinity-category a generator if every property closed under small
colimits and fibres that holds at it holds everywhere.  A transformation between functors of
stable infinity-categories preserving small colimits is invertible if it is invertible at a
generator.  So a symmetric monoidal functor out of a stable infinity-category with a dualisable
generator, such as the modules over an algebra, satisfies the projection formula as soon as its
right adjoint and the tensor products preserve small colimits, whether or not the target has
enough dualisable objects.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, Lemma 9.3.6;
Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `InfinityCat.isInvertibleTransformation_of_generator`: invertibility from a generator.
* `InfinityCat.Operators.satisfiesProjectionFormula_of_generator`: the projection formula.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

/-- A transformation between functors of stable infinity-categories preserving small colimits
is invertible if it is invertible at an object generating under colimits and fibres. -/
theorem isInvertibleTransformation_of_generator {K X : SSet.{u}} [Quasicategory K] [Quasicategory X]
    (hK : IsStableCategory K) (hX : IsStableCategory X) (z₀ : K _⦋0⦌)
    (hgen : ∀ P : K _⦋0⦌ → Prop, P z₀ →
      (∀ (J : SSet.{u}) (_ : ∀ n, Small.{w} (J.obj n)) (p : J ⟶ K)
        (c : (coconeSpace p) _⦋0⦌), (∀ v : J _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c →
          P (coconeApex c)) →
      (∀ (a b z y : K _⦋0⦌) (f'' : Edge a z) (g : Edge z y) (g'' : Edge a b) (f : Edge b y)
        (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
        SSet.IsZeroVertex K z → SSet.IsPullbackSquare τ₁ τ₂ → P b → P y → P a) →
      ∀ x, P x)
    (H : K ⊗ Δ[1] ⟶ X) (h₀ : PreservesSmallColimits.{w} (ι₀ ≫ H))
    (h₁ : PreservesSmallColimits.{w} (ι₁ ≫ H))
    (hz₀ : IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const z₀) (𝟙 Δ[1]) ≫ H)))) :
    IsInvertibleTransformation H := by
  let P : K _⦋0⦌ → Prop := fun x =>
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
  have hcolim : ∀ (J : SSet.{u}) (_ : ∀ n, Small.{w} (J.obj n)) (p : J ⟶ K)
      (c : (coconeSpace p) _⦋0⦌), (∀ v : J _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c →
        P (coconeApex c) := fun J hJ p c hp hc => by
    have hh := isColimitCocone_of_sset hc
    refine IsColimitCocone.isInvertibleEdge_component H hh.1 ?_ ?_ fun k => ?_
    · exact (preservesSmallColimits_iff _).1 h₀ J hJ _ _ hh
    · exact (preservesSmallColimits_iff _).1 h₁ J hJ _ _ hh
    · rw [ι₀_coconeCylinder]
      exact hp k
  intro x
  refine hgen P hz₀ hcolim (fun a b z y f'' g g'' f h τ₁ τ₂ hz hsq hb hy => ?_) x
  obtain ⟨q, q₁, q₂⟩ := exists_square_map τ₁ τ₂
  have hΛ : ∀ n, Small.{w} ((Λ[2, 0] : SSet.{u}).obj n) := fun n => inferInstance
  obtain ⟨hbq, hzq, -⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map q) (τ₂ := (unitSquareTriangle 1 0).map q) q₁ q₂
  have hsq' := (NerveSquare.isPullbackSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map q) (τ₂ := (unitSquareTriangle 1 0).map q) q₁ q₂).2 hsq
  have hd : ((unitSquareEdge 0 0 1 1).map q).edge = h.edge := by
    rw [← τ₁.d₁, ← q₁]
    exact ((unitSquareTriangle 0 1).map q).d₁.symm
  have ha : q.app _ (unitSquareVertex 0 0) = a :=
    ((unitSquareEdge 0 0 1 1).map q).src_eq.symm.trans ((congrArg (K.δ 1) hd).trans h.src_eq)
  have hyq : q.app _ (unitSquareVertex 1 1) = y :=
    ((unitSquareEdge 0 0 1 1).map q).tgt_eq.symm.trans ((congrArg (K.δ 0) hd).trans h.tgt_eq)
  have hzero : P z := by
    let J : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    have : IsEmpty (J _⦋0⦌) := ⟨fun v => v.2.elim⟩
    have : IsEmpty ((J ⊗ Δ[1]) _⦋0⦌) :=
      inferInstanceAs (IsEmpty (J _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
    have hJ : ∀ n, Small.{w} (J.obj n) := fun n =>
      small_of_injective (f := fun v : J.obj n => (PUnit.unit : PUnit.{u + 1})) fun v => v.2.elim
    obtain ⟨c⟩ := nonempty_hom_of_isEmpty (X := J ⊗ Δ[1]) K
    have hc := (isColimitCocone_iff_isStronglyInitial_of_isEmpty c z).2
      (isStronglyInitial_of_isHomInitial hz.1)
    exact IsColimitCocone.isInvertibleEdge_component H hc.1
      ((preservesSmallColimits_iff _).1 h₀ J hJ _ _ hc)
      ((preservesSmallColimits_iff _).1 h₁ J hJ _ _ hc) fun k => k.2.elim
  rw [← ha]
  refine isInvertibleEdge_component_of_isPullbackSquare hK hX H
    ((preservesSmallColimits_iff _).1 h₀ _ hΛ) ((preservesSmallColimits_iff _).1 h₁ _ hΛ) q ?_ ?_
  · exact hsq'
  · intro i j hij
    change P (q.app _ (unitSquareVertex i j))
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hzq.symm ▸ hzero
    · exact hbq.symm ▸ hb
    · exact hyq.symm ▸ hy

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {G : underlyingQCat D ⟶ underlyingQCat C}
  (adj : Adjunction (underlyingFunctor hf) G)

/-- **The projection formula from a dualisable generator.**  No object of the target needs to be
dualisable, and the target need not be presentable. -/
theorem satisfiesProjectionFormula_of_generator [Quasicategory (underlying C.proj : SSet.{u})]
    [Quasicategory (underlying D.proj : SSet.{u})]
    (hst : IsStableCategory (underlying C.proj : SSet.{u}))
    (hTC : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    (hTD : ∀ T, D.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    (hG : PreservesSmallColimits.{w} G.hom) (z₀ : (underlying C.proj : SSet.{u}) _⦋0⦌)
    (hz₀ : IsDualisable C.proj z₀)
    (hgen : ∀ P : (underlying C.proj : SSet.{u}) _⦋0⦌ → Prop, P z₀ →
      (∀ (J : SSet.{u}) (_ : ∀ n, Small.{w} (J.obj n))
        (p : J ⟶ (underlying C.proj : SSet.{u})) (c : (coconeSpace p) _⦋0⦌),
        (∀ v : J _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c → P (coconeApex c)) →
      (∀ (a b z y : (underlying C.proj : SSet.{u}) _⦋0⦌) (f'' : Edge a z) (g : Edge z y)
        (g'' : Edge a b) (f : Edge b y) (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h)
        (τ₂ : Edge.CompStruct g'' f h), SSet.IsZeroVertex (underlying C.proj : SSet.{u}) z →
          SSet.IsPullbackSquare τ₁ τ₂ → P b → P y → P a) →
      ∀ x, P x) :
    SatisfiesProjectionFormula hf adj := by
  intro M N
  refine ⟨exists_isProjectionMap hf adj M N, fun P Q d hd => ?_⟩
  obtain ⟨T, hT⟩ := exists_tensorProduct C
  obtain ⟨T', hT'⟩ := exists_tensorProduct D
  obtain ⟨τ, e₀, e₁, hτ⟩ := exists_projectionTransformation hf adj hT hT' M (𝟙 _)
  refine (hτ N P Q d hd).2 (isInvertibleTransformation_of_generator hst hst z₀ hgen τ ?_ ?_ ?_ N)
  · rw [e₀]
    exact (hTC T hT).2 _
  · have e : lift (SSet.const M) (𝟙 _ ≫ (underlyingFunctor hf).hom) ≫ T' ≫ G.hom =
        (underlyingFunctor hf).hom ≫ (lift (SSet.const M) (𝟙 _) ≫ T') ≫ G.hom := by
      rw [Category.id_comp, Category.assoc (lift _ _), comp_lift_assoc, comp_const,
        Category.comp_id]
    rw [e₁, e]
    exact PresentableObj.preservesSmallColimits_comp ((preservesSmallColimits_iff _).2
      fun _ _ _ _ hh => adj.isColimitCocone_comp hh)
      (PresentableObj.preservesSmallColimits_comp ((hTD T' hT').2 M) hG)
  · obtain ⟨P', Q', d', hd'⟩ := exists_isProjectionMap hf adj M z₀
    exact (hτ z₀ P' Q' d' hd').1 (isInvertibleEdge_projectionMap hf adj hd' hz₀)

end Operators

end InfinityCat
