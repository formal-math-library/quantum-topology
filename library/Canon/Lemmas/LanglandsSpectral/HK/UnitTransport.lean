import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsSpectral.HK.ColouredFibration

/-!
# Transports along operations with the same colours

In a family with its colours replaced, two operations with the same image on colours have the
same colour component.  A transport along the first and a transport of the underlying family
along the second that restricts to the same colours give a transport along the second with the
same ends.  For the Hecke map and the projection, whose factorisation parts agree, this reduces
the unit clause of an action to the underlying family.

## Main results

* `LanglandsSpectral.exists_transport_of_colours`
* `LanglandsSpectral.isUnitalAt_colourPullback`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsStatement

namespace LanglandsSpectral

section

variable {O O' : Type u} [Category.{0} O] [Category.{0} O'] {Φ : O ⥤ O'} {A B R : SSet.{u}}
  {qA : A ⟶ nerve O} {qB : B ⟶ nerve O'} {qR : R ⟶ nerve O'} {K : A ⟶ B} {S : R ⟶ B}
  (hK : K ≫ qB = qA ≫ nerveMap Φ) (hS : S ≫ qB = qR) (hqA : IsCoCartesianFibration qA)
  (hqB : IsCoCartesianFibration qB) (hqR : IsCoCartesianFibration qR)
  (hK' : ∀ e, IsCoCartesianEdge qA e → IsLocallyCoCartesianEdge qB (K.app _ e))
  (hS' : ∀ e, IsCoCartesianEdge qR e → IsLocallyCoCartesianEdge qB (S.app _ e))
  [InnerFibration (pullback.lift K qA hK)]
  (hiso : ∀ s, InfinityCat.IsIsofibration
    (fibreMap (pullback.lift K qA hK) (pullback.lift_snd K qA hK) s))

include hK hS hqA hqB hqR hK' hS' hiso

/-- An edge of the fibre product is locally coCartesian if it is so in the underlying family and
its colours are coCartesian. -/
theorem isLocallyCoCartesianEdge_colourPullback {e : (pullback K S) _⦋1⦌}
    (hA : IsLocallyCoCartesianEdge qA ((pullback.fst K S).app _ e))
    (hR : IsLocallyCoCartesianEdge qR ((pullback.snd K S).app _ e)) :
    IsLocallyCoCartesianEdge (pullback.fst K S ≫ qA) e := by
  have hp := isCoCartesianFibration_colourPullback hK hS hqA hqB hqR hK' hS' hiso
  rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hqA] at hA
  rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hqR] at hR
  rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hp]
  have hB' := hqB.of_isPullback (IsPullback.of_hasPullback qB (nerveMap Φ))
  have hX : IsCoCartesianEdge (pullback.snd qR (nerveMap Φ))
      ((toColours hK hS).app _ e) := by
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback qR (nerveMap Φ)) ?_
    rwa [← NatTrans.comp_app_apply, pullback.lift_fst]
  have hcomp : toColours hK hS ≫ pullback.snd qR (nerveMap Φ) = pullback.fst K S ≫ qA :=
    pullback.lift_snd _ _ _
  exact hcomp ▸ isCoCartesianEdge_fibreProduct (isPullback_toColours hK hS)
    (pullback.lift_snd K qA hK) hB'.1 (isCoCartesianEdge_lift hK hqB hK') hA hX

/-- **Transports with the same colours**: a family of locally coCartesian edges of the fibre
product and one of the underlying family with the same restriction to colours and the same ends
give one of the fibre product over the operation of the second, with the ends of the first. -/
theorem exists_transport_of_colours {D : SSet.{u}} {f' : (nerve O) _⦋1⦌}
    (h : D ⊗ Δ[1] ⟶ pullback K S)
    (hh : ∀ x : D _⦋0⦌, IsLocallyCoCartesianEdge (pullback.fst K S ≫ qA)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)))
    (g : D ⊗ Δ[1] ⟶ A) (hg : g ≫ qA = snd D Δ[1] ≫ SSet.yonedaEquiv.symm f')
    (hc : g ≫ K = h ≫ pullback.fst K S ≫ K)
    (hg' : ∀ x : D _⦋0⦌, IsLocallyCoCartesianEdge qA
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ g)))
    (h₀ : SSet.ι₀ ≫ g = SSet.ι₀ ≫ h ≫ pullback.fst K S)
    (h₁ : SSet.ι₁ ≫ g = SSet.ι₁ ≫ h ≫ pullback.fst K S) :
    ∃ h' : D ⊗ Δ[1] ⟶ pullback K S,
      h' ≫ pullback.fst K S ≫ qA = snd D Δ[1] ≫ SSet.yonedaEquiv.symm f' ∧
      (∀ x : D _⦋0⦌, IsLocallyCoCartesianEdge (pullback.fst K S ≫ qA)
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h'))) ∧
      SSet.ι₀ ≫ h' = SSet.ι₀ ≫ h ∧ SSet.ι₁ ≫ h' = SSet.ι₁ ≫ h := by
  have hw : g ≫ K = (h ≫ pullback.snd K S) ≫ S := by
    rw [hc, pullback.condition, Category.assoc]
  have hlocal := fun x => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge
    (isCoCartesianFibration_colourPullback hK hS hqA hqB hqR hK' hS' hiso) _).2 (hh x)
  refine ⟨pullback.lift g (h ≫ pullback.snd K S) hw, ?_, fun x => ?_, ?_, ?_⟩
  · rw [← hg, pullback.lift_fst_assoc]
  · refine isLocallyCoCartesianEdge_colourPullback hK hS hqA hqB hqR hK' hS' hiso ?_ ?_
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst]
      exact hg' x
    · have := isLocallyCoCartesianEdge_colour hK hS hqA hqB hqR hK' hS' hiso _ (hlocal x)
      rw [← SSet.yonedaEquiv_comp, Category.assoc] at this ⊢
      rwa [pullback.lift_snd]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h₀, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h₁, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]

end

/-- **Units from the underlying family**: the replaced colours act as units as soon as, with a
colour fixed, some transport along the Hecke map has in the underlying family a companion along
the projection with the same ends and the same restriction to colours. -/
theorem isUnitalAt_colourPullback {O' : Type (u + 1)} [Category.{0} O']
    {Φ : HeckeActionOperad.{u + 1} ⥤ O'} {A B R : SSet.{u + 1}}
    {qA : A ⟶ nerve HeckeActionOperad.{u + 1}} {qB : B ⟶ nerve O'} {qR : R ⟶ nerve O'}
    {K : A ⟶ B} {S : R ⟶ B} (hK : K ≫ qB = qA ≫ nerveMap Φ) (hS : S ≫ qB = qR)
    (hqA : IsCoCartesianFibration qA) (hqB : IsCoCartesianFibration qB)
    (hqR : IsCoCartesianFibration qR)
    (hK' : ∀ e, IsCoCartesianEdge qA e → IsLocallyCoCartesianEdge qB (K.app _ e))
    (hS' : ∀ e, IsCoCartesianEdge qR e → IsLocallyCoCartesianEdge qB (S.app _ e))
    [InnerFibration (pullback.lift K qA hK)]
    (hiso : ∀ s, InfinityCat.IsIsofibration
      (fibreMap (pullback.lift K qA hK) (pullback.lift_snd K qA hK) s))
    {U : ℕ → R _⦋0⦌ → Prop}
    (H : ∀ (n : ℕ) (v : R _⦋0⦌), U n v →
      let q := pullback.fst K S ≫ qA
      let s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ :=
        ComposableArrows.mk₀ (HeckeActionOperad.heckeObject n)
      let D : SSet.{u + 1} := fibre ((fibre q s).ι ≫ pullback.snd K S) v
      let i : D ⟶ pullback K S :=
        (fibre ((fibre q s).ι ≫ pullback.snd K S) v).ι ≫ (fibre q s).ι
      ∃ (F : D ⟶ fibre q (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject (n + 1))))
        (h : D ⊗ Δ[1] ⟶ pullback K S) (g : D ⊗ Δ[1] ⟶ A),
        h ≫ q = snd D Δ[1] ≫
          SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (HeckeActionOperad.heckeMap n)) ∧
        (∀ x : D _⦋0⦌, IsLocallyCoCartesianEdge q
          (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))) ∧
        SSet.ι₀ ≫ h = i ∧ SSet.ι₁ ≫ h = F ≫ (fibre q _).ι ∧
        g ≫ qA = snd D Δ[1] ≫
          SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (HeckeActionOperad.projectionMap n)) ∧
        g ≫ K = h ≫ pullback.fst K S ≫ K ∧
        (∀ x : D _⦋0⦌, IsLocallyCoCartesianEdge qA
          (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ g))) ∧
        SSet.ι₀ ≫ g = SSet.ι₀ ≫ h ≫ pullback.fst K S ∧
        SSet.ι₁ ≫ g = SSet.ι₁ ≫ h ≫ pullback.fst K S) :
    IsUnitalAt (pullback.fst K S ≫ qA) (pullback.snd K S) U := by
  intro n v hv
  obtain ⟨F, h, g, h1, h2, h3, h4, g1, g2, g3, g4, g5⟩ := H n v hv
  obtain ⟨h', e1, e2, e3, e4⟩ :=
    exists_transport_of_colours hK hS hqA hqB hqR hK' hS' hiso h h2 g g1 g2 g3 g4 g5
  exact ⟨F, F, ⟨h, h1, h2, h3, h4⟩, ⟨h', e1, e2, e3.trans h3, e4.trans h4⟩,
    areNaturallyEquivalent_refl F⟩

end LanglandsSpectral
