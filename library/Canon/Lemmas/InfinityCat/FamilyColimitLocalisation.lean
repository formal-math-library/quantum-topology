import Canon.Lemmas.InfinityCat.FamilyColimitPullPush
import Canon.Lemmas.InfinityCat.RelativeNerveConeAdjoint
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Localisations out of colimits in `Pr^L` by pull-push

Let `j : R ⟶ C` be a colimit in `Pr^L` of a family over `S`, `e : R ⟶ M` a map of the families
with right adjoints on the fibres, and `push : M ⟶ D × S` left adjoint over `S` to `pull`.  Then
`e` followed by `push` is a cocone, hence it is the restriction of a colimit-preserving functor
`L : C ⟶ D`, and `L` has a right adjoint, colimit preserving when the right adjoints on the fibres
are and fully faithful when the identity is the colimit of the pull-push round trips.  This is the
formal part of spectral localisation.

## Main results

* `InfinityCat.areNaturallyEquivalentOver_snd`: equivalences over the base of maps into a product.
* `InfinityCat.IsFamilyColimit.exists_pullPush_localisation`: the functor and its adjoint.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open TwoCells (timesQCat)

/-- The underlying simplicial set of a quasicategory is a quasicategory. -/
local instance quasicategory_qcatLocalisation (C : SSet.QCat.{u}) : Quasicategory C.obj :=
  C.property

/-- Maps into a product over the second factor are naturally equivalent over it as soon as their
first components are naturally equivalent. -/
theorem areNaturallyEquivalentOver_snd {R C S : SSet.{u}} [Quasicategory C] {f g : R ⟶ C ⊗ S}
    (h : f ≫ snd C S = g ≫ snd C S)
    (e : AreNaturallyEquivalent (f ≫ fst C S) (g ≫ fst C S)) :
    AreNaturallyEquivalentOver (snd C S) f g := by
  obtain ⟨H, H₀, H₁, hH⟩ := e
  refine ⟨innerFibration_snd C S, lift H (fst R Δ[1] ≫ f ≫ snd C S), ?_, ?_, lift_snd _ _,
    fun k => ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, H₀]
    · rw [Category.assoc, lift_snd, ι₀_fst_assoc]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, H₁]
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc, h]
  · let s := (f ≫ snd C S).app _ k
    let y : Δ[1] ⟶ C ⊗ S := lift (const k) (𝟙 Δ[1]) ≫ lift H (fst R Δ[1] ≫ f ≫ snd C S)
    have hy : y ≫ snd C S = SSet.const s := by
      rw [Category.assoc, lift_snd, lift_fst_assoc, const_comp]
    refine ⟨SSet.yonedaEquiv (Subcomplex.lift y (range_le_fibre _ s _ hy)), rfl,
      Straightening.isInvertibleEdge_fibre (isCoCartesianFibration_snd C S) _
        (isCoCartesianEdge_snd_of_invertible ?_)⟩
    obtain ⟨a, b, ⟨c₁⟩, ⟨c₂⟩⟩ := hH k
    exact SSet.isInvertibleEdge_of_left_right
      (Edge.mk' (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H))) c₁ c₂

namespace IsFamilyColimit

/-- **Localisation out of a colimit in `Pr^L` by pull-push.** -/
theorem exists_pullPush_localisation {S R M C D : SSet.QCat.{u}} {p : R.obj ⟶ S.obj}
    {j : R ⟶ C} (hj : IsFamilyColimit.{w} p j.hom) (hSC : HasColimitsOfShape S.obj C.obj)
    (hD : IsPresentable.{w} D.obj)
    (hSD : ∀ L : C ⟶ D, SSet.PreservesSmallColimits.{w} L.hom →
      PreservesColimitsOfShape S.obj L.hom)
    {q : M.obj ⟶ S.obj} (hq : IsCoCartesianFibration q) (e : R ⟶ M) (he : e.hom ≫ q = p)
    (he' : ∀ x, IsCoCartesianEdge p x → IsCoCartesianEdge q (e.hom.app _ x))
    (heR : ∀ s, ∃ (_ : Quasicategory (fibre p s : SSet.{u}))
      (_ : Quasicategory (fibre q s : SSet.{u}))
      (G : (⟨(fibre q s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre p s : SSet.{u}), inferInstance⟩),
      Nonempty (Adjunction (ObjectProperty.homMk (fibreMap e.hom he s)) G) ∧
        SSet.PreservesSmallColimits.{w} G.hom)
    {pull : timesQCat D S ⟶ M} {push : M ⟶ timesQCat D S}
    (hpush : IsRelativeLeftAdjoint q (snd D.obj S.obj) pull push)
    (hpull : ∀ s, ∃ g : D.obj ⟶ (fibre q s : SSet.{u}),
      g ≫ (fibre q s).ι = lift (𝟙 D.obj) (SSet.const s) ≫ pull.hom ∧
        SSet.PreservesSmallColimits.{w} g)
    (hpushc : ∀ s, SSet.PreservesSmallColimits.{w}
      ((fibre q s).ι ≫ push.hom ≫ fst D.obj S.obj))
    (hpushco : ∀ x, IsCoCartesianEdge q x →
      IsCoCartesianEdge (snd D.obj S.obj) (push.hom.app _ x))
    (hβ : ∀ (L : C ⟶ D) (e' : M ⟶ R), InfinityCat.Adjunction e e' → e'.hom ≫ p = q →
      AreNaturallyEquivalentOver (snd D.obj S.obj) (lift (j.hom ≫ L.hom) p)
        (e.hom ≫ push.hom) →
      ∃ β : (S.obj ⊗ D.obj) ⊗ Δ[1] ⟶ D.obj,
        ι₀ ≫ β = lift (snd S.obj D.obj) (fst S.obj D.obj) ≫ pull.hom ≫ e'.hom ≫ j.hom ≫ L.hom ∧
        ι₁ ≫ β = snd S.obj D.obj ∧
        ∀ d : D.obj _⦋0⦌, IsColimitCocone (lift (𝟙 S.obj) (SSet.const d) ▷ Δ[1] ≫ β) d) :
    ∃ L : C ⟶ D, SSet.PreservesSmallColimits.{w} L.hom ∧
      AreNaturallyEquivalentOver (snd D.obj S.obj) (lift (j.hom ≫ L.hom) p)
        (e.hom ≫ push.hom) ∧
      ∃ R' : D ⟶ C, Nonempty (InfinityCat.Adjunction L R') ∧ IsFullyFaithful R'.hom ∧
        SSet.PreservesSmallColimits.{w} R'.hom := by
  have hpq : push.hom ≫ snd D.obj S.obj = q := hpush.2.1
  have hF : IsFamilyCocone.{w} p ((e.hom ≫ push.hom) ≫ fst D.obj S.obj) := by
    refine ⟨fun s => ?_, fun x hx => ?_⟩
    · obtain ⟨_, _, G, ⟨a⟩, -⟩ := heR s
      have hl : SSet.PreservesSmallColimits.{w} (fibreMap e.hom he s) :=
        fun _ _ _ _ hc => a.mapsToColimit hc
      rw [show (fibre p s).ι ≫ (e.hom ≫ push.hom) ≫ fst D.obj S.obj =
          fibreMap e.hom he s ≫ (fibre q s).ι ≫ push.hom ≫ fst D.obj S.obj by
        rw [fibreMap, Subcomplex.lift_ι_assoc]
        exact congrArg ((fibre p s).ι ≫ ·) (Category.assoc _ _ _)]
      exact PresentableObj.preservesSmallColimits_comp hl (hpushc s)
    · obtain ⟨J⟩ := isInvertibleEdge_fst_of_isCoCartesianEdge (hpushco _ (he' x hx))
      exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩
  obtain ⟨L, hL, hLF⟩ := hj.exists_extension hD hF
  have hover : AreNaturallyEquivalentOver (snd D.obj S.obj) (lift (j.hom ≫ L.hom) p)
      (e.hom ≫ push.hom) :=
    areNaturallyEquivalentOver_snd
      ((lift_snd _ _).trans (he.symm.trans
        ((congrArg (e.hom ≫ ·) hpq.symm).trans (Category.assoc _ _ _).symm)))
      (by rwa [lift_fst])
  obtain ⟨R', a, e', ae, he'p, hR', hff⟩ := hj.exists_rightAdjoint_pullPush hSC hD hL (hSD L hL)
    hq e he he' heR hpush hpull hover
  obtain ⟨β, β₀, β₁, hβc⟩ := hβ L e' ae he'p hover
  exact ⟨L, hL, hover, R', ⟨a⟩, hff β β₀ β₁ hβc, hR'⟩

end IsFamilyColimit

end InfinityCat
