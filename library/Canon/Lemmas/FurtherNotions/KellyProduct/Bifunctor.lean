/-
Extension of functors of two variables to cocontinuous bilinear functors.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.Extension
import Canon.Lemmas.FurtherNotions.KellyProduct.Extension
import Canon.Lemmas.FurtherNotions.KellyProduct.Orthogonal
import Mathlib.CategoryTheory.ObjectProperty.Local

/-!
# Extending functors of two variables

Let `V : Y ⥤ M` and `V' : Y' ⥤ N` be functors from small categories to locally presentable linear
categories with fully faithful nerves.

* `FurtherNotions.KellyProduct.essImage_restrictAlong`: the functors on `Y` that extend to cocontinuous
  linear functors on `M`.
* `FurtherNotions.KellyProduct.exists_bifunctor`: a functor `Ψ : Y ⥤ Y' ⥤ L` is the restriction of a
  cocontinuous bilinear functor `M ⥤ N ⥤ L` when it is represented in each variable.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite PrTensor BraidedDualizability.TensDual

namespace FurtherNotions.KellyProduct

variable {k : Type u} [Field k] {Y Y' : Type u} [SmallCategory Y] [SmallCategory Y']
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{u} M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [IsLocallyPresentable.{u} N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- Morphisms to a fixed object turn colimits into limits of modules. -/
theorem preservesLimitsOfShape_linearYoneda_obj (l : L) (J : Type u) [SmallCategory J] :
    PreservesLimitsOfShape J ((linearYoneda k L).obj l) := by
  have : PreservesLimitsOfShape J ((linearYoneda k L).obj l ⋙ forget (ModuleCat.{u} k)) :=
    inferInstanceAs (PreservesLimitsOfShape J (yoneda.obj l))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget (ModuleCat.{u} k))

/-- Restriction of cocontinuous linear functors along a functor. -/
abbrev restrictAlong (k : Type u) [Field k] {M : Type (u + 1)} [Category.{u} M] [Preadditive M]
    [Linear k M] (V : Y ⥤ M) (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] :
    (cocontinuousLinear k M L).FullSubcategory ⥤ Y ⥤ L :=
  (cocontinuousLinear k M L).ι ⋙ (Functor.whiskeringLeft Y M L).obj V

variable [IsLocallyPresentable.{u} L]

instance (V : Y ⥤ M) [(nerve k V).Full] [(nerve k V).Faithful] : (restrictAlong k V L).Full where
  map_surjective {F G} τ := by
    obtain ⟨γ, hγ⟩ := (isCocontDense V L F.obj G.obj F.property G.property).2 τ
    exact ⟨ObjectProperty.homMk γ, hγ⟩

instance (V : Y ⥤ M) [(nerve k V).Full] [(nerve k V).Faithful] :
    (restrictAlong k V L).Faithful where
  map_injective {F G} _ _ h :=
    ObjectProperty.hom_ext _ ((isCocontDense V L F.obj G.obj F.property G.property).1 h)

omit [IsLocallyPresentable.{u} M] in
/-- A functor extends along a functor with fully faithful nerve when its nerve is represented. -/
theorem essImage_restrictAlong (V : Y ⥤ M) [(nerve k V).Full] [(nerve k V).Faithful] {Ψ : Y ⥤ L}
    (h : ∀ l, (nerve k V).essImage ((nerve k Ψ).obj l)) : (restrictAlong k V L).essImage Ψ := by
  have : HasColimitsOfSize.{u, u} L :=
    PrTensorLemmas.hasColimits_of_isLocallyPresentable ‹IsLocallyPresentable.{u} L›
  obtain ⟨E, hE, e⟩ := exists_extension V Ψ h
  exact ⟨⟨E, hE⟩, e⟩

/-- A family of functors on `Y` extends to a family of cocontinuous linear functors on `M` when each
member is represented along `V`. -/
theorem exists_family (V : Y ⥤ M) [(nerve k V).Full] [(nerve k V).Faithful] {Z : Type*} [Category Z]
    (X : Z ⥤ Y ⥤ L) (h : ∀ z l, (nerve k V).essImage ((nerve k (X.obj z)).obj l)) :
    ∃ T : Z ⥤ M ⥤ L, (∀ z, IsCocontinuousLinear k (T.obj z)) ∧
      Nonempty (T ⋙ (Functor.whiskeringLeft Y M L).obj V ≅ X) := by
  have hX (z : Z) : (restrictAlong k V L).essImage (X.obj z) := essImage_restrictAlong V (h z)
  exact ⟨Functor.essImage.liftFunctor X (restrictAlong k V L) hX ⋙ (cocontinuousLinear k M L).ι,
    fun z => (Functor.essImage.liftFunctor X (restrictAlong k V L) hX |>.obj z).property,
    ⟨Functor.essImage.liftFunctorCompIso X (restrictAlong k V L) hX⟩⟩

/-- The presheaves of morphisms to `l` out of the values of a family of functors. -/
abbrev familyNerve (X : N ⥤ Y ⥤ L) (l : L) : Nᵒᵖ ⥤ Yᵒᵖ ⥤ ModuleCat.{u} k :=
  X.op ⋙ Functor.opHom Y L ⋙
    (Functor.whiskeringRight Yᵒᵖ Lᵒᵖ (ModuleCat.{u} k)).obj ((linearYoneda k L).obj l)

omit [IsLocallyPresentable.{u} L] in
/-- If a family of functors on `Y`, cocontinuous in its parameter, is represented along `V` at the
values of `V'`, then it is represented everywhere. -/
theorem essImage_nerve_of_dense (V : Y ⥤ M) [(nerve k V).Full] [(nerve k V).Faithful] (V' : Y' ⥤ N)
    [(nerve k V').Full] [(nerve k V').Faithful] (X : N ⥤ Y ⥤ L)
    (hX : ∀ y, PreservesColimitsOfSize.{u, u} (X.flip.obj y))
    (h : ∀ y' l, (nerve k V).essImage ((nerve k (X.obj (V'.obj y'))).obj l)) (n : N) (l : L) :
    (nerve k V).essImage ((nerve k (X.obj n)).obj l) := by
  obtain ⟨I, A, B, f, hf⟩ := exists_essImage_nerve_iff (k := k) V
  let W : MorphismProperty (Yᵒᵖ ⥤ ModuleCat.{u} k) := .ofHoms f
  have hW (F : Yᵒᵖ ⥤ ModuleCat.{u} k) : (nerve k V).essImage F ↔ W.isLocal F :=
    (hf F).trans ⟨fun h _ _ _ ⟨i⟩ => h i, fun h i => h _ ⟨i⟩⟩
  obtain ⟨κ, _, _, _⟩ := exists_isCardinalPresentable V'.obj
  let Q : ObjectProperty N := fun n => W.isLocal ((familyNerve X l).obj (op n))
  have hQ : Q = ⊤ := by
    refine eq_top_of_isStrongGenerator (κ := κ) (isStrongGenerator_ofObj k V') ?_
      (fun J _ => ⟨?_⟩) ?_
    · rintro _ ⟨y'⟩
      exact ‹∀ y', IsCardinalPresentable (V'.obj y') κ› y'
    · rintro _ ⟨p⟩
      have : PreservesLimitsOfShape Jᵒᵖ (familyNerve (k := k) X l) := by
        refine preservesLimitsOfShape_of_evaluation _ _ fun y => ?_
        have := hX y.unop
        have := preservesLimitsOfShape_op Jᵒᵖ (X.flip.obj y.unop)
        have := preservesLimitsOfShape_linearYoneda_obj (k := k) l
        exact inferInstanceAs (PreservesLimitsOfShape Jᵒᵖ ((X.flip.obj y.unop).op ⋙
          (linearYoneda k L).obj l))
      exact W.isLocal.prop_of_isLimit
        (isLimitOfPreserves (familyNerve (k := k) X l) p.isColimit.op)
          fun j : Jᵒᵖ => p.prop_diag_obj j.unop
    · rintro _ ⟨y'⟩
      exact (hW _).1 (h y' l)
  exact (hW _).2 (hQ.symm.le n trivial)

/-- A functor of two variables extends to a cocontinuous bilinear functor when it is represented in
each variable. -/
theorem exists_bifunctor (V : Y ⥤ M) [(nerve k V).Full] [(nerve k V).Faithful] (V' : Y' ⥤ N)
    [(nerve k V').Full] [(nerve k V').Faithful] (Ψ : Y ⥤ Y' ⥤ L)
    (h₁ : ∀ y' l, (nerve k V).essImage ((nerve k (Ψ.flip.obj y')).obj l))
    (h₂ : ∀ y l, (nerve k V').essImage ((nerve k (Ψ.obj y)).obj l)) :
    ∃ B : M ⥤ N ⥤ L, IsCocontinuousBilinear k B ∧
      Nonempty (V ⋙ B ⋙ (Functor.whiskeringLeft Y' N L).obj V' ≅ Ψ) := by
  obtain ⟨T, hT, ⟨e⟩⟩ := exists_family V' Ψ h₂
  have hT' (y' : Y') (l : L) : (nerve k V).essImage ((nerve k (T.flip.obj (V'.obj y'))).obj l) :=
    (h₁ y' l).ofIso (Functor.isoWhiskerRight (NatIso.op
      (((flipFunctor _ _ _).mapIso e).app y')) ((linearYoneda k L).obj l))
  obtain ⟨S, hS, ⟨e'⟩⟩ := exists_family V T.flip
    (essImage_nerve_of_dense V V' T.flip (fun y => (hT y).2.2) hT')
  refine ⟨S.flip, ⟨fun m => (isCocontDense V).isCocontinuousLinear_flip S hS
    (fun y => (hT y).of_iso (((flipFunctor _ _ _).mapIso e').app y).symm) m, hS⟩, ⟨?_⟩⟩
  refine NatIso.ofComponents (fun y => NatIso.ofComponents
    (fun y' => (e'.app (V'.obj y')).app y ≪≫ (e.app y).app y') ?_) ?_
  · intro y'₁ y'₂ g
    have a := congrArg (fun t => t.app y) (e'.hom.naturality (V'.map g))
    have b := (e.hom.app y).naturality g
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) a).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) b).trans (Category.assoc _ _ _).symm)))
  · intro y₁ y₂ f
    ext y'
    have a := (e'.hom.app (V'.obj y')).naturality f
    have b := congrArg (fun t => t.app y') (e.hom.naturality f)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) a).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) b).trans (Category.assoc _ _ _).symm)))

end FurtherNotions.KellyProduct
