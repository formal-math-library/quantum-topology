/-
Existence of the Deligne–Kelly product of locally presentable linear categories.
-/
import Canon.Lemmas.FurtherNotions.KellyProduct.Bifunctor
import Canon.Lemmas.FurtherNotions.KellyProduct.Generators
import Canon.Lemmas.FurtherNotions.KellyProduct.Presentation

/-!
# The Deligne–Kelly product exists

Two locally presentable `k`-linear categories `M` and `N` have a Deligne–Kelly product
(`FurtherNotions.KellyProduct.exists_isDeligneKellyProduct`).  It is the category of the presheaves on
`Y × Y'` that are represented in each variable, where `Y` and `Y'` are small full subcategories
generating `M` and `N`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite PrTensor BraidedDualizability.TensDual

namespace FurtherNotions.KellyProduct

/-- A functor is an equivalence when its composite with a fully faithful functor `ρ` is fully
faithful and reaches the image of `ρ`. -/
theorem isEquivalence_of_comp {A B C : Type*} [Category A] [Category B] [Category C] {F : A ⥤ B}
    {ρ : B ⥤ C} {H : A ⥤ C} [ρ.Full] [ρ.Faithful] [H.Full] [H.Faithful] (e : F ⋙ ρ ≅ H)
    (h : ∀ b, H.essImage (ρ.obj b)) : F.IsEquivalence where
  faithful := Functor.Faithful.of_comp_iso e
  full := Functor.Full.of_comp_faithful_iso e
  essSurj := ⟨fun b =>
    let ⟨a, ⟨i⟩⟩ := h b
    ⟨a, ⟨ρ.preimageIso (e.app a ≪≫ i)⟩⟩⟩

variable (k : Type u) [Field k]
  (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{u} M]
  (N : Type (u + 1)) [Category.{u} N] [Preadditive N] [Linear k N] [IsLocallyPresentable.{u} N]

/-- A locally presentable linear category receives a functor from a small category with fully
faithful nerve. -/
theorem exists_full_faithful_nerve :
    ∃ (Y : Type u) (_ : SmallCategory Y) (V : Y ⥤ M), (nerve k V).Full ∧ (nerve k V).Faithful := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} M
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator M κ
  let g (i : Shrink.{u} (Subtype P)) : M := ((equivShrink _).symm i).1
  exact ⟨InducedCategory M g, inferInstance, inducedFunctor g, full_faithful_nerve hP _
    fun X hX => ⟨equivShrink _ ⟨X, hX⟩, ⟨eqToIso (by simp [g])⟩⟩⟩

variable {k M N} {Y Y' : Type u} [SmallCategory Y] [SmallCategory Y']
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]

/-- The restriction of a cocontinuous bilinear functor on `M` and `N` to pairs of objects of `Y` and
`Y'`. -/
abbrev restrictPairs (V : Y ⥤ M) (V' : Y' ⥤ N) (L : Type (u + 1)) [Category.{u} L]
    [Preadditive L] [Linear k L] :
    (cocontinuousBilinear k M N L).FullSubcategory ⥤ Y × Y' ⥤ L :=
  (cocontinuousBilinear k M N L).ι ⋙ (Functor.whiskeringLeft Y M (N ⥤ L)).obj V ⋙
    (Functor.whiskeringRight Y (N ⥤ L) (Y' ⥤ L)).obj ((Functor.whiskeringLeft Y' N L).obj V') ⋙
      Functor.uncurry

omit [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N] in
/-- Restriction to pairs of objects is fully faithful when `V` and `V'` are dense for cocontinuous
functors. -/
theorem full_faithful_restrictPairs {V : Y ⥤ M} {V' : Y' ⥤ N} (hV : IsCocontDense k V)
    (hV' : IsCocontDense k V') :
    (restrictPairs V V' L : (cocontinuousBilinear k M N L).FullSubcategory ⥤ _).Full ∧
      (restrictPairs V V' L : (cocontinuousBilinear k M N L).FullSubcategory ⥤ _).Faithful := by
  refine ⟨⟨fun {F G} τ => ?_⟩, ⟨fun {F G} γ γ' h => ObjectProperty.hom_ext _
    (hV.natTrans_ext₂ hV' F.property G.property fun y y' => congrArg (fun t => t.app (y, y')) h)⟩⟩
  obtain ⟨γ, hγ⟩ := hV.exists_natTrans₂ hV' F.property G.property (fun y y' => τ.app (y, y'))
    (fun {y₁ y₂} f y' => by simpa using τ.naturality (Prod.mkHom f (𝟙 y')))
    (fun y {y₁ y₂} g => by simpa using τ.naturality (Prod.mkHom (𝟙 y) g))
  exact ⟨ObjectProperty.homMk γ, NatTrans.ext (funext fun y => hγ y.1 y.2)⟩

variable (k M N) in
/-- Two locally presentable linear categories have a Deligne–Kelly product. -/
theorem exists_isDeligneKellyProduct :
    ∃ (P : Type (u + 1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P) (T : M ⥤ N ⥤ P),
      IsDeligneKellyProduct k T := by
  obtain ⟨Y, _, V, _, _⟩ := exists_full_faithful_nerve k M
  obtain ⟨Y', _, V', _, _⟩ := exists_full_faithful_nerve k N
  let ι : Y ⥤ Y' ⥤ Y × Y' := Functor.curry.obj (𝟭 _)
  obtain ⟨P, _, _, _, t, _, _, _, ht⟩ := exists_presentation (k := k) V V' ι
  obtain ⟨T, hT, ⟨e⟩⟩ := exists_bifunctor V V' (ι ⋙ (Functor.whiskeringRight Y' _ P).obj t)
    (fun y' l => ((ht _).1 ⟨l, ⟨Iso.refl _⟩⟩).1 y') (fun y l => ((ht _).1 ⟨l, ⟨Iso.refl _⟩⟩).2 y)
  refine ⟨P, _, _, _, T, ‹_›, hT, fun L _ _ _ _ => ?_⟩
  obtain ⟨_, _⟩ := full_faithful_restrictPairs (L := L) (isCocontDense (k := k) V)
    (isCocontDense (k := k) V')
  refine isEquivalence_of_comp (ρ := restrictPairs V V' L) (H := restrictAlong k t L)
    (NatIso.ofComponents (fun G => NatIso.ofComponents
      (fun y => G.obj.mapIso ((e.app y.1).app y.2)) ?_) ?_)
    fun F => essImage_restrictAlong t fun l => (ht _).2 ⟨fun y' => ?_, fun y => ?_⟩
  · intro y y' f
    have h₁ := congrArg (fun t => t.app y.2) (e.hom.naturality f.1)
    have h₂ := (e.hom.app y'.1).naturality f.2
    have h₃ : (ι.map f.1).app y.2 ≫ (ι.obj y'.1).map f.2 = f := by ext <;> simp [ι]
    simp only [Functor.comp_obj, Functor.comp_map, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskeringLeft_obj_map, Functor.whiskeringLeft_obj_obj, Functor.whiskerRight_app,
      Functor.whiskeringRight_obj_obj, Functor.whiskeringRight_obj_map] at h₁ h₂
    change (G.obj.map ((T.map (V.map f.1)).app (V'.obj y.2)) ≫
        G.obj.map ((T.obj (V.obj y'.1)).map (V'.map f.2))) ≫
          G.obj.map ((e.hom.app y'.1).app y'.2) =
      G.obj.map ((e.hom.app y.1).app y.2) ≫ G.obj.map (t.map f)
    rw [← G.obj.map_comp, ← G.obj.map_comp, ← G.obj.map_comp, Category.assoc, h₂,
      reassoc_of% h₁, ← t.map_comp, h₃]
  · intro G G' γ
    ext y
    exact (γ.hom.naturality ((e.hom.app y.1).app y.2)).symm
  · let j : V ⋙ F.obj.flip.obj (V'.obj y') ≅ ι.flip.obj y' ⋙ (restrictPairs V V' L).obj F :=
      NatIso.ofComponents (fun y => Iso.refl _) (fun f => by simp [ι])
    exact (essImage_nerve_comp V (F.property.2 (V'.obj y')) l).ofIso
      (Functor.isoWhiskerRight (NatIso.op j.symm) ((linearYoneda k L).obj l))
  · let j : V' ⋙ F.obj.obj (V.obj y) ≅ ι.obj y ⋙ (restrictPairs V V' L).obj F :=
      NatIso.ofComponents (fun y => Iso.refl _) (fun f => by simp [ι])
    exact (essImage_nerve_comp V' (F.property.1 (V.obj y)) l).ofIso
      (Functor.isoWhiskerRight (NatIso.op j.symm) ((linearYoneda k L).obj l))

end FurtherNotions.KellyProduct
