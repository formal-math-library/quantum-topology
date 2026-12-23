/-
The lowest cohomology of a family is locally a product with the base.
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyConstant
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLocalForm
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineSections
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLowest

/-!
# The local form of the lowest cohomology of a family

Over an open `W` of `T` let a holonomic complex `M` in degrees at least `n` be zero or the direct
image along a closed immersion of the inverse image of `K₁` along a projection `T₁ ⟶ V` forgetting
a base of dimension `c`. Then so is the lowest truncation of `M`, with `K₁` replaced by its
truncation, which is in the single degree `n + c`.

## Main results

* `LanglandsSatake.isGE_of_isGE_push_pull`: products with the base reflect lower bounds.
* `LanglandsSatake.exists_chart_lowest`: the lowest truncation on one chart.
* `LanglandsSatake.exists_local_product_lowest`: the local form of the lowest truncation.
* `LanglandsSatake.constant_push_lowest`: its direct image to the base is constant.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

omit [IsAlgClosed k] in
/-- The truncations below a degree of holonomic complexes are holonomic. -/
theorem holonomicComplexes_truncLT {Y : SmoothVariety k} (K : Hol.{w} Y) (m : ℤ) :
    holonomicComplexes Y.obj ((TStructure.t.truncLT m).obj K.obj) := by
  obtain ⟨⟨⟨a, ha⟩, -⟩, hH⟩ := K.property
  let T := (TStructure.t.triangleLTGE m).obj K.obj
  have hT : T ∈ distTriang (DerivedCategory _) :=
    TStructure.t.triangleLTGE_distinguished m K.obj
  have h₁ : T.obj₁.IsLE (m - 1) :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLT m).obj K.obj) (m - 1))
  have h₃ : T.obj₃.IsGE m :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE m).obj K.obj) m)
  refine ⟨⟨⟨min a m, (isGE_iff _ _).2 fun i hi => ?_⟩, ⟨m - 1, h₁⟩⟩, fun i => ?_⟩
  · exact (HomologySequence.exact₁ T hT (i - 1) i (by omega)).isZero_of_both_zeros
      ((isZero_of_isGE T.obj₃ m (i - 1) (by omega)).eq_of_src _ _)
      ((isZero_of_isGE K.obj a i (by omega)).eq_of_tgt _ _)
  · rcases lt_or_ge i m with hi | hi
    · have : IsIso ((homologyFunctor _ i).map T.mor₁) :=
        have := (HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by omega)).2
          ((isZero_of_isGE T.obj₃ m (i - 1) (by omega)).eq_of_src _ _)
        have := (HomologySequence.epi_homologyMap_mor₁_iff T hT i).2
          ((isZero_of_isGE T.obj₃ m i hi).eq_of_tgt _ _)
        isIso_of_mono_of_epi _
      exact IsHolonomicDModule.prop_of_iso (@asIso _ _ _ _ _ this).symm (hH i)
    · exact isHolonomicDModule_of_isZero Y (isZero_of_isLE T.obj₁ (m - 1) i (by omega))

include I in
/-- **Products reflect lower bounds.** If the direct image along a closed immersion of the inverse
image along a smooth map with a section is in degrees at least `n`, so is the complex, shifted. -/
theorem isGE_of_isGE_push_pull {X Y W : SmoothVariety k} (f : X ⟶ Y) {d : ℕ}
    [SmoothOfRelativeDimension d f.hom.left] (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (ι : X ⟶ W)
    [IsClosedImmersion (toSchemeHom ι)] (K : Hol.{w} Y)
    (n : ℤ) (h : ((P.holPush ι).obj ((P.holPull f).obj K)).obj.IsGE n) : K.obj.IsGE (n + d) := by
  let T := (TStructure.t.triangleLTGE (n + d)).obj K.obj
  have hT : T ∈ distTriang (DerivedCategory _) :=
    TStructure.t.triangleLTGE_distinguished (n + d) K.obj
  have h₁ : T.obj₁.IsLE (n + d - 1) :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLT (n + d)).obj K.obj) (n + d - 1))
  have h₃ : T.obj₃.IsGE (n + d) :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE (n + d)).obj K.obj) (n + d))
  have h₁' := holonomicComplexes_truncLT K (n + d)
  let L : Hol.{w} Y := ⟨T.obj₁, h₁'⟩
  let m : L ⟶ K := ObjectProperty.homMk T.mor₁
  obtain ⟨G, p, q, hd⟩ := distinguished_cocone_triangle m
  have hG : G.obj.IsGE (n + d) := by
    have e := isoTriangleOfIso₁₂ _ _ ((holonomicComplexes _).ι.map_distinguished _ hd) hT
      (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
      (Triangle.π₃.mapIso e).symm _ h₃
  let F := P.holPull f ⋙ P.holPush ι
  have hFG : (F.obj G).obj.IsGE (n + d + -(d : ℤ) + 0) := isGE_holPush_of_closedImmersion P ι _ _
    (isGE_holPull_of_smooth P f d G _ hG)
  have hFL : (F.obj L).obj.IsLE (n + d - 1 + -(d : ℤ) + 0) :=
    isLE_holPush_of_closedImmersion P ι _ _ (isLE_holPull_of_smooth P f d L _ h₁)
  rw [show n + d + -(d : ℤ) + 0 = n by omega] at hFG
  rw [show n + d - 1 + -(d : ℤ) + 0 = n - 1 by omega] at hFL
  let Δ := (holonomicComplexes W.obj).ι.mapTriangle.obj (F.mapTriangle.obj (Triangle.mk m p q))
  have hΔ : Δ ∈ distTriang _ :=
    (holonomicComplexes W.obj).ι.map_distinguished _ (F.map_distinguished _ hd)
  have hz₁ : IsZero Δ.obj₁ := by
    obtain ⟨φ, -⟩ := Triangulated.TStructure.triangle_iso_exists TStructure.t hΔ
      (contractible_distinguished₁ Δ.obj₂) (Iso.refl _) (n - 1) n hFL hFG
      (TStructure.t.isLE_of_isZero (isZero_zero _) _) h
    exact (isZero_zero _).of_iso (Triangle.π₁.mapIso φ)
  have hPz : IsZero (F.obj L) := IsZero.of_full_of_faithful_of_isZero
    (holonomicComplexes W.obj).ι _ hz₁
  obtain ⟨u⟩ := nonempty_pull_push_iso P I ι
  have hFz : IsZero ((P.holPull f).obj L) := ((P.holPull ι).map_isZero hPz).of_iso (u.app _).symm
  obtain ⟨c⟩ := I.operations.pullComp s f
  obtain ⟨i⟩ := I.operations.pull_id Y
  have hL : IsZero L := ((P.holPull s).map_isZero hFz).of_iso
    ((i.app L).symm ≪≫ eqToIso (congrArg (fun φ => (P.holPull φ).obj L) hs.symm) ≪≫
      (c.app L).symm)
  refine (isGE_iff _ _).2 fun j hj => ?_
  exact (HomologySequence.exact₂ T hT j).isZero_of_both_zeros
    ((((homologyFunctor _ j).map_isZero ((holonomicComplexes Y.obj).ι.map_isZero hL))).eq_of_src
      _ _) ((isZero_of_isGE T.obj₃ (n + d) j hj).eq_of_tgt _ _)

variable {T C : SmoothVariety k} (base : T ⟶ C) {c : ℕ}
  [SmoothOfRelativeDimension c (toSchemeHom (toPoint C))] (s : point ⟶ C)
  {L M G : Hol.{w} T} {n : ℤ} (hM : M.obj.IsGE n) {a : L ⟶ M} {b : M ⟶ G} {d : G ⟶ L⟦(1 : ℤ)⟧}
  (hd : Triangle.mk a b d ∈ distTriang _) (hL : L.obj.IsLE n) (hG : G.obj.IsGE (n + 1))
  {W : T.obj.left.Opens}

include hd hL hG in
omit [IsAlgClosed k] [SmoothOfRelativeDimension c (toSchemeHom (toPoint C))] in
/-- The lowest truncation vanishes where the complex does. -/
theorem isZero_pull_lowest (hz : IsZero ((P.holPull (openInclusion T W)).obj M)) :
    IsZero ((P.holPull (openInclusion T W)).obj L) := by
  let w := openInclusion T W
  have : SmoothOfRelativeDimension 0 w.hom.left :=
    inferInstanceAs (SmoothOfRelativeDimension 0 W.ι)
  let ι₀ := (holonomicComplexes (restrictOpen T W).obj).ι
  let Δ := ι₀.mapTriangle.obj ((P.holPull w).mapTriangle.obj (Triangle.mk a b d))
  have hΔ : Δ ∈ distTriang _ := ι₀.map_distinguished _ ((P.holPull w).map_distinguished _ hd)
  have h₁ := isLE_holPull_of_smooth P w 0 L n hL
  have h₃ := isGE_holPull_of_smooth P w 0 G (n + 1) hG
  simp only [Nat.cast_zero, neg_zero, add_zero] at h₁ h₃
  refine IsZero.of_full_of_faithful_of_isZero ι₀ _ ?_
  obtain ⟨φ, -⟩ := Triangulated.TStructure.triangle_iso_exists TStructure.t hΔ
    (contractible_distinguished₁ Δ.obj₂) (Iso.refl _) n (n + 1) h₁ h₃
    (TStructure.t.isLE_of_isZero (isZero_zero _) n)
    (TStructure.t.isGE_of_isZero (ι₀.map_isZero hz) (n + 1))
  exact (isZero_zero _).of_iso (Triangle.π₁.mapIso φ)

include I s hM hd hL hG in
/-- **The chart of the lowest truncation.** On a chart on which `M` is a product with the base, so
is its lowest truncation, the factor being in the single degree `n + c`. -/
theorem exists_chart_lowest {T₁ V : SmoothVariety k} (ι : T₁ ⟶ restrictOpen T W)
    [IsClosedImmersion (toSchemeHom ι)] (f : T₁ ⟶ V)
    (hsq : IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T W ≫ base))
      (toSchemeHom (toPoint V)) (toSchemeHom (toPoint C))) (K₁ : Hol.{w} V)
    (e : (P.holPull (openInclusion T W)).obj M ≅ (P.holPush ι).obj ((P.holPull f).obj K₁)) :
    ∃ K₁' : Hol.{w} V, (K₁'.obj.IsLE (n + c) ∧ K₁'.obj.IsGE (n + c)) ∧
      Nonempty ((P.holPull (openInclusion T W)).obj L ≅
        (P.holPush ι).obj ((P.holPull f).obj K₁')) := by
  let w := openInclusion T W
  have : SmoothOfRelativeDimension 0 w.hom.left :=
    inferInstanceAs (SmoothOfRelativeDimension 0 W.ι)
  let Δ := (P.holPull w).mapTriangle.obj (Triangle.mk a b d)
  have hΔ : Δ ∈ distTriang _ := (P.holPull w).map_distinguished _ hd
  have h₁ := isLE_holPull_of_smooth P w 0 L n hL
  have h₂ := isGE_holPull_of_smooth P w 0 M n hM
  have h₃ := isGE_holPull_of_smooth P w 0 G (n + 1) hG
  simp only [Nat.cast_zero, neg_zero, add_zero] at h₁ h₂ h₃
  let ι₀ := (holonomicComplexes (restrictOpen T W).obj).ι
  have hΔ₀ := ι₀.map_distinguished _ hΔ
  have := smoothOfRelativeDimension_isStableUnderBaseChange c
  have hf : SmoothOfRelativeDimension c f.hom.left :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension c) hsq.flip
      ‹SmoothOfRelativeDimension c (toSchemeHom (toPoint C))›
  obtain ⟨σ, hσ⟩ : ∃ σ : V ⟶ T₁, σ ≫ f = 𝟙 V := by
    have hw : 𝟙 V.obj.left ≫ toSchemeHom (toPoint V) =
        toSchemeHom (toPoint V ≫ s) ≫ toSchemeHom (toPoint C) :=
      (Category.id_comp _).trans (congrArg toSchemeHom (hom_ext_point (toPoint V)
        ((toPoint V ≫ s) ≫ toPoint C)))
    refine ⟨ObjectProperty.homMk (Over.homMk (hsq.lift (𝟙 _) _ hw) ?_), ?_⟩
    · rw [← Over.w f.hom, ← Category.assoc]
      exact (congrArg (· ≫ V.obj.hom) (hsq.lift_fst (𝟙 _) _ hw)).trans (Category.id_comp _)
    · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hsq.lift_fst (𝟙 _) _ hw))
  have hK₁ := isGE_of_isGE_push_pull P I f (d := c) σ hσ ι K₁ n
    (@Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ (ι₀.mapIso e) _ h₂)
  obtain ⟨hZ, G', b', d', hd', hG'⟩ := exists_lowestTruncation_triangle K₁ (n + c) hK₁
  let L' : Hol.{w} V := ⟨_, hZ⟩
  let a' : L' ⟶ K₁ := ObjectProperty.homMk ((TStructure.t.truncLEι (n + (c : ℤ))).app K₁.obj)
  have hL' : L'.obj.IsLE (n + c) :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE (n + (c : ℤ))).obj K₁.obj) (n + c))
  have hL'' : L'.obj.IsGE (n + c) :=
    haveI : TStructure.t.IsGE K₁.obj (n + (c : ℤ)) := hK₁
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE (n + (c : ℤ))).obj K₁.obj) (n + c))
  let F := P.holPull f ⋙ P.holPush ι
  have hΔ' : F.mapTriangle.obj (Triangle.mk a' b' d') ∈ distTriang _ := F.map_distinguished _ hd'
  have k₁ : (F.obj L').obj.IsLE (n + c + -(c : ℤ) + 0) := isLE_holPush_of_closedImmersion P ι _ _
    (isLE_holPull_of_smooth P f c L' _ hL')
  have k₃ : (F.obj G').obj.IsGE (n + c + 1 + -(c : ℤ) + 0) :=
    isGE_holPush_of_closedImmersion P ι _ _ (isGE_holPull_of_smooth P f c G' _ hG')
  rw [show n + c + -(c : ℤ) + 0 = n by omega] at k₁
  rw [show n + c + 1 + -(c : ℤ) + 0 = n + 1 by omega] at k₃
  obtain ⟨φ, -⟩ := Triangulated.TStructure.triangle_iso_exists TStructure.t hΔ₀
    (ι₀.map_distinguished _ hΔ') (ι₀.mapIso e) n (n + 1) h₁ h₃ k₁ k₃
  exact ⟨L', ⟨hL', hL''⟩, ⟨ι₀.preimageIso (Triangle.π₁.mapIso φ)⟩⟩


include I s hM hd hL hG in
/-- **The local form of the lowest truncation.** If `M` is locally a product with the base, so is
its lowest truncation, the factor being in the single degree `n + c`. -/
theorem exists_local_product_lowest
    (h : IsZero ((P.holPull (openInclusion T W)).obj M) ∨
      ∃ (T₁ V : SmoothVariety k) (ι : T₁ ⟶ restrictOpen T W) (f : T₁ ⟶ V) (K₁ : Hol.{w} V),
        IsClosedImmersion (toSchemeHom ι) ∧
        IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T W ≫ base))
          (toSchemeHom (toPoint V)) (toSchemeHom (toPoint C)) ∧
        Nonempty ((P.holPull (openInclusion T W)).obj M ≅
          (P.holPush ι).obj ((P.holPull f).obj K₁))) :
    IsZero ((P.holPull (openInclusion T W)).obj L) ∨
      ∃ (T₁ V : SmoothVariety k) (ι : T₁ ⟶ restrictOpen T W) (f : T₁ ⟶ V) (K₁ : Hol.{w} V),
        IsClosedImmersion (toSchemeHom ι) ∧
        IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T W ≫ base))
          (toSchemeHom (toPoint V)) (toSchemeHom (toPoint C)) ∧
        (K₁.obj.IsLE (n + c) ∧ K₁.obj.IsGE (n + c)) ∧
        Nonempty ((P.holPull (openInclusion T W)).obj L ≅
          (P.holPush ι).obj ((P.holPull f).obj K₁)) := by
  rcases h with hz | ⟨T₁, V, ι, f, K₁, hι, hsq, ⟨e⟩⟩
  · exact Or.inl (isZero_pull_lowest P hd hL hG hz)
  · obtain ⟨K₁', h', e'⟩ := exists_chart_lowest P I base (c := c) s hM hd hL hG ι f hsq K₁ e
    exact Or.inr ⟨T₁, V, ι, f, K₁', hι, hsq, h', e'⟩

include I s hM hd hL hG in
/-- **The lowest truncation has constant direct image.** If charts exhibit `M` as products with
the base, as in `constant_push_of_charts`, the direct image of its lowest truncation to the base
is constant. -/
theorem constant_push_lowest (e₀ : ℕ) [SmoothOfRelativeDimension e₀ (toSchemeHom (toPoint C))]
    [(I.operations.pull (toPoint C)).Full] (W₀ : T.obj.left.Opens)
    (hM₀ : I.operations.vanishesOn T W₀ M) {κ : Type*} [Finite κ] (U : κ → T.obj.left.Opens)
    {T₁ V : κ → SmoothVariety k} (ι : ∀ i, T₁ i ⟶ restrictOpen T (U i))
    [∀ i, IsClosedImmersion (toSchemeHom (ι i))] (f : ∀ i, T₁ i ⟶ V i) (Z : ∀ i, Hol.{w} (V i))
    (hsq : ∀ i, IsPullback (toSchemeHom (f i))
      (toSchemeHom (ι i ≫ openInclusion T (U i) ≫ base)) (toSchemeHom (toPoint (V i)))
      (toSchemeHom (toPoint C)))
    (e : ∀ i, Nonempty ((P.holPull (openInclusion T (U i))).obj M ≅
      (P.holPush (ι i)).obj ((P.holPull (f i)).obj (Z i))))
    (hprod : ∀ i (U' : T.obj.left.Opens), U' = W₀ ∨ U' ∈ Set.range U → ∃ V',
      toSchemeHom (ι i ≫ openInclusion T (U i)) ⁻¹ᵁ U' = toSchemeHom (f i) ⁻¹ᵁ V')
    (hcover : ∀ p, p ∈ W₀ ∨ ∃ i, p ∈ U i) :
    constantObjects I.operations C ((P.holPush base).obj L) := by
  have h := fun i => exists_chart_lowest P I base (c := e₀) s hM hd hL hG (ι i) (f i) (hsq i) (Z i)
    (e i).some
  choose Z' _ e' using h
  exact constant_push_of_charts I.operations base W₀ (isZero_pull_lowest P hd hL hG hM₀) U ι f Z'
    hsq e' hprod hcover

end LanglandsSatake

end
