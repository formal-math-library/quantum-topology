import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplitOpen
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointPullback
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionDimension
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionDirectImage
import Canon.Lemmas.LanglandsSatake.DirectImageComposition

/-!
# De Rham cohomology is corepresented

For a smooth scheme `X` of finite type over an algebraically closed field the maps from the
structure module of the point to the direct image `p_* K` of an object `K` bounded above are the
families of maps `j_{n*} O_{X_n}[-n] ⟶ K`, `X_n` being the part of dimension `n` and `j_n` its
inclusion: de Rham cohomology is corepresented by the sum of these objects.

## Main results

* `LanglandsSatake.exists_corepresents_deRham`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands

namespace LanglandsSatake

section Generic

/-- An adjunction whose right adjoint is another functor on a full subcategory corepresents that
functor there at the value of the left adjoint. -/
theorem exists_homEquiv_of_adjunction {C : Type*} [Category C] {D : Type*} [Category D]
    {F : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (P : ObjectProperty D) (e : P.ι ⋙ G ≅ P.ι ⋙ G')
    {O : C} {A : D} (d : F.obj O ≅ A) :
    ∃ E : ∀ L, P L → ((O ⟶ G'.obj L) ≃ (A ⟶ L)),
      ∀ ⦃L L'⦄ (hL : P L) (hL' : P L') (a : L ⟶ L') x,
        E L' hL' (x ≫ G'.map a) = E L hL x ≫ a := by
  refine ⟨fun L hL => ((Iso.refl O).homCongr (e.app ⟨L, hL⟩).symm).trans
      ((adj.homEquiv O L).symm.trans (d.homCongr (Iso.refl L))), fun L L' hL hL' a x => ?_⟩
  have hn := e.inv.naturality (X := ⟨L, hL⟩) (Y := ⟨L', hL'⟩) (ObjectProperty.homMk a)
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.symm_hom, Iso.app_inv, Category.assoc]
  dsimp at hn ⊢
  rw [hn, ← Category.assoc x, Adjunction.homEquiv_naturality_right_symm]
  simp

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- A functor corepresented on each part of a split category is corepresented by the sum of the
corepresenting objects. -/
theorem exists_homEquiv_of_splitFamily {C : Type*} [Category C] [Preadditive C]
    [HasFiniteBiproducts C] {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, Category (D i)]
    [∀ i, Preadditive (D i)] {r : ∀ i, C ⥤ D i} {e : ∀ i, D i ⥤ C} (S : SplitFamily r e)
    {T : Type*} [Category T] [Preadditive T] (G : C ⥤ T) [G.Additive] (G' : ∀ i, D i ⥤ T)
    (P : ObjectProperty C) (Q : ∀ i, ObjectProperty (D i))
    (hQ : ∀ i K, P K → Q i ((r i).obj K)) (c : ∀ i, (Q i).ι ⋙ e i ⋙ G ≅ (Q i).ι ⋙ G' i)
    (O : T) (A : ∀ i, D i) (E : ∀ i L, Q i L → ((O ⟶ (G' i).obj L) ≃ (A i ⟶ L)))
    (hE : ∀ i ⦃L L'⦄ (hL : Q i L) (hL' : Q i L') (a : L ⟶ L') x,
      E i L' hL' (x ≫ (G' i).map a) = E i L hL x ≫ a) :
    ∃ Φ : ∀ K, P K → ((O ⟶ G.obj K) ≃ ((⨁ fun i => (e i).obj (A i)) ⟶ K)),
      ∀ ⦃K K'⦄ (hK : P K) (hK' : P K') (a : K ⟶ K') x,
        Φ K' hK' (x ≫ G.map a) = Φ K hK x ≫ a := by
  let Ψ := fun K (hK : P K) (i : ι) =>
    (((Iso.refl O).homCongr ((c i).app ⟨(r i).obj K, hQ i K hK⟩)).trans
      (E i _ (hQ i K hK))).trans ((S.leftAdjunction i).homEquiv (A i) K).symm
  refine ⟨fun K hK => (S.mapInEquiv G O K).trans ((Equiv.piCongrRight (Ψ K hK)).trans
    { toFun := fun φ => biproduct.desc φ
      invFun := fun g i => biproduct.ι (fun i => (e i).obj (A i)) i ≫ g
      left_inv := fun φ => funext fun i => biproduct.ι_desc _ _
      right_inv := fun g => biproduct.hom_ext' _ _ fun i => biproduct.ι_desc _ _ }),
    fun K K' hK hK' a x => biproduct.hom_ext' _ _ fun i => ?_⟩
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk, biproduct.ι_desc, biproduct.ι_desc_assoc]
  change Ψ K' hK' i ((x ≫ G.map a) ≫ G.map ((S.adj i).unit.app K')) =
    Ψ K hK i (x ≫ G.map ((S.adj i).unit.app K)) ≫ a
  have hn := (c i).hom.naturality (X := ⟨_, hQ i K hK⟩) (Y := ⟨_, hQ i K' hK'⟩)
    (ObjectProperty.homMk ((r i).map a))
  have hu := (S.adj i).unit.naturality a
  dsimp at hn hu
  have h1 : G.map a ≫ G.map ((S.adj i).unit.app K') =
      G.map ((S.adj i).unit.app K) ≫ G.map ((e i).map ((r i).map a)) := by
    rw [← Functor.map_comp, hu, Functor.map_comp]
  simp only [Ψ, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.app_hom, Category.assoc]
  rw [reassoc_of% h1, hn, ← Category.assoc (G.map _), ← Category.assoc x]
  exact (congrArg ((S.leftAdjunction i).homEquiv (A i) K').symm
    (hE i (hQ i K hK) (hQ i K' hK') _ _)).trans
      (Adjunction.homEquiv_naturality_right_symm _ _ _)

end Generic

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The part of dimension `n` of a scheme over a field, as a scheme over the field. -/
abbrev dimensionPartOver (n : ℕ) : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((dimensionLocus X n).ι ≫ X.hom)

/-- The point is smooth over the field. -/
local instance smooth_point' : Smooth (Point.point k).hom := inferInstanceAs (Smooth (𝟙 _))

/-- The inclusion of the part of dimension `n`. -/
abbrev dimensionPartInclusion (n : ℕ) : dimensionPartOver X n ⟶ X :=
  Over.homMk (dimensionLocus X n).ι rfl

/-- The part of dimension `n` is smooth of relative dimension `n`. -/
instance smoothOfRelativeDimension_dimensionPartOver (n : ℕ) :
    SmoothOfRelativeDimension n (dimensionPartOver X n).hom :=
  ProperComparison.smoothOfRelativeDimension_dimensionLocus X n

/-- The part of dimension `n` is smooth. -/
instance smooth_dimensionPartOver (n : ℕ) : Smooth (dimensionPartOver X n).hom :=
  SmoothOfRelativeDimension.smooth n _

/-- The inclusion of a part is an open immersion. -/
instance isOpenImmersion_dimensionPartInclusion (n : ℕ) :
    IsOpenImmersion (dimensionPartInclusion X n).left :=
  inferInstanceAs (IsOpenImmersion (dimensionLocus X n).ι)

/-- The parts are open and closed. -/
theorem isClosed_dimensionLocus' [Smooth X.hom] (n : ℕ) :
    IsClosed (dimensionLocus X n : Set X.left) :=
  isClosed_of_cover (pairwise_disjoint_dimensionLocus X) (iSup_dimensionLocus X) n

/-- The inclusion of a part is a closed immersion. -/
instance isClosedImmersion_dimensionPartInclusion [Smooth X.hom] (n : ℕ) :
    IsClosedImmersion (dimensionPartInclusion X n).left :=
  IsClosedImmersion.of_isPreimmersion _ (by
    change IsClosed (Set.range (dimensionLocus X n).ι)
    rw [Scheme.Opens.range_ι]
    exact isClosed_dimensionLocus' X n)

/-- The part of dimension `n` is quasi-compact. -/
instance quasiCompact_dimensionPartOver [Smooth X.hom] [QuasiCompact X.hom] (n : ℕ) :
    QuasiCompact (dimensionPartOver X n).hom :=
  haveI : QuasiCompact (dimensionLocus X n).ι :=
    inferInstanceAs (QuasiCompact (dimensionPartInclusion X n).left)
  inferInstanceAs (QuasiCompact ((dimensionLocus X n).ι ≫ X.hom))

/-- The dimensions that occur. -/
abbrev OccurringDimension := {n : ℕ // dimensionLocus X n ≠ ⊥}

/-- Finitely many dimensions occur on a quasi-compact scheme. -/
instance finite_occurringDimension [Smooth X.hom] [QuasiCompact X.hom] :
    Finite (OccurringDimension X) :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  finite_nonempty_of_cover (pairwise_disjoint_dimensionLocus X) (iSup_dimensionLocus X)

variable [CharZero k] [Smooth X.hom] [QuasiCompact X.hom]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

omit [CharZero k] [Smooth X.hom] [QuasiCompact X.hom]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))] in
/-- The parts are disjoint. -/
theorem pairwise_opensRange_dimensionPartInclusion : Pairwise fun i i' : OccurringDimension X =>
    (dimensionPartInclusion X i).left.opensRange ⊓
      (dimensionPartInclusion X i').left.opensRange = ⊥ := fun i i' h => by
  change (dimensionLocus X i.1).ι.opensRange ⊓ (dimensionLocus X i'.1).ι.opensRange = ⊥
  rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
  exact pairwise_disjoint_dimensionLocus X fun e => h (Subtype.ext e)

omit [CharZero k] [QuasiCompact X.hom]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))] in
/-- The parts cover. -/
theorem iSup_opensRange_dimensionPartInclusion :
    ⨆ i : OccurringDimension X, (dimensionPartInclusion X i).left.opensRange = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  obtain ⟨n, hn⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge hx)
  refine Opens.mem_iSup.2 ⟨⟨n, fun h => (h ▸ hn : x ∈ (⊥ : X.left.Opens))⟩, ?_⟩
  change x ∈ (dimensionLocus X n).ι.opensRange
  rwa [Scheme.Opens.opensRange_ι]

/-- The splitting of the derived category by the parts. -/
def dimensionSplitFamily :
    SplitFamily
      (fun i : OccurringDimension X => shriekPullback.{w, w, u} (dimensionPartInclusion X i))
      (fun i : OccurringDimension X => directImage.{w, w, u} (dimensionPartInclusion X i)) :=
  shriekPullbackSplitFamily.{w, u, 0} (fun i : OccurringDimension X => dimensionPartInclusion X i)
    (pairwise_opensRange_dimensionPartInclusion X) (iSup_opensRange_dimensionPartInclusion X)

/-- The structure module of a part, moved to `X` and shifted by minus its dimension. -/
abbrev deRhamSummand (i : OccurringDimension X) :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  (directImage (dimensionPartInclusion X i)).obj
    (((singleFunctor _ 0).obj (structureModule (dimensionPartOver X i)))⟦-(i.1 : ℤ)⟧)

omit [CharZero k] in
/-- Restriction to a part keeps the objects bounded above. -/
theorem minus_shriekPullback_dimensionPartInclusion (n : ℕ)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : TStructure.t.minus K) :
    TStructure.t.minus ((shriekPullback (dimensionPartInclusion X n)).obj K) := by
  refine TStructure.t.minus.prop_of_iso
    ((shriekPullbackOpenIso (dimensionPartInclusion X n)).app K).symm ?_
  obtain ⟨b, hb⟩ := hK
  refine ⟨b, (DerivedCategory.isLE_iff _ _).2 fun m hm => ?_⟩
  exact ((restrictDModules (dimensionPartInclusion X n)).map_isZero
    (DerivedCategory.isZero_of_isLE K b m hm (hX := hb))).of_iso
      (((restrictDModules (dimensionPartInclusion X n)).mapDerivedHomologyIso m).app K)

variable [IsAlgClosed k]

/-- On a scheme smooth of relative dimension `n` the maps from the structure module of the point
to `f_* K` are naturally the maps from `O[-n]` to `K`, for `K` bounded above. -/
theorem exists_pointHomEquiv_of_pure {V : Over (Spec (CommRingCat.of k))} [Smooth V.hom]
    (n : ℕ) (f : V ⟶ Point.point k) [SmoothOfRelativeDimension n f.left] :
    ∃ E : ∀ L, TStructure.t.minus L →
        (((singleFunctor _ 0).obj (structureModule (Point.point k)) ⟶ (directImage f).obj L) ≃
          (((singleFunctor _ 0).obj (structureModule V))⟦-(n : ℤ)⟧ ⟶ L)),
      ∀ ⦃L L'⦄ (hL : TStructure.t.minus L) (hL' : TStructure.t.minus L') (a : L ⟶ L') x,
        E L' hL' (x ≫ (directImage f).map a) = E L hL x ≫ a := by
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf V)
  have : Smooth f.left := SmoothOfRelativeDimension.smooth n f.left
  obtain ⟨e⟩ := SixOperations.nonempty_minus_derivedSheafHom_iso_directImage f n
  have hflat := isStalkFlat_transferBimodule f
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  let := DerivedCategory.kInjectiveDerivedCommShift
    (transferBimodule f).sheafHom
  let adj₀ : (transferBimodule f).sheafTensorOnSheaves.mapDerivedCategory ⊣
      kInjectiveDerived (transferBimodule f).sheafHom :=
    RelativeBimodule.derivedSheafTensorAdjunction
  let adj := ((adj₀.comp (shiftEquiv' _ (-(n : ℤ)) (n : ℤ) (neg_add_cancel _)).toAdjunction
    ).ofNatIsoRight ((kInjectiveDerived (transferBimodule f).sheafHom).commShiftIso (n : ℤ)))
  let O := (singleFunctor _ 0).obj (structureModule (Point.point k))
  have hO : TStructure.t.minus O := ⟨0, inferInstance⟩
  exact exists_homEquiv_of_adjunction adj _ e ((shiftFunctor _ (-(n : ℤ))).mapIso
    (((hflat.derivedTensorIsoOfFlat (constantsHom (Point.point k))).symm.app ⟨O, hO⟩) ≪≫
      Point.derivedInverseImageStructureIso f))

/-- **De Rham cohomology is corepresented**: naturally in objects `K` bounded above, the maps from
the structure module of the point to `p_* K` are the maps from the sum of the `deRhamSummand`s
to `K`. -/
theorem exists_corepresents_deRham (p : X ⟶ Point.point k) :
    ∃ E : ∀ K, TStructure.t.minus K →
        (((singleFunctor _ 0).obj (structureModule (Point.point k)) ⟶ (directImage p).obj K) ≃
          ((⨁ deRhamSummand X) ⟶ K)),
      ∀ ⦃K K'⦄ (hK : TStructure.t.minus K) (hK' : TStructure.t.minus K') (a : K ⟶ K') x,
        E K' hK' (x ≫ (directImage p).map a) = E K hK x ≫ a := by
  let S := dimensionSplitFamily X
  have : (directImage p).Additive := Functor.additive_of_preserves_binary_products _
  have hf : ∀ i : OccurringDimension X,
      SmoothOfRelativeDimension i.1 (dimensionPartInclusion X i ≫ p).left := fun i => by
    rw [show (dimensionPartInclusion X i ≫ p).left = (dimensionPartOver X i).hom from
      (Category.comp_id _).symm.trans (Over.w (dimensionPartInclusion X i ≫ p))]
    infer_instance
  choose E hE using fun i : OccurringDimension X =>
    haveI := hf i
    exists_pointHomEquiv_of_pure i.1 (dimensionPartInclusion X i ≫ p)
  let c := fun i : OccurringDimension X =>
    (nonempty_directImage_comp_iso (dimensionPartInclusion X i) p).some
  exact exists_homEquiv_of_splitFamily S (directImage p) _ _ _
    (fun i K hK => minus_shriekPullback_dimensionPartInclusion X i.1 hK) c _ _ E hE

end LanglandsSatake

end
