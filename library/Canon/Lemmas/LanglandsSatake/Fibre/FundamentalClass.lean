import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.LanglandsStatement.GysinMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsSatake.DirectImageComposition
import Canon.Lemmas.LanglandsSatake.Fibre.DimensionPartModule
import Canon.Lemmas.LanglandsSatake.Fibre.ExtComposition
import Canon.Lemmas.LanglandsStatement.DimensionPart

/-!
# Fundamental classes of closed immersions

Let `g : X ⟶ Y` be a closed immersion of smooth schemes of finite type over an algebraically
closed field, taking the part of dimension `n` into the part of dimension `n + c`. The de Rham
cohomology of `X` and that of `Y` after `g_*` are both corepresented, so the isomorphism
`(Y → pt)_* g_* ≅ (X → pt)_*` is composition with a class in `Ext^c(O_Y, g_* O_X)`: a fundamental
class.

## Main results

* `LanglandsSatake.exists_ext_comp_bijective_dimensionPart`: on each part.
* `LanglandsSatake.subsingleton_ext_pushforward_of_preimage_eq_bot`: off the image.
* `LanglandsSatake.exists_isFundamentalClass`: the class.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt
  HasFiniteBiproducts.of_hasFiniteProducts smooth_point'

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

omit [Smooth X.hom] in
/-- A section of `O_n` vanishes on an open that misses the part of dimension `n`. -/
theorem isZeroOn_structureModuleOfDim {n : ℕ} {W : X.left.Opens}
    (hW : W ⊓ dimensionLocus X n = ⊥) : IsZeroOn (structureModuleOfDim X n) W := by
  refine fun V hV => subsingleton_of_forall_eq
    (0 : (structureModuleOfDim X n).val.obj (op V)) fun s => Subtype.ext ?_
  choose U hU hxU hs using fun x : V =>
    s.2 x.1 x.2 fun hx => (hW.le ⟨hV x.2, hx⟩ : x.1 ∈ (⊥ : X.left.Opens))
  exact TopCat.Sheaf.eq_of_locally_eq'
    (⟨(structureModule X).val.presheaf, (structureModule X).isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat X.left) U V (fun x => homOfLE (hU x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU _⟩) _ _
    fun x => (hs x).trans (map_zero _).symm

/-- The sections supported in a part are sent to themselves by the projection to that part and to
zero by the others. -/
theorem sectionsSupportedInι_dimensionProjection (n m : ℕ) :
    sectionsSupportedInι (structureModule X) (dimensionLocus X n) ≫ dimensionProjection X m =
      if n = m then sectionsSupportedInι (structureModule X) (dimensionLocus X n) else 0 := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun s => ?_))
  obtain ⟨U⟩ := U
  let a : Γ(X.left, U) := s.1
  suffices h : restrictSections X le_top (dimensionFunction X m) * a = if n = m then a else 0 by
    refine h.trans ?_
    split_ifs <;> rfl
  have hloc : ∀ x : U, ∃ (V : X.left.Opens) (h : V ≤ U), x.1 ∈ V ∧
      ((∃ (h' : V ≤ dimensionLocus X n), True) ∨ restrictSections X h a = 0) := fun x => by
    by_cases hx : x.1 ∈ dimensionLocus X n
    · exact ⟨U ⊓ dimensionLocus X n, inf_le_left, ⟨x.2, hx⟩, Or.inl ⟨inf_le_right, trivial⟩⟩
    · obtain ⟨V, hV, hxV, h0⟩ := s.2 x.1 x.2 hx
      exact ⟨V, hV, hxV, Or.inr h0⟩
  choose V hV hxV hcase using hloc
  refine X.left.sheaf.eq_of_locally_eq' V U (fun x => homOfLE (hV x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV _⟩) _ _ fun x => ?_
  change restrictSections X (hV x) (_ * a) = restrictSections X (hV x) (if n = m then a else 0)
  rw [map_mul, restrictSections_restrictSections, apply_ite (restrictSections X (hV x)), map_zero]
  rcases hcase x with ⟨h', -⟩ | h0
  · rw [dimensionFunction_restrict X m h']
    split_ifs <;> simp
  · rw [h0]
    simp

/-- Inclusion of a part followed by the retraction to that part is the identity. -/
theorem sectionsSupportedInι_retraction_self (n : ℕ) :
    sectionsSupportedInι (structureModule X) (dimensionLocus X n) ≫ structureModuleRetraction X n =
      𝟙 (structureModuleOfDim X n) := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun s => Subtype.ext ?_))
  exact congrArg (fun q => (q.val.app U).hom s)
    ((sectionsSupportedInι_dimensionProjection (X := X) n n).trans (if_pos rfl))

/-- Inclusion of a part followed by the retraction to another is zero. -/
theorem sectionsSupportedInι_retraction_of_ne {n m : ℕ} (h : n ≠ m) :
    sectionsSupportedInι (structureModule X) (dimensionLocus X n) ≫ structureModuleRetraction X m =
      0 := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun s => Subtype.ext ?_))
  exact congrArg (fun q => (q.val.app U).hom s)
    ((sectionsSupportedInι_dimensionProjection (X := X) n m).trans (if_neg h))

/-- Extensions out of a zero object vanish. -/
private theorem subsingleton_ext_of_isZero {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    {A B : C}
    (h : IsZero A) (j : ℕ) : Subsingleton (Ext A B j) :=
  subsingleton_of_forall_eq 0 fun x => by
    rw [← Ext.mk₀_id_comp x, (IsZero.iff_id_eq_zero A).1 h]
    simp

/-- If `H` and `H'` are corepresented on classes of objects by `B` and `A` and agree after `F`,
composing with some map `B ⟶ F A` is bijective. -/
theorem exists_comp_bijective_of_corepresented {C : Type*} [Category C] {D : Type*} [Category D]
    {T : Type*} [Category T] (F : C ⥤ D) {Fg : C ⥤ D} {H : D ⥤ T} {H' : C ⥤ T}
    (P : ObjectProperty C) (P' : ObjectProperty D) (hF : ∀ K, P K → P' (F.obj K))
    (d : P.ι ⋙ Fg ≅ P.ι ⋙ F) (c : P.ι ⋙ Fg ⋙ H ≅ P.ι ⋙ H') {O : T} {A : C} {B : D} (hA : P A)
    (EX : ∀ K, P K → ((O ⟶ H'.obj K) ≃ (A ⟶ K)))
    (hEX : ∀ ⦃K K'⦄ (hK : P K) (hK' : P K') (a : K ⟶ K') x,
      EX K' hK' (x ≫ H'.map a) = EX K hK x ≫ a)
    (EY : ∀ L, P' L → ((O ⟶ H.obj L) ≃ (B ⟶ L)))
    (hEY : ∀ ⦃L L'⦄ (hL : P' L) (hL' : P' L') (a : L ⟶ L') x,
      EY L' hL' (x ≫ H.map a) = EY L hL x ≫ a) :
    ∃ G : B ⟶ F.obj A, ∀ K, P K → Function.Bijective fun f : A ⟶ K => G ≫ F.map f := by
  let e : P.ι ⋙ F ⋙ H ≅ P.ι ⋙ H' :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight d.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ c
  let Θ := fun K (hK : P K) =>
    ((EX K hK).symm.trans ((Iso.refl O).homCongr (e.app ⟨K, hK⟩).symm)).trans
      (EY (F.obj K) (hF K hK))
  refine ⟨Θ _ hA (𝟙 _), fun K hK => ?_⟩
  suffices h : (fun f : A ⟶ K => Θ _ hA (𝟙 _) ≫ F.map f) = Θ K hK by
    rw [h]
    exact (Θ K hK).bijective
  funext f
  have h₁ : (EX K hK).symm f = (EX _ hA).symm (𝟙 _) ≫ H'.map f :=
    (Equiv.symm_apply_eq _).2 (by rw [hEX hA hK f, Equiv.apply_symm_apply, Category.id_comp])
  have hn := e.inv.naturality (X := ⟨_, hA⟩) (Y := ⟨K, hK⟩) (ObjectProperty.homMk f)
  dsimp at hn
  simp only [Θ, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.symm_hom, Iso.app_inv, h₁, Category.assoc]
  rw [hn, ← Category.assoc]
  exact (hEY (hF A hA) (hF K hK) (F.map f) _).symm

variable [CharZero k] [QuasiCompact X.hom] [Smooth Y.hom] [QuasiCompact Y.hom]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

omit [Smooth X.hom] [QuasiCompact X.hom] in
/-- There are no maps from the object of a part to a shift of a module vanishing on the part. -/
theorem subsingleton_hom_deRhamSummand (q : OccurringDimension Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : IsZeroOn M (dimensionLocus Y q.1)) {K : DerivedCategory _} {m : ℤ}
    (e : K ≅ ((singleFunctor _ 0).obj M)⟦m⟧) : Subsingleton (deRhamSummand Y q ⟶ K) := by
  let j := dimensionPartInclusion Y q.1
  have hz : IsZero ((restrictDModules j).obj M) :=
    (isZero_restrictDModules_iff j M).2 fun W hW s =>
      (hM W (hW.trans (Scheme.Opens.opensRange_ι _).le)).elim _ _
  have hK : IsZero ((shriekPullback j).obj K) :=
    ((shiftFunctor _ m).map_isZero ((singleFunctor _ 0).map_isZero hz)).of_iso
      ((shriekPullback j).mapIso e ≪≫ (shriekPullbackOpenIso j).app _ ≪≫
        ((restrictDModules j).mapDerivedCategory.commShiftIso m).app _ ≪≫
        (shiftFunctor _ m).mapIso (((restrictDModules j).mapDerivedCategorySingleFunctor 0).app M))
  exact subsingleton_of_forall_eq 0 fun x => (((dimensionSplitFamily Y).leftAdjunction q).homEquiv
    _ _).injective (hK.eq_of_tgt _ _)

variable [IsAlgClosed k] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]

omit [IsAlgClosed k] in
/-- The objects corepresenting de Rham cohomology are bounded above. -/
theorem minus_deRhamSummands : TStructure.t.minus (⨁ deRhamSummand.{w} X) := by
  have := Fintype.ofFinite (OccurringDimension X)
  let b : ℕ := Finset.univ.sup fun i : OccurringDimension X => i.1
  refine ⟨b, (DerivedCategory.isLE_iff _ _).2 fun m hm => ?_⟩
  let G := homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) m
  refine IsZero.of_iso ?_ (G.mapBiproduct (deRhamSummand.{w} X))
  refine (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i => IsZero.eq_of_tgt ?_ _ _)
  obtain ⟨e⟩ := nonempty_deRhamSummandIso.{w} X i
  refine IsZero.of_iso ?_ (G.mapIso e)
  have hi : i.1 ≤ b := Finset.le_sup (f := fun i : OccurringDimension X => i.1) (Finset.mem_univ i)
  have : (((singleFunctor _ 0).obj (structureModuleOfDim X i.1))⟦-(i.1 : ℤ)⟧).IsLE (i.1 : ℤ) :=
    TStructure.t.isLE_shift _ 0 (-(i.1 : ℤ)) i.1 (by omega)
  exact DerivedCategory.isZero_of_isLE _ (i.1 : ℤ) m (by omega)

/-- An exact functor keeps the objects bounded above. -/
theorem minus_mapDerivedCategory {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {A : DerivedCategory C}
    (hA : TStructure.t.minus A) : TStructure.t.minus (F.mapDerivedCategory.obj A) := by
  obtain ⟨b, hb⟩ := hA
  refine ⟨b, (DerivedCategory.isLE_iff _ _).2 fun n hn => ?_⟩
  exact (F.map_isZero (DerivedCategory.isZero_of_isLE A b n hn (hX := hb))).of_iso
    ((F.mapDerivedHomologyIso n).app A)

/-- **`(Y → pt)_* g_* ≅ (X → pt)_*` is composition with a map of the corepresenting objects.** -/
theorem exists_deRhamSummands_comp_bijective :
    ∃ G : (⨁ deRhamSummand.{w} Y) ⟶
        (pushforwardDModule g).mapDerivedCategory.obj (⨁ deRhamSummand.{w} X),
      ∀ K, TStructure.t.minus K → Function.Bijective fun f : (⨁ deRhamSummand.{w} X) ⟶ K =>
        G ≫ (pushforwardDModule g).mapDerivedCategory.map f := by
  let G := (pushforwardDModule g).mapDerivedCategory
  let p : Y ⟶ Point.point k := Over.homMk Y.hom (Category.comp_id _)
  obtain ⟨EY, hEY⟩ := exists_corepresents_deRham Y p
  obtain ⟨EX, hEX⟩ := exists_corepresents_deRham X (g ≫ p)
  let c := (nonempty_directImage_comp_iso g p).some
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g
  have : PreservesFiniteLimits (transferBimoduleLeft g).embeddingImage :=
    (hflat.preservesFiniteLimits_colimits_embeddingImage g.left.isClosedEmbedding).1
  have : PreservesFiniteColimits (transferBimoduleLeft g).embeddingImage :=
    (hflat.preservesFiniteLimits_colimits_embeddingImage g.left.isClosedEmbedding).2
  let d : TStructure.t.minus.ι ⋙ directImage g ≅ TStructure.t.minus.ι ⋙ G :=
    directImageIsoEmbeddingImage g g.left.isClosedEmbedding hflat
  exact exists_comp_bijective_of_corepresented G TStructure.t.minus TStructure.t.minus
    (fun _ hK => minus_mapDerivedCategory _ hK) d c minus_deRhamSummands EX hEX EY hEY

variable {c : ℕ} (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + c))

omit [CharZero k] [Smooth X.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [IsAlgClosed k] [IsClosedImmersion g.left] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
include hc in
/-- The part of dimension `n` of `X` is the preimage of that of dimension `n + c`. -/
theorem preimage_inf_dimensionLocus_eq_bot {n q : ℕ} (h : q ≠ n + c) :
    g.left ⁻¹ᵁ dimensionLocus Y q ⊓ dimensionLocus X n = ⊥ :=
  eq_bot_iff.2 fun _ hx => (h (dimensionLocus_unique hx.1 (hc n hx.2))).elim

omit [QuasiCompact X.hom] [IsAlgClosed k] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- Nothing extends `O_p` by the image of a module that vanishes over the part of dimension
`p`. -/
theorem subsingleton_ext_pushforward_of_isZeroOn {p : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsZeroOn M (g.left ⁻¹ᵁ dimensionLocus Y p)) (j : ℕ) :
    Subsingleton (Ext (structureModuleOfDim Y p) ((pushforwardDModule g).obj M) j) := by
  by_cases hb : dimensionLocus Y p = ⊥
  · exact subsingleton_ext_of_isZero (isZero_sectionsSupportedIn _ hb) j
  have hz : IsZeroOn ((pushforwardDModule g).obj M) (dimensionLocus Y p) :=
    (isZeroOn_pushforwardDModule_iff g M).2 hM
  obtain ⟨e⟩ := nonempty_deRhamSummandIso.{w} Y ⟨p, hb⟩
  let K := ((singleFunctor _ 0).obj ((pushforwardDModule g).obj M))⟦(j : ℤ) - p⟧
  have := subsingleton_hom_deRhamSummand.{w} ⟨p, hb⟩ hz (Iso.refl K)
  exact (Ext.homEquiv.trans (((Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor (DerivedCategory _) (-(p : ℤ)))).homEquiv).trans
      (e.symm.homCongr ((shiftFunctorAdd' (DerivedCategory _) (j : ℤ) (-(p : ℤ)) ((j : ℤ) - p)
        (by omega)).app _).symm))).injective.subsingleton

omit [QuasiCompact X.hom] [IsAlgClosed k] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- **Off the image there are no extensions**: if no point of `X` lies over the part of dimension
`p`, nothing extends `O_p` by the image of a module. -/
theorem subsingleton_ext_pushforward_of_preimage_eq_bot {p : ℕ}
    (hp : g.left ⁻¹ᵁ dimensionLocus Y p = ⊥)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (j : ℕ) :
    Subsingleton (Ext (structureModuleOfDim Y p) ((pushforwardDModule g).obj M) j) :=
  subsingleton_ext_pushforward_of_isZeroOn.{w} g
    (fun _ hV => subsingleton_sections_of_le_bot M (hV.trans hp.le)) j

include hc in
/-- **On each part a class composes bijectively**: a class in `Ext^c(O_(n+c), g_* O_n)` gives
bijections from `Ext^l(O_n, M)` to `Ext^(c+l)(O_(n+c), g_* M)`, and the latter vanishes below
degree `c`. -/
theorem exists_ext_comp_bijective_dimensionPart (n : ℕ) :
    ∃ γ : Ext (structureModuleOfDim Y (n + c))
        ((pushforwardDModule g).obj (structureModuleOfDim X n)) c,
      ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X),
        (∀ (l q : ℕ) (h : c + l = q), Function.Bijective
          fun x : Ext (structureModuleOfDim X n) M l =>
            γ.comp (x.mapExactFunctor (pushforwardDModule g)) h) ∧
        ∀ j, j < c → Subsingleton
          (Ext (structureModuleOfDim Y (n + c)) ((pushforwardDModule g).obj M) j) := by
  by_cases hn : dimensionLocus X n = ⊥
  · have hp : g.left ⁻¹ᵁ dimensionLocus Y (n + c) = ⊥ := eq_bot_iff.2 fun x hx => by
      obtain ⟨m, hm⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge (Opens.mem_top x))
      have := dimensionLocus_unique hx (hc m hm)
      obtain rfl : n = m := by omega
      exact hn ▸ hm
    have hA : IsZero (structureModuleOfDim X n) := isZero_sectionsSupportedIn _ hn
    refine ⟨0, fun M => ⟨fun l q h => ⟨fun x y _ => ?_, fun z => ⟨0, ?_⟩⟩, fun j _ =>
      subsingleton_ext_pushforward_of_preimage_eq_bot.{w} g hp M j⟩⟩
    · exact (subsingleton_ext_of_isZero hA l).elim _ _
    · exact (subsingleton_ext_pushforward_of_preimage_eq_bot.{w} g hp M q).elim _ _
  have hq : dimensionLocus Y (n + c) ≠ ⊥ := fun hb => hn (eq_bot_iff.2 fun x hx => by
    have : g.left x ∈ (⊥ : Y.left.Opens) := hb ▸ hc n hx
    exact this.elim)
  let i : OccurringDimension X := ⟨n, hn⟩
  let q : OccurringDimension Y := ⟨n + c, hq⟩
  let F := pushforwardDModule g
  obtain ⟨G, hG⟩ := exists_deRhamSummands_comp_bijective.{w} g
  obtain ⟨eA⟩ := nonempty_deRhamSummandIso.{w} X i
  obtain ⟨eB⟩ := nonempty_deRhamSummandIso.{w} Y q
  have hzero : ∀ (i' : OccurringDimension X) (q' : OccurringDimension Y), q'.1 ≠ i'.1 + c →
      biproduct.ι (deRhamSummand.{w} Y) q' ≫ G ≫
        F.mapDerivedCategory.map (biproduct.π (deRhamSummand.{w} X) i') = 0 := fun i' q' h => by
    obtain ⟨e⟩ := nonempty_deRhamSummandIso.{w} X i'
    have := subsingleton_hom_deRhamSummand.{w} q'
      ((isZeroOn_pushforwardDModule_iff g _).2
        (isZeroOn_structureModuleOfDim (preimage_inf_dimensionLocus_eq_bot g hc h)))
      (F.mapDerivedCategory.mapIso e ≪≫ (F.mapDerivedCategory.commShiftIso _).app _ ≪≫
        (shiftFunctor _ _).mapIso ((F.mapDerivedCategorySingleFunctor 0).app _))
    exact this.elim _ _
  have hcomp := fun {K} hK => bijective_component F.mapDerivedCategory G TStructure.t.minus hG i q
    (fun i' hi' => hzero i' q fun h => hi' (Subtype.ext (by dsimp [q, i] at h ⊢; omega)))
    (fun q' hq' => hzero i q' fun h => hq' (Subtype.ext h)) (K := K) hK
  refine exists_ext_comp_bijective F (n + c : ℤ) n c rfl
    (eB.inv ≫ (biproduct.ι (deRhamSummand.{w} Y) q ≫ G ≫
      F.mapDerivedCategory.map (biproduct.π (deRhamSummand.{w} X) i)) ≫
        F.mapDerivedCategory.map eA.hom) fun M m => ?_
  let K := ((singleFunctor _ 0).obj M)⟦m⟧⟦-(n : ℤ)⟧
  have hK : TStructure.t.minus K := ⟨(n : ℤ) - m, by
    have := TStructure.t.isLE_shift ((singleFunctor _ 0).obj M) 0 m (-m) (by omega)
    exact TStructure.t.isLE_shift _ (-m) (-(n : ℤ)) _ (by omega)⟩
  have heq : (fun f : ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦-(n : ℤ)⟧ ⟶ K =>
      (eB.inv ≫ (biproduct.ι (deRhamSummand.{w} Y) q ≫ G ≫
        F.mapDerivedCategory.map (biproduct.π (deRhamSummand.{w} X) i)) ≫
          F.mapDerivedCategory.map eA.hom) ≫ F.mapDerivedCategory.map f) =
      (eB.homCongr (Iso.refl _)) ∘ (fun f => (biproduct.ι (deRhamSummand.{w} Y) q ≫ G ≫
        F.mapDerivedCategory.map (biproduct.π (deRhamSummand.{w} X) i)) ≫
          F.mapDerivedCategory.map f) ∘ (eA.symm.homCongr (Iso.refl K)) := funext fun f => by
    simp
  rw [heq]
  exact (Equiv.bijective _).comp ((hcomp hK).comp (Equiv.bijective _))

omit [QuasiCompact X.hom] [QuasiCompact Y.hom]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [IsAlgClosed k] [IsClosedImmersion g.left] in
/-- A component of the Gysin map. -/
theorem gysinPart_apply {e : ℤ} {p : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    (x : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e))
    (m : { m : ℕ // (m : ℤ) = (p : ℤ) + e }) (hp : c ≤ p) (hm : c ≤ m.1) :
    gysinPart γ e p M x m = (gysinClassPart γ p (p - c)).comp
      ((x (p - c) ⟨m.1 - c, by have := m.2; omega⟩).mapExactFunctor (pushforwardDModule g))
      (Nat.add_sub_of_le hm) := by
  simp [gysinPart, gysinInDegree, hp, hm]
  rfl

omit [QuasiCompact X.hom] [QuasiCompact Y.hom]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [IsAlgClosed k] [IsClosedImmersion g.left] in
/-- The Gysin map on the part of dimension `n + c` is composition with the component of the
class. -/
theorem gysinMap_apply_part {e : ℤ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    (x : (pointPushforward X e).obj M) (n : ℕ)
    (m : { m : ℕ // (m : ℤ) = ((n + c : ℕ) : ℤ) + e }) (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e })
    (h : c + l.1 = m.1) :
    ((gysinMap γ e).app M).hom x (n + c) m =
      (gysinClassPart γ (n + c) n).comp ((x n l).mapExactFunctor (pushforwardDModule g)) h := by
  refine (gysinPart_apply g γ x m (Nat.le_add_left c n) (show c ≤ m.1 by omega)).trans ?_
  have key : ∀ n', n' = n → ∀ (l' : { l' : ℕ // (l' : ℤ) = (n' : ℤ) + e })
      (h' : c + l'.1 = m.1),
      (gysinClassPart γ (n + c) n').comp ((x n' l').mapExactFunctor (pushforwardDModule g)) h' =
        (gysinClassPart γ (n + c) n).comp ((x n l).mapExactFunctor (pushforwardDModule g)) h := by
    rintro n' rfl l' h'
    obtain rfl : l' = l := Subtype.ext (by omega)
    rfl
  exact key _ (Nat.add_sub_cancel n c) _ _

omit [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))] [IsAlgClosed k]
  [QuasiCompact X.hom] in
include hc in
/-- A class is fundamental when on each part its component composes bijectively and nothing
extends below degree `c`. -/
theorem isFundamentalClass_of_bijective_parts
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    (hγ : ∀ (n : ℕ) (M : SheafOfModules.{u} (differentialOperatorSheaf X)),
      (∀ (l q : ℕ) (h : c + l = q), Function.Bijective
        fun x : Ext (structureModuleOfDim X n) M l =>
          (gysinClassPart γ (n + c) n).comp (x.mapExactFunctor (pushforwardDModule g)) h) ∧
      ∀ j, j < c → Subsingleton
        (Ext (structureModuleOfDim Y (n + c)) ((pushforwardDModule g).obj M) j)) :
    IsFundamentalClass γ := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun Z => HasDerivedCategory.standard _
  refine fun e M => ⟨fun x y hxy => funext fun n => funext fun l => ?_, fun z => ?_⟩
  · let m : { m : ℕ // (m : ℤ) = ((n + c : ℕ) : ℤ) + e } :=
      ⟨c + l.1, by have := l.2; push_cast; omega⟩
    refine ((hγ n M).1 l.1 m.1 rfl).1 ?_
    dsimp only
    rw [← gysinMap_apply_part g γ x n m l rfl, ← gysinMap_apply_part g γ y n m l rfl]
    exact congrFun (congrFun hxy (n + c)) m
  choose x hx using fun (n : ℕ) (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e }) =>
    ((hγ n M).1 l.1 (c + l.1) rfl).2
      (z (n + c) ⟨c + l.1, by have := l.2; push_cast; omega⟩)
  have hx' : ∀ p m, ((gysinMap γ e).app M).hom x p m = z p m := fun p m => by
    by_cases hp : p < c
    · have hzero : g.left ⁻¹ᵁ dimensionLocus Y p = ⊥ := eq_bot_iff.2 fun x hx => by
        obtain ⟨m, hm⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge (Opens.mem_top x))
        have := dimensionLocus_unique hx (hc m hm)
        omega
      exact (subsingleton_ext_pushforward_of_preimage_eq_bot g hzero M m.1).elim _ _
    obtain ⟨n, rfl⟩ : ∃ n, p = n + c := ⟨p - c, by omega⟩
    by_cases hm : m.1 < c
    · exact ((hγ n M).2 m.1 hm).elim _ _
    obtain ⟨m, hm'⟩ := m
    obtain ⟨l, rfl⟩ : ∃ l, m = c + l := ⟨m - c, by dsimp at hm; omega⟩
    exact (gysinMap_apply_part g γ x n ⟨c + l, hm'⟩ ⟨l, by push_cast at hm'; omega⟩ rfl).trans
      (hx n ⟨l, by push_cast at hm'; omega⟩)
  exact ⟨x, funext fun p => funext fun m => hx' p m⟩

omit [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))] in
include hc in
/-- **Fundamental classes exist**: a closed immersion of smooth schemes of finite type over an
algebraically closed field, of constant codimension `c`, has a class in `Ext^c(O_Y, g_* O_X)`
whose Gysin map is bijective on every module. -/
theorem exists_isFundamentalClass :
    ∃ γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c,
      IsFundamentalClass γ := by
  classical
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun Z => HasDerivedCategory.standard _
  let F := pushforwardDModule g
  choose γ hγ using fun n => exists_ext_comp_bijective_dimensionPart g hc n
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  let Γ : Ext (structureModule Y) (F.obj (structureModule X)) c := ∑ n ∈ s,
    (Ext.mk₀ (structureModuleRetraction Y (n + c))).comp ((γ n).comp
      (Ext.mk₀ (F.map (sectionsSupportedInι (structureModule X) (dimensionLocus X n))))
        (add_zero c)) (zero_add c)
  refine ⟨Γ, isFundamentalClass_of_bijective_parts g hc Γ fun n M => ?_⟩
  suffices hpart : gysinClassPart Γ (n + c) n = γ n by
    rw [hpart]
    exact hγ n M
  by_cases hn : dimensionLocus X n = ⊥
  · exact (subsingleton_of_forall_eq 0 fun x => by
      rw [← Ext.comp_mk₀_id x, (IsZero.iff_id_eq_zero _).1
        (F.map_isZero (isZero_sectionsSupportedIn (structureModule X) hn))]
      simp).elim _ _
  have hns : n ∈ s := by_contra fun h => hn (hs n h)
  let ι₀ := Ext.mk₀ (sectionsSupportedInι (structureModule Y) (dimensionLocus Y (n + c)))
  let r₀ := Ext.mk₀ (F.map (structureModuleRetraction X n))
  change ((Ext.bilinearComp _ _ _ 0 c c (zero_add c)) ι₀)
    (((Ext.bilinearComp _ _ _ c 0 c (add_zero c)).flip r₀) Γ) = γ n
  rw [map_sum, map_sum]
  simp only [Ext.bilinearComp, AddMonoidHom.flip_apply, AddMonoidHom.mk'_apply, ι₀, r₀]
  rw [Finset.sum_eq_single n]
  · simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp, sectionsSupportedInι_retraction_self,
      CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]
    exact Ext.comp_mk₀_id _
  · intro m _ hm
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Ext.mk₀_comp_mk₀_assoc, sectionsSupportedInι_retraction_of_ne
        (show n + c ≠ m + c by omega), Ext.mk₀_zero, Ext.zero_comp]
  · exact fun h => absurd hns h

end LanglandsSatake

end
