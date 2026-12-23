/-
Objects with micro-support in the zero section have locally constant cohomology.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.ConstantSheafCriterion
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheafMicroSupport
import Canon.Lemmas.MicrolocalSheaf.Manifold.LineEquivalence
import Canon.Lemmas.MicrolocalSheaf.Manifold.TubePropagation
import Canon.Lemmas.Topology.SectionSheaf.Constant
import Canon.Lemmas.Topology.SectionSheaf.Covering
import Mathlib.Geometry.RingedSpace.Stalks

/-!
# Micro-support in the zero section

A bounded object with micro-support in the zero section of a vector space is the inverse image of
one on a point, by propagation along each coordinate, so its cohomology sheaves are constant. On a
manifold they are therefore locally constant where the micro-support is in the zero section.
Conversely a sheaf has its micro-support in the zero section where it is locally constant.

## Main results

* `MicrolocalSheaf.isLocallyConstantOn_homology`.
* `MicrolocalSheaf.eq_zero_of_isLocallyConstantOn`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Opposite Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {k : Type u} [Ring k] {X Y : TopCat.{u}}

/-- On a space with one point the germs of a sheaf are its global sections. -/
theorem bijective_germ_top_of_subsingleton [Subsingleton X]
    (A : TopCat.Sheaf (ModuleCat.{u} k) X) (x : X) :
    Function.Bijective (A.presheaf.germ ⊤ x (Opens.mem_top x)) := by
  have htop : ∀ W : Opens X, x ∈ W → W = ⊤ := fun W hW =>
    top_le_iff.1 fun y _ => Subsingleton.elim x y ▸ hW
  refine ⟨fun a b h => ?_, fun t => ?_⟩
  · obtain ⟨W, hW, i₁, i₂, e⟩ := A.presheaf.germ_eq x _ _ a b h
    obtain rfl := htop W hW
    rwa [Subsingleton.elim i₂ i₁, Subsingleton.elim i₁ (𝟙 _), op_id, A.presheaf.map_id] at e
  · obtain ⟨W, hW, a, ha⟩ := A.presheaf.exists_germ_eq t
    obtain rfl := htop W hW
    exact ⟨a, ha⟩

/-- Whether the germs at a point are those of unique sections does not change under
isomorphisms. -/
theorem bijective_germ_congr {A B : TopCat.Sheaf (ModuleCat.{u} k) X} (e : A ≅ B) (U : Opens X)
    (x : X) (hx : x ∈ U) (h : Function.Bijective (B.presheaf.germ U x hx)) :
    Function.Bijective (A.presheaf.germ U x hx) := by
  let s : A.presheaf.stalk x ≅ B.presheaf.stalk x := (moduleStalk k x).mapIso e
  let t : A.presheaf.obj (op U) ≅ B.presheaf.obj (op U) :=
    ((sheafToPresheaf _ _).mapIso e).app (op U)
  have h₁ : A.presheaf.germ U x hx ≫ s.hom = t.hom ≫ B.presheaf.germ U x hx :=
    TopCat.Presheaf.stalkFunctor_map_germ U x hx e.hom.hom
  have h₂ := (ConcreteCategory.isIso_iff_bijective _).2 h
  exact (ConcreteCategory.isIso_iff_bijective _).1 (IsIso.of_isIso_fac_right h₁)

/-- The germs of a sheaf at the points of an open subspace are those of its restriction. -/
theorem bijective_germ_range {j : X ⟶ Y} (hj : IsOpenEmbedding j)
    (A : TopCat.Sheaf (ModuleCat.{u} k) Y) (x : X)
    (h : Function.Bijective (((TopCat.Sheaf.pullback (ModuleCat.{u} k) j).obj A).presheaf.germ ⊤ x
      (Opens.mem_top x))) :
    Function.Bijective
      (A.presheaf.germ ⟨range j, hj.isOpen_range⟩ (j x) (mem_range_self x)) := by
  let Z : AlgebraicGeometry.PresheafedSpace (ModuleCat.{u} k) := ⟨Y, A.presheaf⟩
  let B := (openRestrict hj).obj A
  let s : B.presheaf.stalk x ≅ A.presheaf.stalk (j x) := Z.restrictStalkIso hj x
  have h₁ : B.presheaf.germ ⊤ x (Opens.mem_top x) ≫ s.hom =
      A.presheaf.germ (hj.functor.obj ⊤) (j x) ⟨x, Opens.mem_top x, rfl⟩ :=
    Z.restrictStalkIso_hom_eq_germ hj ⊤ x (Opens.mem_top x)
  have h₂ := (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_germ_congr ((hj.sheafPullbackIso (ModuleCat.{u} k)).symm.app A) ⊤ x _ h)
  have h₃ : ∀ U : Opens Y, U = hj.functor.obj ⊤ → ∀ hU : j x ∈ U,
      IsIso (A.presheaf.germ U (j x) hU) := by
    rintro _ rfl hU
    exact h₁ ▸ IsIso.comp_isIso' h₂ s.isIso_hom
  exact (ConcreteCategory.isIso_iff_bijective _).1 (h₃ _ (Opens.ext image_univ.symm) _)

end TopCat.Sheaf.Microlocal

namespace MicrolocalSheaf

open TopCat.Sheaf.Microlocal

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)] in
/-- A sheaf is constant when its inverse image along a map with a section is. -/
theorem nonempty_iso_constant_of_pullback {X Y : TopCat.{u}} {f : X ⟶ Y} {s : Y ⟶ X}
    (h : s ≫ f = 𝟙 Y) {A : TopCat.Sheaf (ModuleCat.{u} k) Y} {N : ModuleCat.{u} k}
    (e : constantSheafObj k X N ≅ (TopCat.Sheaf.pullback (ModuleCat.{u} k) f).obj A) :
    Nonempty (constantSheafObj k Y N ≅ A) :=
  ⟨((pullbackConstantIso k s).app N).symm ≪≫ (TopCat.Sheaf.pullback _ s).mapIso e ≪≫
    (pullbackCompIso k s f).app A ≪≫
      (eqToIso (congrArg (TopCat.Sheaf.pullback (ModuleCat.{u} k)) h)).app A ≪≫
        (pullbackIdentityIso Y).app A⟩

/-- On a vector space an object with micro-support in the zero section has constant cohomology
sheaves. -/
theorem exists_iso_constant_homology (n : ℕ) : ∀ {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V], Module.finrank ℝ V = n →
    ∀ {G : SheafDerived k (TopCat.of V)}, microClass 𝓘(ℝ, V) ∅ G → ∀ i : ℤ,
      ∃ N, Nonempty (constantSheafObj k (TopCat.of V) N ≅
        (DerivedCategory.homologyFunctor _ i).obj G) := by
  induction n with
  | zero =>
    intro V _ _ _ hV G _ i
    have : Subsingleton V := Module.finrank_zero_iff.1 hV
    exact ⟨_, FarTopology.SkeinFloer.nonempty_iso_constantSheaf_of_forall_germ_bijective _ (𝟙 _)
      fun x => by
        rw [Category.id_comp]
        exact bijective_germ_top_of_subsingleton _ x⟩
  | succ n ih =>
    intro V _ _ _ hV G hG i
    let W := EuclideanSpace ℝ (ULift.{u} (Fin n))
    let e : (W × ℝ) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [W, hV])
    let f : TopCat.of (W × ℝ) ⟶ TopCat.of V := TopCat.ofHom ⟨e, e.continuous⟩
    let s : TopCat.of V ⟶ TopCat.of (W × ℝ) := TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
    have he : ContMDiff (𝓘(ℝ, W).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) 1 e := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact e.contDiff.contMDiff
    have he' : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, W).prod 𝓘(ℝ, ℝ)) 1 e.symm := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact e.symm.contDiff.contMDiff
    have hf : IsSmoothOpenEmbedding (𝓘(ℝ, W).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) f :=
      .of_inverse he he' e.symm_apply_apply e.apply_symm_apply
    have h : restrictCovectors (𝓘(ℝ, W).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) f ∅ ⊆ lineLift ∅ :=
      fun _ ⟨_, hq, _⟩ => hq.elim
    obtain ⟨G₀, hG₀, ⟨φ⟩⟩ := (isEquivalenceOn_projMap (k := k) (I := 𝓘(ℝ, W)) (N := W)
      ∅).exists_obj _ (((hf.microClass_derivedPullback hG).imp id fun h' =>
        h'.trans (union_subset_union_left _ h)))
    obtain ⟨N, ⟨ψ⟩⟩ := ih (by simp [W]) hG₀ i
    refine ⟨N, nonempty_iso_constant_of_pullback (f := f) (s := s) (by ext; simp [s, f]) ?_⟩
    exact ((pullbackConstantIso k (projMap W)).app N).symm ≪≫
      (TopCat.Sheaf.pullback _ (projMap W)).mapIso ψ ≪≫
        (((TopCat.Sheaf.pullback _ (projMap W)).mapDerivedHomologyIso i).app G₀).symm ≪≫
          (DerivedCategory.homologyFunctor _ i).mapIso φ ≪≫
            ((TopCat.Sheaf.pullback _ f).mapDerivedHomologyIso i).app G

/-- Over an embedded vector space on which the micro-support is in the zero section the germs of
the cohomology sheaves are those of the sections. -/
theorem bijective_germ_homology {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {g : V → M}
    (hg : IsSmoothOpenEmbedding 𝓘(ℝ, V) I g) {F : SheafDerived k (TopCat.of M)}
    (hF : HasBoundedStalks F) (h : ∀ q ∈ microSupport I F, q.proj ∈ range g → q.2 = 0) (i : ℤ)
    (x : M) (hx : x ∈ range g) :
    Function.Bijective (((DerivedCategory.homologyFunctor _ i).obj F).presheaf.germ
      (⟨range g, hg.isOpenEmbedding.isOpen_range⟩ : Opens (TopCat.of M)) x hx) := by
  obtain ⟨v, rfl⟩ := hx
  let f : TopCat.of V ⟶ TopCat.of M := TopCat.ofHom ⟨g, hg.isOpenEmbedding.continuous⟩
  have hf : IsSmoothOpenEmbedding 𝓘(ℝ, V) I f := hg
  have hG : microClass 𝓘(ℝ, V) ∅ ((derivedPullback k f).obj F) := by
    refine ⟨hF.derivedPullback f, fun p hp => Or.inr ?_⟩
    rw [hf.microSupport_derivedPullback] at hp
    obtain ⟨q, hq, h₁, h₂⟩ := hp
    have h₃ : p ∈ restrictCovectors 𝓘(ℝ, V) I f {q | q.2 = 0} :=
      ⟨q, h q hq (h₁ ▸ mem_range_self _), h₁, h₂⟩
    rwa [restrictCovectors_zero] at h₃
  obtain ⟨N, ⟨ψ⟩⟩ := exists_iso_constant_homology _ rfl hG i
  exact bijective_germ_range (j := f) hg.isOpenEmbedding _ v <| bijective_germ_congr
    (ψ ≪≫ ((TopCat.Sheaf.pullback _ f).mapDerivedHomologyIso i).app F).symm ⊤ v _ <|
      bijective_germ_of_family isPreconnected_univ (constantSection _)
        (fun x _ => bijective_germ_constantSection N x) _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- On an open set over which the micro-support is in the zero section the cohomology sheaves are
locally constant. -/
theorem isLocallyConstantOn_homology {F : SheafDerived k (TopCat.of M)} (hF : HasBoundedStalks F)
    {X : Set M} (hX : IsOpen X) (h : ∀ q ∈ microSupport 𝓘(ℝ, E) F, q.proj ∈ X → q.2 = 0) (i : ℤ) :
    IsLocallyConstantOn ((DerivedCategory.homologyFunctor _ i).obj F) X := by
  intro x hx
  obtain ⟨c, K, hc, rfl, hK, -, hKX⟩ := exists_ballEmbedding (E := E) x hX hx
  exact ⟨⟨range c, hc.isOpenEmbedding.isOpen_range⟩, mem_range_self 0, fun y hy =>
    bijective_germ_homology hc hF (fun q hq hq' => h q hq (hKX (hK hq'))) i y hy⟩

/-- Over a set on which a sheaf is locally constant its micro-support is in the zero section. -/
theorem eq_zero_of_isLocallyConstantOn {A : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M)}
    {X : Set M} (hA : IsLocallyConstantOn A X) :
    ∀ q ∈ microSupport 𝓘(ℝ, E) ((DerivedCategory.singleFunctor _ 0).obj A),
      q.proj ∈ X → q.2 = 0 := by
  intro q hq hqX
  obtain ⟨U, hxU, hU⟩ := hA _ hqX
  let U' : Opens M := U
  let j : TopCat.of U' ⟶ TopCat.of M := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsSmoothOpenEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) j := .subtypeVal U'
  let B := (TopCat.Sheaf.pullback (ModuleCat.{u} k) j).obj A
  let η := ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) j).unit.app A).hom
  let φ : A.presheaf.obj (op U) ⟶ B.presheaf.obj (op ⊤) :=
    η.app (op U) ≫ B.presheaf.map (homOfLE fun y _ => y.2 : ⊤ ⟶ (Opens.map j).obj U).op
  obtain ⟨ψ⟩ := FarTopology.SkeinFloer.nonempty_iso_constantSheaf_of_forall_germ_bijective B φ
    fun y => by
      have h₁ : φ ≫ B.presheaf.germ ⊤ y (Opens.mem_top y) =
          A.presheaf.germ U (j y) y.2 ≫ stalkTranspose j η y :=
        (Category.assoc _ _ _).trans ((congrArg (η.app (op U) ≫ ·)
          (B.presheaf.germ_res (homOfLE fun y _ => y.2 : ⊤ ⟶ (Opens.map j).obj U) y trivial)).trans
            (germ_stalkTranspose (g := j) η y U y.2).symm)
      have h₂ : IsIso (stalkTranspose j η y) := isIso_pullbackStalkHom j A y
      have h₃ := (ConcreteCategory.isIso_iff_bijective _).2 (hU (j y) y.2)
      exact (ConcreteCategory.isIso_iff_bijective _).1 (h₁ ▸ IsIso.comp_isIso' h₃ h₂)
  let e : (derivedPullback k j).obj ((DerivedCategory.singleFunctor _ 0).obj A) ≅
      (DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k (TopCat.of U') _) :=
    ((TopCat.Sheaf.pullback (ModuleCat.{u} k) j).mapDerivedCategorySingleFunctor 0).app A ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso ψ.symm
  have h₀ : (⟨⟨q.proj, hxU⟩, (q.2 : E →L[ℝ] ℝ).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j ⟨q.proj, hxU⟩)⟩ :
      Manifold.CotangentBundle 𝓘(ℝ, E) U') ∈ microSupport 𝓘(ℝ, E)
        ((derivedPullback k j).obj ((DerivedCategory.singleFunctor _ 0).obj A)) := by
    rw [hj.microSupport_derivedPullback]
    exact ⟨q, hq, rfl, rfl⟩
  rw [microSupport_congr e] at h₀
  have h₁ := microSupport_constant_subset k _ h₀
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := hj.surjective_mfderiv ⟨q.proj, hxU⟩ v
  exact DFunLike.congr_fun h₁ w

end MicrolocalSheaf
