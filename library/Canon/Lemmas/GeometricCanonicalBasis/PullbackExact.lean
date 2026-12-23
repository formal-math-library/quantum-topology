import Canon.Lemmas.GeometricCanonicalBasis.FilteredPullback
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Idempotents
import Canon.Lemmas.GeometricCanonicalBasis.LocallyConstantAlgebra
import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf

/-!
# Exactness of the inverse image of `ℓ`-adic sheaves

Let `f : Y ⟶ X` be a morphism of schemes. The constant sheaf `ℚ̄_ℓ` on the pro-étale site of `Y` is
the inverse image of the one on the pro-étale site of `X`. So the inverse image of sheaves of
`ℚ̄_ℓ`-modules along `f` is exact.

For the proof let `s` be a section of `ℚ̄_ℓ` on an affine scheme `V` that is weakly étale over `Y`
and lies over an affine open subscheme `Spec A` of `X`. It comes from a section on the spectrum of
the ring of locally constant functions from `V` to `A`, which is weakly étale over `A`. If a section
on an affine scheme `U` that is weakly étale over `X` vanishes on `V`, then `V` maps to the closed
subscheme of `U` on which the section vanishes, and this is weakly étale over `U` as well.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A sieve on a weakly étale scheme is a covering for the pro-étale topology if every point is in
the image of an étale morphism in the sieve. -/
theorem mem_topology_of_forall_exists_etale {V : X.ProEt} {S : Sieve V}
    (h : ∀ x : V.left, ∃ (W : X.ProEt) (g : W ⟶ V), Etale g.left ∧ x ∈ Set.range g.left ∧ S g) :
    S ∈ Scheme.ProEt.topology X V := by
  choose W g hg hx hS using h
  have hR : Presieve.ofArrows W g ∈ Scheme.ProEt.precoverage X V := by
    unfold Scheme.ProEt.precoverage
    rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    exact Scheme.etalePrecoverage_le_proetalePrecoverage _
      ((Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun x ↦ ⟨x, hx x⟩, hg⟩)
  refine (Scheme.ProEt.topology X).superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hR)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨x⟩
  exact hS x

set_option backward.isDefEq.respectTransparency false in
/-- A weakly étale morphism to a weakly étale scheme, as a morphism of the pro-étale site. -/
noncomputable def proEtOver (V : X.ProEt) {W : Scheme.{u}} (g : W ⟶ V.left) [WeaklyEtale g] :
    Scheme.ProEt.mk (S := X) (g ≫ V.hom) ⟶ V :=
  MorphismProperty.Over.homMk g

end

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

instance : RepresentablyFlat (proEtBaseChange f) :=
  flat_of_preservesFiniteLimits _

set_option backward.isDefEq.respectTransparency false in
/-- The morphism to a base change given by a morphism of schemes. -/
noncomputable def proEtLift {W : Y.ProEt} {U : X.ProEt} (g : W.left ⟶ U.left)
    (hg : g ≫ U.hom = W.hom ≫ f) : W ⟶ (proEtBaseChange f).obj U :=
  MorphismProperty.Over.homMk (pullback.lift g W.hom hg) (pullback.lift_snd _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The morphism to the base change lies over the given one. -/
theorem proEtLift_fst {W : Y.ProEt} {U : X.ProEt} (g : W.left ⟶ U.left)
    (hg : g ≫ U.hom = W.hom ≫ f) : (proEtLift f g hg).left ≫ proEtBaseChangeFst f U = g :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms to a base change are equal if their projections are. -/
theorem proEtBaseChange_hom_ext {W : Y.ProEt} {U : X.ProEt} {g g' : W ⟶ (proEtBaseChange f).obj U}
    (h : g.left ≫ proEtBaseChangeFst f U = g'.left ≫ proEtBaseChangeFst f U) : g = g' := by
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext h ?_)
  exact (Over.w g.hom).trans (Over.w g'.hom).symm

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The morphism from the inverse image of the constant sheaf to the constant sheaf. -/
noncomputable abbrev coefficientDesc :
    extension (proEtBaseChange f) (coefficientSheaf ℓ X).obj ⟶ (coefficientSheaf ℓ Y).obj :=
  extensionDesc (coefficientMap ℓ f).hom

variable {ℓ} in
/-- The value at a point of a section, for the constant sheaf. -/
noncomputable def coefficientValue {V : X.ProEt} (s : (coefficientSheaf ℓ X).obj.obj (op V))
    (x : V.left) : PadicAlgCl ℓ :=
  s.down.1 x

variable {ℓ} in
/-- Sections of the constant sheaf with the same values are equal. -/
theorem coefficientSection_ext {V : X.ProEt} {s t : (coefficientSheaf ℓ X).obj.obj (op V)}
    (h : ∀ x, coefficientValue s x = coefficientValue t x) : s = t :=
  ULift.down_injective (Subtype.ext (ContinuousMap.ext h))

/-- Sections keep their values under the inverse image. -/
theorem coefficientValue_desc {W : Y.ProEt} {U : X.ProEt} (h : W ⟶ (proEtBaseChange f).obj U)
    (r : (coefficientSheaf ℓ X).obj.obj (op U)) (x : W.left) :
    coefficientValue ((coefficientDesc f ℓ).app (op W)
        ((toExtension h : (coefficientSheaf ℓ X).obj.obj (op U) ⟶ _) r)) x =
      coefficientValue r ((h.left ≫ proEtBaseChangeFst f U) x) :=
  congrArg (fun z ↦ coefficientValue z x) (extensionDescApp_apply (coefficientMap ℓ f).hom h r)

/-- A section of the constant sheaf comes from its inverse image if it is the composition of a
section with a morphism. -/
theorem exists_coefficientDesc_eq_of_comp {W : Y.ProEt} {U : X.ProEt} (g : W.left ⟶ U.left)
    (hg : g ≫ U.hom = W.hom ≫ f) (r : (coefficientSheaf ℓ X).obj.obj (op U))
    (s : (coefficientSheaf ℓ Y).obj.obj (op W))
    (h : ∀ x, coefficientValue r (g x) = coefficientValue s x) :
    ∃ t : (extension (proEtBaseChange f) (coefficientSheaf ℓ X).obj).obj (op W),
      (coefficientDesc f ℓ).app _ t = s :=
  ⟨(toExtension (proEtLift f g hg) : (coefficientSheaf ℓ X).obj.obj (op U) ⟶ _) r,
    coefficientSection_ext fun x ↦ (coefficientValue_desc f ℓ _ r x).trans
      ((congrArg (fun i : W.left ⟶ U.left ↦ coefficientValue r (i x))
        (proEtLift_fst f g hg)).trans (h x))⟩

/-- A section of the constant sheaf comes from its inverse image on every affine open subset that
maps to an affine one. -/
theorem exists_coefficientDesc_eq {V : Y.ProEt} {U₀ : X.Opens} (hU₀ : IsAffineOpen U₀)
    {O : V.left.Opens} (hO : IsAffineOpen O) (h : O ≤ (V.hom ≫ f) ⁻¹ᵁ U₀)
    (s : (coefficientSheaf ℓ Y).obj.obj (op V)) :
    ∃ t : (extension (proEtBaseChange f) (coefficientSheaf ℓ X).obj).obj
        (op (.mk (hO.fromSpec ≫ V.hom))),
      (coefficientDesc f ℓ).app _ t =
        (coefficientSheaf ℓ Y).obj.map (proEtOver V hO.fromSpec).op s := by
  let φ : Γ(X, U₀) →+* Γ(V.left, O) := ((V.hom ≫ f).appLE U₀ O h).hom
  let s' : C(PrimeSpectrum Γ(V.left, O), PadicAlgCl ℓ) := s.down.1.comp hO.fromSpec.base.hom
  obtain ⟨ψ, hψ⟩ := exists_ringHom_locallyConstant φ
  let B := LocallyConstant (PrimeSpectrum Γ(V.left, O)) Γ(X, U₀)
  let b : Spec (.of B) ⟶ Spec Γ(X, U₀) := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₀) B))
  have : WeaklyEtale b := (weaklyEtale_SpecMap_iff _ _).2 inferInstance
  let U : X.ProEt := .mk (b ≫ hU₀.fromSpec)
  obtain ⟨E, hE, hs'⟩ := exists_finiteDimensional_forall_mem ℓ
    (comp_mem_adicFunctions s.down.2 hO.fromSpec.base.hom)
  let r : (coefficientSheaf ℓ X).obj.obj (op U) :=
    ⟨⟨s' ∘ pointOfPrime _ _, continuous_comp_pointOfPrime s'.continuous⟩,
      fun _ ↦ ⟨E, hE, .of_forall fun _ ↦ hs' _⟩⟩
  let g : Spec Γ(V.left, O) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom ψ)
  have hg : g ≫ b ≫ hU₀.fromSpec = (hO.fromSpec ≫ V.hom) ≫ f := by
    have h₁ : ψ.comp (algebraMap _ B) = φ := RingHom.ext fun a ↦
      PrimeSpectrum.toPiLocalization_injective _ (funext fun x ↦ hψ (algebraMap _ B a) x)
    have h₂ : g ≫ b = Spec.map ((V.hom ≫ f).appLE U₀ O h) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h₁]
      rfl
    rw [← Category.assoc, h₂, hU₀.SpecMap_appLE_fromSpec _ hO, Category.assoc]
  exact exists_coefficientDesc_eq_of_comp f ℓ (W := .mk (hO.fromSpec ≫ V.hom)) (U := U) g hg r _
    fun x ↦ apply_pointOfPrime_comap hψ s'.continuous x

/-- Locally every section of the constant sheaf comes from its inverse image. -/
instance : Presheaf.IsLocallySurjective (Scheme.ProEt.topology Y) (coefficientDesc f ℓ) where
  imageSieve_mem {V} s := by
    refine mem_topology_of_forall_exists_etale fun x ↦ ?_
    obtain ⟨U₀, hU₀, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := (V.hom ≫ f) x)
      trivial
    obtain ⟨O, hO, hx, h⟩ := exists_isAffineOpen_mem_and_subset (U := (V.hom ≫ f) ⁻¹ᵁ U₀) (x := x)
      hx
    refine ⟨_, _, ?_, ?_, exists_coefficientDesc_eq f ℓ hU₀ hO h s⟩
    · change Etale hO.fromSpec
      infer_instance
    · change x ∈ Set.range hO.fromSpec
      rw [hO.range_fromSpec]
      exact hx

attribute [local instance] hasColimitsOfShape_of_finallySmall
  IsFiltered.isSifted FinallySmall.preservesColimitsOfShape_of_isFiltered in
/-- Every section of the inverse image of a presheaf of rings comes from a section of the
presheaf. -/
theorem exists_toExtension_ring_eq {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)}
    [Category.{u} D] {F : C ⥤ D} [RepresentablyFlat F] {R : Cᵒᵖ ⥤ RingCat.{u + 1}} {V : D}
    (d : (extension F R).obj (op V)) :
    ∃ (U : C) (h : V ⟶ F.obj U) (r : R.obj (op U)), (toExtension h : R.obj (op U) ⟶ _) r = d := by
  have : PreservesColimitsOfShape (StructuredArrow V F)ᵒᵖ (forget RingCat.{u + 1}) :=
    FinallySmall.preservesColimitsOfShape_of_isFiltered.{u + 1} _ _
  obtain ⟨A, r, hr⟩ := Concrete.isColimit_exists_rep _ (colimit.isColimit (neighbourhoods F R V)) d
  exact ⟨A.unop.right, A.unop.hom, r, hr⟩

set_option backward.isDefEq.respectTransparency false in
/-- The projections of base changes commute with the base change of a morphism. -/
theorem comp_proEtBaseChange_map {W : Y.ProEt} {U U' : X.ProEt} (k : U' ⟶ U)
    (h : W ⟶ (proEtBaseChange f).obj U') :
    (h ≫ (proEtBaseChange f).map k).left ≫ proEtBaseChangeFst f U =
      (h.left ≫ proEtBaseChangeFst f U') ≫ k.left := by
  rw [Category.assoc, ← (isPullback_proEtBaseChangeFst f k).w, ← Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A morphism to a base change lies over `f`. -/
theorem comp_proEtBaseChangeFst_hom {W : Y.ProEt} {U : X.ProEt}
    (h : W ⟶ (proEtBaseChange f).obj U) :
    (h.left ≫ proEtBaseChangeFst f U) ≫ U.hom = W.hom ≫ f := by
  have h₁ : proEtBaseChangeFst f U ≫ U.hom = ((proEtBaseChange f).obj U).hom ≫ f :=
    pullback.condition
  have h₂ : h.left ≫ ((proEtBaseChange f).obj U).hom = W.hom := Over.w h.hom
  rw [Category.assoc, h₁, ← Category.assoc, h₂]

set_option backward.isDefEq.respectTransparency false in
/-- A morphism to a base change factors over the base change of `U'` as soon as its first part
factors over `U'`. -/
theorem comp_eq_proEtLift_comp {V W : Y.ProEt} {U U' : X.ProEt} (i : W ⟶ V)
    (h : V ⟶ (proEtBaseChange f).obj U) (k : U' ⟶ U) (g : W.left ⟶ U'.left)
    (hg : g ≫ U'.hom = W.hom ≫ f) (e : g ≫ k.left = i.left ≫ h.left ≫ proEtBaseChangeFst f U) :
    i ≫ h = proEtLift f g hg ≫ (proEtBaseChange f).map k := by
  refine proEtBaseChange_hom_ext f ?_
  rw [comp_proEtBaseChange_map, proEtLift_fst, e, ← Category.assoc]
  rfl

/-- The restriction of a section of the inverse image of the constant sheaf vanishes if it factors
through a morphism along which the corresponding function vanishes. -/
theorem extension_map_eq_zero_of_comp {V W : Y.ProEt} {U U' : X.ProEt} (i : W ⟶ V)
    (h : V ⟶ (proEtBaseChange f).obj U) (r : (coefficientSheaf ℓ X).obj.obj (op U)) (k : U' ⟶ U)
    (hk : ∀ x, coefficientValue r (k.left x) = 0) (g : W.left ⟶ U'.left)
    (hg : g ≫ U'.hom = W.hom ≫ f) (e : g ≫ k.left = i.left ≫ h.left ≫ proEtBaseChangeFst f U) :
    (extension (proEtBaseChange f) (coefficientSheaf ℓ X).obj).map i.op
      ((toExtension h : (coefficientSheaf ℓ X).obj.obj (op U) ⟶ _) r) = 0 := by
  refine (ConcreteCategory.congr_hom (toExtension_map i h) r).trans ?_
  rw [comp_eq_proEtLift_comp f i h k g hg e, ← map_toExtension]
  exact (congrArg (toExtension (proEtLift f g hg) : (coefficientSheaf ℓ X).obj.obj (op U') ⟶ _)
    (coefficientSection_ext hk)).trans (map_zero _)

/-- A section of the inverse image of the constant sheaf vanishes on an affine open subset that maps
to an affine one if the corresponding function does. -/
theorem extension_map_eq_zero {V : Y.ProEt} {U : X.ProEt} (h : V ⟶ (proEtBaseChange f).obj U)
    (r : (coefficientSheaf ℓ X).obj.obj (op U))
    (hr : ∀ x, coefficientValue r ((h.left ≫ proEtBaseChangeFst f U) x) = 0) {U₀ : U.left.Opens}
    (hU₀ : IsAffineOpen U₀) {O : V.left.Opens} (hO : IsAffineOpen O)
    (hle : O ≤ (h.left ≫ proEtBaseChangeFst f U) ⁻¹ᵁ U₀) :
    (extension (proEtBaseChange f) (coefficientSheaf ℓ X).obj).map (proEtOver V hO.fromSpec).op
      ((toExtension h : (coefficientSheaf ℓ X).obj.obj (op U) ⟶ _) r) = 0 := by
  let φ : Γ(U.left, U₀) →+* Γ(V.left, O) :=
    ((h.left ≫ proEtBaseChangeFst f U).appLE U₀ O hle).hom
  let r' : C(PrimeSpectrum Γ(U.left, U₀), PadicAlgCl ℓ) := r.down.1.comp hU₀.fromSpec.base.hom
  obtain ⟨I, hI, hIφ, hI₀⟩ := exists_weaklyEtale_quotient (φ := φ) r'.continuous (z := 0)
    fun x ↦ (congrArg (fun i : Spec Γ(V.left, O) ⟶ U.left ↦ coefficientValue r (i x))
      (hU₀.SpecMap_appLE_fromSpec _ hO hle)).trans (hr (hO.fromSpec x))
  let b : Spec (.of (Γ(U.left, U₀) ⧸ I)) ⟶ Spec Γ(U.left, U₀) :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(U.left, U₀) (Γ(U.left, U₀) ⧸ I)))
  have : WeaklyEtale b := (weaklyEtale_SpecMap_iff _ _).2 hI
  let g : Spec Γ(V.left, O) ⟶ Spec (.of (Γ(U.left, U₀) ⧸ I)) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I φ hIφ))
  have hg₁ : g ≫ b ≫ hU₀.fromSpec = hO.fromSpec ≫ h.left ≫ proEtBaseChangeFst f U := by
    have : g ≫ b = Spec.map ((h.left ≫ proEtBaseChangeFst f U).appLE U₀ O hle) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun i ↦ Spec.map (CommRingCat.ofHom i)) (Ideal.Quotient.lift_comp_mk I φ hIφ)
    rw [← Category.assoc, this, hU₀.SpecMap_appLE_fromSpec _ hO]
  have hg : g ≫ (b ≫ hU₀.fromSpec) ≫ U.hom = (hO.fromSpec ≫ V.hom) ≫ f := by
    rw [← Category.assoc, hg₁, Category.assoc, comp_proEtBaseChangeFst_hom, Category.assoc]
  exact extension_map_eq_zero_of_comp f ℓ (proEtOver V hO.fromSpec) h r
    (proEtOver U (b ≫ hU₀.fromSpec)) (fun x ↦ hI₀ x) g hg hg₁

/-- Sections of the inverse image of the constant sheaf that give the same function agree
locally. -/
instance : Presheaf.IsLocallyInjective (Scheme.ProEt.topology Y) (coefficientDesc f ℓ) where
  equalizerSieve_mem {V} x y hxy := by
    obtain ⟨U, h, r, hr⟩ := exists_toExtension_ring_eq (V := V.unop) (x - y)
    have h₀ : (coefficientDesc f ℓ).app V ((toExtension h :
        (coefficientSheaf ℓ X).obj.obj (op U) ⟶ _) r) = 0 := by
      rw [hr]
      exact (map_sub _ _ _).trans (sub_eq_zero.2 hxy)
    refine mem_topology_of_forall_exists_etale fun p ↦ ?_
    obtain ⟨U₀, hU₀, hp, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
      (x := (h.left ≫ proEtBaseChangeFst f U) p) trivial
    obtain ⟨O, hO, hp, hle⟩ := exists_isAffineOpen_mem_and_subset
      (U := (h.left ≫ proEtBaseChangeFst f U) ⁻¹ᵁ U₀) (x := p) hp
    refine ⟨_, proEtOver V.unop hO.fromSpec, ?_, ?_, ?_⟩
    · change Etale hO.fromSpec
      infer_instance
    · change p ∈ Set.range hO.fromSpec
      rw [hO.range_fromSpec]
      exact hp
    · refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans ?_)
      rw [← hr]
      refine extension_map_eq_zero f ℓ h r (fun q ↦ ?_) hU₀ hO hle
      exact (coefficientValue_desc f ℓ h r q).symm.trans
        (congrArg (fun z ↦ coefficientValue z q) h₀)

/-- The inverse image of sheaves of `ℚ̄_ℓ`-modules is exact. -/
instance : PreservesFiniteLimits (AdicSheaf.pullback ℓ f) :=
  preservesFiniteLimits_pullback (coefficientMap ℓ f)

end ComparisonTheorems.GeometricCanonicalBasis
