import Canon.Lemmas.GeometricCanonicalBasis.PullbackCover
import Canon.Lemmas.GeometricCanonicalBasis.PullbackExact
import Canon.Lemmas.GeometricCanonicalBasis.PullbackSections

/-!
# Sections of inverse images of `ℓ`-adic sheaves

Let `f : Y ⟶ X` be a morphism of schemes and `F` a sheaf of `ℚ̄_ℓ`-modules on `X`. Locally every
section of the inverse image of `F` comes from a section of `F`. If `f` is quasi-compact and
surjective, then the sections of `F` are determined by their images in the inverse image.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} (f : Y ⟶ X) (F : AdicSheaf ℓ X)

/-- The map from the sections of a sheaf over `U` to those of its inverse image over a weakly étale
scheme with a morphism to the base change of `U`. -/
noncomputable def AdicSheaf.pullbackMap {V : Y.ProEt} {U : X.ProEt}
    (h : V ⟶ (proEtBaseChange f).obj U) :
    F.val.obj (op U) →+ ((AdicSheaf.pullback ℓ f).obj F).val.obj (op V) :=
  GeometricCanonicalBasis.pullbackMap (coefficientMap ℓ f) F h

/-- Restriction of the inverse image of a section. -/
theorem AdicSheaf.restrict_pullbackMap {V W : Y.ProEt} {U : X.ProEt} (i : W ⟶ V)
    (h : V ⟶ (proEtBaseChange f).obj U) (m : F.val.obj (op U)) :
    restrictHom _ i (F.pullbackMap f h m) = F.pullbackMap f (i ≫ h) m :=
  GeometricCanonicalBasis.restrict_pullbackMap (coefficientMap ℓ f) F i h m

/-- Inverse image of the restriction of a section. -/
theorem AdicSheaf.pullbackMap_restrict {V : Y.ProEt} {U U' : X.ProEt}
    (h : V ⟶ (proEtBaseChange f).obj U') (k : U' ⟶ U) (m : F.val.obj (op U)) :
    F.pullbackMap f h (restrictHom F k m) = F.pullbackMap f (h ≫ (proEtBaseChange f).map k) m :=
  GeometricCanonicalBasis.pullbackMap_restrict (coefficientMap ℓ f) F h k m

/-- The composition of a section of the constant sheaf with a morphism to the base change. -/
noncomputable def coefficientPullback {V : Y.ProEt} {U : X.ProEt}
    (h : V ⟶ (proEtBaseChange f).obj U) (r : (coefficientSheaf ℓ X).obj.obj (op U)) :
    (coefficientSheaf ℓ Y).obj.obj (op V) :=
  (coefficientSheaf ℓ Y).obj.map h.op ((coefficientMap ℓ f).hom.app (op U) r)

/-- The inverse image of sections is semilinear over the inverse image of coefficients. -/
theorem AdicSheaf.pullbackMap_smul {V : Y.ProEt} {U : X.ProEt} (h : V ⟶ (proEtBaseChange f).obj U)
    (r : (coefficientSheaf ℓ X).obj.obj (op U)) (m : F.val.obj (op U)) :
    F.pullbackMap f h (r • m) = coefficientPullback f h r • F.pullbackMap f h m :=
  GeometricCanonicalBasis.pullbackMap_smul (coefficientMap ℓ f) F h r m

variable {f F}

/-- Locally every section of the inverse image of a sheaf comes from a section of the sheaf. -/
theorem AdicSheaf.exists_pullbackMap_eq {V : Y.ProEt}
    (s : ((AdicSheaf.pullback ℓ f).obj F).val.obj (op V)) :
    ∃ T ∈ Scheme.ProEt.topology Y V, ∀ ⦃W : Y.ProEt⦄ (i : W ⟶ V), T i →
      ∃ (U : X.ProEt) (h : W ⟶ (proEtBaseChange f).obj U) (m : F.val.obj (op U)),
        F.pullbackMap f h m = restrictHom _ i s :=
  GeometricCanonicalBasis.exists_pullbackMap_eq (coefficientMap ℓ f) F s

/-- Locally a finite family of sections of the inverse image of a sheaf comes from one family of
sections of the sheaf. -/
theorem AdicSheaf.exists_pullbackMap_eq_family {J : Type*} [Fintype J] {V : Y.ProEt} {U₀ : X.ProEt}
    (h₀ : V ⟶ (proEtBaseChange f).obj U₀)
    (s : J → ((AdicSheaf.pullback ℓ f).obj F).val.obj (op V)) :
    ∃ T ∈ Scheme.ProEt.topology Y V, ∀ ⦃W : Y.ProEt⦄ (i : W ⟶ V), T i →
      ∃ (U : X.ProEt) (k : U ⟶ U₀) (h : W ⟶ (proEtBaseChange f).obj U) (m : J → F.val.obj (op U)),
        h ≫ (proEtBaseChange f).map k = i ≫ h₀ ∧
          ∀ j, F.pullbackMap f h (m j) = restrictHom _ i (s j) := by
  classical
  choose T hT hs using fun j ↦ AdicSheaf.exists_pullbackMap_eq (s j)
  refine ⟨Finset.univ.inf T, Finset.inf_induction (GrothendieckTopology.top_mem _ _)
    (fun _ h₁ _ h₂ ↦ GrothendieckTopology.intersection_covering _ h₁ h₂) fun j _ ↦ hT j,
    fun W i hi ↦ ?_⟩
  choose U h m hm using fun j ↦ hs j i
    ((Finset.inf_le (Finset.mem_univ j) : Finset.univ.inf T ≤ T j) _ hi)
  let A (j : Option J) : StructuredArrow W (proEtBaseChange f) :=
    j.elim (.mk (i ≫ h₀)) fun j ↦ .mk (h j)
  obtain ⟨B, hB⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image A)
  have b (j : Option J) : B ⟶ A j := (hB (Finset.mem_image_of_mem A (Finset.mem_univ j))).some
  let k (j : J) : B.right ⟶ U j := (b (some j)).right
  have hk (j : J) : B.hom ≫ (proEtBaseChange f).map (k j) = h j := StructuredArrow.w (b (some j))
  refine ⟨B.right, (b none).right, B.hom, fun j ↦ restrictHom F (k j) (m j),
    StructuredArrow.w (b none), fun j ↦ (F.pullbackMap_restrict f B.hom (k j) (m j)).trans ?_⟩
  rw [hk, hm]

/-- If the image of a section in the inverse image vanishes, then locally a restriction of the
section vanishes. -/
theorem AdicSheaf.exists_restrict_eq_zero {V : Y.ProEt} {U : X.ProEt}
    {h : V ⟶ (proEtBaseChange f).obj U} {m : F.val.obj (op U)} (hm : F.pullbackMap f h m = 0) :
    ∃ T ∈ Scheme.ProEt.topology Y V, ∀ ⦃W : Y.ProEt⦄ (i : W ⟶ V), T i →
      ∃ (U' : X.ProEt) (k : U' ⟶ U) (h' : W ⟶ (proEtBaseChange f).obj U'),
        h' ≫ (proEtBaseChange f).map k = i ≫ h ∧ restrictHom F k m = 0 :=
  GeometricCanonicalBasis.exists_restrict_eq_zero (coefficientMap ℓ f) F h m hm

/-- Along a quasi-compact surjective morphism the sections of a sheaf are determined by their images
in the inverse image. -/
theorem AdicSheaf.injective_pullbackMap [QuasiCompact f] [Surjective f] (U : X.ProEt) :
    Function.Injective (F.pullbackMap f (𝟙 ((proEtBaseChange f).obj U))) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm ↦ ?_
  obtain ⟨T, hT, h⟩ := AdicSheaf.exists_restrict_eq_zero hm
  let R : Sieve U :=
    { arrows := fun W k ↦ restrictHom F k m = 0
      downward_closed := fun {W W' k} hk g ↦ by
        rw [← restrictHom_restrictHom, show restrictHom F k m = 0 from hk, map_zero] }
  refine eq_of_restrictHom_eq F (mem_topology_of_baseChange (R := R) hT fun W i hi ↦ ?_)
    fun W k hk ↦ (show restrictHom F k m = 0 from hk).trans (map_zero _).symm
  obtain ⟨U', k, h', hk, hm'⟩ := h i hi
  exact ⟨U', k, h', hk.trans (Category.comp_id i), hm'⟩

end ComparisonTheorems.GeometricCanonicalBasis
