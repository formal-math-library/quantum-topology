import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Systems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleNeighbourhoods
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex

/-!
# Inverse images of constructible sheaves

The inverse image of a constructible `ℓ`-adic sheaf under a smooth map of quotient stacks is
constructible.

## Main definitions

* `FurtherNotions.WebsterWilliamson.complexInverseImage F hφ E`: the inverse image of constructible
  complexes.

## Main results

* `FurtherNotions.WebsterWilliamson.isConstructible_inverseImage`: the sheaves.
-/

open CategoryTheory Functor Limits Opposite WebsterWilliamson QuotientStack LisseEtale Weil

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {φ : Map S T} (hφ : φ.IsSmooth)

section

variable [Algebra.IsSeparable k F] {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} R)} {p q r : LisseEtale S F}

/-- Every factor of a morphism from the source comes from a factor in the source. -/
theorem exists_lisseMap_map_eq {u : p ⟶ r} {b : q ⟶ r}
    {g : (lisseMap F hφ).obj p ⟶ (lisseMap F hφ).obj q}
    (h : (lisseMap F hφ).map u = g ≫ (lisseMap F hφ).map b) :
    ∃ g' : p ⟶ q, (lisseMap F hφ).map g' = g ∧ u = g' ≫ b := by
  let a : q.ring →ₐ[k] p.ring := g.algHom
  have h₁ : u.algHom = a.comp b.algHom := congr(($h).algHom)
  let g' : p ⟶ q := .mk a g.comp_structureMap ((mapGroup a b.translation)⁻¹ * u.translation) (by
    rw [mul_smul, u.translation_smul, h₁, mapPoint_comp, ← b.translation_smul, mapPoint_smul,
      inv_smul_smul])
  have h₂ : u = g' ≫ b := Hom.ext h₁ (mul_inv_cancel_left _ _).symm
  refine ⟨g', hom_ext_of_comp ((lisseMap F hφ).map b) rfl ?_, h₂⟩
  rw [← h, h₂, Functor.map_comp]

/-- A section of a sheaf vanishes near a point if and only if it does so as a section of the inverse
image. -/
theorem vanishesAt_inverseImage_iff {s : K.obj.obj (op ((lisseMap F hφ).obj p))}
    {P : PrimeSpectrum p.ring} : VanishesAt ((sheafInverseImage F hφ R).obj K) (p := p) s P ↔
      VanishesAt K (p := (lisseMap F hφ).obj p) s P := by
  refine ⟨fun ⟨q, f, hf, h⟩ ↦ ⟨(lisseMap F hφ).obj q, (lisseMap F hφ).map f, hf, h⟩,
    fun ⟨q, f, hf, hP, h⟩ ↦ ?_⟩
  obtain ⟨p', a, e, -, ha, he, hab⟩ := exists_isEtale_lisseMap hφ f hf
  refine ⟨p', a, ha, hab hP, ?_⟩
  change K.obj.map ((lisseMap F hφ).map a).op s = 0
  rw [he, op_comp, K.obj.map_comp, ModuleCat.comp_apply, h, map_zero]

/-- The inverse image of a sheaf that is locally constant on a subset is locally constant there. -/
theorem isLocallyConstantOn_inverseImage {Z : Set (PrimeSpectrum p.ring)}
    (h : IsLocallyConstantOn K (p := (lisseMap F hφ).obj p) Z) :
    IsLocallyConstantOn ((sheafInverseImage F hφ R).obj K) Z := fun P hP ↦ by
  obtain ⟨q, f, hf, hf', V, hV, h⟩ := h P hP
  obtain ⟨p', a, e, _, ha, he, hab⟩ := exists_isEtale_lisseMap hφ f hf
  let m : K.obj.obj (op q) →ₗ[R] K.obj.obj (op ((lisseMap F hφ).obj p')) := (K.obj.map e.op).hom
  have key {r : LisseEtale S F} (g : r ⟶ p') (t : K.obj.obj (op ((lisseMap F hφ).obj r)))
      (T : PrimeSpectrum r.ring) (v) : VanishesAt ((sheafInverseImage F hφ R).obj K) (p := r)
        (t - K.obj.map ((lisseMap F hφ).map g).op (m v)) T ↔ VanishesAt K
          (p := (lisseMap F hφ).obj r) (t - K.obj.map ((lisseMap F hφ).map g ≫ e).op v) T := by
    rw [vanishesAt_inverseImage_iff, op_comp, K.obj.map_comp]
    rfl
  refine ⟨p', a, ha, hab hf', V.map m, inferInstanceAs (Finite (m '' V)),
    fun r g hg t T hT ↦ ?_⟩
  obtain ⟨v, hv, hv'⟩ := h ((lisseMap F hφ).obj r) ((lisseMap F hφ).map g ≫ e)
    ((hg.lisseMap hφ).comp (GeometricPoint.isEtale_of_isIso e)) t T (by
      rw [Category.assoc, ← he, ← Functor.map_comp]
      exact hT)
  refine ⟨⟨m v, v, v.2, rfl⟩, (key g t T v).2 hv, ?_⟩
  rintro ⟨_, w, hw, rfl⟩ hw'
  exact Subtype.ext (congrArg (m ·.1) (hv' ⟨w, hw⟩ ((key g t T w).1 hw')))

/-- The inverse image of sheaves keeps the inverse images under maps of schemes. -/
theorem isInverseImage_inverseImage {f : p ⟶ q} (h : IsInverseImage K ((lisseMap F hφ).map f)) :
    IsInverseImage ((sheafInverseImage F hφ R).obj K) f := fun p q c d f hc hd w T ↦ by
  replace h := h ((lisseMap F hφ).map c) ((lisseMap F hφ).map d) ((lisseMap F hφ).map f)
    (hc.lisseMap hφ) (hd.lisseMap hφ) (by rw [← Functor.map_comp, w, Functor.map_comp])
  refine ⟨fun t ↦ ?_, fun s hs ↦ (vanishesAt_inverseImage_iff hφ).2
    ((h T).2 s ((vanishesAt_inverseImage_iff hφ).1 hs))⟩
  obtain ⟨_, _, a, b, g, s, ha, hb, hT, h₁, h₂⟩ := (h T).1 t
  obtain ⟨p', a', e, _, ha', he, hT'⟩ := exists_isEtale_lisseMap hφ a ha
  obtain ⟨q', b', i, _, hb', hi, -⟩ := exists_isEtale_lisseMap hφ b hb
  obtain ⟨g', hg, hg'⟩ := exists_lisseMap_map_eq hφ (u := a' ≫ f) (b := b') (g := e ≫ g ≫ inv i) (by
    rw [Functor.map_comp, he, hi, Category.assoc, h₁]
    simp)
  refine ⟨p', q', a', b', g', K.obj.map i.op s, ha', hb', hT' hT, hg', ?_⟩
  change K.obj.map ((lisseMap F hφ).map a').op t = K.obj.map ((lisseMap F hφ).map g').op _
  have h₃ : K.obj.map i.op ≫ K.obj.map (e ≫ g ≫ inv i).op = K.obj.map g.op ≫ K.obj.map e.op := by
    simp [← K.obj.map_comp, ← op_comp]
  rw [he, hg, op_comp, K.obj.map_comp]
  exact (congrArg (K.obj.map e.op) h₂).trans congr($h₃ s).symm

instance : PreservesFiniteColimits (sheafInverseImage F hφ R) := by
  have (q : (LisseEtale T F)ᵒᵖ) : HasLimitsOfShape (StructuredArrow q (lisseMap F hφ).op)
    (ModuleCat.{0} R) := hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  have := ((lisseMap F hφ).sheafAdjunctionCocontinuous (ModuleCat.{0} R) (lisseEtaleTopology S F)
    (lisseEtaleTopology T F)).leftAdjoint_preservesColimits
  infer_instance

/-- The inverse image of a constructible `ℓ`-adic sheaf is constructible. -/
theorem isConstructible_inverseImage {ℓ : ℕ}
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} R)} (h : IsConstructible ℓ K) :
    IsConstructible ℓ (K ⋙ sheafInverseImage F hφ R) := fun m ↦ by
  let G := sheafInverseImage F hφ R
  obtain ⟨h₁, h₂, h₃, ⟨h₄⟩⟩ := h m
  refine ⟨fun p Z hZ hZ' ↦ ?_, fun f ↦ isInverseImage_inverseImage hφ (h₂ _), ?_⟩
  · obtain ⟨U, hU, hU', h⟩ := h₁ ((lisseMap F hφ).obj p) Z hZ hZ'
    exact ⟨U, hU, hU', isLocallyConstantOn_inverseImage hφ h⟩
  · have h₀ : G.map (ℓ ^ m • 𝟙 (K.obj (op (m + 1)))) = ℓ ^ m • 𝟙 ((K ⋙ G).obj (op (m + 1))) := by
      rw [G.map_nsmul, G.map_id]
      rfl
    have h₅ := (G.map_comp _ (K.map (homOfLE m.le_succ).op)).symm.trans
      ((congrArg G.map h₃).trans (G.map_zero _ _))
    rw [← h₀]
    exact ⟨h₅, ⟨CokernelCofork.mapIsColimit _ h₄ G⟩⟩

end

variable [Fintype k] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The inverse image of an `ℓ`-adic sheaf without torsion has no torsion. -/
theorem isTorsionFree_inverseImage {V : Adic.ModuleSystem T F E} (h : Adic.IsTorsionFree V) :
    Adic.IsTorsionFree ((adicInverseImage F hφ E).obj V) :=
  fun m p ↦ h m (op ((lisseMap F hφ).obj p.unop))

variable [S.IsAlgebraic] [T.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- The inverse image of a constructible complex is constructible. -/
theorem constructibleComplex_inverseImage
    (K : (Adic.constructibleComplex T F E).FullSubcategory) :
    Adic.constructibleComplex S F E ((adicInverseImage F hφ E).mapDerivedPlus.obj K.obj) := by
  let G := adicInverseImage F hφ E
  have : (Adic.constructibleComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  have : ((Adic.constructibleComplex S F E).inverseImage G.mapDerivedPlus).IsStableUnderRetracts :=
    ⟨fun r h ↦ (ObjectProperty.triangEnvelope _).prop_of_retract (r.map _) h⟩
  suffices h : Adic.constructibleComplex T F E ≤
      (Adic.constructibleComplex S F E).inverseImage G.mapDerivedPlus from h _ K.property
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
  rintro _ ⟨V, hV, ⟨e⟩⟩
  exact (Adic.constructibleComplex S F E).prop_of_iso
    ((_root_.StatementNotions.WebsterWilliamson.singlePlusIso G).symm.app V ≪≫
      G.mapDerivedPlus.mapIso e)
    (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _
      ⟨isConstructible_inverseImage hφ hV.1, isTorsionFree_inverseImage hφ hV.2⟩))

variable (F E) in
/-- The inverse image of constructible complexes of `ℓ`-adic sheaves under a smooth map. -/
def latticeInverseImage : (Adic.constructibleComplex T F E).FullSubcategory ⥤
    (Adic.constructibleComplex S F E).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (adicInverseImage F hφ E).mapDerivedPlus)
    (constructibleComplex_inverseImage hφ)

instance : (latticeInverseImage F hφ E).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).CommShift ℤ)

instance : (latticeInverseImage F hφ E).IsTriangulated :=
  inferInstanceAs (ObjectProperty.lift _ _ _).IsTriangulated

instance : (adicInverseImage F hφ E).Linear (IntegerRing E) where
  map_smul _ _ := rfl

instance : (latticeInverseImage F hφ E).Linear (IntegerRing E) where
  map_smul f c :=
    ObjectProperty.hom_ext _ ((adicInverseImage F hφ E).mapDerivedPlus.map_smul c f.hom)

variable (F E) in
/-- The inverse image under a smooth map of quotient stacks of complexes with coefficients in the
algebraic closure of the `ℓ`-adic numbers. -/
def complexInverseImage : Adic.RationalComplex T F E ⥤ Adic.RationalComplex S F E :=
  ScalarExtension.mapKaroubi _ _ (latticeInverseImage F hφ E)

instance : (complexInverseImage F hφ E).Additive :=
  inferInstanceAs (ScalarExtension.mapKaroubi _ _ _).Additive

instance : (complexInverseImage F hφ E).Linear (AlgebraicClosure ℚ_[ℓ]) :=
  inferInstanceAs ((ScalarExtension.mapKaroubi _ _ _).Linear _)

instance : (complexInverseImage F hφ E).CommShift ℤ :=
  inferInstanceAs ((ScalarExtension.mapKaroubi _ _ _).CommShift ℤ)

instance : (complexInverseImage F hφ E).IsTriangulated :=
  inferInstanceAs (ScalarExtension.mapKaroubi _ _ _).IsTriangulated

variable (F E) in
/-- On a complex with a lattice, the inverse image is that of the lattice. -/
def ofLatticeInverseImageIso : Adic.ofLattice T F E ⋙ complexInverseImage F hφ E ≅
    latticeInverseImage F hφ E ⋙ Adic.ofLattice S F E :=
  ScalarExtension.ofKaroubiIso _ _

/-- The properties of the lattices of the inverse image. -/
theorem hasLattice_inverseImage
    {P : ObjectProperty (DerivedCategory.Plus (Adic.ModuleSystem T F E))}
    {P' : ObjectProperty (DerivedCategory.Plus (Adic.ModuleSystem S F E))}
    (h : ∀ L, P L → P' ((adicInverseImage F hφ E).mapDerivedPlus.obj L))
    {K : Adic.RationalComplex T F E} (hK : Adic.HasLattice P K) :
    Adic.HasLattice P' ((complexInverseImage F hφ E).obj K) := by
  obtain ⟨_, ⟨X, hX, ⟨e⟩⟩, ⟨r⟩⟩ := hK
  exact ⟨_, ⟨(latticeInverseImage F hφ E).obj X, h _ hX, ⟨Iso.refl _⟩⟩,
    ⟨((r.trans (.ofIso e.symm)).map (complexInverseImage F hφ E)).trans
      (.ofIso ((ofLatticeInverseImageIso F hφ E).app X))⟩⟩

end FurtherNotions.WebsterWilliamson
