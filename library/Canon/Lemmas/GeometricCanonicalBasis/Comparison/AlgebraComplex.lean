import Canon.Lemmas.GeometricCanonicalBasis.AbelianCohomology
import Canon.Lemmas.GeometricCanonicalBasis.CocycleClass
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ConstantComplex
import Canon.Lemmas.GeometricCanonicalBasis.HomologyMaps
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus
import Canon.Lemmas.GeometricCanonicalBasis.Truncation
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Complexes of functors on algebras and cohomology

Let `G` be a complex of flasque functors on `k`-algebras that begins in degree `a`. It gives a
complex of sheaves on the pro-étale site of a scheme over `k`. If `G` is exact in degrees greater
than `a` at the algebras for which étale covers split, then this is a resolution of the sheaf `F` of
the cocycles in degree `a`, and the cohomology of `F` on an affine object `U` is the cohomology of
the complex `G(Γ(U))`.

## Main definitions

* `algebraComplex`: the complex of sheaves.

## Main results

* `exists_isClassMapAt`: the cohomology of the sheaf of cocycles.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry StatementNotions StatementNotions.EtaleCohomology
  DerivedCategory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Single

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] {K : CochainComplex.Plus C}

/-- The cohomology of a complex as an object of the derived category. -/
def homologyQIso (n : ℤ) : (Plus.homologyFunctor C n).obj (Plus.Q.obj K) ≅ K.obj.homology n :=
  (homologyFunctorFactors C n).app K.obj

/-- A resolution of an object that begins in degree `a` is the shifted object in the derived
category. -/
theorem nonempty_singleFunctor_iso {a : ℤ} (h₁ : ∀ n < a, IsZero (K.obj.X n))
    (h₂ : ∀ n, a < n → K.obj.ExactAt n) {F : C} {φ : F ⟶ K.obj.X a} (_ : Mono φ)
    {hφ : φ ≫ K.obj.d a (a + 1) = 0} (h : (ShortComplex.mk φ _ hφ).Exact) :
    Nonempty ((Plus.singleFunctor C a).obj F ≅ Plus.Q.obj K) := by
  have : (Plus.Q.obj K).IsLE a := (plus_isLE_iff _ _).2 fun i hi ↦
    ((K.obj.exactAt_iff_isZero_homology i).1 (h₂ i hi)).of_iso (homologyQIso i)
  have : (Plus.Q.obj K).IsGE a := (plus_isGE_iff _ _).2 fun i hi ↦
    ((K.obj.exactAt_iff_isZero_homology i).1
      (ShortComplex.exact_of_isZero_X₂ _ (h₁ i hi))).of_iso (homologyQIso i)
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_plusSingleFunctor_obj (Plus.Q.obj K) a
  let e₁ : F ≅ K.obj.cycles a :=
    h.fIsKernel.conePointUniqueUpToIso (K.obj.cyclesIsKernel a (a + 1) (by simp))
  let e₂ : K.obj.cycles a ≅ K.obj.homology a :=
    K.obj.isoHomologyπ (a - 1) a (by simp) ((h₁ _ (by simp)).eq_of_src _ _)
  exact ⟨(Plus.singleFunctor C a).mapIso (e₁ ≪≫ e₂ ≪≫ (homologyQIso a).symm ≪≫
    (Plus.homologyFunctor C a).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso C a).app A) ≪≫
      e.symm⟩

end Single

attribute [local instance] HasDerivedCategory.standard commShiftRightDerivedFunctorPlus

variable {X : Scheme.{u}}

/-- The cohomology of a complex that consists of one sheaf in degree `a`. -/
def abelianCohomologySingleIso (F : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1})
    (a n m : ℤ) (h : -a + n = m) : (abelianCohomology X n).obj ((Plus.singleFunctor _ a).obj F) ≅
      (abelianCohomology X m).obj ((Plus.singleFunctor _ 0).obj F) :=
  (abelianCohomology X n).mapIso
      (((Plus.singleFunctors _).shiftIso (-a) a 0 (by simp)).app F).symm ≪≫
    (Plus.homologyFunctor _ n).mapIso ((sheafToPresheaf (Scheme.ProEt.topology X)
      AddCommGrpCat.{u + 1}).rightDerivedFunctorPlus.commShiftIso (-a) |>.app _) ≪≫
    homologyShiftIso _ (-a) n m h

variable {k : Type u} [CommRing k] (Φ : X.ProEtᵒᵖ ⥤ CommAlgCat.{u} k)
  (G : FunctorComplex.{u} (CommAlgCat.{u} k))

/-- The complex of sheaves that a complex of functors on algebras gives. -/
def algebraComplex : CochainComplex (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) ℤ :=
  .of (fun n ↦ (algebraSheaf Φ).obj (G.X n ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}))
    (fun n ↦ (algebraSheaf Φ).map (Functor.whiskerRight (G.differential n) _)) fun n ↦ by
      rw [← Functor.map_comp, ← Functor.whiskerRight_comp, G.differential_comp,
        Functor.whiskerRight_zero, Functor.map_zero]

/-- The differential of the complex of sheaves. -/
lemma algebraComplex_d (n : ℤ) : (algebraComplex Φ G).d n (n + 1) =
    (algebraSheaf Φ).map (Functor.whiskerRight (G.differential n) _) :=
  CochainComplex.of_d (fun n ↦ (algebraSheaf Φ).obj (G.X n ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}))
    (fun n ↦ (algebraSheaf Φ).map (Functor.whiskerRight (G.differential n) _)) n

variable {Φ G}

/-- The maps to the sheaves commute with the differentials. -/
lemma toAlgebraSheaf_comp_d (n : ℤ) : toAlgebraSheaf Φ (G.X n ⋙ AddCommGrpCat.uliftFunctor) ≫
    ((algebraComplex Φ G).d n (n + 1)).hom = Functor.whiskerLeft Φ
      (Functor.whiskerRight (G.differential n) _) ≫
        toAlgebraSheaf Φ (G.X (n + 1) ⋙ AddCommGrpCat.uliftFunctor) := by
  rw [algebraComplex_d]
  ext U x
  exact (toAlgebraSheaf_naturality Φ _ U x).symm

/-- The cohomology of the sheaf of the cocycles in degree `a` of a complex of flasque functors that
is exact in larger degrees at the algebras for which étale covers split. -/
theorem exists_isClassMapAt (e : Φ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u} ≅
      (Scheme.ProEt.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ) (hG : ∀ n, IsFlasque (G.X n))
    {a : ℤ} (h₁ : ∀ n < a, IsZero (G.X n)) (h₂ : ∀ n, a ≤ n → ∀ U : X.ProEt, IsAffine U.left →
      HasEtaleSections Γ(U.left, ⊤) → G.IsExactAt n (Φ.obj (op U)))
    {n m : ℤ} (h : -a + (n + 1) = m) :
    ∃ γ : Φ ⋙ cocycles G (n + 1) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶
      (abelianCohomology X m).obj ((Plus.singleFunctor _ 0).obj
        ((algebraSheaf Φ).obj (cocycles G a ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}))),
      ∀ U : X.ProEt, IsAffine U.left → IsClassMapAt γ (op U) := by
  have hG' (n) : HasWeaklyEtaleDescent (G.X n ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
    (hasWeaklyEtaleDescent_of_isFlasque (hG n)).ulift
  have h₁' (n) (hn : n < a) : IsZero ((algebraComplex Φ G).X n) :=
    (algebraSheaf Φ).map_isZero (Functor.isZero _ fun E ↦
      (AddCommGrpCat.uliftFunctor.{u + 1, u}).map_isZero ((h₁ n hn).obj E))
  let K : CochainComplex.Plus (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :=
    ⟨algebraComplex Φ G, a, (CochainComplex.isStrictlyGE_iff _ _).2 h₁'⟩
  obtain ⟨i⟩ : Nonempty ((Plus.singleFunctor _ a).obj ((algebraSheaf Φ).obj (cocycles G a ⋙
      AddCommGrpCat.uliftFunctor.{u + 1, u})) ≅ Plus.Q.obj K) := by
    have hι : Functor.whiskerRight (cocyclesι G a) AddCommGrpCat.uliftFunctor.{u + 1, u} ≫
        Functor.whiskerRight (G.differential a) _ = 0 := by
      rw [← Functor.whiskerRight_comp, cocyclesι_differential, Functor.whiskerRight_zero]
    have : Mono (Functor.whiskerRight (cocyclesι G a) AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
      have (A : CommAlgCat.{u} k) : Mono ((Functor.whiskerRight (cocyclesι G a)
          AddCommGrpCat.uliftFunctor.{u + 1, u}).app A) :=
        (AddCommGrpCat.mono_iff_injective _).2 fun _ _ h ↦
          ULift.down_injective (Subtype.ext (congr_arg ULift.down h))
      NatTrans.mono_of_mono_app _
    have := (algebraSheaf Φ).map_mono (Functor.whiskerRight (cocyclesι G a)
      AddCommGrpCat.uliftFunctor.{u + 1, u})
    have h := exact_algebraSheaf e hι (hG' _) (hG' _) fun U _ _ ↦
      exact_uliftFunctor_map fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
    simp only [← algebraComplex_d] at h
    refine nonempty_singleFunctor_iso (K := K) h₁' (fun n hn ↦ ?_) this h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp⟩
    have hn' : a ≤ n := by omega
    have hd : Functor.whiskerRight (G.differential n) AddCommGrpCat.uliftFunctor.{u + 1, u} ≫
        Functor.whiskerRight (G.differential (n + 1)) _ = 0 := by
      rw [← Functor.whiskerRight_comp, G.differential_comp, Functor.whiskerRight_zero]
    have h := exact_algebraSheaf e hd (hG' _) (hG' _) fun U hU hU' ↦
      exact_uliftFunctor_map fun x ↦ ⟨h₂ n hn' U hU hU' x, fun ⟨y, hy⟩ ↦ hy ▸ G.d_d n y⟩
    simp only [← algebraComplex_d] at h
    exact (K.obj.exactAt_iff' n (n + 1) (n + 1 + 1) (by simp) (by simp)).2 h
  let L := ((sheafToPresheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}).mapHomologicalComplex
    (.up ℤ)).obj K.obj
  let δ := (toAbelianCohomology X (n + 1)).app K ≫ (abelianCohomology X (n + 1)).map i.inv ≫
    (abelianCohomologySingleIso _ a (n + 1) m h).hom
  refine ⟨cocycleClass (L := L) (τ := fun n ↦ toAlgebraSheaf Φ _) toAlgebraSheaf_comp_d (n + 1) ≫ δ,
    fun U hU ↦ IsClassMapAt.comp (isClassMapAt_cocycleClass _ n fun n ↦
      bijective_toAlgebraSheaf_app (hG' n) e hU) ((ConcreteCategory.isIso_iff_bijective _).1 ?_)⟩
  refine IsIso.comp_isIso' (isIso_toAbelianCohomology_app (n + 1) (K := K)
    (fun n ↦ isCechAcyclic_algebraSheaf (hG' n) e) hU) ?_
  exact inferInstanceAs (IsIso (((evaluation _ _).obj (op U)).map ((abelianCohomology X (n + 1)).map
    i.inv ≫ (abelianCohomologySingleIso _ a (n + 1) m h).hom)))

end ComparisonTheorems.GeometricCanonicalBasis
