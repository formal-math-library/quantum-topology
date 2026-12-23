import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOne

/-!
# Torsion sheaves as constructible complexes

The multiplication by `ℓ` on the constant `ℓ`-adic sheaf is a constructible complex. It stands for
the constant sheaf with values in `O / ℓ`, which has torsion.

## Main results

* `FurtherNotions.WebsterWilliamson.constructibleComplex_constantSheaf`: the constant `ℓ`-adic sheaf.
* `FurtherNotions.WebsterWilliamson.exists_exact_homology`: the cohomology of the cone of a map.
* `FurtherNotions.WebsterWilliamson.not_isTorsionFree_of_exact`: the sheaf with values in `O / ℓ`.
-/

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The cohomology of the cone of a map between objects in degree zero is the cokernel. -/
theorem exists_exact_homology {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {X Y : A}
    {f : X ⟶ Y} {K : Plus A} {g : (Plus.singleFunctor A 0).obj Y ⟶ K}
    {δ : K ⟶ ((Plus.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((Plus.singleFunctor A 0).map f) g δ ∈ distinguishedTriangles) :
    ∃ (π : Y ⟶ (Plus.homologyFunctor A 0).obj K) (h : f ≫ π = 0),
      Epi π ∧ (ShortComplex.mk f π h).Exact := by
  let H := Plus.homologyFunctor A 0
  have : (((Plus.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧).IsLE (-1) :=
    Plus.TStructure.t.isLE_shift _ 0 1 (-1) (by lia)
  have h := Plus.isZero_homology_of_isLE (((Plus.singleFunctor A 0).obj X)⟦(1 : ℤ)⟧) (-1) 0 (by lia)
  have hg : Epi (H.map g) :=
    (H.map_distinguished_exact _ (rot_of_distTriang _ hT)).epi_f (h.eq_of_tgt _ _)
  let e : Plus.singleFunctor A 0 ⋙ H ≅ 𝟭 A := singleFunctorCompHomologyFunctorIso A 0
  have h₁ : f ≫ e.inv.app Y ≫ H.map g = 0 := by
    rw [← Category.assoc, ← Functor.id_map f, e.inv.naturality, Category.assoc]
    exact (congrArg (_ ≫ ·) ((H.map_comp _ _).symm.trans
      ((congrArg H.map (comp_distTriang_mor_zero₁₂ _ hT)).trans (H.map_zero _ _)))).trans comp_zero
  refine ⟨e.inv.app Y ≫ H.map g, h₁, epi_comp _ _, ShortComplex.exact_of_iso
    (ShortComplex.isoMk (S₁ := (shortComplexOfDistTriangle _ hT).map H)
      (S₂ := .mk f (e.inv.app Y ≫ H.map g) h₁) (e.app X) (e.app Y) (Iso.refl _)
        (e.hom.naturality f).symm ?_) (H.map_distinguished_exact _ hT)⟩
  exact (e.hom_inv_id_app_assoc Y (H.map g)).trans (Category.comp_id _).symm

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

variable (S F E) in
/-- The constant `ℓ`-adic sheaf is a constructible complex. -/
theorem constructibleComplex_constantSheaf [S.IsAlgebraic] [NeZero (ℓ : k)]
    [FiniteDimensional ℚ_[ℓ] E] : Adic.constructibleComplex S F E
      ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E)) :=
  have h : Adic.rankOneSystem S F (1 : (IntegerRing E)ˣ) = Adic.constantSheaf S F E :=
    ObjectProperty.FullSubcategory.ext (congrArg (Weil.constantSystem S F) (map_one (scalarAut _)))
  h ▸ Adic.constructibleComplex_rankOneSystem S F 1

variable {V : Adic.ModuleSystem S F E}

/-- If `ℓ` kills an `ℓ`-adic sheaf without torsion, then its transition maps are zero. -/
theorem map_eq_zero_of_isTorsionFree (h : Adic.IsTorsionFree V) (hV : ℓ • 𝟙 V = 0) (m : ℕ) :
    V.obj.obj.a.map (homOfLE m.le_succ).op = 0 :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
    h m p s congr(($(hV).hom.hom.f.app (op (m + 1))).hom.app p s))))

/-- The constant sheaf with values in `O / ℓ` has torsion. -/
theorem not_isTorsionFree_of_exact [FiniteDimensional ℚ_[ℓ] E] (P : GeometricPoint S F)
    {π : Adic.constantSheaf S F E ⟶ V} {h : (ℓ • 𝟙 _) ≫ π = 0}
    (hπ : (ShortComplex.mk _ π h).Exact) [Epi π] : ¬ Adic.IsTorsionFree V := fun hV ↦ by
  let X := Adic.constantSheaf S F E
  have h₁ : ℓ • 𝟙 V = 0 := by
    rw [← cancel_epi π, Preadditive.comp_nsmul, Category.comp_id, comp_zero, ← h,
      Preadditive.nsmul_comp, Category.id_comp]
  let T := adicStalk F E P.toPoint (op 1)
  let t := X.obj.obj.a.map (homOfLE (Nat.le_succ 1)).op
  have h₂ : t ≫ π.hom.hom.f.app (op 1) = 0 :=
    (π.hom.hom.f.naturality (homOfLE (Nat.le_succ 1)).op).trans
      ((congrArg (_ ≫ ·) (map_eq_zero_of_isTorsionFree hV h₁ 1)).trans comp_zero)
  have h₃ : Epi (P.toPoint.sheafFiber.map t) := by
    let M := adicQuotients ℓ (IntegerRing E)
    let g : M.obj (op 2) ⟶ M.obj (op 1) := M.map (homOfLE (Nat.le_succ 1)).op
    have hg : Epi g := (ModuleCat.epi_iff_surjective _).2 (surjective_quotients ℓ (Nat.le_succ 1)).1
    have h₀ : Epi ((constantStalk P.toPoint).hom.app (M.obj (op 1))) := inferInstance
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ (@epi_comp _ _ _ _ _ g hg _ h₀)
      ((constantStalk P.toPoint).hom.naturality g).symm
  have h₄ : T.map π = 0 := (cancel_epi (P.toPoint.sheafFiber.map t)).1
    ((P.toPoint.sheafFiber.map_comp _ _).symm.trans
      ((congrArg _ h₂).trans ((Functor.map_zero _ _ _).trans comp_zero.symm)))
  have h₅ : T.map (ℓ • 𝟙 X) = 0 := by
    have h' := congrArg P.toPoint.sheafFiber.map (X.property 1)
    rw [pow_one, Functor.map_nsmul, Functor.map_zero] at h'
    exact (Functor.map_nsmul ..).trans h'
  have h₆ : Mono (T.map π) := (hπ.map T).mono_g h₅
  exact not_isZero_adicStalk_constantSheaf P.toPoint (IsZero.of_mono_eq_zero (T.map π) h₄)

end FurtherNotions.WebsterWilliamson
