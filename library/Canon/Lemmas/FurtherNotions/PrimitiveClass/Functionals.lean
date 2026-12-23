import Canon.Lemmas.FurtherNotions.PrimitiveClass.CohomologyRing
import Canon.Lemmas.FurtherNotions.PrimitiveClass.Slices
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Primitive
import Canon.Lemmas.SatakeTheory.PinningPart2.ClassesInput

/-!
# Classes of the affine Grassmannian as functionals on the dual group

Through an equivalence of the Satake category with the representations of the dual group the
cohomology ring of the affine Grassmannian acts by functionals on that group.  A class of degree `a`
has degree `a` for the sum of the positive coroots, and its slices commute with the principal
nilpotent.

## Main results

* `FurtherNotions.PrimitiveClass.exists_functionals`: the algebra map into the functionals.
* `FurtherNotions.PrimitiveClass.isCentralising_functional`: the functionals of classes.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra SatakeTheory WithConv
  CategoryTheory.FibreFunctor RootPairing LanglandsSatake
open scoped DirectSum

namespace FurtherNotions.PrimitiveClass

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

/-- An algebra map out of a graded algebra on a part. -/
theorem toAlgebra_lof {ι K B : Type*} {A : ι → Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring K]
    [∀ i, AddCommMonoid (A i)] [∀ i, Module K (A i)] [DirectSum.GSemiring A]
    [DirectSum.GAlgebra K A] [Semiring B] [Algebra K B] (f : ∀ i, A i →ₗ[K] B)
    (hone : f _ GradedMonoid.GOne.one = 1)
    (hmul : ∀ {i j} (x : A i) (y : A j), f _ (GradedMonoid.GMul.mul x y) = f _ x * f _ y) (i : ι)
    (x : A i) : DirectSum.toAlgebra K A f hone hmul (DirectSum.lof K ι A i x) = f i x :=
  DirectSum.toModule_lof K i x

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {O : Type u} [CommRing O] [HopfAlgebra k O]

/-- **Cup product is an algebra map into the functionals.** -/
theorem exists_functionals {P : BorelTorus k H X} (hγ : ∀ n, IsFundamentalClass (γ n))
    {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
    (hact : ∀ a x, IsActionOf ρ γ P x.1
      (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x)))
    {S : FDComod k O ⥤ ρ.SatakeCategory P} (β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule) :
    ∃ φ : TotalCohomology ρ γ →ₐ[k] WithConv (O →ₗ[k] k),
      ∀ y V, FDComod.act (φ y).ofConv V = conjEnd _ β (act y) V := by
  let lof (a : ℕ) := DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a
  have huniq {a : ℕ} {x : grassmannianCohomology ρ γ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
      (h : IsActionOf ρ γ P x.1 η) : act (lof a x) = η :=
    ((isActionOf_iff P).1 (hact a x)).unique hγ ((isActionOf_iff P).1 h)
  choose f hf using fun η : ρ.cohomology P γ ⟶ ρ.cohomology P γ =>
    FDComod.exists_act_eq (fun V => conjEnd _ β η V) fun f => conjEnd_natural _ β η f
  let ψ : TotalCohomology ρ γ →ₗ[k] WithConv (O →ₗ[k] k) :=
    { toFun y := toConv (f (act y))
      map_add' x y := by
        refine ofConv_injective (FDComod.act_injective fun V => (hf _ V).symm.trans ?_)
        rw [ofConv_add, FDComod.act_add, map_add]
        refine Eq.trans ?_ (congrArg₂ (· + ·) (hf _ V) (hf _ V))
        exact map_add (overEquiv _ β V).conj _ _
      map_smul' r x := by
        refine ofConv_injective (FDComod.act_injective fun V => (hf _ V).symm.trans ?_)
        rw [map_smul]
        refine (map_smul (overEquiv _ β V).conj r _).trans ?_
        refine (congrArg (r • ·) (hf (act x) V)).trans ?_
        exact (map_smul V.toRightComodule.convAction r (toConv (f (act x)))).symm }
  let F (a : ℕ) : grassmannianCohomology ρ γ a →ₗ[k] WithConv (O →ₗ[k] k) := ψ ∘ₗ lof a
  have hone : F 0 (unit ρ γ) = 1 := by
    refine ofConv_injective (FDComod.act_injective fun V => (hf _ V).symm.trans ?_)
    have h : act (lof 0 (unit ρ γ)) = 𝟙 _ := huniq (isActionOf_unitFamily γ P)
    refine (congrArg (conjEnd _ β · V) h).trans ?_
    exact (LinearEquiv.conj_id _).trans (map_one V.toRightComodule.convAction).symm
  have hmul {a b : ℕ} (x : grassmannianCohomology ρ γ a) (y : grassmannianCohomology ρ γ b) :
      F (a + b) (cup x y) = F a x * F b y := by
    refine ofConv_injective (FDComod.act_injective fun V => (hf _ V).symm.trans ?_)
    have h : act (lof (a + b) (cup x y)) = act (lof b y) ≫ act (lof a x) :=
      huniq (isActionOf_cup (hact a x) (hact b y))
    refine (congrArg (conjEnd _ β · V) h).trans ?_
    rw [FDComod.act_mul]
    exact (LinearEquiv.conj_comp _ _ _).trans (congrArg₂ (· ∘ₗ ·) (hf _ V) (hf _ V))
  refine ⟨DirectSum.toAlgebra k _ F hone fun {a b} x y => hmul x y, fun y V => ?_⟩
  have hφ : (DirectSum.toAlgebra k _ F hone fun {a b} x y => hmul x y).toLinearMap = ψ :=
    DirectSum.linearMap_ext k fun a => LinearMap.ext fun x => toAlgebra_lof F hone
      (fun x y => hmul x y) a x
  exact (congrArg (fun g : WithConv (O →ₗ[k] k) => FDComod.act g.ofConv V)
    (LinearMap.congr_fun hφ y)).trans (hf _ V).symm

variable [ConnectedSpace (PrimeSpectrum H)] {P : Pinning k H X}
  {Pd : Pinning k O (Module.Dual ℤ X)} [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  {S : FDComod k O ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
  {wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)}

set_option maxHeartbeats 1000000 in
-- the instances on the category of germs are found by unfolding
/-- **The functional of a class** has its degree, and its slices commute with the principal
nilpotent. -/
theorem isCentralising_functional (hG : IsReductive k H) (hγ : ∀ n, IsFundamentalClass (γ n))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
      S β)
    (hpair : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      ∀ A B : ρ.SatakeCategory P.toBorelTorus,
        let F := ρ.cohomology P.toBorelTorus γ
        let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
        t ≫ (c.app A ▷ F.obj B) = (c.app A ▷ F.obj B) ≫ t)
    {ι : Type u} [Fintype ι] {R : RootDatum ι (Module.Dual ℤ X) X} {b : R.Base}
    (hdeg : evalDegree k P.twoRho = twoRhoCheckMap k b) {a : ℕ} {x : LevelClasses ρ a}
    {η : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
    (hη : IsActionOf ρ γ P.toBorelTorus x η) {f : WithConv (O →ₗ[k] k)}
    (hf : ∀ V, FDComod.act f.ofConv V = conjEnd _ β η V) : IsCentralising Pd b a f := by
  have := hG.1
  have := hS.isMonoidal
  have hη' := (isActionOf_iff P.toBorelTorus).1 hη
  constructor
  · refine ofConv_injective (FDComod.act_injective fun V => ?_)
    have hshift (l : X →+ ℤ) (v) (hv : v ∈ wt.part (S.obj V) l) : (η.app (S.obj V)).hom v ∈
        ⨆ (l' : X →+ ℤ) (_ : l' P.twoRho = l P.twoRho + a), wt.part (S.obj V) l' :=
      app_mem_biSup_twoRho wt (fun B e => by
        simp only [hwt]
        exact biSup_closureWeightPart_eq ρ P.toBorelTorus γ hG hγ B e) η a
        (fun B e w hw => hη'.app_mem_part hγ B e hw) _ l hv
    have h := lie_torusLie_of_shift Pd.torus (twoRhoCheckMap k b) (a : k) V (conjEnd _ β η V)
      fun χ v hv => ?_
    · rw [← hf V] at h
      refine (?_ : V.toRightComodule.convAction (_ - _) =
        V.toRightComodule.convAction (((a : ℤ) : k) • _))
      rw [map_sub, map_mul, map_mul, map_smul, Int.cast_natCast]
      exact h
    · rw [← hS.map_weight V χ] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      have h := Submodule.mem_map_of_mem (f := (β.hom.app V).hom) (hshift _ w hw)
      refine (conjEnd_overEquiv _ β η V w).symm ▸ SetLike.le_def.1 ?_ h
      rw [Submodule.map_iSup]
      refine iSup_le fun l' => ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hl' => ?_
      have hχ : twoRhoCheckMap k b l'.toIntLinearMap = twoRhoCheckMap k b χ + (a : k) := by
        rw [← hdeg]
        have h' : ((l' P.twoRho : ℤ) : k) = ((χ P.twoRho + (a : ℤ) : ℤ) : k) := congrArg _ hl'
        simpa using h'
      refine le_trans ?_ (le_iSup₂ l'.toIntLinearMap hχ)
      rw [← hS.map_weight V l'.toIntLinearMap]
      rfl
  · refine (forall_commute_slice_iff _ _).2 fun V W => ?_
    rw [hf]
    exact conjEnd_commute_rTensor _ β η c Pd.principalNilpotent
      (fun V v => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hS.map_endomorphism V)) v)
      (hpair a _ η hη') V W

end FurtherNotions.PrimitiveClass

end
