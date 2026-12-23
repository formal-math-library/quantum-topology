import Canon.Lemmas.FurtherNotions.PrimitiveClass.Centralising
import Canon.Lemmas.FurtherNotions.PrimitiveClass.Functionals
import Canon.Lemmas.SatakeTheory.PinningPart2.ClassesOfInputs

/-!
# The classes of the affine Grassmannian are a finite dual of the dual group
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

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {O : Type u} [CommRing O] [HopfAlgebra k O]
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum O)] {P : Pinning k H X}
  {Pd : Pinning k O (Module.Dual ℤ X)} [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  {S : FDComod k O ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
  {wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)}

set_option maxHeartbeats 1000000 in
-- the instances on the category of germs are found by unfolding
/-- **The classes on the affine Grassmannian are functionals on the dual group.** -/
theorem injective_functionals (hG : IsReductive k H) (hGd : IsReductive k O)
    (hdual : P.IsDual Pd) (hγ : ∀ n, IsFundamentalClass (γ n))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
      S β)
    (hpair : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      ∀ A B : ρ.SatakeCategory P.toBorelTorus,
        let F := ρ.cohomology P.toBorelTorus γ
        let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
        t ≫ (c.app A ▷ F.obj B) = (c.app A ▷ F.obj B) ≫ t)
    (hIC : ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k O,
      Simple V → Pd.IsHighestWeight V l →
        ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V))
    (hstep : ∀ θ μ : X →+ ℤ, θ ≠ 0 → P.IsDominant θ → P.DominanceLE 0 θ →
      (∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant μ → ReachesSchubert ρ P.toBorelTorus μ →
        ReachesSchubert ρ P.toBorelTorus (θ + μ))
    {act : TotalCohomology ρ γ →ₗ[k]
      (ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ)}
    (hact : ∀ a x, IsActionOf ρ γ P.toBorelTorus x.1
      (act (DirectSum.lof k ℕ (fun a => SatakeTheory.grassmannianCohomology ρ γ a) a x)))
    {φ : TotalCohomology ρ γ →ₐ[k] WithConv (O →ₗ[k] k)}
    (hφ : ∀ y V, FDComod.act (φ y).ofConv V = conjEnd _ β (act y) V) :
    Function.Injective φ := by
  have := hGd.1
  have : Algebra.FiniteType k O := inferInstance
  obtain ⟨hker, -⟩ := classes_of_step hG hGd hdual hγ hwt hS hpair hIC hstep
  obtain ⟨ι, _, R, b, hRd, hdeg, -⟩ := exists_isReachingFamily hG hGd hdual hIC hstep
  let lof (a : ℕ) := DirectSum.lof k ℕ (fun a => SatakeTheory.grassmannianCohomology ρ γ a) a
  refine injective_of_degree (P := Pd) (b := b) (fun a x => isCentralising_functional hG hγ hwt hS
    hpair hdeg (hact a x) fun V => hφ (lof a x) V) fun a x h => ?_
  -- the action of a class through its functional
  have hval {η : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
      {ξ : PointDerivation k O} (h : ∀ V, conjEnd _ β η V = PointDerivation.differential V ξ)
      (V : FDComod k O) : η.app (S.obj V) ≫ β.hom.app V =
        β.hom.app V ≫ ModuleCat.ofHom (PointDerivation.differential V ξ) :=
    ModuleCat.hom_ext (LinearMap.ext fun v =>
      (conjEnd_overEquiv _ β η V v).symm.trans (LinearMap.congr_fun (h V) (overEquiv _ β V v)))
  have h0 : act (lof a x) = 0 := NatTrans.ext (funext fun A =>
    eq_zero_of_differential_zero (W := wt.part) hS _ 0 (hval fun V => by
      rw [← hφ, h, map_zero]
      exact map_zero V.toRightComodule.convAction) rfl A)
  have h1 := hker a _ ((mem_grassmannianCohomology_iff hG P.toBorelTorus hγ).1 x.2)
    ((isActionOf_iff P.toBorelTorus).1 (h0 ▸ hact a x))
  exact Subtype.ext ((pairedLevels ρ a).map_eq_zero_iff.1 h1)

set_option maxHeartbeats 1000000 in
-- the instances on the category of germs are found by unfolding
/-- **The classes on the affine Grassmannian are a finite dual of the functions on the dual
group.** -/
theorem isFiniteDual_functionals (hG : IsReductive k H) (hGd : IsReductive k O)
    (hdual : P.IsDual Pd) (hγ : ∀ n, IsFundamentalClass (γ n))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
      S β)
    (hpair : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      ∀ A B : ρ.SatakeCategory P.toBorelTorus,
        let F := ρ.cohomology P.toBorelTorus γ
        let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
        t ≫ (c.app A ▷ F.obj B) = (c.app A ▷ F.obj B) ≫ t)
    (hIC : ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k O,
      Simple V → Pd.IsHighestWeight V l →
        ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V))
    (hstep : ∀ θ μ : X →+ ℤ, θ ≠ 0 → P.IsDominant θ → P.DominanceLE 0 θ →
      (∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant μ → ReachesSchubert ρ P.toBorelTorus μ →
        ReachesSchubert ρ P.toBorelTorus (θ + μ))
    [∀ a, Module.Finite k (SatakeTheory.grassmannianCohomology ρ γ a)]
    {act : TotalCohomology ρ γ →ₗ[k]
      (ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ)}
    (hact : ∀ a x, IsActionOf ρ γ P.toBorelTorus x.1
      (act (DirectSum.lof k ℕ (fun a => SatakeTheory.grassmannianCohomology ρ γ a) a x)))
    {φ : TotalCohomology ρ γ →ₐ[k] WithConv (O →ₗ[k] k)}
    (hφ : ∀ y V, FDComod.act (φ y).ofConv V = conjEnd _ β (act y) V) :
    IsFiniteDual (A := TotalCohomology ρ γ) φ := by
  have := hGd.1
  have : Algebra.FiniteType k O := inferInstance
  obtain ⟨-, hsurj⟩ := classes_of_step hG hGd hdual hγ hwt hS hpair hIC hstep
  obtain ⟨ι, _, R, b, hRd, hdeg, T₀, wgt, hT₀⟩ :=
    exists_isReachingFamily hG hGd hdual hIC hstep
  let lof (a : ℕ) := DirectSum.lof k ℕ (fun a => SatakeTheory.grassmannianCohomology ρ γ a) a
  have hcent (a : ℕ) (x) : IsCentralising Pd b a (φ (lof a x)) :=
    isCentralising_functional hG hγ hwt hS hpair hdeg (hact a x) fun V => hφ (lof a x) V
  have hlift {a : ℕ} {x : Paired.LevelClasses ρ a} (hx : x ∈ Paired.grassmannianCohomology ρ γ a) :
      ∃ y : SatakeTheory.grassmannianCohomology ρ γ a, pairedLevels ρ a y.1 = x :=
    ⟨⟨(pairedLevels ρ a).symm x, (mem_grassmannianCohomology_iff hG P.toBorelTorus hγ).2
      (by rwa [LinearEquiv.apply_symm_apply])⟩, LinearEquiv.apply_symm_apply _ _⟩
  have hinj (a : ℕ) (x) (h : φ (lof a x) = 0) : x = 0 := DirectSum.of_injective a
    ((injective_functionals hG hGd hdual hγ hwt hS hpair hIC hstep hact hφ (h.trans
      (map_zero φ).symm)).trans (map_zero (lof a)).symm)
  have hrange : centralizerAlgebra Pd ≤ φ.range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨s, ζ, hζ, rfl⟩ := exists_sum_mem_principalCentralizer hG hGd hdual hξ
    rw [map_sum]
    refine sum_mem fun a ha => ?_
    obtain ⟨x, hx, η, hη, hηζ⟩ := hsurj a (ζ a) (hζ a ha).1 (hζ a ha).2
    obtain ⟨y, rfl⟩ := hlift hx
    refine ⟨lof a y, ofConv_injective (FDComod.act_injective fun V => (hφ _ V).trans ?_)⟩
    rw [((isActionOf_iff P.toBorelTorus).1 (hact a y)).unique hγ hη]
    refine LinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := (overEquiv _ β V).surjective v
    exact (conjEnd_overEquiv _ β η V v).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hηζ V)) v)
  refine isFiniteDual hGd hRd (fun a f => ⟨fun hf => ?_, ?_⟩) hinj
  · refine exists_lof_eq_of_split hGd hRd hcent hrange T₀ hT₀.simple (fun Q n y => ?_) hf
    obtain ⟨z, hz, h⟩ := hT₀.exists_split (β := β) hG hdual hγ hRd
      (CupTransfer.isPushInjective hG P.toBorelTorus hγ) a Q n fun q => pairedLevels ρ a (y q).1
    obtain ⟨z, rfl⟩ := hlift hz
    refine ⟨z, fun q hq => ?_⟩
    rw [hφ, hφ]
    exact h q hq _ _ ((isActionOf_iff P.toBorelTorus).1 (hact a z))
      ((isActionOf_iff P.toBorelTorus).1 (hact a (y q)))
  · rintro ⟨x, rfl⟩
    exact hcent a x

end FurtherNotions.PrimitiveClass

end
