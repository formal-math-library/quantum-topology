import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TorsionComplexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LineRoots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LocalRoots

/-!
# Exact sequences of systems of roots

On the charts of a quotient stack with the line bundle of a character, the systems of roots of
homogeneous units are an extension of the integers by such systems of units, and those of constant
roots of unity are an extension by the Tate twist. Both remain exact in tensor products with sheaves
of `ℓ`-adic modules.

## Main results

* `WebsterWilliamson.LineChart.shortExact_lineRoots`
* `WebsterWilliamson.LineChart.shortExact_constantRoots`
-/

open CategoryTheory StatementNotions.EtaleCohomology Opposite

noncomputable section

namespace WebsterWilliamson.LineChart

open QuotientStack

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  (ℓ : ℕ) [Fact ℓ.Prime] (J : UnitsResolution.{0, 0} k)

/-- A unit whose image in the resolution is zero. -/
theorem eq_zero_of_augmentation_eq_zero {q : (LineChart k F)ᵒᵖ} {a : (units k F).obj q}
    (h : (unitsι ≫ augmentation J).app q a = 0) : a = 0 := by
  let c := Units.map (IsScalarTower.toAlgHom k q.unop.ring (LaurentPolynomial q.unop.ring) :
    q.unop.ring →* LaurentPolynomial q.unop.ring)
  have h₁ : c.toAdditive a = 0 := by
    refine J.ε_injective _ ((Eq.trans ?_ h).trans (map_zero _).symm)
    exact ((congrArg (J.ε _ (c.toAdditive a) + ·) (zero_smul ℤ _)).trans (add_zero _)).symm
  exact Units.map_injective (FaithfulSMul.algebraMap_injective _ (LaurentPolynomial q.unop.ring))
    (h₁.trans (map_one c).symm)

instance : IsTorsionFree ℓ (lineRoots F ℓ J) where
  injective_nsmul q := injective_nsmul_rootPresheaf ℓ _ q fun (a, j) h h' ↦ by
    obtain rfl : j = 0 := (smul_eq_zero_iff_right (Fact.out : ℓ.Prime).ne_zero).1 congr(($h).2)
    exact congrArg (fun a ↦ (a, 0)) (eq_zero_of_augmentation_eq_zero J h')

instance : IsTorsionFree ℓ (unitRoots F ℓ J) where
  injective_nsmul q := injective_nsmul_rootPresheaf ℓ _ q fun _ _ ↦
    eq_zero_of_augmentation_eq_zero J

instance : IsTorsionFree ℓ (torsionRoots F ℓ J) where
  injective_nsmul q := injective_nsmul_rootPresheaf ℓ _ q fun _ _ h ↦
    Subtype.ext (eq_zero_of_augmentation_eq_zero J h)

instance : IsTorsionFree ℓ (constantRoots F ℓ J) where
  injective_nsmul q := injective_nsmul_rootPresheaf ℓ _ q fun _ h _ ↦
    injective_nsmul_rootPresheaf ℓ (torsionPresheafι ℓ (fieldUnits k F)) q
      (fun _ _ h ↦ Subtype.ext h) (h.trans (smul_zero _).symm)

instance [NeZero (ℓ : k)] : IsTorsionFree ℓ (tateTwist k F ℓ) where
  injective_nsmul _ := smul_right_injective ℤ_[ℓ] (Fact.out : ℓ.Prime).ne_zero

variable {S : QuotientStack k} (χ : Character S)
  (N : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))

/-- The systems of roots of homogeneous units are an extension of the integers. -/
theorem shortExact_lineRoots : ∃ h, (ShortComplex.mk
    (((groupTensor (etaleTopology S F) ℓ).map (Functor.whiskerLeft (χ.lineCharts F).op
      (unitRootsι F ℓ J))).app N)
    (((groupTensor (etaleTopology S F) ℓ).map (Functor.whiskerLeft (χ.lineCharts F).op
      (rootDegree F ℓ J))).app N) h).ShortExact := by
  let s := (χ.lineCharts F).op
  let f := Functor.whiskerLeft s (unitsι (k := k) (F := F))
  let g := Functor.whiskerLeft s (degree (k := k) (F := F))
  let θ := Functor.whiskerLeft s (augmentation (F := F) J)
  have hfg : f ≫ g = 0 := rfl
  have := Presheaf.isLocallyInjective_of_injective (etaleTopology S F) f
    fun _ _ _ h ↦ congr(($h).1)
  have := Presheaf.isLocallySurjective_of_surjective (etaleTopology S F) g
    fun _ d ↦ ⟨(0, d), rfl⟩
  have := isLocallySurjective_rootPresheafπ (ℓ := ℓ) (θ := θ) (etaleTopology S F) (g := g)
    fun _ ↦ J.exists_nsmul_eq (Fact.out : ℓ.Prime).ne_zero
  refine shortExact_groupTensor ℓ (f := rootPresheafMap ℓ f (θ := θ) rfl)
    (g := rootPresheafπ ℓ θ ≫ g) (rootPresheafMap_comp f rfl hfg)
    (imageSieve_rootPresheafMap_mem f rfl _ fun p x hx ↦ ?_)
    (IsTorsionFree.injective_nsmul (M := (Functor.const _).obj (.of ℤ ℤ))) N
  obtain ⟨x, rfl⟩ : ∃ y, f.app p y = x := ⟨x.1, Prod.ext rfl hx.symm⟩
  rw [Presheaf.imageSieve_app]
  exact (etaleTopology S F).top_mem _

variable [NeZero (ℓ : k)] [IsAlgClosed F]

/-- The systems of roots of constant roots of unity are an extension by the Tate twist. -/
theorem shortExact_constantRoots : ∃ h, (ShortComplex.mk
    (((groupTensor (etaleTopology S F) ℓ).map (Functor.whiskerLeft (χ.lineCharts F).op
      (constantRootsι F ℓ J))).app N)
    (((groupTensor (etaleTopology S F) ℓ).map (Functor.whiskerLeft (χ.lineCharts F).op
      (constantRootsπ F ℓ J))).app N) h).ShortExact := by
  let s := (χ.lineCharts F).op
  let f := Functor.whiskerLeft s (tateTwistι (k := k) (F := F) ℓ)
  let g := Functor.whiskerLeft s (fieldRootsπ (k := k) (F := F) ℓ)
  let θ := Functor.whiskerLeft s (torsionPresheafι ℓ (units k F) ≫ unitsι ≫ augmentation J)
  have hfg : f ≫ g = 0 := congrArg (Functor.whiskerLeft s) (tateTwistι_comp F ℓ)
  have := Presheaf.isLocallyInjective_of_injective (etaleTopology S F) f
    fun p ↦ injective_tateTwistι ℓ (s.obj p)
  have : Presheaf.IsLocallySurjective (etaleTopology S F) g := isLocallySurjective_fieldRootsπ χ ℓ
  exact shortExact_groupTensor ℓ
    (f := rootPresheafι ℓ f (θ := g ≫ θ) (by rw [← Category.assoc, hfg, Limits.zero_comp]))
    (g := rootPresheafMap ℓ g (θ := θ) rfl) (rootPresheafι_comp f _ rfl hfg)
    (imageSieve_rootPresheafι_mem f _ _ rfl (imageSieve_tateTwistι_mem χ ℓ))
    (IsTorsionFree.injective_nsmul (M := s ⋙ torsionRoots F ℓ J)) N

end WebsterWilliamson.LineChart
