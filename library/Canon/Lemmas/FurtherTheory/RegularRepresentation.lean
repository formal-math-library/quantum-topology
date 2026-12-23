import Canon.Lemmas.PrTensor.IndCompletion
import Canon.Lemmas.PrTensor.RightRestrictedRegular

/-!
# The regular representation of an infinite group

The group algebra `k[G]`, as a representation of `G`, represents the underlying vector space, so it
is a compact object of the category of all representations. For an infinite group neither its
underlying vector space nor its tensor square is compact.

* `FurtherTheory.isFinitelyPresentable_regularRep`: the regular representation is compact.
* `FurtherTheory.finite_range_of_isFinitelyPresentable`: a map from a compact representation to one
  with trivial action has finite-dimensional image.
* `FurtherTheory.not_isFinitelyPresentable_regularRep_tensor`: the tensor square of the regular
  representation is not compact.
* `FurtherTheory.forgetCentralAlg`: the vector spaces as a central algebra over the representations,
  along the forgetful functor.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite PrTensor

noncomputable section

namespace FurtherTheory

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (k : Type u) [Field k] (G : Type) [Group G]

/-- The regular representation: the group algebra `k[G]` with the left translations. -/
def regularRep : Action (ModuleCat.{u} k) G where
  V := ModuleCat.of k (G →₀ k)
  ρ :=
    { toFun := fun g => ModuleCat.ofHom (Finsupp.lmapDomain k k (g * ·))
      map_one' := ModuleCat.hom_ext (Finsupp.lhom_ext fun h a => by simp)
      map_mul' := fun g h => ModuleCat.hom_ext (Finsupp.lhom_ext fun x a => by
        simp [End.mul_def, mul_assoc]) }

variable {k G}

/-- The translation of a basis vector. -/
theorem regularRep_ρ_single (g h : G) (a : k) :
    ((regularRep k G).ρ g).hom (Finsupp.single h a) = Finsupp.single (g * h) a :=
  Finsupp.mapDomain_single

/-- The map from the regular representation that takes the unit to a given vector. -/
def regularRepHom (X : Action (ModuleCat.{u} k) G) (x : X.V) : regularRep k G ⟶ X where
  hom := ModuleCat.ofHom (Finsupp.linearCombination k fun g : G => (X.ρ g).hom x)
  comm g := ModuleCat.hom_ext (Finsupp.lhom_ext fun h a => by
    have h₁ : (X.ρ (g * h)).hom x = (X.ρ g).hom ((X.ρ h).hom x) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (X.ρ.map_mul g h)) x
    change Finsupp.linearCombination k (fun g : G => (X.ρ g).hom x)
      (((regularRep k G).ρ g).hom (Finsupp.single h a)) =
        (X.ρ g).hom (Finsupp.linearCombination k (fun g : G => (X.ρ g).hom x) (Finsupp.single h a))
    rw [regularRep_ρ_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      map_smul, h₁])

variable (k G) in
/-- A map from the regular representation is a vector of the target. -/
def coyonedaRegularRepIso :
    coyoneda.obj (op (regularRep k G)) ≅
      Action.forget (ModuleCat.{u} k) G ⋙ forget (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun X => Equiv.toIso
      { toFun := fun f => f.hom.hom (Finsupp.single 1 (1 : k))
        invFun := fun x => regularRepHom X x
        left_inv := fun f => Action.Hom.ext (ModuleCat.hom_ext (Finsupp.lhom_ext fun h a => by
          have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm h))
            (Finsupp.single 1 (1 : k))
          change f.hom.hom (((regularRep k G).ρ h).hom (Finsupp.single 1 (1 : k))) =
            (X.ρ h).hom (f.hom.hom (Finsupp.single 1 (1 : k))) at h₁
          change Finsupp.linearCombination k
            (fun g : G => (X.ρ g).hom (f.hom.hom (Finsupp.single 1 (1 : k))))
              (Finsupp.single h a) = f.hom.hom (Finsupp.single h a)
          rw [Finsupp.linearCombination_single, ← h₁, regularRep_ρ_single, mul_one]
          exact (f.hom.hom.map_smul a _).symm.trans (congrArg f.hom.hom
            ((Finsupp.smul_single a h (1 : k)).trans (by rw [smul_eq_mul, mul_one])))))
        right_inv := fun x => by
          have h₁ : (X.ρ 1).hom x = x :=
            LinearMap.congr_fun (congrArg ModuleCat.Hom.hom X.ρ.map_one) x
          change Finsupp.linearCombination k (fun g : G => (X.ρ g).hom x)
            (Finsupp.single 1 (1 : k)) = x
          rw [Finsupp.linearCombination_single, one_smul, h₁] })
    fun f => by
      ext g
      rfl

variable (k G) in
/-- The regular representation is a compact object of the category of all representations. -/
theorem isFinitelyPresentable_regularRep : IsFinitelyPresentable.{u} (regularRep k G) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  constructor
  intro J _ _
  exact preservesColimitsOfShape_of_natIso (coyonedaRegularRepIso k G).symm

/-- A map from a compact representation to a vector space with trivial action has finite-dimensional
image: it factors through a finite-dimensional subspace. -/
theorem finite_range_of_isFinitelyPresentable (X : Action (ModuleCat.{u} k) G)
    [IsFinitelyPresentable.{u} X] (V : ModuleCat.{u} k)
    (f : X ⟶ (PrTensorLemmas.trivialFunctor k G).obj V) :
    Module.Finite k (LinearMap.range f.hom.hom) := by
  obtain ⟨J, _, _, F, c, ⟨hc⟩, rfl⟩ := PrTensorLemmas.exists_filtered_isColimit_fgModuleCat k V
  have := (PrTensorLemmas.isCocontinuousLinear_trivialFunctor k G).2.2
  obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (isColimitOfPreserves (PrTensorLemmas.trivialFunctor k G) hc) f
  have : Module.Finite k
      ((F ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj j) := (F.obj j).property
  let W : Submodule k ((PrTensorLemmas.trivialFunctor k G).obj c.pt).V :=
    LinearMap.range (c.ι.app j).hom
  have : FiniteDimensional k W := Module.Finite.range (c.ι.app j).hom
  refine Submodule.finiteDimensional_of_le (S₂ := W) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨p.hom.hom x, LinearMap.congr_fun (congrArg (fun t => t.hom.hom) hp) x⟩

variable (k G) in
/-- The linear map `g ⊗ h ↦ g⁻¹ h` on the group algebra. -/
def differenceMap : TensorProduct k (G →₀ k) (G →₀ k) →ₗ[k] G →₀ k :=
  TensorProduct.lift (Finsupp.lsum k fun g : G =>
    LinearMap.toSpanSingleton k _ (Finsupp.lmapDomain k k (g⁻¹ * ·)))

/-- The value of the map `g ⊗ h ↦ g⁻¹ h` on basis vectors. -/
theorem differenceMap_single (g h : G) (a b : k) :
    differenceMap k G (Finsupp.single g a ⊗ₜ Finsupp.single h b) =
      Finsupp.single (g⁻¹ * h) (a * b) := by
  simp [differenceMap, Finsupp.lmapDomain_apply]

variable (k G) in
/-- The map `g ⊗ h ↦ g⁻¹ h` does not change when both arguments are translated. -/
def regularRepDifference : regularRep k G ⊗ regularRep k G ⟶
    (PrTensorLemmas.trivialFunctor k G).obj (ModuleCat.of k (G →₀ k)) where
  hom := ModuleCat.ofHom (differenceMap k G)
  comm g := ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext fun a x =>
    Finsupp.lhom_ext fun b y => by
      change differenceMap k G (((regularRep k G).ρ g).hom (Finsupp.single a x) ⊗ₜ[k]
        ((regularRep k G).ρ g).hom (Finsupp.single b y)) =
          differenceMap k G (Finsupp.single a x ⊗ₜ[k] Finsupp.single b y)
      rw [regularRep_ρ_single, regularRep_ρ_single, differenceMap_single, differenceMap_single,
        mul_inv_rev, mul_assoc, inv_mul_cancel_left]))

variable (k G) in
/-- For an infinite group the tensor square of the regular representation is not compact. -/
theorem not_isFinitelyPresentable_regularRep_tensor [Infinite G] :
    ¬ IsFinitelyPresentable.{u} (regularRep k G ⊗ regularRep k G) := fun h => by
  have hf := finite_range_of_isFinitelyPresentable _ _ (regularRepDifference k G)
  have htop : LinearMap.range (differenceMap k G) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun x => ?_
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := And.intro hx hy
      exact ⟨x' + y', map_add _ _ _⟩
    | single g a => exact ⟨Finsupp.single 1 1 ⊗ₜ Finsupp.single g a, by
        rw [differenceMap_single, inv_one, one_mul, one_mul]⟩
  have h₁ : Module.Finite k (LinearMap.range (differenceMap k G)) := hf
  rw [htop] at h₁
  have h₂ : Module.Finite k (G →₀ k) := Module.Finite.equiv Submodule.topEquiv
  exact not_finite_iff_infinite.2 inferInstance (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := G)))

variable (k G) in
/-- For an infinite group the underlying vector space of the regular representation is not
compact. -/
theorem not_isFinitelyPresentable_regularRep_V [Infinite G] :
    ¬ IsFinitelyPresentable.{u} (regularRep k G).V := fun h => by
  have h₁ : Module.Finite k (G →₀ k) :=
    PrTensorLemmas.finite_of_isFinitelyPresentable k (ModuleCat.of k (G →₀ k)) h
  exact not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := G)))

variable (k G) in
/-- The vector spaces as a central algebra over the representations of a group on the left, along
the forgetful functor, and over themselves on the right: the pair of a representation `x` and a
vector space `W` acts by `x ⊗ W`. -/
def forgetCentralAlg : CentralAlg (PrTensorLemmas.repBrTensCat k G) (BrTensCat.vect k) :=
  @PrTensorLemmas.targetCentralAlg k _ (PrTensorLemmas.repBrTensCat k G) (BrTensCat.vect k)
    (Action.forget (ModuleCat.{u} k) G)
    (inferInstance : (Action.forget (ModuleCat.{u} k) G).Braided)
    ⟨inferInstanceAs (Action.forget (ModuleCat.{u} k) G).Additive,
      inferInstanceAs ((Action.forget (ModuleCat.{u} k) G).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{u, u} (Action.forget (ModuleCat.{u} k) G))⟩

variable (k G) in
/-- The category of representations of a group is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_action :
    IsLocallyFinitelyPresentable.{u} (Action (ModuleCat.{u} k) G) := by
  have := PrTensorLemmas.isLocallyFinitelyPresentable_moduleCat k
  have h₁ : IsLocallyFinitelyPresentable.{u}
      ((AsSmall.{u} (SingleObj G))ᵒᵖᵒᵖ ⥤ ModuleCat.{u} k) := inferInstance
  have e : ((AsSmall.{u} (SingleObj G))ᵒᵖᵒᵖ ⥤ ModuleCat.{u} k) ≌ Action (ModuleCat.{u} k) G :=
    ((opOpEquivalence (AsSmall.{u} (SingleObj G))).congrLeft.trans
      (AsSmall.equiv (C := SingleObj G)).congrLeft.symm).trans
      (Action.functorCategoryEquivalence (ModuleCat.{u} k) G).symm
  exact e.isCardinalLocallyPresentable Cardinal.aleph0.{u}

end FurtherTheory
