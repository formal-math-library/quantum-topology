/-
Vector spaces over the signs: traces, weighted traces and the parity twist.
-/
import Canon.Lemmas.DefectTQFT.ForgetfulModuleCategory
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.LinearAlgebra.Trace

/-!
# Vector spaces acted on by the signs

The signs act on vector spaces by forgetting the label.  For the pivotal structure of the trivial
character every partial trace is the endomorphism itself, so the trace of matrices is a module
trace, and a trace weighting the first vector of a basis twice has all its laws but cyclicity.

* `FurtherTheory.SignActionModels.plainPivotal`: the pivotal structure of the trivial character.
* `FurtherTheory.SignActionModels.weightedTrace`: the trace weighting the first basis vector
  twice.
* `FurtherTheory.SignActionModels.exists_swap_weightedTrace`: it is not cyclic.
* `FurtherTheory.SignActionModels.parityLinear`: the identity functor with structure isomorphisms
  the sign of the acting object.
-/

namespace FurtherTheory.SignActionModels

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat ModuleTraceModels
  DefectTQFT.ForgetfulModuleCategory

attribute [local instance] action

/-- The pivotal structure of the trivial character. -/
abbrev plainPivotal : PivotalCategoryB Signs := PointedSkel.charPivotal 1

attribute [local instance 2000] plainPivotal

/-- Every partial trace is the endomorphism itself. -/
theorem actionPartialTrace_eq {X : Signs} {m : FGModuleCat.{0} ℚ} (f : X ⊙ₗ m ⟶ X ⊙ₗ m) :
    actionPartialTrace f = f := by
  change 𝟙 m ≫ ((η_ (Xᘁ : Signs) ((Xᘁ : Signs)ᘁ : Signs) ≫ (Xᘁ : Signs) ◁
      (PivotalCategoryB.pivotalIso X).inv).1 • 𝟙 m) ≫ 𝟙 m ≫ f ≫ 𝟙 m ≫
      ((ε_ X (Xᘁ : Signs)).1 • 𝟙 m) ≫ 𝟙 m = f
  simp [PivotalCategoryB.pivotalIso]
  exact Category.comp_id f

/-- The trace of matrices is a module trace. -/
theorem exists_moduleTrace :
    ∃ Θ : ModuleTrace ℚ Signs (FGModuleCat.{0} ℚ),
      ∀ (m : FGModuleCat.{0} ℚ) (f : m ⟶ m), Θ.tr m f = LinearMap.trace ℚ m f.hom.hom := by
  refine ⟨⟨fun m => (LinearMap.trace ℚ m).comp
      ({ toFun := fun f => f.hom.hom, map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : (m ⟶ m) →ₗ[ℚ] Module.End ℚ m),
    fun {m n} f g => LinearMap.trace_comp_comm' f.hom.hom g.hom.hom, fun {m n} f h => ?_,
    fun X m f => by rw [actionPartialTrace_eq]; rfl⟩, fun _ _ => rfl⟩
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_
  have h1 := h (FGModuleCat.ofHom (φ.smulRight x))
  change LinearMap.trace ℚ m ((φ.smulRight x).comp f.hom.hom) = 0 at h1
  have h2 : (φ.smulRight x).comp f.hom.hom = (φ.comp f.hom.hom).smulRight x := rfl
  rwa [h2, LinearMap.trace_smulRight] at h1

/-- The weight of a basis vector. -/
def weight {n : ℕ} (i : Fin n) : ℚ := if (i : ℕ) = 0 then 2 else 1

/-- The trace of a matrix in a chosen basis, its first entry weighted twice. -/
noncomputable def weightedTrace (m : FGModuleCat.{0} ℚ) : (m ⟶ m) →ₗ[ℚ] ℚ where
  toFun f := ∑ i, weight i *
    (Module.finBasis ℚ m).repr (f.hom.hom (Module.finBasis ℚ m i)) i
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ * (Module.finBasis ℚ m).repr (f.hom.hom _ + g.hom.hom _) i = _
    rw [map_add, Finsupp.add_apply, mul_add]
  map_smul' r f := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ * (Module.finBasis ℚ m).repr (r • f.hom.hom _) i = _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The weighted trace gives non-degenerate pairings. -/
theorem weightedTrace_nondegenerate {m n : FGModuleCat.{0} ℚ} (f : m ⟶ n)
    (h : ∀ g : n ⟶ m, weightedTrace m (f ≫ g) = 0) : f = 0 := by
  let b := Module.finBasis ℚ m
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (b.ext fun i => ?_))
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_
  have h1 := h (FGModuleCat.ofHom (φ.smulRight (b i)))
  change ∑ j, weight j * b.repr (φ (f.hom.hom (b j)) • b i) j = 0 at h1
  simp [Finsupp.single_apply, Finset.sum_ite_eq] at h1
  rcases h1 with h1 | h1
  · simp [weight] at h1
    split at h1 <;> norm_num at h1
  · exact h1

/-- The weighted trace is compatible with the action. -/
theorem weightedTrace_action (X : Signs) (m : FGModuleCat.{0} ℚ) (f : X ⊙ₗ m ⟶ X ⊙ₗ m) :
    weightedTrace (X ⊙ₗ m) f = weightedTrace m (actionPartialTrace f) := by
  rw [actionPartialTrace_eq]
  rfl

/-- On the plane some automorphism changes the weighted trace of an endomorphism. -/
theorem exists_swap_weightedTrace :
    ∃ (m : FGModuleCat.{0} ℚ) (e : m ≅ m) (f : m ⟶ m),
      weightedTrace m (e.inv ≫ f ≫ e.hom) ≠ weightedTrace m f := by
  let m : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
  let b := Module.finBasis ℚ m
  have hd : Module.finrank ℚ m = 2 := Module.finrank_fin_fun ℚ
  let i₀ : Fin (Module.finrank ℚ m) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℚ m) := ⟨1, by omega⟩
  let E : m ≃ₗ[ℚ] m := b.equiv b (Equiv.swap i₀ i₁)
  let e : m ≅ m := LinearEquiv.toFGModuleCatIso E
  let f : m ⟶ m := FGModuleCat.ofHom ((b.coord i₀).smulRight (b i₀))
  have hne : i₁ ≠ i₀ := by simp [i₀, i₁]
  refine ⟨m, e, f, ?_⟩
  have hf : weightedTrace m f = 2 := by
    change ∑ j, weight j * b.repr (b.coord i₀ (b j) • b i₀) j = 2
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by simp [Ne.symm hj])
      (by simp)]
    simp [weight, i₀]
  have hg : weightedTrace m (e.inv ≫ f ≫ e.hom) = 1 := by
    change ∑ j, weight j * b.repr (E (b.coord i₀ (E.symm (b j)) • b i₀)) j = 1
    have hsymm : ∀ j, E.symm (b j) = b (Equiv.swap i₀ i₁ j) := fun j => by
      rw [LinearEquiv.symm_apply_eq]
      simp [E]
    simp only [hsymm]
    rw [Finset.sum_eq_single i₁ (fun j _ hj => by
      have : Equiv.swap i₀ i₁ j ≠ i₀ := fun h => hj (by
        have := congrArg (Equiv.swap i₀ i₁) h
        simpa using this)
      simp [Ne.symm this]) (by simp)]
    simp [E, weight, i₁]
  rw [hf, hg]
  norm_num

/-- The sign of an object, as a scalar of identities. -/
noncomputable abbrev signScalar (c : Signs) (m : FGModuleCat.{0} ℚ) : m ⟶ m :=
  (signChar c.as : ℚ) • 𝟙 m

/-- The identity functor of vector spaces with structure isomorphisms the sign of the acting
object. -/
@[instance_reducible]
noncomputable def parityLinear : (𝟭 (FGModuleCat.{0} ℚ)).LeftLinear Signs where
  μₗ c m := signScalar c m
  δₗ c m := signScalar c m
  μₗ_naturality_left {c c'} f m := by
    change (f.1 • 𝟙 m) ≫ signScalar c' m = signScalar c m ≫ (f.1 • 𝟙 m)
    by_cases h : c.as = c'.as
    · simp [h, smul_smul, mul_comm]
    · simp [PointedSkel.val_eq_zero f h]
  μₗ_naturality_right c {m m'} f := by
    change f ≫ signScalar c m' = signScalar c m ≫ f
    simp
  μₗ_associativity c c' m := by
    change signScalar (c ⊗ c') m ≫ 𝟙 m = 𝟙 m ≫ signScalar c' m ≫ signScalar c m
    simp [signScalar, smul_smul]
  μₗ_unitality m := by
    change 𝟙 m = signScalar (𝟙_ Signs) m ≫ 𝟙 m
    simp [signScalar]
  δₗ_naturality_left {c c'} f m := by
    change (f.1 • 𝟙 m) ≫ signScalar c' m = signScalar c m ≫ (f.1 • 𝟙 m)
    by_cases h : c.as = c'.as
    · simp [h, smul_smul, mul_comm]
    · simp [PointedSkel.val_eq_zero f h]
  δₗ_naturality_right c {m m'} f := by
    change f ≫ signScalar c m' = signScalar c m ≫ f
    simp
  δₗ_associativity c c' m := by
    change signScalar (c ⊗ c') m ≫ 𝟙 m = 𝟙 m ≫ signScalar c m ≫ signScalar c' m
    simp [signScalar, smul_smul, mul_comm]
  δₗ_unitality_inv m := by
    change 𝟙 m = 𝟙 m ≫ signScalar (𝟙_ Signs) m
    simp [signScalar]
  μₗ_comp_δₗ c m := by
    change signScalar c m ≫ signScalar c m = 𝟙 m
    rcases Int.units_eq_one_or c.as with h | h <;> simp [h, signChar, smul_smul]
  δₗ_comp_μₗ c m := by
    change signScalar c m ≫ signScalar c m = 𝟙 m
    rcases Int.units_eq_one_or c.as with h | h <;> simp [h, signChar, smul_smul]

end FurtherTheory.SignActionModels
