/-
The maps of the universal construction of a pairing, in the proofs and officially.
-/
import Canon.AlgebraicTopology.TQFT.NonSemisimple.UniversalConstruction
import Canon.Other.Proofs.TQFT.UniversalConstruction

/-!
# The universal construction of a pairing

In the proofs `Canon.universalSpace Z` is made from a pairing `Z` of a set of tests with a set of
states, with values in a commutative ring, and `Canon.universalSpace.map` is induced by a map of
states.  Officially `UniversalConstruction.space` is made from a complex matrix, and
`UniversalConstruction.map` is induced by adjoint maps from generators to combinations of
generators.  For complex pairings the two spaces are the same quotient and the two maps agree
wherever both are defined.  Combinations of states may themselves be taken for states, and then
every official map is one of the maps of the proofs.

## Main definitions and results

* `Published2.Links.UniversalConstruction.spaceEquiv`: the spaces agree.
* `Published2.Links.UniversalConstruction.spaceEquiv_map`: the maps agree, for every map of states.
* `Published2.Links.UniversalConstruction.linearSpaceEquiv_map`: every official map is a map of the
  proofs, with the combinations of generators as tests and states.
-/

noncomputable section

namespace Published2.Links.UniversalConstruction

open Finsupp
open _root_.UniversalConstruction (pairing space inducedPairing)

universe v w

variable {A A' : Type v} {B B' : Type w} {Z : A → B → ℂ} {Z' : A' → B' → ℂ}

/-- The pairing of a test with a combination of states. -/
theorem pairing_single (Z : A → B → ℂ) (a : A) (x : B →₀ ℂ) :
    pairing Z (single a 1) x = linearCombination ℂ (fun b a => Z a b) x a := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, Pi.add_apply]
  | single b c => simp [pairing]

/-- The combinations that the proofs divide by are the right kernel of the official pairing. -/
theorem ker_linearCombination (Z : A → B → ℂ) :
    LinearMap.ker (linearCombination ℂ fun b a => Z a b) = LinearMap.ker (pairing Z).flip := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, funext_iff]
  refine ⟨fun h => lhom_ext fun a c => ?_, fun h a => ?_⟩
  · rw [← smul_single_one, map_smul, LinearMap.flip_apply, pairing_single, h a]
    simp
  · rw [← pairing_single, ← LinearMap.flip_apply, h]
    rfl

/-- **The spaces agree**: for every complex pairing the space of the proofs is the official space of
the universal construction; the vector of a state is the class of its generator. -/
def spaceEquiv (Z : A → B → ℂ) : Canon.universalSpace Z ≃ₗ[ℂ] space Z :=
  Submodule.quotEquivOfEq _ _ (ker_linearCombination Z)

/-- The vector of a state is the class of its generator. -/
@[simp]
theorem spaceEquiv_vector (b : B) :
    spaceEquiv Z (Canon.universalSpace.vector Z b) = Submodule.Quotient.mk (single b 1) :=
  rfl

/-- The value of a vector on a test is its official pairing with the class of the test. -/
theorem inducedPairing_spaceEquiv (a : A) (x : Canon.universalSpace Z) :
    inducedPairing Z (Submodule.Quotient.mk (single a 1)) (spaceEquiv Z x) =
      Canon.universalSpace.evaluate a x := by
  induction x using Submodule.Quotient.induction_on with | _ x => exact pairing_single Z a x

/-- A map of states along which the tests pull back has an adjoint in the official sense. -/
theorem exists_adjoint {f : B → B'} (h : ∀ a', ∃ a, ∀ b, Z' a' (f b) = Z a b) :
    ∃ g : A' → A, ∀ b a',
      pairing Z' (single a' 1) (single (f b) 1) = pairing Z (single (g a') 1) (single b 1) := by
  choose g hg using h
  exact ⟨g, fun b a' => by simp [pairing_single, hg]⟩

/-- **The maps agree.** For complex pairings, the map that the proofs attach to a map of states is
the official map of the universal construction, for every adjoint of the map of states; there is one
by `exists_adjoint`. -/
theorem spaceEquiv_map (f : B → B') (h : ∀ a', ∃ a, ∀ b, Z' a' (f b) = Z a b) (g : A' → A →₀ ℂ)
    (hg : ∀ b a', pairing Z' (single a' 1) (single (f b) 1) = pairing Z (g a') (single b 1))
    (x : Canon.universalSpace Z) :
    spaceEquiv Z' (Canon.universalSpace.map f h x) =
      _root_.UniversalConstruction.map (fun b => single (f b) 1) g hg (spaceEquiv Z x) := by
  induction x using Submodule.Quotient.induction_on with | _ x => ?_
  have key : lmapDomain ℂ ℂ f = linearCombination ℂ fun b => single (f b) (1 : ℂ) :=
    lhom_ext fun b c => by simp
  exact congrArg (Submodule.Quotient.mk (p := LinearMap.ker (pairing Z').flip))
    (LinearMap.congr_fun key x)

/-! ### Combinations as states -/

/-- The combinations of generators as tests and states of the proofs: their pairing. -/
def linearPairing (Z : A → B → ℂ) (y : A →₀ ℂ) (x : B →₀ ℂ) : ℂ :=
  pairing Z y x

/-- The space of the proofs for all combinations of generators is the official space: the vector of
a combination is its class. -/
def linearSpaceEquiv (Z : A → B → ℂ) : Canon.universalSpace (linearPairing Z) ≃ₗ[ℂ] space Z :=
  LinearEquiv.ofBijective
    (Submodule.mapQ _ _ (linearCombination ℂ (id : (B →₀ ℂ) → B →₀ ℂ)) fun x hx => by
      refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
      have key : ((pairing Z) y).comp (linearCombination ℂ (id : (B →₀ ℂ) → B →₀ ℂ)) =
          (LinearMap.proj y).comp (linearCombination ℂ fun b a => linearPairing Z a b) :=
        lhom_ext fun b c => by simp [linearPairing]
      exact (LinearMap.congr_fun key x).trans (congrFun (LinearMap.mem_ker.1 hx) y))
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      refine Canon.universalSpace.ext_evaluate fun y => ?_
      rw [map_zero]
      induction x using Submodule.Quotient.induction_on with | _ x => ?_
      have h := LinearMap.congr_fun (LinearMap.mem_ker.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)) y
      have key : ((pairing Z) y).comp (linearCombination ℂ (id : (B →₀ ℂ) → B →₀ ℂ)) =
          (LinearMap.proj y).comp (linearCombination ℂ fun b a => linearPairing Z a b) :=
        lhom_ext fun b c => by simp [linearPairing]
      exact (LinearMap.congr_fun key x).symm.trans h,
    fun x => by
      induction x using Submodule.Quotient.induction_on with | _ x => ?_
      exact ⟨Canon.universalSpace.vector _ x, congrArg Submodule.Quotient.mk (by simp)⟩⟩

/-- The vector of a combination of generators is its class. -/
@[simp]
theorem linearSpaceEquiv_vector (x : B →₀ ℂ) :
    linearSpaceEquiv Z (Canon.universalSpace.vector _ x) = Submodule.Quotient.mk x :=
  congrArg (Submodule.Quotient.mk (p := LinearMap.ker (pairing Z).flip)) (by simp)

/-- An official adjoint of a linear map of the states pulls back every combination of tests. -/
theorem exists_linearPairing_eq {f : B → B' →₀ ℂ} {g : A' → A →₀ ℂ}
    (h : ∀ b a', pairing Z' (single a' 1) (f b) = pairing Z (g a') (single b 1)) (y' : A' →₀ ℂ) :
    ∃ y, ∀ x, linearPairing Z' y' (linearCombination ℂ f x) = linearPairing Z y x := by
  refine ⟨linearCombination ℂ g y', fun x => ?_⟩
  have key : (pairing Z').compl₂ (linearCombination ℂ f) =
      (pairing Z).comp (linearCombination ℂ g) :=
    lhom_ext fun a' c => lhom_ext fun b d => by
      rw [← smul_single_one a' c, ← smul_single_one b d]
      simp only [map_smul, LinearMap.smul_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        linearCombination_single, one_smul, h]
  exact LinearMap.congr_fun (LinearMap.congr_fun key y') x

/-- **Every official map is a map of the proofs.** The official map of adjoint maps of generators is
the map that the proofs attach to the linear extension of the map of generators, as a map of the
combinations of generators. -/
theorem linearSpaceEquiv_map (f : B → B' →₀ ℂ) (g : A' → A →₀ ℂ)
    (h : ∀ b a', pairing Z' (single a' 1) (f b) = pairing Z (g a') (single b 1))
    (x : Canon.universalSpace (linearPairing Z)) :
    linearSpaceEquiv Z' (Canon.universalSpace.map (linearCombination ℂ f)
        (exists_linearPairing_eq h) x) =
      _root_.UniversalConstruction.map f g h (linearSpaceEquiv Z x) := by
  refine LinearMap.congr_fun (f := (linearSpaceEquiv Z').toLinearMap.comp
    (Canon.universalSpace.map _ (exists_linearPairing_eq h)))
    (g := (_root_.UniversalConstruction.map f g h).comp (linearSpaceEquiv Z).toLinearMap) ?_ x
  refine LinearMap.ext_on_range Canon.universalSpace.span_vector fun y => ?_
  simp [_root_.UniversalConstruction.map]

end Published2.Links.UniversalConstruction
