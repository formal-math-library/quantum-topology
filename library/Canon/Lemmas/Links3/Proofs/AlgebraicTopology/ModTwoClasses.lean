import Canon.Bridge.Proofs.LinkHomology.Square
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.SharedLemmasB.RelativeSingularCohomology
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableSquare

/-!
# Relative classes modulo two and the second Steenrod square

A proof of the library takes the cochains modulo two of a space to be functions of the maps from the
standard simplex, and the cochains relative to a family of subsets to be those that vanish on the
simplices lying in a member. The cocycles, the coboundaries and the classes are the official ones,
which are read on the singular simplicial set, and so is the second Steenrod square.

## Main results

* `Published3.Links.ModTwoClasses.map_relCocycles`: relative cocycles.
* `Published3.Links.ModTwoClasses.classesEquiv`: classes relative to a family of subsets.
* `Published3.Links.ModTwoClasses.relativeClassesEquiv`: classes relative to one subset.
* `Published3.Links.ModTwoClasses.exists_linearEquiv_steenrodSqTwo`: the second Steenrod square of a
  based space.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Simplicial Opposite
open Canon.LinkHomology Canon.ModTwoCochain

namespace Published3.Links.ModTwoClasses

variable (X : Type) [TopologicalSpace X] (𝒜 : Set (Set X)) (n : ℕ)

/-- Functions of the maps from the standard simplex as cochains on the singular simplicial set. -/
def cochainEquiv : Cochain X n ≃ₗ[ZMod 2] ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌))

variable {X n}

/-- The coboundaries correspond; modulo two their signs do not matter. -/
theorem cochainEquiv_modTwoCoboundary (f : Cochain X n) :
    cochainEquiv X (n + 1) (modTwoCoboundary X n f) =
      singularCochainCoboundary (ZMod 2) (ZMod 2) (TopCat.of X) n (cochainEquiv X n f) := by
  have hs : singularCochainCoboundary (ZMod 2) (ZMod 2) (TopCat.of X) n =
      singularCoboundary (ZMod 2) X (ZMod 2) n := by
    rw [SharedLemmasB.singularCochainCoboundary_eq_smul]
    obtain h | h := neg_one_pow_eq_or ℤ n
    · rw [h, one_smul]
    · rw [h, neg_one_smul, ZModModule.neg_eq_self]
  obtain ⟨u, rfl⟩ := (cochainEquiv X n).symm.surjective f
  rw [LinearEquiv.apply_symm_apply, hs, ← LinearEquiv.eq_symm_apply]
  exact toOtherCochain_coboundary u

/-- The cochains that vanish on the simplices lying in a member of the family are the official
relative cochains. -/
theorem isRelCochain_iff (f : Cochain X n) :
    IsRelCochain 𝒜 f ↔ cochainEquiv X n f ∈
      relativeSingularCochains (ZMod 2) (ZMod 2) (TopCat.of X) 𝒜 n := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
  exact ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).forall_congr_right.symm

/-- A cochain is a relative cocycle exactly when it is one in the official sense. -/
theorem isRelCocycle_iff (f : Cochain X n) :
    IsRelCocycle 𝒜 f ↔ cochainEquiv X n f ∈
      relativeSingularCocycles (ZMod 2) (ZMod 2) (TopCat.of X) 𝒜 n := by
  refine and_congr (isRelCochain_iff 𝒜 f) ?_
  rw [← (cochainEquiv X (n + 1)).map_eq_zero_iff, cochainEquiv_modTwoCoboundary]
  exact LinearMap.mem_ker.symm

/-- A cochain is a relative coboundary exactly when it is one in the official sense. -/
theorem isRelCoboundary_iff (f : Cochain X n) :
    IsRelCoboundary 𝒜 f ↔ cochainEquiv X n f ∈
      relativeSingularCoboundaries (ZMod 2) (ZMod 2) (TopCat.of X) 𝒜 n := by
  cases n with
  | zero => exact (cochainEquiv X 0).map_eq_zero_iff.symm
  | succ m =>
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, (isRelCochain_iff 𝒜 g).1 hg, (cochainEquiv_modTwoCoboundary g).symm⟩
    · rintro ⟨ψ, hψ, h⟩
      obtain ⟨g, rfl⟩ := (cochainEquiv X m).surjective ψ
      exact ⟨g, (isRelCochain_iff 𝒜 g).2 hψ, (cochainEquiv X (m + 1)).injective
        ((cochainEquiv_modTwoCoboundary g).trans h)⟩

/-- **Relative cocycles.** The relative cocycles are the official ones. -/
theorem map_relCocycles :
    (relCocycles 𝒜 n).map (cochainEquiv X n : Cochain X n →ₗ[ZMod 2] _) =
      relativeSingularCocycles (ZMod 2) (ZMod 2) (TopCat.of X) 𝒜 n := by
  ext φ
  obtain ⟨f, rfl⟩ := (cochainEquiv X n).surjective φ
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact isRelCocycle_iff 𝒜 f

variable (n)

/-- **Classes relative to a family of subsets.** They are the official relative classes, and the
class of a cocycle goes to the class of the same cocycle. -/
def classesEquiv : Classes 𝒜 n ≃ₗ[ZMod 2]
    relativeSingularCohomology (ZMod 2) (ZMod 2) (TopCat.of X) 𝒜 n :=
  Submodule.Quotient.equiv _ _ ((cochainEquiv X n).ofSubmodules _ _ (map_relCocycles 𝒜)) (by
    ext φ
    obtain ⟨f, rfl⟩ := ((cochainEquiv X n).ofSubmodules _ _ (map_relCocycles 𝒜)).surjective φ
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    exact isRelCoboundary_iff 𝒜 f.1)

/-- **Classes relative to a subset.** They are the official relative cohomology. -/
def relativeClassesEquiv (S : Set X) : Classes {S} n ≃ₗ[ZMod 2]
    relativeCohomology (ZMod 2) X (ZMod 2) S n :=
  (classesEquiv {S} n).trans
    (SharedLemmasB.relativeCohomologyEquiv (ZMod 2) (ZMod 2) X S n).symm

variable {n}

/-- The class of a cocycle goes to the class of the same cocycle. -/
theorem relativeClassesEquiv_classMk {S : Set X} {f : Cochain X n} (hf : IsRelCocycle {S} f)
    (hf' : cochainEquiv X n f ∈ relativeCocycles (ZMod 2) X (ZMod 2) S n) :
    relativeClassesEquiv n S (classMk hf) = Submodule.Quotient.mk ⟨cochainEquiv X n f, hf'⟩ :=
  rfl

/-- The square by four omitted vertices vanishes in the degrees below two. -/
theorem square_eq_zero_of_lt (hn : n < 2) (f : Cochain X n) : square f = 0 := by
  funext σ
  rw [square, cupOmitting, Canon.CupI.pairSum, Pi.zero_apply]
  refine Finset.sum_eq_zero fun U hU => ?_
  have hU' := (Finset.mem_powersetCard.1 hU).2
  interval_cases n
  · have := hU' ▸ U.card_le_univ
    simp at this
  · rw [(Finset.card_eq_iff_eq_univ U).1 (by rw [hU', Fintype.card_fin]),
      show Canon.CupI.part (Finset.univ : Finset (Fin 4)) true = Finset.univ by decide]
    exact mul_eq_zero_of_right _ (dif_neg (by simp))

/-- **The second Steenrod square of relative classes.** It is the official one. -/
theorem relativeClassesEquiv_squareClass (S : Set X) {m : ℕ} (h : m = n + 2)
    (x : Classes {S} n) :
    relativeClassesEquiv m S (squareClass {S} h x) =
      steenrodSq 2 S h.symm (relativeClassesEquiv n S x) := by
  subst h
  obtain ⟨f, hf, rfl⟩ := classMk_surjective x
  rw [squareClass_classMk]
  rcases lt_or_ge n 2 with hn | hn
  · rw [steenrodSq_eq_zero_of_lt S _ hn, LinearMap.zero_apply,
      (classMk_eq_zero hf.square).2 (by rw [square_eq_zero_of_lt hn]; exact .zero), map_zero]
  · refine congrArg Submodule.Quotient.mk (Subtype.ext ((cochainEquiv X (n + 2)).symm.injective ?_))
    refine ((cochainEquiv X (n + 2)).symm_apply_apply (square f)).trans ?_
    exact cupOmitting_toOtherCochain (i := n - 2) (by omega) (cochainEquiv X n f)
      (cochainEquiv X n f)

/-- **The second Steenrod square of a based space.** The reduced cohomology modulo two of a based
space in the degrees `n ≥ 0` is the official cohomology relative to the base point, and the second
Steenrod square is the official one. In negative degrees the reduced cohomology is zero. -/
theorem exists_linearEquiv_steenrodSqTwo (x₀ : X) :
    ∃ e : ∀ n : ℕ, reducedCohomologyModTwo X x₀ n ≃ₗ[ZMod 2]
        relativeCohomology (ZMod 2) X (ZMod 2) {x₀} n,
      (∀ (n : ℕ) (f : modTwoCocycles X x₀ n) (φ : relativeCocycles (ZMod 2) X (ZMod 2) {x₀} n),
        cochainEquiv X n f = φ → e n (Submodule.Quotient.mk f) = Submodule.Quotient.mk φ) ∧
      ∀ (a b : ℕ) (h : a + 2 = b) (h' : (b : ℤ) = a + 2) (x : reducedCohomologyModTwo X x₀ a),
        e b (steenrodSqTwo X x₀ h' x) = steenrodSq 2 {x₀} h (e a x) := by
  refine ⟨fun n => (pointClasses X x₀ n).symm.trans (relativeClassesEquiv n {x₀}),
    fun n f φ hφ => ?_, fun a b h h' x => ?_⟩
  · exact congrArg Submodule.Quotient.mk (Subtype.ext hφ)
  · obtain ⟨y, rfl⟩ := (pointClasses X x₀ a).surjective x
    rw [← pointClasses_squareClass h.symm h']
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact relativeClassesEquiv_squareClass {x₀} h.symm y

end Published3.Links.ModTwoClasses
