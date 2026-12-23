import Canon.Lemmas.GroupScheme.FppfLift
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The group scheme `μ_p` and its unit section

For a prime number `p` the group scheme `μ_p` of `p`-th roots of unity over a field `K` is
`Spec K[ℤ/p]`, the spectrum of the group algebra of the cyclic group of order `p` with its Hopf
algebra structure.  The unit section `Spec K ⟶ μ_p` does not lift the identity point of `μ_p`
after any flat surjective base change.  When `K` has characteristic `p`, every element `x` of
`K[ℤ/p]` satisfies `x ^ p = ε(x) ^ p`, so `μ_p` has a single point and the unit section is
surjective on the underlying spaces.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace AlgebraicGeometry.GroupScheme

variable (K : Type u) [Field K] (p : ℕ)

/-- The group scheme `μ_p = Spec K[ℤ/p]` of `p`-th roots of unity over the field `K`. -/
noncomputable def rootsOfUnityGroup : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj (op (CommHopfAlgCat.of K (AddMonoidAlgebra K (ZMod p))))

/-- In characteristic `p`, the `p`-th power of an element `x` of `K[ℤ/p]` is the constant
`ε(x) ^ p`, where `ε` is the counit: the `p`-th power map is additive and sends each group
element to `1`. -/
theorem pow_char_eq_algebraMap_counit [Fact p.Prime] [CharP K p]
    (x : AddMonoidAlgebra K (ZMod p)) :
    x ^ p = algebraMap K (AddMonoidAlgebra K (ZMod p))
      (Coalgebra.counit (R := K) (A := AddMonoidAlgebra K (ZMod p)) x ^ p) := by
  have hchar : CharP (AddMonoidAlgebra K (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap K (AddMonoidAlgebra K (ZMod p))).injective p
  induction x using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, zero_pow (Fact.out : p.Prime).ne_zero, zero_pow (Fact.out : p.Prime).ne_zero,
      map_zero]
  | add x y hx hy =>
    rw [add_pow_char, hx, hy, map_add, add_pow_char, map_add]
  | single g a =>
    rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.counit_single, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
    rfl

/-- In characteristic `p` the unit section `Spec K ⟶ μ_p` is surjective on the underlying
spaces: the kernel of the counit consists of nilpotent elements, so it is the only prime ideal
of `K[ℤ/p]`. -/
theorem surjective_unit_rootsOfUnityGroup [Fact p.Prime] [CharP K p] :
    Surjective η[(rootsOfUnityGroup K p).X].left := by
  change Surjective (Spec.map (CommRingCat.ofHom
    (Bialgebra.counitAlgHom K (AddMonoidAlgebra K (ZMod p)) :
      AddMonoidAlgebra K (ZMod p) →+* K)))
  refine ⟨fun x => ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩⟩
  have hx : x.asIdeal.IsPrime := x.isPrime
  refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
  change Coalgebra.counit (R := K) (A := AddMonoidAlgebra K (ZMod p)) a ∈ (⊥ : Ideal K) ↔
    a ∈ x.asIdeal
  rw [Ideal.mem_bot]
  have hker : ∀ b : AddMonoidAlgebra K (ZMod p),
      Coalgebra.counit (R := K) (A := AddMonoidAlgebra K (ZMod p)) b = 0 → b ∈ x.asIdeal := by
    intro b hb
    have h1 := pow_char_eq_algebraMap_counit K p b
    rw [hb, zero_pow (Fact.out : p.Prime).ne_zero, map_zero] at h1
    exact hx.mem_of_pow_mem p (h1 ▸ x.asIdeal.zero_mem)
  refine ⟨hker a, fun ha => ?_⟩
  by_contra hne
  have h2 : a - algebraMap K (AddMonoidAlgebra K (ZMod p))
      (Coalgebra.counit (R := K) (A := AddMonoidAlgebra K (ZMod p)) a) ∈ x.asIdeal := by
    refine hker _ ?_
    rw [map_sub, sub_eq_zero]
    exact (Bialgebra.counit_algebraMap (R := K) (A := AddMonoidAlgebra K (ZMod p)) _).symm
  have h3 : algebraMap K (AddMonoidAlgebra K (ZMod p))
      (Coalgebra.counit (R := K) (A := AddMonoidAlgebra K (ZMod p)) a) ∈ x.asIdeal := by
    have h4 := x.asIdeal.sub_mem ha h2
    rwa [sub_sub_cancel] at h4
  have hu : IsUnit (algebraMap K (AddMonoidAlgebra K (ZMod p))
      (Coalgebra.counit (R := K) (A := AddMonoidAlgebra K (ZMod p)) a)) :=
    (IsUnit.mk0 _ hne).map _
  exact hx.ne_top (Ideal.eq_top_of_isUnit_mem _ h3 hu)

/-- The unit section `Spec K ⟶ μ_p` does not lift the identity point of `μ_p` after any flat
surjective base change: otherwise `μ_p` would be the trivial group scheme, but the generator of
`ℤ/p` is not a constant of `K[ℤ/p]`. -/
theorem not_exists_lift_unit_rootsOfUnityGroup [Fact p.Prime] :
    ¬ ∃ (T' : Over (Spec (CommRingCat.of K))) (g : T' ⟶ (rootsOfUnityGroup K p).X)
      (b : T' ⟶ 𝟙_ (Over (Spec (CommRingCat.of K)))),
      Flat g.left ∧ Surjective g.left ∧
        g ≫ 𝟙 (rootsOfUnityGroup K p).X = b ≫ η[(rootsOfUnityGroup K p).X] := by
  intro h
  have h1 := retraction_comp_eq_id_of_exists_lift η[(rootsOfUnityGroup K p).X]
    (toUnit (rootsOfUnityGroup K p).X) (toUnit_unique _ _) h
  have h2 : (toUnit (rootsOfUnityGroup K p).X).left ≫ η[(rootsOfUnityGroup K p).X].left =
      𝟙 (rootsOfUnityGroup K p).X.left := congrArg CommaMorphism.left h1
  have h3 : Spec.map (CommRingCat.ofHom
      ((algebraMap K (AddMonoidAlgebra K (ZMod p))).comp
        (Bialgebra.counitAlgHom K (AddMonoidAlgebra K (ZMod p)) :
          AddMonoidAlgebra K (ZMod p) →+* K))) =
      Spec.map (𝟙 (CommRingCat.of (AddMonoidAlgebra K (ZMod p)))) := by
    rw [Spec.map_id]
    refine Eq.trans ?_ h2
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    congr 1
  have h4 := congrArg (fun φ => φ.hom (AddMonoidAlgebra.single (1 : ZMod p) (1 : K)))
    (Spec.map_injective h3)
  have h5 : algebraMap K (AddMonoidAlgebra K (ZMod p))
      (Coalgebra.counit (R := K) (A := AddMonoidAlgebra K (ZMod p))
        (AddMonoidAlgebra.single (1 : ZMod p) (1 : K))) =
      AddMonoidAlgebra.single (1 : ZMod p) (1 : K) := h4
  rw [AddMonoidAlgebra.counit_single] at h5
  have h6 : (AddMonoidAlgebra.single (0 : ZMod p) (1 : K) : AddMonoidAlgebra K (ZMod p)) =
      AddMonoidAlgebra.single (1 : ZMod p) (1 : K) := h5
  have h7 : (0 : ZMod p) = 1 := AddMonoidAlgebra.single_left_injective (R := K) one_ne_zero h6
  have hp : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  exact zero_ne_one h7

end AlgebraicGeometry.GroupScheme
