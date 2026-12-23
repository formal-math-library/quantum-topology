import Canon.Agreement.Braid.ArtinPresentation
import Canon.Lemmas.ConfigurationSpace.StandardLoops
import Canon.Published3.ConfigurationSpace.FadellNeuwirth

/-!
# Configurations of points of the plane in Artin's theorem

The proof that the braid group is the fundamental group of the unordered configurations of `n`
points of the plane has its own fibre inclusion, its own action of the permutations and its own
homomorphism from the presented braid group to the loops. They agree with the official notions.

## Main results

* `Published3.Links.PlaneLoops.fibreMap_eq`: the fibre inclusion over the points `0, …, n - 1`.
* `Published3.Links.PlaneLoops.smul_eq_permAction`: the action of the permutations.
* `Published3.Links.PlaneLoops.toLoops_eq`: the homomorphism to the loops.
-/

noncomputable section

open MulOpposite
open Braid (BraidGroup ConfigBraidGroup halfTwistClass halfTwistLoop halfTwistPoints planeBase)
open ConfigurationSpace (basePoint toLoops toPunctures)

namespace Published3.Links.PlaneLoops

variable {n : ℕ}

/-- The plane without the points `0, …, n - 1` is the complement of the points of the standard
configuration. -/
def pointsHomeomorph (n : ℕ) : PuncturedPlane.Points n ≃ₜ
    {w : ℂ // ∀ k, (_root_.ConfigurationSpace.standard n).1 k ≠ w} :=
  (Homeomorph.refl ℂ).subtype fun _ =>
    ⟨fun h k => (h k k.isLt).symm, fun h k hk => (h ⟨k, hk⟩).symm⟩

/-- **The fibre inclusion.** The inclusion of the plane without the points `0, …, n - 1` in the
configurations of `n + 1` points is the official inclusion of the fibre over `(0, …, n - 1)`. -/
theorem fibreMap_eq (n : ℕ) : _root_.ConfigurationSpace.fibreMap n =
    (ConfigurationSpace.fibreInclusion (_root_.ConfigurationSpace.standard n)).comp
      (pointsHomeomorph n : C(PuncturedPlane.Points n, _)) :=
  rfl

/-- **The action of the permutations.** The two actions of the permutations of the labels on the
ordered configurations are equal. -/
theorem smul_eq_permAction {I M : Type*} [TopologicalSpace M] (σ : Equiv.Perm I)
    (w : TopCat.configurationSpace I M) :
    UnorderedConfigurationSpace.permAction.toSMul.smul σ w =
      ConfigurationSpace.permAction I M σ w :=
  rfl

/-- The affine bijection `z ↦ 2 z / (n + 1) - 1` of the plane, applied to the points of a
configuration. -/
def affine (n : ℕ) :
    UnorderedConfigurationSpace (Fin n) ℂ ≃ₜ UnorderedConfigurationSpace (Fin n) ℂ :=
  UnorderedConfigurationSpace.congrHomeomorph (toPunctures n)

/-- The affine bijection carries the configuration `{1, …, n}` to the punctures of the unit
disc. -/
theorem affine_planeBase (n : ℕ) : affine n (planeBase n) = basePoint n :=
  _root_.ConfigurationSpace.congrHomeomorph_natTuple

/-- The affine bijection carries loops of configurations at `{1, …, n}` to loops at the punctures
of the unit disc. -/
def affineLoops (n : ℕ) :
    FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (planeBase n) ≃*
      FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n) :=
  MulEquiv.ofBijective (FundamentalGroup.mapOfEq (affine n : C(_, _)) (affine_planeBase n))
    ((affine n).bijective_mapOfEq (affine_planeBase n))

/-- The affine bijection carries the official half twists to the loops of the generators. -/
theorem affineLoops_halfTwistClass (j : Fin (n - 1)) :
    affineLoops n (halfTwistClass j).unop = toLoops n (BraidGroup.σ j) := by
  rw [_root_.ConfigurationSpace.toLoops_σ]
  refine (FundamentalGroup.mapOfEq_apply _ (affine_planeBase n) _).trans
    (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_)))
  refine congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun k => ?_))
  refine Eq.trans (congrArg (toPunctures n) ?_)
    (_root_.ConfigurationSpace.toPunctures_halfTurnPoint j k t)
  change halfTwistPoints j t k = _root_.ConfigurationSpace.halfTurnPoint j k t
  rw [halfTwistPoints, _root_.ConfigurationSpace.halfTurnPoint, Braid.slot, Braid.slot]
  split_ifs <;> ring

/-- Reading a braid word backwards: the anti-automorphism of the braid group that fixes the
generators. -/
def reverse (n : ℕ) : BraidGroup n →* (BraidGroup n)ᵐᵒᵖ :=
  BraidGroup.lift (fun i => op (BraidGroup.σ i))
    (fun i j h => unop_injective (by simpa using (BraidGroup.σ_comm h).symm))
    (fun i j h => unop_injective (by simpa [mul_assoc] using BraidGroup.σ_braid h))

/-- **The homomorphism to the loops.** Let `e` be the official isomorphism from the presented braid
group to the loops at `{1, …, n}`, which sends the generators to the half twists. Loops compose in
the opposite order on the two sides, so the homomorphism of the proof sends a braid to the loop that
`e` gives for the braid read backwards, carried to the punctures of the disc by the affine
bijection. -/
theorem toLoops_eq {e : BraidGroup n ≃* ConfigBraidGroup n}
    (he : RefAgreement.Braid.IsHalfTwistIso e) (b : BraidGroup n) :
    toLoops n b = affineLoops n (e (reverse n b).unop).unop := by
  let f : BraidGroup n →* FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n) :=
    MonoidHom.mk' (fun b => affineLoops n (e (reverse n b).unop).unop) fun a b => by
      rw [map_mul, unop_mul, map_mul, unop_mul, map_mul]
  refine DFunLike.congr_fun (f := toLoops n) (g := f) (PresentedGroup.ext fun j => ?_) b
  refine (affineLoops_halfTwistClass j).symm.trans ?_
  change _ = affineLoops n (e (reverse n (BraidGroup.σ j)).unop).unop
  rw [reverse, BraidGroup.lift_σ, unop_op, he j]

end Published3.Links.PlaneLoops
