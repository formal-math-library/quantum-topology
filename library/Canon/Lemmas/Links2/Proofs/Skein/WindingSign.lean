import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Links2.Proofs.FramedLink.Cores
import Canon.Lemmas.Links2.Proofs.FramedLink.Stack
import Canon.Lemmas.Links2.Proofs.Skein.StackingProduct
import Canon.Other.Proofs.Lemmas.Skein.WindingGrading
import Canon.Published2.SkeinSignAction

/-!
# Signs of winding numbers and the first cohomology with two elements

A map of a connected surface to the circle has a winding number on each closed curve. Its parity is
a class in the first cohomology of the surface with coefficients `ℤ/2`, and multiplying each link by
the sign of its winding is the action of this class on the skein algebra.

## Main results

* `Published2.Links.SkeinAlgebra.windingCharacter`: the parity of the winding number.
* `Published2.Links.SkeinAlgebra.kauffmanBracketEquiv_windingEquiv`: its action multiplies each link
  by the sign of its winding.
-/

open Function Real
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinAlgebra

open Skein.OtherBridge SkeinBoundary

section Character

variable {X : Type*} [TopologicalSpace X]

/-- The parity of the winding number under a map to the circle, as a character of the fundamental
group. -/
def windingCharacter (p : C(X, Circle)) (x : X) : FundamentalGroup X x →* ℤˣ :=
  (zpowersHom ℤˣ (-1)).comp
    ((Circle.fundamentalGroupEquiv (p x)).toMonoidHom.comp (FundamentalGroup.map p x))

/-- On a closed curve the character is the sign of the winding number. -/
theorem windingCharacter_eq_loopSign (p : C(X, Circle)) {x : X} {g : FundamentalGroup X x}
    {γ : C(Circle, X)} (h : g.RepresentsLoop γ) :
    windingCharacter p x g = Canon.loopSign fun t => p (γ (Circle.exp (2 * π * t))) := by
  obtain ⟨q, hq⟩ := h.map p
  obtain ⟨θ, k, hθ, hl, hk⟩ := Canon.exists_angle
    (g := fun t => p (γ (Circle.exp (2 * π * t)))) (by fun_prop) fun t => by
      simp only [mul_add, mul_one, Circle.periodic_exp _]
  rw [Canon.loopSign_eq_negOnePow (Canon.hasLogShift_of_angle hθ hl hk)]
  have key : Circle.fundamentalGroupEquiv (p x) (FundamentalGroup.map p x g) =
      Multiplicative.ofAdd k := by
    rw [← Circle.fundamentalGroupEquiv_mulEquivOfPath q, hq]
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun t => θ t, by fun_prop⟩
      (fun t => hl t) k).2 ?_
    simpa using hk 0
  exact (congrArg (zpowersHom ℤˣ (-1)) key).trans rfl

end Character

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] [ConnectedSpace F] {p : F → Circle}
  (hp : MDifferentiable I 𝓘(ℝ, ℂ) fun x => (p x : ℂ))
  (o : Canon.ManifoldOrientation I F) (hF : Module.finrank ℝ E = 2)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The automorphism by the parity of winding** under a map of a connected surface to the circle
is the action of the class in the first cohomology that is the parity of the winding number. -/
theorem kauffmanBracketEquiv_windingEquiv (x : F) (y : Canon.SkeinAlgebra o R A) :
    kauffmanBracketEquiv o hF R A (Canon.SkeinAlgebra.windingEquiv hp o R A y) =
      Published2.SkeinAlgebra.signAction (Manifold.Orientation.ofOther o) R A x
        (windingCharacter ⟨p, Topology.IsInducing.subtypeVal.continuous_iff.2 hp.continuous⟩ x)
        (kauffmanBracketEquiv o hF R A y) := by
  have : PathConnectedSpace F := ChartedSpace.pathConnectedSpace_of_modelWithCorners I F
  let e : Canon.SkeinAlgebra o R A ≃ₐ[R] Skein.SkeinAlgebra (Manifold.Orientation.ofOther o) R A :=
    SkeinBoundary.algebraEquiv (Manifold.Orientation.ofOther o) hF R A
  let φ := Published2.SkeinAlgebra.signAction (Manifold.Orientation.ofOther o) R A x
    (windingCharacter ⟨p, Topology.IsInducing.subtypeVal.continuous_iff.2 hp.continuous⟩ x)
  show e (Canon.SkeinAlgebra.windingEquiv hp o R A y) = φ (e y)
  induction y using Canon.SkeinAlgebra.induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r K =>
  simp only [map_smul]
  congr 1
  obtain ⟨L, hL, h⟩ := SkeinBoundary.exists_mk_eq (Manifold.Orientation.ofOther o) R A K
  have h' : Canon.SkeinAlgebra.mk o R A K = Canon.SkeinAlgebra.mk o R A L := h
  obtain ⟨U, hU⟩ := Published2.Links.FramedLink.exists_thickens_iff.2 (isInterior_map
    contMDiff_fromThickening fromThickening_injective
    (isOrientationPreserving_fromThickening (Manifold.Orientation.ofOther o))
    injective_mfderiv_fromThickening hL)
  have hU' := hU.linkClass_eq
  obtain ⟨b, hb, hb', hbL⟩ := hU
  have h1 : e (Canon.SkeinAlgebra.mk o R A L) =
      Skein.SkeinModule.mk (Skein.thickenedOrientation (Manifold.Orientation.ofOther o)) R A U :=
    algebraEquiv_mk (Manifold.Orientation.ofOther o) hF R A hL hU'
  choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x
    (ContinuousMap.fst.comp (hb.coreLoop i))
  rw [h', h1, Canon.SkeinAlgebra.windingEquiv_mk, map_smul, h1]
  refine Eq.trans ?_ (Published2.SkeinAlgebra.signAction_mk _ R A _
    (Skein.FramedLink.hasCores_coreLoop hb hb') hγ).symm
  rw [Int.cast_smul_eq_zsmul, ← Units.smul_def]
  refine congrArg (· • _) (Finset.prod_congr rfl fun i _ => ?_)
  rw [windingCharacter_eq_loopSign _ (hγ i)]
  refine congrArg Canon.loopSign (funext fun t => congrArg p ?_)
  exact (congrArg Prod.fst ((hb.coreLoop_exp i t).trans
    (congrArg Bundle.TotalSpace.proj (hbL i t)))).symm

/-- The linear map that multiplies each link by the sign of its winding is the same action. -/
theorem kauffmanBracketEquiv_windingMap (x : F) (y : Canon.SkeinAlgebra o R A) :
    kauffmanBracketEquiv o hF R A (Canon.SkeinAlgebra.windingMap hp o R A y) =
      Published2.SkeinAlgebra.signAction (Manifold.Orientation.ofOther o) R A x
        (windingCharacter ⟨p, Topology.IsInducing.subtypeVal.continuous_iff.2 hp.continuous⟩ x)
        (kauffmanBracketEquiv o hF R A y) :=
  kauffmanBracketEquiv_windingEquiv hp o hF R A x y

end Published2.Links.SkeinAlgebra
