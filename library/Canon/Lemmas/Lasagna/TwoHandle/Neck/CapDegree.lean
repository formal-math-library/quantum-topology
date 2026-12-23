/-
The bidegree of a cap.
-/
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapBall
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapSurface
import Canon.Lemmas.Lasagna.TwoHandle.Value
import Canon.Lemmas.SingularHomology.EulerUniverse

/-!
# Caps are discs

The surface of a cap is a closed disc, so it lowers the quantum degree by `N - 1`, and a theory in
which the empty link has nothing in negative quantum degree kills the labels below the top one.

## Main results

* `Lasagna.Diagram.IsCap.eulerCharacteristic_eq_one`: the surface of a cap has `χ = 1`.
* `Lasagna.Theory.IsNeckCutting.evaluate_cap_eq_zero`: the low labels of a cap give zero.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

open CapChart

/-- The surface of a cap is a disc. -/
theorem Diagram.IsCap.eulerCharacteristic_eq_one
    {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink} (hE : E.IsCap) :
    AlgebraicTopology.eulerCharacteristic E.surface.carrier = 1 := by
  obtain ⟨_, r₀, hr₀, -, hF⟩ := exists_straightened (E.ball ()) hE.1 (E.image_subset' ())
  have hr : 0 < min 1 r₀ := lt_min one_pos hr₀
  obtain ⟨F, -, -, -, hFS, hFφ⟩ := hF (min 1 r₀) ⟨hr, min_le_right _ _⟩
  have e : F '' E.surface.carrier = discMap (min 1 r₀) '' closedBall (0 : E2) 1 := by
    have hS : F '' smallSphere = smallSphere :=
      subset_antisymm (image_subset_iff.2 fun x hx => (hFS x).2 hx) fun x hx =>
        ⟨F.symm x, (hFS _).1 (by rwa [F.apply_symm_apply]), F.apply_symm_apply x⟩
    rw [image_discMap_closedBall hr (min_le_left _ _), hE.2]
    show F '' (smallSphere \ _) = _
    rw [image_sdiff (f := ⇑F) F.injective, hS, image_image]
    exact congrArg _ (image_congr fun p hp => hFφ p (ball_subset_closedBall hp))
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hemb : Topology.IsEmbedding ((closedBall (0 : E2) 1).domRestrict (discMap (min 1 r₀))) :=
    ((contDiff_discMap hr).continuous.comp continuous_subtype_val).isClosedEmbedding
      (fun y y' h => Subtype.ext (LeftInverse.injective (discInv_discMap hr) h)) |>.isEmbedding
  have : ContractibleSpace (closedBall (0 : E2) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  refine (AlgebraicTopology.eulerCharacteristic_congr ?_).trans
    (BordismB.eulerCharacteristic_eq_one_of_contractibleSpace (closedBall (0 : E2) 1))
  exact (F.toHomeomorph.image E.surface.carrier).trans
    ((Homeomorph.setCongr (e.trans (range_domRestrict _ _).symm)).trans hemb.toHomeomorph.symm)

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}

/-- A label of bidegree `(0, j)` with `j < N - 1` gives a cap the value zero. -/
theorem Theory.IsNeckCutting.evaluate_cap_eq_zero (hA : A.IsNeckCutting)
    {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink} (hE : E.IsCap) {p : ℤ × ℤ}
    (hp : p.2 < (N : ℤ) - 1) (y : A.space roundUnknot p) :
    A.evaluate E (fun _ => p) (fun _ => y) = 0 := by
  refine hA.eq_zero_of_neg _ _ ?_
  simp [Surface.degree, hE.eulerCharacteristic_eq_one]
  omega

end Lasagna

end
