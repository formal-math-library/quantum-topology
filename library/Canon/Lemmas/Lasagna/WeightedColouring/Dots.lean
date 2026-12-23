/-
Dots in the lasagna algebras of weighted colourings.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringCap
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapValue
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapDegree
import Canon.Lemmas.Lasagna.WeightedColouring.Cable

/-!
# Dots in the lasagna algebras of weighted colourings

A sphere with an input ball takes a class of the round unknot to the sum of its values at the
constant colourings with their weights.  So the classes of the dots are those for which this sum is
`1`.

## Main results

* `Lasagna.ColourWeights.weightedSum_cap`: the value of a sphere.
* `Lasagna.ColourWeights.isDot_iff`: the dots.
* `Lasagna.ColourWeights.sphereValue_eq_zero`: labels of other degrees have the value `0`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set AlgebraicTopology StatementNotions
open FloerLinks.ColouringTheory

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The surface of a cap is connected. -/
theorem Diagram.IsCap.connectedSpace {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink}
    (hE : E.IsCap) : ConnectedSpace E.surface.carrier := by
  obtain ⟨p, hp⟩ := isPreconnected_roundUnknot.2
  obtain ⟨hmeet, hcar⟩ := hE
  have hS : IsPreconnected {x : E4 | ‖x‖ = 1 / 2 ∧ x 3 = 0} := by
    have e : {x : E4 | ‖x‖ = 1 / 2 ∧ x 3 = 0} =
        (fun y : EuclideanSpace ℝ (Fin 3) => (!₂[y 0, y 1, y 2, 0] : E4)) '' sphere 0 (1 / 2) := by
      ext x
      simp only [mem_ofPred_eq, mem_image, mem_sphere_zero_iff_norm]
      constructor
      · rintro ⟨hx, h3⟩
        refine ⟨!₂[x 0, x 1, x 2], ?_, ?_⟩
        · rw [← hx, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_three, Fin.sum_univ_four, h3]
        · ext j
          fin_cases j <;> simp [h3]
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, by simp⟩
        rw [← hy, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three, Fin.sum_univ_four]
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    rw [e]
    refine (isPreconnected_sphere hrank _ _).image _ (Continuous.continuousOn ?_)
    fun_prop
  have hcl : IsClosed {x : E4 | ‖x‖ = 1 / 2 ∧ x 3 = 0} :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hpre := isPreconnected_inter_carrier E () isPreconnected_roundUnknot.1
    isPreconnected_roundUnknot.2 hS hcl subset_rfl inter_subset_right hcar
  rw [inter_eq_right.2 (hcar.subset.trans sdiff_subset)] at hpre
  have := Subtype.preconnectedSpace hpre
  exact ⟨⟨_, mapsTo_inp E () hp⟩⟩

namespace ColourWeights

variable {C R : Type} [Fintype C] [CommRing R] {N : ℕ} (w : ColourWeights C R N)

/-- The weight of a colouring of a connected surface is a power of that of its colour. -/
theorem total_of_connectedSpace (S : Surface (𝓡 4) E4) [ConnectedSpace S.carrier]
    (f : LocallyConstant S.carrier C) (x : S.carrier) :
    w.total f = w.weight (f x) ^ eulerCharacteristic S.carrier := by
  have hne : ∀ c, c ≠ f x → eulerCharacteristic (f ⁻¹' {c}) = 0 := fun c hc =>
    have : IsEmpty (f ⁻¹' {c}) := ⟨fun y => hc
      (y.2.symm.trans (f.isLocallyConstant.apply_eq_of_preconnectedSpace _ _))⟩
    eulerCharacteristic_of_isEmpty
  have hone : eulerCharacteristic (f ⁻¹' {f x}) = eulerCharacteristic S.carrier :=
    (Finset.sum_eq_single (f x) (fun c _ hc => hne c hc)
      fun h => absurd (Finset.mem_univ _) h).symm.trans (sum_eulerCharacteristic S f)
  refine (Finset.prod_eq_single (f x) (fun c _ hc => by rw [hne c hc, zpow_zero])
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  rw [hone]

/-- The value of a sphere with an input ball at a function on the colourings of the round unknot. -/
def sphereValue (u : LocallyConstant roundUnknot.carrier C → R) : R :=
  ∑ y, (w.weight y : R) * u (LocallyConstant.const _ y)

/-- **A sphere with an input ball** has the weighted sum of the values at the constant
colourings. -/
theorem weightedSum_cap {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink} (hE : E.IsCap)
    (u : LocallyConstant roundUnknot.carrier C → R)
    (c : LocallyConstant emptySphereLink.carrier C) :
    w.weightedSum E (fun _ => u) c = w.sphereValue u := by
  obtain ⟨p, hp⟩ := isPreconnected_roundUnknot.2
  have := hE.connectedSpace
  refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_)
    (stateSum_of_connectedSpace E (fun κ => (w.weight (κ ⟨p, hp⟩) : R) * u κ) c)
  rw [w.total_of_connectedSpace E.surface f ⟨_, mapsTo_inp E () hp⟩, hE.eulerCharacteristic_eq_one,
    zpow_one, Fintype.prod_unique, Fintype.prod_unique]
  rfl

/-- The empty surface has the value `1`. -/
theorem weightedSum_of_isEmpty
    (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink)
    (hZ : Z.surface.carrier = ∅)
    (u : ∀ e : Empty, LocallyConstant (e.elim : SphereLink).carrier C → R)
    (c : LocallyConstant emptySphereLink.carrier C) : w.weightedSum Z u c = 1 := by
  have : IsEmpty Z.surface.carrier := isEmpty_coe_sort.2 hZ
  refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) (stateSum_of_isEmpty Z u c)
  rw [w.total_eq_one fun _ => eulerCharacteristic_of_isEmpty, Units.val_one, one_mul]

/-- **The dots** are the classes that a sphere takes to `1`. -/
theorem isDot_iff {x : w.theory.space roundUnknot (0, (N : ℤ) - 1)} :
    w.theory.IsDot x ↔ w.sphereValue (x : w.part roundUnknot (0, (N : ℤ) - 1)).1 = 1 := by
  have hE : ∀ E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink, E.IsCap → ∀ c,
      (w.evaluation E (fun _ => (0, (N : ℤ) - 1)) fun _ => x).1 c = w.sphereValue x.1 :=
    fun E hE c => (congrFun (w.coe_evaluation E _ _) c).trans (w.weightedSum_cap hE _ c)
  have hZ : ∀ Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink,
      Z.surface.carrier = ∅ → ∀ c, (w.evaluation Z (fun e => e.elim) fun e => e.elim).1 c = 1 :=
    fun Z hZ c => (congrFun (w.coe_evaluation Z _ _) c).trans (w.weightedSum_of_isEmpty Z hZ _ c)
  constructor
  · intro h
    obtain ⟨E, hcap, -⟩ := CapDiagram.exists_cap
    obtain ⟨_⟩ := nonempty_unique_colouring (C := C) emptySphereLink.carrier
    have h' := (w.coe_eq_of_of_eq (h E hcap Diagram.noBalls Diagram.noBalls_carrier)).1
    exact (hE E hcap default).symm.trans ((congrFun h' default).trans (hZ _ rfl default))
  · intro h E hcap Z hempty
    have : IsEmpty Z.surface.carrier := isEmpty_coe_sort.2 hempty
    refine w.of_eq_of_coe_eq ?_ (funext fun c => (hE E hcap c).trans (h.trans (hZ Z hempty c).symm))
    simp [Surface.degree, hcap.eulerCharacteristic_eq_one, eulerCharacteristic_of_isEmpty]

/-- Labels of the round unknot have the value `0` on a sphere, unless the degree of the sphere
allows another. -/
theorem sphereValue_eq_zero [IsDomain R] {p : ℤ × ℤ}
    (hp : w.root ^ (p.2 + (1 - (N : ℤ))) ≠ 1) (y : w.part roundUnknot p) :
    w.sphereValue y.1 = 0 := by
  have h : w.sphereValue y.1 = (w.root ^ (p.2 + (1 - (N : ℤ))) : Rˣ) * w.sphereValue y.1 := by
    rw [sphereValue, Finset.mul_sum]
    refine (Equiv.sum_comp w.turn fun c =>
      (w.weight c : R) * y.1 (LocallyConstant.const _ c)).symm.trans
      (Finset.sum_congr rfl fun c _ => ?_)
    have hy : y.1 (LocallyConstant.const _ (w.turn c)) = (w.root ^ p.2 : Rˣ) *
        y.1 (LocallyConstant.const _ c) := y.2.2 (LocallyConstant.const _ c)
    rw [hy, w.weight_turn, zpow_add]
    push_cast
    ring
  have h' : ((w.root ^ (p.2 + (1 - (N : ℤ))) : Rˣ) - 1 : R) * w.sphereValue y.1 = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.1 h').resolve_left fun h0 => hp (Units.ext (sub_eq_zero.1 h0))

end ColourWeights

end Lasagna

end
