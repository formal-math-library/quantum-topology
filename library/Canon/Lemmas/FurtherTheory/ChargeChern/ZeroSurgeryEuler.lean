/-
The Chern classes of all Euler structures of the surgery framed by zero on the unknot.
-/
import Canon.Lemmas.FurtherTheory.ChargeChern.ClosedAction
import Canon.Lemmas.FurtherTheory.ChargeChern.StructureDegree

/-!
# Chern classes on the surgery framed by zero

On the manifold obtained by surgery along the great circle framed by `0` the Euler structures are
told apart by a degree, and first homology by the angle.  A class `c` carries a structure of
degree `d` to the one of degree `d + α c`, and the Chern class of a structure of degree `d` is the
one class on which the angle takes the value `2 d`.

## Main results

* `FurtherTheory.ChargeChern.exists_degree_isEulerChernClass_iff`
* `FurtherTheory.ChargeChern.existsUnique_isEulerChernClass_zeroSurgery`
* `FurtherTheory.ChargeChern.existsUnique_homologyAction_zeroSurgery`
* `FurtherTheory.ChargeChern.existsUnique_isEulerChernClass_two_zsmul`
-/

open scoped Manifold ContDiff
open Set Metric AlgebraicTopology SmoothEulerStructure

noncomputable section

namespace FurtherTheory.ChargeChern

open Knot.SphereTube Manifold3.UnknotSurgery Manifold3.IsChargeStructure IsEulerChernClass

variable {M : Type} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ}

/-- **The action of first homology moves the degree**, and the Chern class is twice the degree. -/
theorem exists_degree_isEulerChernClass_iff
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    {f : C(M, Circle)}
    (hf : ∀ y ∈ greatCircle.complement,
      (f (φ y) : ℂ) = phase (wCoord (y : EuclideanSpace ℝ (Fin 4))))
    (hα : IsWindingHom (fun x => (f x : ℂ)) α) :
    ∃ D : SmoothEulerStructure (𝓡 3) M → ℤ, Function.Injective D ∧
      (∀ c s t, HomologyAction c s t ↔ α c = D t - D s) ∧
      (∀ o' σ c, IsEulerChernClass o' σ c ↔ α c = 2 * D σ) ∧
      ∀ (k : Fin 1 → ℤ) (σ : SmoothEulerStructure (𝓡 3) M),
        Manifold3.IsChargeStructure o (tube 0) φ k σ → k 0 = 2 * D σ + 1 := by
  obtain ⟨μ, hμ⟩ := exists_meridian hφ
  obtain ⟨D, hinj, hneg, htwist, hcharge⟩ := exists_structureDegree hφ hf hα
  have hact : ∀ c s t, HomologyAction c s t ↔ α c = D t - D s := by
    refine fun c s t => ⟨fun h => ?_, fun h => ?_⟩
    · refine h.induct (motive := fun c t => α c = D t - D s) (by rw [map_zero, sub_self]) ?_
      intro c g l V γ u v hu hv hγ hg huv ih
      rw [map_add, ih, htwist l V γ u v hu hv hγ huv, hg]
      omega
    · obtain ⟨l, V, γ, hγ, hval⟩ := exists_knot_of_winding hφ hf hα (D t - D s)
      obtain ⟨u, v, hu, hv, rfl, huv⟩ := Manifold3.ZeroSurgery.exists_twist V s
      have h1 := htwist l V γ u v hu hv hγ huv
      rw [show t = SmoothEulerStructure.mk v hv from hinj (by omega)]
      exact .of_isTwistOn V hu hv hγ (windingHom_injective hφ hf hα hμ (hval.trans h.symm)) huv
  refine ⟨D, hinj, hact, fun o' σ c => ?_, hcharge⟩
  have := hφ.compactSpace_and_metrizableSpace.1
  obtain ⟨⟨w, hw⟩, rfl⟩ := Quotient.exists_rep σ
  refine (isEulerChernClass_mk_iff hw).trans ?_
  rw [hact, hneg w hw, sub_neg_eq_add, ← two_mul]
  rfl

/-- **Every structure of the surgery framed by `0` has exactly one Chern class.** -/
theorem existsUnique_isEulerChernClass_zeroSurgery
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    (o' : Manifold.Orientation (𝓡 3) M) (σ : SmoothEulerStructure (𝓡 3) M) :
    ∃! c, IsEulerChernClass o' σ c := by
  obtain ⟨f, α, hf, hα⟩ := exists_angle hφ
  obtain ⟨μ, hμ⟩ := exists_meridian hφ
  obtain ⟨D, -, -, hD, -⟩ := exists_degree_isEulerChernClass_iff hφ hf hα
  obtain ⟨-, -, γ, -, hval⟩ := exists_knot_of_winding hφ hf hα (2 * D σ)
  exact ⟨_, (hD o' σ _).2 hval, fun c hc =>
    windingHom_injective hφ hf hα hμ (((hD o' σ c).1 hc).trans hval.symm)⟩

/-- **The action is free and transitive** on the structures of the surgery framed by `0`. -/
theorem existsUnique_homologyAction_zeroSurgery
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    (s t : SmoothEulerStructure (𝓡 3) M) : ∃! c, HomologyAction c s t := by
  obtain ⟨f, α, hf, hα⟩ := exists_angle hφ
  obtain ⟨μ, hμ⟩ := exists_meridian hφ
  obtain ⟨D, -, hD, -, -⟩ := exists_degree_isEulerChernClass_iff hφ hf hα
  obtain ⟨-, -, γ, -, hval⟩ := exists_knot_of_winding hφ hf hα (D t - D s)
  exact ⟨_, (hD _ s t).2 hval, fun c hc =>
    windingHom_injective hφ hf hα hμ (((hD c s t).1 hc).trans hval.symm)⟩

/-- **The Chern classes of the surgery framed by `0` are the even classes**, each of one
structure. -/
theorem existsUnique_isEulerChernClass_two_zsmul
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    (o' : Manifold.Orientation (𝓡 3) M) (e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :
    ∃! σ, IsEulerChernClass o' σ ((2 : ℤ) • e) := by
  obtain ⟨f, α, hf, hα⟩ := exists_angle hφ
  obtain ⟨D, hinj, hD, hc, hk⟩ := exists_degree_isEulerChernClass_iff hφ hf hα
  have he : α ((2 : ℤ) • e) = 2 * α e := map_zsmul α 2 e
  obtain ⟨s, hs⟩ := Manifold3.UnknotCharge.exists_isChargeStructure_zero_one hφ
  obtain ⟨l, V, γ, hγ, hval⟩ := exists_knot_of_winding hφ hf hα (α e)
  obtain ⟨u, v, hu, hv, rfl, huv⟩ := Manifold3.ZeroSurgery.exists_twist V s
  have h1 := (hD _ _ _).1 (.of_isTwistOn V hu hv hγ rfl huv)
  have h2 := hk _ _ hs
  refine ⟨SmoothEulerStructure.mk v hv, (hc _ _ _).2 ?_, fun t ht => hinj ?_⟩
  · omega
  · have := (hc _ _ _).1 ht
    omega

end FurtherTheory.ChargeChern
