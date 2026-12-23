/-
Trivialisations of isomorphic bundles over a part of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# Trivialisations of isomorphic bundles

An isomorphism of two bundles over an orbifold of dimension three makes a trivialisation of one of
them over a part of the orbifold a trivialisation of the other one.  Corresponding connections have
parallel sections over the same regions.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_trivialization`: trivialisations.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isIrreducibleOver_iff`: parallel sections.
-/

open scoped Manifold Quaternion
open TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (formMap)

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {F F' : QuaternionBundle T} {Φ : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : F.IsBundleMap F' (.refl X) Φ 1 c)
include h

/-- **Trivialisations of isomorphic bundles**: corresponding connections have the same form. -/
theorem exists_trivialization {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}
    {e : OrientedFrame o} (V : F.Trivialization e) : ∃ V' : F'.Trivialization e, ∀ a b,
      (∀ x, a x = formMap 1 (Φ x).symm (b x) + c x) → V'.connection b = V.connection a := by
  have h1 := V.isBundleMap.trans
    (h.onRegular F.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive)
  rw [OpenPartialHomeomorph.trans_refl] at h1
  refine ⟨⟨V.nonempty, fun x => (V.toFibre x).trans (Φ x.1.1), V.matrix, V.matrix_mem,
    fun x => V.potential x + formMap (V.matrix x) (V.toFibre x).symm (c x.1.1), ?_⟩,
      fun a b hab => funext₂ fun i x => ?_⟩
  · simpa using h1
  · have h2 : formMap (V.matrix x) ((V.toFibre x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x.1.1) =
        formMap (V.matrix x) (((V.toFibre x).trans (Φ x.1.1)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x.1.1) +
          formMap (V.matrix x) ((V.toFibre x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (c x.1.1) := by
      rw [hab, map_add, InstantonKnot.formMap_formMap, mul_one]
      rfl
    have h3 := congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i + V.potential x i) h2
    exact (add_left_comm _ _ _).trans ((add_comm _ _).trans h3.symm)

private theorem isIrreducibleOver {R : Set X} {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hab : ∀ x, a x = formMap 1 (Φ x).symm (b x) + c x) (ha : F.IsIrreducibleOver R a) :
    F'.IsIrreducibleOver R b := fun f hf x hx => by
  have hmul (x : X) (p q : ℍ[ℝ]) : (Φ x).symm (p * q) = (Φ x).symm p * (Φ x).symm q :=
    (Φ x).injective (by simp [h.map_mul])
  refine (Φ x).symm.map_eq_zero_iff.1 (ha (fun y => (Φ y).symm (f y)) (fun y hy => ?_) x hx)
  obtain ⟨h1, h2, h3⟩ := hf y hy
  refine ⟨h.isSmoothAt_comp (Set.mem_univ y) h1, ?_, PiLp.ext fun i => ?_⟩
  · rw [InstantonKnot.re_apply_of_map_mul (hmul y), h2]
  · have h4 := h.deriv_comp i (Set.mem_univ y) h1.isDiffAt
    have h5 := congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => (Φ y).symm (v i)) h3
    simp only [covForm_apply, PiLp.zero_apply, Ring.lie_def, map_add, map_sub, hmul, map_zero]
      at h5
    have h6 : F.covForm a (fun y => (Φ y).symm (f y)) y i = F.deriv i (fun y => (Φ y).symm (f y)) y
      + ⁅(Φ y).symm (b y i) + c y i, (Φ y).symm (f y)⁆ := by
      rw [covForm_apply, hab, PiLp.add_apply, InstantonKnot.formMap_apply_eq]
      simp [Matrix.one_apply]
    refine h6.trans (Eq.trans ?_ h5)
    have h7 : ∑ l, (1 : X → Matrix (Fin 3) (Fin 3) ℝ) y i l • F'.deriv l f y = F'.deriv i f y := by
      simp [Matrix.one_apply]
    refine (congrArg (· + _) (h4.trans (congrArg ((Φ y).symm · - _) h7))).trans ?_
    rw [Ring.lie_def, Ring.lie_def, add_mul, mul_add]
    simp only [OpenPartialHomeomorph.refl_apply, id_eq]
    abel

/-- **Parallel sections over a region** of corresponding connections. -/
theorem isIrreducibleOver_iff {R : Set X} {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hab : ∀ x, a x = formMap 1 (Φ x).symm (b x) + c x) :
    F.IsIrreducibleOver R a ↔ F'.IsIrreducibleOver R b := by
  refine ⟨h.isIrreducibleOver hab, ?_⟩
  have h1 := h.symm F.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive
  simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq, Pi.one_apply,
    inv_one] at h1
  refine isIrreducibleOver (Φ := fun x => (Φ x).symm) h1 fun x => ?_
  rw [hab, map_add, LinearIsometryEquiv.symm_symm, add_neg_cancel_right,
    InstantonKnot.formMap_formMap, mul_one]
  simp

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
