/-
Framed necks of genus two with charts in the Euclidean space.
-/
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Layer
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.OddNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SheetMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.NeckSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.EuclideanCharts

/-!
# Framed necks over the product of a circle and a surface

## Main results

* `FurtherProofs.PropertyP.RootData.exists_isFramedNeck`: the covering of the product of a circle
  and a closed surface of genus two is a framed neck.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Function Bruschlinsky

noncomputable section

namespace FurtherProofs.PropertyP.RootData

variable {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] [IsManifold (𝓡 2) ∞ R]

/-- **Framed necks** over the product of a circle and a surface, which gets charts in the Euclidean
space. -/
theorem exists_isFramedNeck (a : RootData (Fin 2) (Circle × R)) (o : Manifold.Orientation (𝓡 2) R)
    (hR : Surface.IsOfType R 2 0 0) {x : R} {γ : C(Circle, R)}
    (h : Odd (degree ⟨fun z => (z, x), by fun_prop⟩ (cls (a.direction 0)) *
        degree ⟨fun z => (1, γ z), by fun_prop⟩ (cls (a.direction 1)) -
      degree ⟨fun z => (z, x), by fun_prop⟩ (cls (a.direction 1)) *
        degree ⟨fun z => (1, γ z), by fun_prop⟩ (cls (a.direction 0)))) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) V)
      (_ : IsManifold (𝓡 3) ∞ V) (δ : V ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ (Circle × R))
      (b : RootData (Fin 2) V) (f : Fin 3 → (y : V) → TangentSpace (𝓡 3) y)
      (d d' : Fin 3 → Fin 2 → ℤˣ) (up low : ℝ × ℂ → b.Cover),
      (∀ i y, b.toFun i y = a.toFun i (δ y)) ∧
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ ∧
      IsFramedNeck (𝓡 3) (b.liftFrame f) pairTwist d d' up low := by
  obtain ⟨f, d, d', p, q, hf, hpq, hd, hfp⟩ := a.exists_frame_isGenusTwoNeck o hR h
  obtain ⟨V, _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_euclidean ((𝓡 1).prod (𝓡 2)) (Circle × R) (n := 3)
    (by simp)
  let b : RootData (Fin 2) V :=
    { toFun := fun i y => a.toFun i (Φ.symm y)
      continuous_toFun := fun i => (a.continuous_toFun i).comp Φ.symm.continuous
      ne_zero := fun i y => a.ne_zero i _ }
  have hb : ∀ i w, b.toFun i (Φ w) = (fun (_ : Fin 2) (_ : Circle × R) => (1 : ℂ)) i w ^ 2 *
      a.toFun i w := fun i w => by simp [b]
  have hr : ∀ i : Fin 2, Continuous ((fun (_ : Fin 2) (_ : Circle × R) => (1 : ℂ)) i) := fun _ =>
    continuous_const
  have hD := isLocalDiffeomorph_coverMap hb Φ.isLocalDiffeomorph hr
  have hDb : Bijective (coverMap hb) := ⟨injective_coverMap hb Φ.injective, range_eq_univ.1 (by
    rw [range_coverMap, EquivLike.range_eq_univ Φ, preimage_univ])⟩
  have hN := hpq.comp hD hDb (coverMap_smul hb)
  refine ⟨V, _, _, inferInstance, Φ.symm, b, Manifold.pushFrame Φ f, d, d', _, _, fun _ _ => rfl,
    Manifold.isLocalFrameOn_pushFrame Φ hf, ⟨hN, hd, b.isTwist _, fun i x hx => ?_⟩⟩
  have hx' := widePlane_subset hx
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod (𝓡 2)) p x :=
    (hpq.isSheet_up.isLocalDiffeomorphAt x hx').contMDiffAt.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) a.proj (p x) :=
    (contMDiff_proj (n := ∞) _).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) (𝓡 3) Φ (a.proj (p x)) :=
    (Φ.contMDiff _).mdifferentiableAt (by simp)
  refine (liftFrame_eq_mfderiv hN.isSheet_up (B := Φ ∘ a.proj ∘ p) (fun _ _ => rfl) hx' ?_).symm
  have h4 : f i (a.proj (p x)) = mfderiv ((𝓡 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) a.proj (p x)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod (𝓡 2)) p x (sheetBasis i)) :=
    (mfderiv_proj_liftFrame i (p x)).symm.trans (congrArg _ (hfp i x hx))
  refine (Manifold.pushFrame_apply Φ f i (a.proj (p x))).trans
    (Eq.trans (congrArg _ h4) ((mfderiv_comp_apply x h3 (h2.comp x h1) _).trans ?_).symm)
  exact congrArg _ (mfderiv_comp_apply x h2 h1 _)

end FurtherProofs.PropertyP.RootData
