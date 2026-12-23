/-
The product of the plane without two points and the surface of a neck, with two ends exchanged.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PantsCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PantsPlane

/-!
# A map to the product with cylindrical ends

The product of the plane without two points and the surface of a neck is embedded in the product
with cylindrical ends.  The map is `1 - w` near the point zero of the plane, and `-w` near infinity.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCopy.exists_pantsMap`
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The functions `1 - w` and `w` on the plane without the points `0` and `1`. -/
theorem isPlaneLabelling_pants : IsPlaneLabelling ![fun w => 1 - w, fun w => w] pants where
  contDiffOn := Fin.forall_fin_two.2 ⟨(contDiff_const.sub contDiff_id).contDiffOn, contDiffOn_id⟩
  ne_zero := Fin.forall_fin_two.2 ⟨fun _ hw => sub_ne_zero.2 (mem_pants.1 hw).2.symm,
    fun _ hw => (mem_pants.1 hw).1⟩

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- **The map to the product with cylindrical ends.** -/
theorem SurfaceNeck.IsCopy.exists_pantsMap {K : SurfaceNeck} {d : R → K} (h : K.IsCopy α n u d)
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    ∃ (b : K.planePiece isPlaneLabelling_pants → pantsPiece α hn) (φ : ℂ → ℂ), Piece.IsPart b ∧
      Piece.CarriesField b (fun x => normalField K.normal (K.planeBase isPlaneLabelling_pants x).2)
        (fun y => normalField n (pantsProj y).2) ∧
      (∀ x, ((pantsProj (b x)).1 : ℂ) = φ (K.planeBase isPlaneLabelling_pants x).1 ∧
        d (pantsProj (b x)).2 = (K.planeBase isPlaneLabelling_pants x).2) ∧
      (∀ w, ‖w‖ ≤ 1 / 2 → φ w = 1 - w) ∧ (∀ w, 6 ≤ ‖w‖ → φ w = -w) ∧
      (∀ x, 1 / 2 ≤ ‖(K.planeBase isPlaneLabelling_pants x).1‖ →
        ‖(K.planeBase isPlaneLabelling_pants x).1‖ ≤ 6 → pantsTime (pantsProj (b x)).1 < 1) ∧
      (∀ y, Real.exp (-(6 * Real.pi)) ≤ ‖((pantsProj y).1 : ℂ)‖ → y ∈ range b) ∧
      InjOn φ pants ∧ ∀ w ∈ pants, ContDiffAt ℝ ∞ φ w ∧ 0 < (planeDeriv φ w).det := by
  obtain ⟨φ, c, hφ, hφi, hφs, hc, hφc, hF, hF', hφ0, hφ6, hφt, hφr⟩ := exists_pantsPlane
  obtain ⟨m, hm, hm', hmb⟩ := K.exists_planeMap isPlaneLabelling_pants isPlaneLabelling_id hφ hφi
    hφs hc hφc (Fin.forall_fin_two.2 ⟨hF, hF'⟩)
  obtain ⟨k, hk, hk', hkb⟩ := h.exists_pantsPiece hn
  have hb : ∀ x, ((pantsProj (k (m x))).1 : ℂ) = φ (K.planeBase isPlaneLabelling_pants x).1 ∧
      d (pantsProj (k (m x))).2 = (K.planeBase isPlaneLabelling_pants x).2 := fun x => by
    rw [(hkb (m x)).1, (hkb (m x)).2, hmb]
    exact ⟨rfl, rfl⟩
  refine ⟨k ∘ m, φ, hk.comp hm, hk'.comp hm' hk hm, hb, hφ0, hφ6, fun x h1 h2 => ?_, fun y hy => ?_,
    hφi, fun w hw => ⟨(hφs w hw).contDiffAt (pants.2.mem_nhds hw), (hφc w hw).2.1⟩⟩
  · rw [Function.comp_apply, (hb x).1]
    exact hφt _ (planeBase_mem x) h1 h2
  · obtain ⟨w, hw, hwy⟩ := hφr _ (pantsProj y).1.2 hy
    obtain ⟨x, hx⟩ := exists_planeBase_eq (K := K) (h := isPlaneLabelling_pants)
      (p := (w, d (pantsProj y).2)) hw
    have h1 := hb x
    rw [hx] at h1
    have h2 : (pantsRoots α).proj (k (m x)) = (pantsRoots α).proj y :=
      Prod.ext (Subtype.ext (h1.1.trans hwy)) (h.bijective.1 h1.2)
    obtain ⟨g, hg⟩ := RootData.proj_eq_iff.1 h2
    exact ⟨g • x, ((hk.comp hm).map_smul g x).trans hg⟩

end FurtherProofs.PropertyP
