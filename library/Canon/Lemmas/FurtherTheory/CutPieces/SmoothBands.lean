/-
Disjoint open annuli in a smooth surface are made smooth together by a homeomorphism.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.PlaneSmoothing
import Canon.Lemmas.Topology.CylinderPlane

/-!
# Smoothing disjoint annuli

## Main results

* `FurtherTheory.CutPieces.isOpenEmbedding_domRestrict_toCylinder`: an annulus read in the plane.
* `FurtherTheory.CutPieces.exists_homeomorph_localDiffeomorphAt`: the homeomorphism.
-/

open Set Function Topology Homeomorph
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.CutPieces

/-- An open annulus, read in the plane without the origin, is an open embedding. -/
theorem isOpenEmbedding_domRestrict_toCylinder {X : Type*} [TopologicalSpace X]
    {b : Circle × ℝ → X} (hb : IsOpenEmbedding b) :
    IsOpenEmbedding (({0}ᶜ : Set ℂ).domRestrict fun w => b (toCylinder w)) := by
  let e : ({0}ᶜ : Set ℂ) ≃ₜ Circle × ℝ :=
    { toFun := fun w => toCylinder w
      invFun := fun p => ⟨toPlane p, toPlane_ne_zero p⟩
      left_inv := fun w => Subtype.ext (toPlane_toCylinder w.2)
      right_inv := fun p => toCylinder_toPlane p
      continuous_toFun := continuous_iff_continuousAt.2 fun w =>
        (continuousAt_toCylinder w.2).comp continuous_subtype_val.continuousAt
      continuous_invFun := continuous_toPlane.subtype_mk _ }
  exact hb.comp e.isOpenEmbedding

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- Finitely many disjoint open annuli in a surface are made smooth on a compact part by one
homeomorphism of the surface, which maps each of them onto itself. -/
theorem exists_homeomorph_localDiffeomorphAt {ι : Type*} [Finite ι] {b : ι → Circle × ℝ → X}
    (hb : ∀ i, IsOpenEmbedding (b i))
    (hd : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) {C : Set ℂ} (hC : IsCompact C)
    (h0 : (0 : ℂ) ∉ C) :
    ∃ F : X ≃ₜ X, (∀ i, F '' range (b i) = range (b i)) ∧ ∀ i, ∀ w ∈ C,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => F (b i (toCylinder w))) w := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ A : Finset ι, ∃ F : X ≃ₜ X, (∀ i, F '' range (b i) = range (b i)) ∧
      ∀ i ∈ A, ∀ w ∈ C,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => F (b i (toCylinder w))) w by
    obtain ⟨F, hF, hA⟩ := H Finset.univ
    exact ⟨F, hF, fun i => hA i (Finset.mem_univ i)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨.refl X, fun i => by simp, by simp⟩
  | @insert a A _ ih =>
    obtain ⟨F, hF, hA⟩ := ih
    obtain ⟨H, Q, -, -, -, -, hfix, hloc⟩ := BorderedFloer.exists_isotopy_localDiffeomorphAt
      (isOpen_compl_singleton (x := (0 : ℂ)))
      (isOpenEmbedding_domRestrict_toCylinder (F.isOpenEmbedding.comp (hb a)))
      isClosed_empty (by simp) hC fun w hw h => h0 ((mem_singleton_iff.1 h) ▸ hw)
    have hmem : ∀ i p, F (b i p) ∈ range (b i) := fun i p => hF i ▸ ⟨_, mem_range_self p, rfl⟩
    have hout : ∀ x ∉ range (b a), H 1 x = x := fun x hx => hfix 1 x fun ⟨w, _, hw⟩ =>
      hx (hw ▸ hmem a (toCylinder w))
    have hoth : ∀ i, i ≠ a → ∀ x ∈ range (b i), H 1 x = x := fun i hi x hx =>
      hout x fun h => disjoint_left.1 (hd hi) hx h
    refine ⟨F.trans (H 1), fun i => ?_, fun i hi w hw => ?_⟩
    · rw [show ⇑(F.trans (H 1)) = ⇑(H 1) ∘ ⇑F from rfl, image_comp, hF]
      by_cases hi : i = a
      · subst hi
        have h1 : H 1 '' (range (b i))ᶜ = (range (b i))ᶜ :=
          (image_congr fun x hx => hout x hx).trans (image_id' _)
        rw [(H 1).image_compl] at h1
        exact compl_injective h1
      · exact (image_congr fun x hx => hoth i hi x hx).trans (image_id' _)
    · by_cases hia : i = a
      · subst hia
        exact hloc w (Or.inr hw)
      · have : (fun w => (F.trans (H 1)) (b i (toCylinder w))) =
            fun w => F (b i (toCylinder w)) :=
          funext fun w => hoth i hia _ (hmem i _)
        rw [this]
        exact hA i ((Finset.mem_insert.1 hi).resolve_left hia) w hw

end FurtherTheory.CutPieces

end
