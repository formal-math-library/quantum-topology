/-
Lasagna diagrams moved by isotopies of the ball that fix its sphere.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.SphereGerm
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Diagrams moved by isotopies

An isotopy of `ℝ⁴` that fixes the unit sphere carries a lasagna diagram to one with the same links
and the same value.

## Main results

* `FurtherTheory.TreeChart.exists_moved`: the moved diagram.
-/

open Set Function Filter Metric Lasagna
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {ι : Type} [Fintype ι]
  [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}

/-- A family that fixes the sphere is an isotopy of the ball. -/
theorem isBallIsotopy {O : Set R4} {Θ : ℝ → R4 → R4} (hΘ : Manifold.IsSupportedFamily O Θ)
    (hfix : ∀ t x, ‖x‖ = 1 → Θ t x = x) : IsBallIsotopy Θ where
  contDiff := hΘ.1
  map_zero := hΘ.2.1
  fix_sphere t x hx := hfix t x (mem_sphere_zero_iff_norm.1 hx)
  bijOn t := by
    have hmem : ∀ x : R4, Θ t x ∈ closedBall (0 : R4) 1 ↔ x ∈ closedBall (0 : R4) 1 := fun x => by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, le_iff_lt_or_eq, le_iff_lt_or_eq,
        norm_lt_one_iff hΘ hfix]
      refine or_congr_right ⟨fun h => ?_, fun h => by rw [hfix t x h, h]⟩
      have e : Θ t (Θ t x) = Θ t x := hfix t _ h
      rwa [(hΘ.bijective t).1 e] at h
    refine ⟨fun x hx => (hmem x).2 hx, (hΘ.bijective t).1.injOn, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := (hΘ.bijective t).2 y
    exact ⟨x, (hmem x).1 hy, rfl⟩
  bijective_fderiv t x _ := hΘ.bijective_fderiv t x

/-- **The moved diagram** has the value of the diagram. -/
theorem exists_moved (D : Lasagna.Diagram L T) {O : Set R4} {Θ : ℝ → R4 → R4}
    (hΘ : Manifold.IsSupportedFamily O Θ) (hfix : ∀ t x, ‖x‖ = 1 → Θ t x = x) :
    ∃ D' : Lasagna.Diagram L T, IsImageUnder (Θ 1) D.ball D.surface D'.ball D'.surface ∧
      D'.surface.boundary = Θ 1 '' D.surface.boundary ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  have hiso := isBallIsotopy hΘ hfix
  obtain ⟨D', hD', hb⟩ := hiso.exists_image_diagram 1 D
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let Φ : R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4 :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun x => (hinv 1 x).1
      right_inv := fun x => (hinv 1 x).2
      contMDiff_toFun := (hΘ.contDiff 1).contMDiff
      contMDiff_invFun := (hΘ'.contDiff 1).contMDiff }
  refine ⟨D', hD', hb, fun d v => ?_⟩
  refine (A.of_evaluate_eq_of_isCarriedTo D D' (f := Φ) (e := Equiv.refl _)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨hD'.2.1, hD'.2.2.1, hD'.2.2.2, fun i => ?_,
      fun i p => (hD'.1 i p (sphere_subset_closedBall p.2)).symm,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => (L i).isMappedTo_refl⟩
    (fun x => Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (show mfderiv (𝓡 4) (𝓡 4) Φ x = fderiv ℝ (Θ 1) x from mfderiv_eq_fderiv)
      (hΘ.det_fderiv_pos 1 x)) (hiso.bijOn 1).image_eq
    (fun p hp => hiso.fix_sphere 1 _ hp) fun i =>
      congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans
    (by rw [koszulSign_refl, Units.val_one, one_smul]; rfl)
  show Θ 1 '' (D.ball i).image = (D'.ball i).image
  rw [Ball.image, Ball.image, image_image]
  exact (image_congr fun p hp => hD'.1 i p hp).symm

end FurtherTheory.TreeChart

end
