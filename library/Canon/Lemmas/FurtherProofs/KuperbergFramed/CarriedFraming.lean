/-
Framings carried along by an isotopy of the manifold.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.FramingHomotopyDiffeomorph
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Framings and isotopies

The end of a smooth family of diffeomorphisms which starts at the identity carries every framing to
a homotopic one.

## Main results

* `FurtherProofs.KuperbergFramed.framingHomotopic_of_family`
-/

open Manifold
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {n : ℕ} {B : Type*} [TopologicalSpace B]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) B} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace B M] [IsManifold I ∞ M] [BoundarylessManifold I M] {o : Orientation I M}
  {F G : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- The end of a smooth family of diffeomorphisms which starts at the identity carries a framing to
a homotopic framing. -/
theorem framingHomotopic_of_family {Ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Ψ p.1 p.2) (h0 : ∀ x, Ψ 0 x = x)
    (hF : IsFraming o F) (hG : ∀ p v, G (Ψ 1 p) v = mfderiv I I (Ψ 1) p (F p v)) :
    FramingHomotopic o F G := by
  have h0' : Ψ 0 = Diffeomorph.refl I M ∞ := Diffeomorph.ext h0
  choose L hL using fun t => exists_frame_map_diffeomorph (Ψ t) F
  have hsymm : Continuous fun q : ℝ × M => (Ψ q.1).symm q.2 :=
    continuous_iff_continuousAt.2 fun q =>
      (contMDiffAt_symm_family hΨ BoundarylessManifold.isInteriorPoint).continuousAt
  refine ⟨fun t => L t, ?_, fun t => hF.map_diffeomorph (Ψ t)
    (Orientation.preserves_of_diffeomorph_family o Ψ hΨ h0' t) (hL t), ?_,
    frame_map_diffeomorph_unique (Ψ 1) (hL 1) hG⟩
  · have h1 : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        tangentMap I I (Ψ q.1.1)
          (⟨(Ψ q.1.1).symm q.1.2, F ((Ψ q.1.1).symm q.1.2) q.2⟩ : TangentBundle I M) := by
      have ht : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) => (q.1.1 : ℝ) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      exact (continuous_tangentMap_family (θ := fun t x => Ψ t x) hΨ).comp (ht.prodMk
        (hF.1.comp ((hsymm.comp (ht.prodMk (continuous_snd.comp continuous_fst))).prodMk
          continuous_snd)))
    refine h1.congr fun ⟨⟨t, q⟩, v⟩ => ?_
    obtain ⟨p, rfl⟩ := (Ψ t).surjective q
    have hp : (Ψ t).symm (Ψ t p) = p := (Ψ t).symm_apply_apply p
    show tangentMap I I (Ψ t)
      (⟨(Ψ t).symm (Ψ t p), F ((Ψ t).symm (Ψ t p)) v⟩ : TangentBundle I M) =
        (⟨Ψ t p, L t (Ψ t p) v⟩ : TangentBundle I M)
    rw [hp, tangentMap, hL]
  · have hid : ∀ φ : M ≃ₘ^∞⟮I, I⟯ M, φ = Diffeomorph.refl I M ∞ →
        ∀ p v, F (φ p) v = mfderiv I I φ p (F p v) := by
      rintro _ rfl p v
      rw [Diffeomorph.coe_refl, mfderiv_id]
      rfl
    exact frame_map_diffeomorph_unique (Ψ 0) (hL 0) (hid _ h0')

end FurtherProofs.KuperbergFramed
