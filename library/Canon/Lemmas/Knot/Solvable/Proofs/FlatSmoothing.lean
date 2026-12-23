/-
Topological tubes of knots in the 3-sphere, carried onto smooth tubes.
-/
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Links2.Proofs.Knot.CircleTubes
import Canon.Lemmas.Manifold.GluedManifold
import Canon.FurtherTheorems.GraphKnot.Proofs.OpenDiffeo

/-!
# Smoothing a topological tube of a knot

## Main results

* `Knot.exists_tube_of_isOpenEmbedding`: a topological open tube of a smooth knot in the 3-sphere is
  carried onto a smooth tube by a homeomorphism of the 3-sphere that keeps the knot, once its discs
  are shrunk.
-/

noncomputable section

open Set Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Knot

/-- **Smoothing a tube.**  Let `τ` be an open embedding of `S¹ × ℂ` in the 3-sphere whose core is a
smooth knot.  Once its discs are shrunk, a homeomorphism of the 3-sphere carries `τ` onto a smooth
tube whose core consists of the same points as the knot. -/
theorem exists_tube_of_isOpenEmbedding
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hτ : IsOpenEmbedding τ)
    (hK : range (fun u => τ (u, 0)) = K.carrier) :
    ∃ (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K')
      (Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (s : ℂ → ℂ), K'.carrier = K.carrier ∧ IsOpenEmbedding s ∧ s 0 = 0 ∧
        ∀ t w, T 0 (t, w) = Θ (τ (Circle.exp t, s w)) := by
  let C := SphereTube.greatCircle
  let B := SphereTube.tube 0
  have hj := B.isOpenEmbedding_circleTube 0
  have hC : range (fun u => B.circleTube 0 (u, 0)) = C.carrier :=
    (B.range_circleTube_core 0).trans C.carrier_eq_range.symm
  let U : Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨range (B.circleTube 0), hj.isOpen_range⟩
  let U' : Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨range τ, hτ.isOpen_range⟩
  let e : Circle × ℂ ≃ₜ U := hj.isEmbedding.toHomeomorph
  let e' : Circle × ℂ ≃ₜ U' := hτ.isEmbedding.toHomeomorph
  have hCU : ∀ i t, C i t ∈ U := fun i t => by
    obtain ⟨u, hu⟩ := hC.ge (C.apply_mem_carrier i t)
    exact ⟨_, hu⟩
  have hKU : ∀ i t, K i t ∈ U' := fun i t => by
    obtain ⟨u, hu⟩ := hK.ge (K.apply_mem_carrier i t)
    exact ⟨_, hu⟩
  have hval : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (V : Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (h : ∀ i t, L i t ∈ V),
      Subtype.val '' (L.restrict V h).carrier = L.carrier := fun L V h => by
    rw [Link.carrier_eq_range, Link.carrier_eq_range, ← range_comp]
    rfl
  have he : (C.restrict U hCU).carrier = range fun u => e (u, 0) :=
    Subtype.val_injective.image_injective (by
      rw [hval, ← hC, ← range_comp]
      rfl)
  have he' : (K.restrict U' hKU).carrier = range fun u => e' (u, 0) :=
    Subtype.val_injective.image_injective (by
      rw [hval, ← hK, ← range_comp]
      rfl)
  obtain ⟨A⟩ := FurtherTheorems.GraphKnot.exists_tube_restrict U hCU
  obtain ⟨A'⟩ := FurtherTheorems.GraphKnot.exists_tube_restrict U' hKU
  obtain ⟨G, hG, hGr, -, Z, hZ, hGZ⟩ :=
    Link.exists_regular_of_image_carrier A A' (e.symm.trans e') (by
      rw [he, he', ← range_comp]
      exact congrArg range (funext fun u => congrArg e' (e.symm_apply_apply _)))
  obtain ⟨Θ, hΘ, -⟩ := Canon.exists_homeomorph_extend hτ (e.trans (G.trans e'.symm))
    (e.isCompact_preimage.2 hZ) fun p hp => by
      show e'.symm (G (e p)) = p
      rw [hGZ _ hp]
      simp
  have hΘG : ∀ p, Θ (τ p) = G (e p) := fun p =>
    (hΘ p).trans (congrArg Subtype.val (e'.apply_symm_apply (G (e p))))
  have hreg : ∀ p, e p ∈ Canon.Smoothing.regularSet G →
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (fun q => Θ (τ q)) p := fun p hp => by
    have h1 : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ e p :=
      (Manifold.isLocalDiffeomorph_subtype_val U (e p)).of_comp e.continuous.continuousAt
        (B.isLocalDiffeomorph_circleTube 0 p)
    rw [funext hΘG]
    exact (h1.comp (K := 𝓡 3) (P := U') hp).comp (K := 𝓡 3)
      (P := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.isLocalDiffeomorph_subtype_val U' (G (e p)))
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ)))
    ((Canon.Smoothing.isOpen_regularSet G).preimage e.continuous) (by
      rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
      exact hGr (he.ge ⟨z, rfl⟩))
  obtain ⟨ε, hε, hεv⟩ := nhds_basis_ball.mem_iff.1 (hv.mem_nhds (hv0 rfl))
  let s := OpenPartialHomeomorph.univBall (0 : ℂ) ε
  have hssrc : s.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hs0 : s 0 = (0 : ℂ) := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hsv : ∀ w, s w ∈ v := fun w => hεv (by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hε]
    exact s.map_source (hssrc ▸ mem_univ w))
  have hsl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s := fun w =>
    ⟨{ s.toPartialEquiv with
        open_source := s.open_source
        open_target := s.open_target
        contMDiffOn_toFun :=
          (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffOn
        contMDiffOn_invFun := by
          show ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s.symm s.target
          rw [OpenPartialHomeomorph.univBall_target _ hε]
          exact (OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contMDiffOn },
      hssrc.symm ▸ mem_univ w, fun _ _ => rfl⟩
  have hf : Published2.Links.CircleTubes.IsSmoothTubeFamily
      fun (_ : Fin 1) (p : Circle × ℂ) => Θ (τ (p.1, s p.2)) :=
    { isLocalDiffeomorph := fun _ p =>
        (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap (hsl p.2)).comp
          (K := 𝓡 3) (P := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (hreg _ (huv ⟨hu (mem_univ p.1), hsv p.2⟩))
      injective := fun _ => Θ.injective.comp (hτ.injective.comp
        (Function.injective_id.prodMap (s.isOpenEmbedding hssrc).injective))
      disjoint := fun h => absurd (Subsingleton.elim _ _) h }
  refine ⟨hf.coreLink, hf.tube, Θ, s, ?_, s.isOpenEmbedding hssrc, hs0, fun _ _ => rfl⟩
  rw [← hval K U' hKU, ← hG, he, ← range_comp, ← range_comp, Link.carrier_eq_range,
    ← hf.tube.range_circleTube_core, hf.circleTube_tube]
  exact congrArg range (funext fun u => (congrArg (fun w => Θ (τ (u, w))) hs0).trans (hΘG _))

end Knot
