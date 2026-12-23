/-
Loops near a retract of three-space bound singular discs.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.Basic
import Mathlib.Analysis.Complex.Tietze

/-!
# Loops near a cell

A compact set in a compact manifold which is a retract of a copy of three-space is a retract of the
manifold.  A loop near it is close to its image under the retraction, and this image bounds a
singular disc in the set.

## Main results

* `FurtherProofs.NearSpheres.loopsFill_of_leftInverse`: loops near the set bound singular discs
  near it.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.NearSpheres

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- Loops near a compact set that is a retract of a copy of three-space bound singular discs
near it. -/
theorem loopsFill_of_leftInverse {A : Set N} (hA : IsCompact A) {f : N → ℂ × ℝ}
    (hf : ContinuousOn f A) {g : ℂ × ℝ → N} (hg : Continuous g) (hgA : ∀ q, g q ∈ A)
    (hgf : ∀ x ∈ A, g (f x) = x) : LoopsFill A := by
  intro V hV hAV
  have : Nonempty N := ⟨g 0⟩
  obtain ⟨n, ι, U, r, hι, hU, hr, hιU, hrι⟩ :=
    Manifold.exists_smooth_retraction (n := 3) (M := N)
  have hι := hι.continuous
  have hO : IsOpen (U ∩ r ⁻¹' V) := hr.continuousOn.isOpen_inter_preimage hU hV
  have hιO {x} (hx : x ∈ V) : ι x ∈ U ∩ r ⁻¹' V := ⟨hιU x, by rwa [mem_preimage, hrι]⟩
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hA.isClosed ⟨A.domRestrict f, hf.domRestrict⟩
  obtain ⟨V', I, hV', -, hAV', hI, hVI⟩ := generalized_tube_lemma hA
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (n := (fun x : N × ℝ => AffineMap.lineMap (ι x.1) (ι (g (F x.1))) x.2) ⁻¹' (U ∩ r ⁻¹' V))
    (hO.preimage (by fun_prop)) fun ⟨x, t⟩ hx => by
      have h : F x = f x := congr($hF ⟨x, hx.1⟩)
      rw [mem_preimage, h, hgf x hx.1, AffineMap.lineMap_same_apply]
      exact hιO (hAV hx.1)
  have hVI {x} (hx : x ∈ V') {t} (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap (ι x) (ι (g (F x))) t ∈ U ∩ r ⁻¹' V := by
    have h := hVI (mk_mem_prod hx (hI ht))
    rwa [mem_preimage] at h
  refine ⟨V', hV', hAV', fun φ hφ hφV => ?_⟩
  obtain ⟨p, hp⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere
    ⟨(sphere 0 1).domRestrict (ι ∘ φ), (hι.comp_continuousOn hφ).domRestrict⟩
  obtain ⟨q, hq⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere
    ⟨(sphere 0 1).domRestrict (F ∘ φ), (F.continuous.comp_continuousOn hφ).domRestrict⟩
  have hp (z) (hz : z ∈ sphere 0 1) : p z = ι (φ z) := congr($hp ⟨z, hz⟩)
  have hq (z) (hz : z ∈ sphere 0 1) : q z = F (φ z) := congr($hq ⟨z, hz⟩)
  obtain ⟨S, hS, hS'⟩ : ∃ S : ℂ × ℝ → EuclideanSpace ℝ (Fin n), Continuous S ∧ ∀ z t,
      S (z, t) = AffineMap.lineMap (p z) (ι (g (q z))) t :=
    ⟨fun z => AffineMap.lineMap (p z.1) (ι (g (q z.1))) z.2, by fun_prop, fun _ _ => rfl⟩
  have hC : IsCompact (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 ∩ S ⁻¹' (U ∩ r ⁻¹' V)ᶜ) :=
    ((isCompact_closedBall 0 1).prod isCompact_Icc).inter_right (hO.isClosed_compl.preimage hS)
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_sphere (x := (0 : ℂ)) (ε := 1)) (hC.image continuous_fst).isClosed <| by
      rw [disjoint_left]
      rintro _ hz ⟨⟨z, t⟩, ⟨ht, ht'⟩, rfl⟩
      refine ht' ?_
      rw [hS', hp z hz, hq z hz]
      exact hVI (hφV hz) ht.2
  have hτO (z) (hz : z ∈ closedBall 0 1) : S (z, τ z) ∈ U ∩ r ⁻¹' V := by
    by_contra h
    have h1 : τ z = 1 := hτ1 ⟨(z, τ z), ⟨⟨hz, hτ z⟩, h⟩, rfl⟩
    rw [hS', h1, AffineMap.lineMap_apply_one] at h
    exact h (hιO (hAV (hgA (q z))))
  refine ⟨fun z => r (S (z, τ z)), hr.continuousOn.comp (by fun_prop) fun z hz => (hτO z hz).1,
    fun z hz => (hτO z hz).2, fun z hz => ?_⟩
  have h0 : τ z = 0 := hτ0 hz
  change r (S (z, τ z)) = φ z
  rw [hS', h0, AffineMap.lineMap_apply_zero, hp z hz, hrι]

end FurtherProofs.NearSpheres
