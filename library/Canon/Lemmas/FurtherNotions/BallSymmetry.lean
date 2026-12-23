/-
Isotopies of surfaces in the four-ball whose boundary knot has trivial symmetry group.
-/
import Canon.Lemmas.KhovanovStudies.BallSurface.Values
import Canon.Lemmas.FurtherNotions.BallIsotopies

/-!
# Knots without symmetries and isotopies rel boundary

An ambient isotopy of the four-ball, free on the boundary sphere, that carries one surface to
another with the same boundary knot can be changed so that it fixes the sphere, provided that the
knot has trivial symmetry group.  The end of the isotopy is a symmetry of the knot, so it is undone
by a path of symmetries, spread over a collar where the second surface is a cone.  The loop of
diffeomorphisms of the sphere that remains is spread over the ball and undone near the centre, where
there is no surface.

## Main results

* `FurtherNotions.BallSymmetry.isBallIsotopy_radialTwist`: paths of diffeomorphisms of the sphere,
  spread over the ball.
* `FurtherNotions.BallSymmetry.smoothlyIsotopicRelBoundary_of_hasTrivialSymmetryGroup`: the isotopy.
-/

open Knot Metric Set Filter Manifold.SphereCone FurtherNotions.BallIsotopies
open FurtherProofs.HaydenSundberg
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.BallSymmetry

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Its unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- Twists that depend smoothly on a time are smooth in the time and the point together. -/
theorem contDiff_radialTwist_mul (v : S3) {τ : ℝ → ℝ} {k : ℝ → S3 → S3}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => k p.1 p.2)
    (h0 : ∀ p, k 0 p = p) (hτ : ContDiff ℝ ∞ τ) {a : ℝ} (ha : 0 < a) (hτa : ∀ r ≤ a, τ r = 0) :
    ContDiff ℝ ∞ fun p : ℝ × E4 => radialTwist v (fun r => p.1 * τ r) k p.2 := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge ‖x.2‖ a with hx | hx
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds hx)] with y hy
    have hy' : ‖y.2‖ ≤ a := le_of_lt hy
    exact radialTwist_of_eq_zero v _ k h0 (by simp [hτa _ hy'])
  · have hx0 : x.2 ≠ 0 := norm_ne_zero_iff.1 (ha.trans_le hx).ne'
    have hopen : IsOpen {p : ℝ × E4 | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × E4 => ‖p.2‖) {p | p.2 ≠ 0} :=
      fun p hp => ((contDiffAt_norm ℝ hp).comp p contDiffAt_snd).contDiffWithinAt
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × E4) (𝓡 3) ∞ (fun p : ℝ × E4 => radial v p.2) {p | p.2 ≠ 0} :=
      (contMDiffOn_radial v).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp
    have h3 : ContMDiffOn 𝓘(ℝ, ℝ × E4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun p : ℝ × E4 => (p.1 * τ ‖p.2‖, radial v p.2)) {p | p.2 ≠ 0} :=
      (contDiff_fst.contDiffOn.mul (hτ.comp_contDiffOn h1)).contMDiffOn.prodMk h2
    have h5 : ContDiffOn ℝ ∞ (fun p : ℝ × E4 => (k (p.1 * τ ‖p.2‖) (radial v p.2) : E4))
        {p | p.2 ≠ 0} :=
      contMDiffOn_iff_contDiffOn.1 ((contMDiff_coe_sphere (m := ∞)).comp_contMDiffOn
        (hk.comp_contMDiffOn h3))
    exact (h1.smul h5).contDiffAt (hopen.mem_nhds hx0)

/-- Twists keep the norm. -/
theorem norm_radialTwist (v : S3) (τ : ℝ → ℝ) (k : ℝ → S3 → S3) (x : E4) :
    ‖radialTwist v τ k x‖ = ‖x‖ := by
  simp [radialTwist, norm_smul]

/-- **A path of diffeomorphisms of the sphere, spread over the ball**, is an isotopy of the ball. -/
theorem isBallIsotopy_radialTwist (v : S3) {τ : ℝ → ℝ} {k : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => k p.1 p.2)
    (h0 : ∀ p, k 0 p = p) (hτ : ContDiff ℝ ∞ τ) {a : ℝ} (ha : 0 < a) (hτa : ∀ r ≤ a, τ r = 0) :
    IsBallIsotopy fun t => radialTwist v (fun r => t * τ r) fun s => k s := by
  have hB : ∀ (σ : ℝ → ℝ) (j : ℝ → S3 → S3),
      MapsTo (radialTwist v σ j) (closedBall 0 1) (closedBall 0 1) := fun σ j x hx => by
    rw [mem_closedBall_zero_iff, norm_radialTwist]
    exact mem_closedBall_zero_iff.1 hx
  have h0' : ∀ p, (k 0).symm p = p := fun p => by
    conv_lhs => rw [← h0 p]
    exact (k 0).symm_apply_apply p
  have hk' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => (k p.1).symm p.2 :=
    fun p => Manifold.contMDiffAt_symm_family hk BoundarylessManifold.isInteriorPoint
  refine ⟨(contDiff_radialTwist_mul v hk h0 hτ ha hτa).contDiffOn,
    fun x _ => radialTwist_of_eq_zero v _ _ h0 (zero_mul _), fun t => ⟨hB _ _,
      radialTwist v (fun r => t * τ r) fun s => (k s).symm, ?_, hB _ _, fun x _ => ⟨?_, ?_⟩⟩⟩
  · exact ((contDiff_radialTwist_mul v (k := fun s => (k s).symm) hk' h0' hτ ha hτa).comp
      (contDiff_const.prodMk contDiff_id)).contDiffOn
  · exact radialTwist_radialTwist v _ _ _ (fun s p => (k s).symm_apply_apply p) x
  · exact radialTwist_radialTwist v _ _ _ (fun s p => (k s).apply_symm_apply p) x

/-- **Isotopies made to fix the boundary sphere.**  Let `K` have trivial symmetry group, let `S`
and `S'` meet the sphere in `K`, and let `S'` be a cone near the sphere and miss the centre. -/
theorem smoothlyIsotopicRelBoundary_of_cone {K : Link (𝓡 3) S3 1} (hK : HasTrivialSymmetryGroup K)
    {S S' : Set E4} (hS : ∀ p : S3, (p : E4) ∈ S ↔ p ∈ K.carrier) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hS' : ∀ r : ℝ, 1 - ε < r → r ≤ 1 → ∀ p : S3, r • (p : E4) ∈ S' ↔ p ∈ K.carrier) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hSa : ∀ x ∈ S', a ≤ ‖x‖) (h : SmoothlyIsotopicInBall S S') :
    SmoothlyIsotopicRelBoundary S S' := by
  obtain ⟨hSB, hSB', ψ, hψ, he⟩ := h
  obtain ⟨f, hf, hfs, hf0⟩ := exists_sphere_family_of_isBallIsotopy hψ
  have hB : ∀ p : S3, (p : E4) ∈ closedBall (0 : E4) 1 := fun p => sphere_subset_closedBall p.2
  have hinj : InjOn (ψ 1) (closedBall 0 1) := fun x hx y hy e => by
    obtain ⟨-, φ, -, -, hi⟩ := hψ.2.2 1
    rw [← (hi x hx).1, e, (hi y hy).1]
  have hfK : ∀ p : S3, f 1 p ∈ K.carrier ↔ p ∈ K.carrier := fun p => by
    rw [← hS' 1 (by linarith) le_rfl, one_smul, hf, ← he, ← hS]
    exact ⟨fun ⟨x, hx, e⟩ => hinj (hSB hx) (hB p) e ▸ hx, fun hp => ⟨p, hp, rfl⟩⟩
  -- The symmetry at the end of the isotopy is undone by a path of symmetries.
  obtain ⟨k, hk, hk0, hk1, hkK⟩ := hK (f 1).symm (by
    ext p
    exact ⟨fun ⟨q, hq, e⟩ => (hfK p).1 (by rwa [← e, (f 1).apply_symm_apply]),
      fun hp => ⟨f 1 p, (hfK p).2 hp, (f 1).symm_apply_apply p⟩⟩)
  have hk0' : ∀ p, k 0 p = p := fun p => by rw [hk0]; rfl
  let g : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun t => ((f t).trans (k t)).symm
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => g p.1 p.2 := fun p =>
    Manifold.contMDiffAt_symm_family (θ := fun t => (f t).trans (k t))
      (hk.comp (contMDiff_fst.prodMk hfs)) BoundarylessManifold.isInteriorPoint
  have hgk : ∀ t p, g t (k t (f t p)) = p := fun t p =>
    ((f t).trans (k t)).symm_apply_apply p
  have hg0 : ∀ p, g 0 p = p := fun p => by
    have e := hgk 0 p
    rwa [hf0, hk0'] at e
  have hg1 : ∀ p, g 1 p = p := fun p => by
    have e := hgk 1 p
    rwa [hk1, (f 1).symm_apply_apply] at e
  -- The two twists: one in the collar, one over the ball, undone near the centre.
  let v : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let β : ContDiffBump (1 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let μ : ℝ → ℝ := fun r => Real.smoothTransition ((r - a / 2) / (a / 2))
  have hβ : ∀ r ≤ 1 - ε / 2, β r = 0 := fun r hr => β.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    show ε / 2 ≤ -(r - 1)
    linarith)
  have hβ1 : β 1 = 1 := β.one_of_mem_closedBall (mem_closedBall_self (by positivity))
  have hμ0 : ∀ r ≤ a / 2, μ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hμ1 : ∀ r, a ≤ r → μ r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  have hμ : ContDiff ℝ ∞ μ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hΘ := isBallIsotopy_radialTwist v hk hk0' β.contDiff (sub_pos.2 (by linarith)) hβ
  have hI := isBallIsotopy_radialTwist v hg hg0 hμ (half_pos ha) hμ0
  refine ⟨hSB, hSB', _, isBallIsotopy_comp (isBallIsotopy_comp hψ hΘ) hI, fun t x hx => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p : S3, (p : E4) = x := ⟨⟨x, hx⟩, rfl⟩
    have e1 := radialTwist_smul v (fun r => t * β r) (fun s => k s) one_pos (f t p)
    have e2 := radialTwist_smul v (fun r => t * μ r) (fun s => g s) one_pos (k t (f t p))
    simp only [one_smul, hβ1, hμ1 1 ha1, mul_one] at e1 e2
    show radialTwist v _ _ (radialTwist v _ _ (ψ t p)) = p
    rw [← hf, e1, e2, hgk]
  · have hdir : ∀ x : E4, x ≠ 0 → ∃ p : S3, x = ‖x‖ • (p : E4) := fun x hx =>
      ⟨radial v x, (norm_smul_radial v hx).symm⟩
    have hIS : ∀ x ∈ S', radialTwist v (fun r => 1 * μ r) (fun s => g s) x = x := fun x hx => by
      have hx0 := ha.trans_le (hSa x hx)
      obtain ⟨p, hp⟩ := hdir x (norm_pos_iff.1 hx0)
      have e := radialTwist_smul v (fun r => 1 * μ r) (fun s => g s) hx0 p
      rwa [← hp, hμ1 _ (hSa x hx), mul_one, hg1, ← hp] at e
    have hΘS : ∀ x, ‖x‖ ≤ 1 - ε / 2 →
        radialTwist v (fun r => 1 * β r) (fun s => k s) x = x := fun x hx =>
      radialTwist_of_eq_zero v _ _ hk0' (by rw [hβ _ hx, mul_zero])
    have hΘr : ∀ r : ℝ, 0 < r → ∀ p : S3,
        radialTwist v (fun r => 1 * β r) (fun s => k s) (r • (p : E4)) = r • (k (β r) p : E4) :=
      fun r hr p => by simpa using radialTwist_smul v (fun r => 1 * β r) (fun s => k s) hr p
    have hΘS' : radialTwist v (fun r => 1 * β r) (fun s => k s) '' S' = S' := by
      ext y
      rcases le_or_gt ‖y‖ (1 - ε / 2) with hy | hy
      · refine ⟨?_, fun h => ⟨y, h, hΘS y hy⟩⟩
        rintro ⟨x, hx, rfl⟩
        rw [norm_radialTwist] at hy
        rwa [hΘS x hy]
      · have hy0 : 0 < ‖y‖ := by linarith
        obtain ⟨q, hq⟩ := hdir y (norm_pos_iff.1 hy0)
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [norm_radialTwist] at hy hy0
          obtain ⟨p, hp⟩ := hdir x (norm_pos_iff.1 hy0)
          have h1 := mem_closedBall_zero_iff.1 (hSB' hx)
          have hpK := (hS' ‖x‖ (by linarith) h1 p).1 (hp ▸ hx)
          rw [hp, hΘr _ hy0, hS' _ (by linarith) h1]
          exact (hkK _).subset ⟨p, hpK, rfl⟩
        · intro h
          have h1 := mem_closedBall_zero_iff.1 (hSB' h)
          obtain ⟨p, hpK, hp⟩ := (hkK (β ‖y‖)).superset
            ((hS' ‖y‖ (by linarith) h1 q).1 (hq ▸ h))
          exact ⟨‖y‖ • (p : E4), (hS' _ (by linarith) h1 p).2 hpK, by rw [hΘr _ hy0, hp, ← hq]⟩
    show (fun x => radialTwist v (fun r => 1 * μ r) (fun s => g s)
      (radialTwist v (fun r => 1 * β r) (fun s => k s) (ψ 1 x))) '' S = S'
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := hΘS'.subset ⟨ψ 1 x, he.subset ⟨x, hx, rfl⟩, rfl⟩
      show radialTwist v _ _ _ ∈ S'
      rwa [hIS _ h1]
    · intro hy
      obtain ⟨z, hz, hzy⟩ := hΘS'.superset hy
      obtain ⟨x, hx, rfl⟩ := he.superset hz
      exact ⟨x, hx, by simp only [hzy, hIS y hy]⟩

/-- **A knot without symmetries does not move.**  If the knot `L` has trivial symmetry group, then
two surfaces of cobordisms from `L` that are smoothly isotopic in the ball are isotopic rel
boundary. -/
theorem smoothlyIsotopicRelBoundary_of_hasTrivialSymmetryGroup
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    (hL : HasTrivialSymmetryGroup L.toSphere) {C C' : LinkCobordism L M}
    (h : SmoothlyIsotopicInBall C.ballSurface C'.ballSurface) :
    SmoothlyIsotopicRelBoundary C.ballSurface C'.ballSurface := by
  obtain ⟨ε, hε, -, hC⟩ := exists_cone C
  obtain ⟨ε', hε', hε1', hC'⟩ := exists_cone C'
  exact smoothlyIsotopicRelBoundary_of_cone hL
    (fun p => by simpa using hC 1 (by linarith) le_rfl p) hε' hε1' hC' one_half_pos
    one_half_lt_one.le (fun x hx => (LinkCobordism.one_half_lt_norm_of_mem_ballSurface hx).le) h

end FurtherNotions.BallSymmetry

end
