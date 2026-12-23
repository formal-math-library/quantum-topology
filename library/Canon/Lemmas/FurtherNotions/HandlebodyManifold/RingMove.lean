/-
A ring in the boundary of a 4-manifold moves over a 2-handle.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.FilledDisc
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.IsotopyExtension
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.RoundBand
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze

/-!
# A ring moves over a 2-handle

A disc with two holes is embedded in the boundary of a 4-manifold, and a 2-handle is attached along
the ring round one of the holes.  In the new 4-manifold the ring round the other hole moves over the
handle to the outer boundary of the disc.

## Main result

* `FurtherNotions.RelativeHandlebody.exists_diffeomorph_ring`: a diffeomorphism of the new 4-manifold
  which carries the one ring to the other and does not move a compact set off the disc.
-/

open Set Function Metric Filter Topology Skein Skein.PlanarAnnuli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open FurtherNotions.KirbySlide (wideDisc ring_eq)
open Kirby.UnknotZeroTrace (Disc)

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {T : Fin 1 → Circle × EuclideanHalfSpace 3 → B} {f : B → X}
  {h : Fin 1 → ℂ × Disc → X} {p : ℂ → B} {ε : ℝ}

/-- **The first ring moves over the handle** to the outer boundary of the disc. -/
theorem exists_diffeomorph_ring [T2Space X] [IsManifold (𝓡∂ 4) ∞ X]
    (hX : IsTwoHandleAttachment T f h) (hp : IsBoundaryPiece p (wideDisc ε)) (hε : 0 < ε)
    (hε1 : ε < 1) (hTp : ∀ (u : Circle) t, |t| ≤ 1 → T 0 (u, side t) = p (3 + rim t * u))
    {K : Set B} (hK : IsCompact K) (hKp : Disjoint K (p '' wideDisc ε)) :
    ∃ Ψ : X ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ X, (∀ o : Manifold.Orientation (𝓡∂ 4) X, o.Preserves o Ψ) ∧
      (∀ x ∈ K, Ψ (f x) = f x) ∧ Ψ '' (f '' (p '' ring (-3) 1)) = f '' (p '' ring 0 6) := by
  obtain ⟨q, hq, hqp, hqK⟩ := exists_filledDisc hX hp hε hTp
  have hKT : ∀ x ∈ K, x ∉ attachingCircles T := fun x hx hx' =>
    disjoint_left.1 hKp hx (attachingCircles_subset hε hTp hx')
  have hfK : IsClosed (f '' K) := (hK.image_of_continuousOn fun x hx =>
    (hX.isLocalDiffeomorphAt x (hKT x hx)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hqW : ∀ z ∈ wideRing ε, q z ∉ f '' K := by
    rintro z hz ⟨x, hx, e⟩
    obtain ⟨y, ⟨⟨w, hw, rfl⟩, hy⟩, e'⟩ | h1 := hqK z hz
    · exact disjoint_left.1 hKp hx ⟨w, hw, hX.injOn hy (hKT x hx) (e'.trans e.symm)⟩
    · exact hX.handle_zero_ne (hKT x hx) _ _ (e.trans h1).symm
  -- the family of rings
  obtain ⟨a, ha, -, ham, hae⟩ := FieldTheoryResults.RTDefect.exists_squeeze (l := 0) (r := 1) one_pos
    (show 0 < ε / 9 by linarith)
  obtain ⟨b, hb, hbd, hbm, hbe⟩ := FieldTheoryResults.RTDefect.exists_squeeze (l := -1) (r := 1) (by norm_num)
    (show 0 < ε / 9 by linarith)
  let c : ℝ → ℂ := fun u => ((-3 * (1 - a u) : ℝ) : ℂ)
  let r : ℝ → ℝ → ℝ := fun u t => 1 + 5 * a u + b t
  have hmem : ∀ u x, roundBand (c u) (r u) x ∈ wideRing ε := by
    rintro u ⟨s, t⟩
    obtain ⟨h1, h2⟩ := ham u
    obtain ⟨h3, h4⟩ := hbm t
    have h5 := norm_roundBand_sub (c u) (r u) s t
    rw [abs_of_pos (by simp only [r]; linarith)] at h5
    have h6 : ‖c u‖ = 3 * |1 - a u| := by
      simp only [c]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      norm_num
    have h7 : ‖c u + 3‖ = 3 * |a u| := by
      simp only [c]
      rw [show (((-3 * (1 - a u) : ℝ) : ℂ) + 3) = ((3 * a u : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul]
      norm_num
    have h8 := norm_add_le (roundBand (c u) (r u) (s, t) - c u) (c u)
    have h9 := norm_sub_le (roundBand (c u) (r u) (s, t) + 3) (c u + 3)
    rw [sub_add_cancel, h5, h6] at h8
    rw [add_sub_add_right_eq_sub, h5, h7] at h9
    simp only [r] at h8 h9
    constructor
    · cases abs_cases (1 - a u) <;> linarith
    · cases abs_cases (a u) <;> linarith
  let F : ℝ → Fin 1 → ℝ × ℝ → X := fun u _ x => q (roundBand (c u) (r u) x)
  have hr : ∀ u, ContDiff ℝ ∞ (r u) := fun u => contDiff_const.add hb
  have hr0 : ∀ u t, 0 < r u t := fun u t => by
    have := (ham u).1
    have := (hbm t).1
    simp only [r]
    linarith
  have hrd : ∀ u t, 0 < deriv (r u) t := fun u t => by
    simp only [r]
    rw [deriv_const_add]
    exact hbd t
  have hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 4) ∞ fun x : ℝ × ℝ × ℝ => F x.1 i x.2 :=
      fun i x => by
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => roundBand (c x.1) (r x.1) x.2 := by
      have h2 : (fun x : ℝ × ℝ × ℝ => roundBand (c x.1) (r x.1) x.2) = fun x : ℝ × ℝ × ℝ =>
          c x.1 + r x.1 x.2.2 * CircleBand.curve x.2.1 := funext fun x => roundBand_apply _ _ _ _
      have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => a x.1 := ha.comp contDiff_fst
      have h4 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => b x.2.2 :=
        hb.comp (contDiff_snd.comp contDiff_snd)
      have h5 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => CircleBand.curve x.2.1 :=
        CircleBand.contDiff_curve.comp (contDiff_fst.comp contDiff_snd)
      rw [h2]
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.sub h3))).add
        ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.add (contDiff_const.mul h3)).add h4)).mul
          h5)
    exact (hq.contMDiffAt _ (hmem x.1 x.2)).comp x h1.contMDiff.contMDiffAt
  have hFd : ∀ u i x, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (F u i) x) := fun u i x => by
    have h1 := contDiff_roundBand (c u) (hr u)
    rw [show F u i = q ∘ roundBand (c u) (r u) from rfl,
      mfderiv_comp x ((hq.contMDiffAt _ (hmem u x)).mdifferentiableAt (by simp))
        (h1.differentiable (by simp) x).mdifferentiableAt, mfderiv_eq_fderiv]
    exact (hq.injective_mfderiv _ (hmem u x)).comp
      (injective_fderiv_roundBand _ (hr u) (hr0 u _).ne' (hrd u _).ne')
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_diffeomorph_of_boundary_bands hF
    (fun u i x => hq.isBoundaryPoint _ (hmem u x))
    (fun u i s t => congrArg q (roundBand_add_one _ _ s t))
    (fun u _ i s t _ => hFd u i (s, t)) (fun u _ i j s t s' t' _ _ e => ⟨Subsingleton.elim i j,
      eq_of_roundBand_eq (strictMono_of_deriv_pos (hrd u)).injective (hr0 u)
        (hq.injOn (hmem u _) (hmem u _) e)⟩)
    hfK.isOpen_compl (fun u _ i s t _ => hqW _ (hmem u _))
  refine ⟨Ψ, h1, fun x hx => h2 _ (not_not.2 (mem_image_of_mem f hx)), ?_⟩
  -- the rings at the ends
  have hbt : ∀ t, |t| ≤ 1 → b t = (t + 1) / 2 := fun t ht => by
    rw [hbe t (abs_le.1 ht)]
    norm_num
  have hring : ∀ (c : ℂ) (ρ : ℝ), 0 < ρ → f '' (p '' ring c ρ) =
      (fun x => f (p (annulusBand c ρ (ρ + 1) x))) '' (univ ×ˢ Icc (-1) 1) := fun c ρ hρ => by
    rw [ring_eq, ← image_annulusBand c hρ (lt_add_one ρ), image_image, image_image]
  have h0 : ∀ s t, |t| ≤ 1 → F 0 0 (s, t) = f (p (annulusBand (-3) 1 (1 + 1) (s, t))) :=
      fun s t ht => by
    have e : roundBand (c 0) (r 0) (s, t) = annulusBand (-3) 1 (1 + 1) (s, t) := by
      simp only [roundBand_apply, annulusBand, radius, c, r, hbt t ht, hae 0 (by simp)]
      push_cast
      ring
    rw [← e]
    refine hqp _ ?_
    have h5 := norm_annulusBand_sub (-3) 1 (1 + 1) s t
    have h6 := radius_mem (ρ₁ := 1) (ρ₂ := 1 + 1) ht (by norm_num)
    rw [← e, abs_of_pos (by linarith [h6.1])] at h5
    have h7 := norm_sub_le (roundBand (c 0) (r 0) (s, t) - -3) (roundBand (c 0) (r 0) (s, t) - 3)
    rw [h5, sub_sub_sub_cancel_left, show ‖(3 : ℂ) - -3‖ = 6 by norm_num] at h7
    linarith [h6.2]
  have h4 : ∀ s t, |t| ≤ 1 → F 1 0 (s, t) = f (p (annulusBand 0 6 (6 + 1) (s, t))) :=
      fun s t ht => by
    have e : roundBand (c 1) (r 1) (s, t) = annulusBand 0 6 (6 + 1) (s, t) := by
      simp only [roundBand_apply, annulusBand, radius, c, r, hbt t ht, hae 1 (by simp)]
      push_cast
      ring
    rw [← e]
    refine hqp _ ?_
    have h5 := norm_annulusBand_sub 0 6 (6 + 1) s t
    have h6 := radius_mem (ρ₁ := 6) (ρ₂ := 6 + 1) ht (by norm_num)
    rw [← e, abs_of_pos (by linarith [h6.1]), sub_zero] at h5
    have h7 := norm_sub_norm_le (roundBand (c 1) (r 1) (s, t)) 3
    rw [h5, show ‖(3 : ℂ)‖ = 3 by norm_num] at h7
    linarith [h6.1]
  rw [hring _ _ one_pos, hring _ _ (by norm_num), image_image]
  refine image_congr ?_
  rintro ⟨s, t⟩ ⟨-, ht⟩
  rw [← h0 s t (abs_le.2 ht), ← h4 s t (abs_le.2 ht)]
  exact h3 0 s t (abs_le.2 ht)

end FurtherNotions.RelativeHandlebody

end
