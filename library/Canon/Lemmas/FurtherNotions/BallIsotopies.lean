/-
Isotopies of the four-ball: laws, boundary knots, a conical disc; symmetries of knots.
-/
import Canon.Knot.BallSurface
import Canon.Lemmas.FloerApplications.HaydenSundberg.TopologicalIsotopy
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.FurtherNotions.BallCone
import Canon.Lemmas.FurtherNotions.BallPush
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Ball.Isotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Ball.SphereStraightening
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Topology.CircleDegree

/-!
# Isotopies of the four-ball

Smooth isotopies of the ball can be composed and run backwards, and they restrict to isotopies of
the sphere. So surfaces that are isotopic in the ball have equivalent boundary knots, and a
surface is carried to surfaces of the same genus. The cone over the boundary of the flat disc is
topologically, but not smoothly, isotopic to the disc. A symmetry of a knot that is joined to the
identity through symmetries keeps the direction of the knot.

## Main results

* `FurtherNotions.BallIsotopies.isBallIsotopy_comp`, `exists_isBallIsotopy_symm`: the laws.
* `FurtherNotions.BallIsotopies.exists_sphere_family_of_isBallIsotopy`: restriction to the sphere.
* `FurtherNotions.BallIsotopies.isProperBallSurface_image`: surfaces under diffeomorphisms.
* `FurtherNotions.BallIsotopies.exists_isotopicB_isProperBallSurface`: surfaces under isotopies.
* `FurtherNotions.BallIsotopies.topologicallyIsotopicRelBoundary_cone`,
  `FurtherNotions.BallIsotopies.not_smoothlyIsotopicInBall_cone`: the conical disc.
* `FurtherNotions.BallIsotopies.not_isotopicB_reverse_of_hasTrivialSymmetryGroup`: a knot with trivial
  symmetry group is not invertible.
-/

open Knot Metric Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.BallIsotopies

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Its unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

variable {ψ χ : ℝ → E4 → E4} {S S' : Set E4} {K K' : Link (𝓡 3) S3 1} {g : ℕ}

/-! ### Laws -/

/-- Isotopies of the ball compose. -/
theorem isBallIsotopy_comp (h : IsBallIsotopy ψ) (h' : IsBallIsotopy χ) :
    IsBallIsotopy fun t x => χ t (ψ t x) := by
  refine ⟨h'.1.comp (contDiffOn_fst.prodMk h.1) fun p hp => ⟨mem_univ _, (h.2.2 p.1).1 hp.2⟩,
    fun x hx => (congrArg (χ 0) (h.2.1 x hx)).trans (h'.2.1 x hx), fun t => ?_⟩
  obtain ⟨hm, φ, hφ, hφm, hi⟩ := h.2.2 t
  obtain ⟨hm', φ', hφ', hφm', hi'⟩ := h'.2.2 t
  exact ⟨hm'.comp hm, φ ∘ φ', hφ.comp hφ' hφm', hφm.comp hφm', fun x hx =>
    ⟨(congrArg φ (hi' _ (hm hx)).1).trans (hi x hx).1,
      (congrArg (χ t) (hi _ (hφm' hx)).2).trans (hi' x hx).2⟩⟩

/-- An isotopy of the ball run backwards from its end: its last map is the inverse of that of the
given one, and it fixes the points of the ball that the given one fixes at all times. -/
theorem exists_isBallIsotopy_symm (h : IsBallIsotopy ψ) :
    ∃ χ : ℝ → E4 → E4, IsBallIsotopy χ ∧ (∀ x ∈ closedBall (0 : E4) 1, χ 1 (ψ 1 x) = x) ∧
      ∀ x ∈ closedBall (0 : E4) 1, (∀ t, ψ t x = x) → ∀ t, χ t x = x := by
  obtain ⟨hm, φ, hφ, hφm, hi⟩ := h.2.2 1
  refine ⟨fun t x => ψ (1 - t) (φ x), ⟨?_, fun x hx => ?_, fun t => ?_⟩, fun x hx => ?_,
    fun x hx hf t => ?_⟩
  · exact h.1.comp ((contDiff_const.sub contDiff_fst).contDiffOn.prodMk
      (hφ.comp contDiffOn_snd fun p hp => hp.2)) fun p hp => ⟨mem_univ _, hφm hp.2⟩
  · simpa using (hi x hx).2
  · obtain ⟨hm', φ', hφ', hφm', hi'⟩ := h.2.2 (1 - t)
    exact ⟨hm'.comp hφm, ψ 1 ∘ φ', (h.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y hy => ⟨mem_univ _, hy⟩).comp hφ' hφm', hm.comp hφm', fun x hx =>
      ⟨(congrArg (ψ 1) (hi' _ (hφm hx)).1).trans (hi x hx).2,
        (congrArg (ψ (1 - t)) (hi _ (hφm' hx)).1).trans (hi' x hx).2⟩⟩
  · simpa [(hi x hx).1] using h.2.1 x hx
  · have e : φ x = x := by
      have := (hi x hx).1
      rwa [hf 1] at this
    exact (congrArg (ψ (1 - t)) e).trans (hf _)

/-- Isotopies of the ball can be conjugated by linear isometries. -/
theorem isBallIsotopy_conj (P : E4 ≃ₗᵢ[ℝ] E4) (h : IsBallIsotopy ψ) :
    IsBallIsotopy fun t x => P.symm (ψ t (P x)) := by
  have hP : ∀ Q : E4 ≃ₗᵢ[ℝ] E4, MapsTo Q (closedBall 0 1) (closedBall 0 1) := fun Q x hx => by
    rwa [mem_closedBall_zero_iff, Q.norm_map, ← mem_closedBall_zero_iff]
  refine ⟨P.symm.contDiff.comp_contDiffOn (h.1.comp
    (contDiff_fst.prodMk (P.contDiff.comp contDiff_snd)).contDiffOn fun p hp =>
      ⟨mem_univ _, hP P hp.2⟩), fun x hx => ?_, fun t => ?_⟩
  · exact (congrArg P.symm (h.2.1 _ (hP P hx))).trans (P.symm_apply_apply x)
  · obtain ⟨hm, φ, hφ, hφm, hi⟩ := h.2.2 t
    refine ⟨(hP P.symm).comp (hm.comp (hP P)), fun x => P.symm (φ (P x)),
      P.symm.contDiff.comp_contDiffOn (hφ.comp P.contDiff.contDiffOn (hP P)),
      (hP P.symm).comp (hφm.comp (hP P)), fun x hx => ?_⟩
    simp only [P.apply_symm_apply]
    exact ⟨by rw [(hi _ (hP P hx)).1, P.symm_apply_apply],
      by rw [(hi _ (hP P hx)).2, P.symm_apply_apply]⟩

/-- Pushing the interior of the ball along a vector, by an amount that depends smoothly on the
time, is an isotopy of the ball. -/
theorem isBallIsotopy_push {v : E4} {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (h0 : s 0 = 0)
    (hb : ∀ t, |s t| * ‖v‖ < 1 / 2) : IsBallIsotopy fun t => BallPush.push v (s t) :=
  ⟨(BallPush.contDiff_push.comp ((hs.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn,
    fun x _ => by simp [BallPush.push, h0], fun t => ⟨BallPush.mapsTo_push (hb t),
      BallPush.pull v (s t), BallPush.contDiffOn_pull (hb t), BallPush.mapsTo_pull (hb t),
      fun x hx => ⟨BallPush.pull_push (hb t) (mem_closedBall_zero_iff.1 hx),
        BallPush.push_pull (hb t) (mem_closedBall_zero_iff.1 hx)⟩⟩⟩

/-- A homeomorphism of the set `B` that carries exactly the points of `S` to points of `S'`
restricts to a homeomorphism of `S` onto `S'`. -/
theorem nonempty_homeomorph_of_forall_iff {X : Type*} [TopologicalSpace X] {B S S' : Set X}
    (f : B ≃ₜ B) (hS : S ⊆ B) (hS' : S' ⊆ B) (h : ∀ x : B, (f x : X) ∈ S' ↔ (x : X) ∈ S) :
    Nonempty (S ≃ₜ S') :=
  ⟨{ toFun := fun x => ⟨f ⟨x, hS x.2⟩, (h _).2 x.2⟩
     invFun := fun y => ⟨f.symm ⟨y, hS' y.2⟩, (h _).1 (by simp)⟩
     left_inv := fun x => Subtype.ext (by simp)
     right_inv := fun y => Subtype.ext (by simp)
     continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
       (f.continuous.comp (continuous_subtype_val.subtype_mk _))) _
     continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
       (f.symm.continuous.comp (continuous_subtype_val.subtype_mk _))) _ }⟩

/-! ### The boundary sphere -/

/-- The last map of an isotopy of the ball is the restriction of a diffeomorphism of space, which
restricts to a diffeomorphism of the sphere. -/
theorem exists_diffeomorph_of_isBallIsotopy (h : IsBallIsotopy ψ) :
    ∃ (Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) (f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3), EqOn Φ (ψ 1) (closedBall 0 1) ∧
      Φ '' closedBall 0 1 = closedBall 0 1 ∧ ∀ p : S3, (f p : E4) = Φ p := by
  obtain ⟨Φ, hΦ, -, hB⟩ := (FurtherProofs.HaydenSundberg.isClosedBallMotion_of_isBallIsotopy
    h).exists_diffeomorph
  obtain ⟨f, hf⟩ := FurtherProofs.HaydenSundberg.exists_sphereDiffeomorph Φ hB
  exact ⟨Φ, f, hΦ, hB, hf⟩

/-- **An isotopy of the ball restricts to an isotopy of the sphere**: a smooth family of
diffeomorphisms of the sphere that starts at the identity. -/
theorem exists_sphere_family_of_isBallIsotopy (h : IsBallIsotopy ψ) :
    ∃ f : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, (∀ t p, (f t p : E4) = ψ t p) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × S3 => f p.1 p.2) ∧
      f 0 = Diffeomorph.refl (𝓡 3) S3 ∞ := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  have hB : ∀ p : S3, (p : E4) ∈ closedBall (0 : E4) 1 := fun p => sphere_subset_closedBall p.2
  have hf : ∀ t, ∃ f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, ∀ p : S3, (f p : E4) = ψ t p := fun t => by
    have ht : IsBallIsotopy fun s => ψ (s * t) :=
      ⟨h.1.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd).contDiffOn
        fun p hp => ⟨mem_univ _, hp.2⟩, fun x hx => by simpa using h.2.1 x hx,
        fun s => h.2.2 (s * t)⟩
    obtain ⟨Φ, f, hΦ, -, hf⟩ := exists_diffeomorph_of_isBallIsotopy ht
    exact ⟨f, fun p => by simpa using (hf p).trans (hΦ (hB p))⟩
  choose f hf using hf
  refine ⟨f, hf, ?_, Diffeomorph.ext fun p => Subtype.ext ((hf 0 p).trans (h.2.1 p (hB p)))⟩
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ fun p : ℝ × S3 => ψ p.1 p.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × E4) ∞
        fun p : ℝ × S3 => (p.1, (p.2 : E4)) :=
      contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
    exact h.1.contMDiffOn.comp_contMDiff h1 fun p => ⟨mem_univ _, hB p.2⟩
  have := hs.codRestrict_sphere (n := 3) (E := E4) fun p => by
    rw [← hf]
    exact (f p.1 p.2).2
  exact this.congr fun p => Subtype.ext (hf p.1 p.2)

/-! ### Surfaces -/

/-- **Surfaces under diffeomorphisms**: a diffeomorphism of space that keeps the ball carries the
surfaces of a knot to surfaces, of the same genus, of every knot with the image points. -/
theorem isProperBallSurface_image {Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4}
    (hB : Φ '' closedBall 0 1 = closedBall 0 1) {f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hf : ∀ p : S3, (f p : E4) = Φ p) (hK : K'.carrier = f '' K.carrier)
    (h : IsProperBallSurface K S g) : IsProperBallSurface K' (Φ '' S) g := by
  refine ⟨?_, ?_, h.2.2.of_homeomorph (Φ.toHomeomorph.image S)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨φ, hps, hφ, hφ', hφB, hφS⟩ := h.1 p hp
    have hs := contMDiff_iff_contDiff.1 Φ.contMDiff
    have hs' := contMDiff_iff_contDiff.1 Φ.symm.contMDiff
    let θ := Φ.toHomeomorph.symm.toOpenPartialHomeomorph.trans φ
    have hsource : θ.source = Φ.symm ⁻¹' φ.source :=
      (OpenPartialHomeomorph.trans_source _ _).trans (univ_inter _)
    have htarget : θ.target = φ.target := by
      rw [OpenPartialHomeomorph.trans_target]
      exact inter_univ _
    have himage : ∀ Y : Set E4, θ '' (θ.source ∩ Φ '' Y) = φ '' (φ.source ∩ Y) := fun Y => by
      ext z
      constructor
      · rintro ⟨_, ⟨hx, y, hy, rfl⟩, rfl⟩
        rw [hsource, mem_preimage, Φ.symm_apply_apply] at hx
        exact ⟨y, ⟨hx, hy⟩, congrArg φ (Φ.symm_apply_apply y).symm⟩
      · rintro ⟨y, ⟨hy, hyY⟩, rfl⟩
        refine ⟨Φ y, ⟨?_, y, hyY, rfl⟩, congrArg φ (Φ.symm_apply_apply y)⟩
        rw [hsource, mem_preimage, Φ.symm_apply_apply]
        exact hy
    refine ⟨θ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsource, mem_preimage, Φ.symm_apply_apply]
      exact hps
    · rw [hsource]
      exact hφ.comp hs'.contDiffOn fun x hx => hx
    · rw [htarget]
      exact hs.comp_contDiffOn hφ'
    · rw [htarget, ← hφB, ← himage, hB]
    · rw [htarget, ← hφS, ← himage]
  · have hn : ∀ x, ‖Φ x‖ = 1 ↔ ‖x‖ = 1 := fun x => by
      constructor
      · intro hx
        obtain ⟨q, hq⟩ := f.surjective ⟨Φ x, mem_sphere_zero_iff_norm.2 hx⟩
        have e : x = q := Φ.injective ((congrArg Subtype.val hq).symm.trans (hf q))
        exact e ▸ mem_sphere_zero_iff_norm.1 q.2
      · intro hx
        rw [← hf ⟨x, mem_sphere_zero_iff_norm.2 hx⟩]
        exact mem_sphere_zero_iff_norm.1 (f _).2
    rw [hK]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      obtain ⟨q, hq, rfl⟩ := h.2.1.subset
        ⟨hx, mem_sphere_zero_iff_norm.2 ((hn x).1 (mem_sphere_zero_iff_norm.1 hy))⟩
      exact ⟨f q, mem_image_of_mem f hq, hf q⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨⟨q, (h.2.1.symm.subset (mem_image_of_mem _ hq)).1, (hf q).symm⟩, (f q).2⟩

/-- **Surfaces under isotopies.** A set that is smoothly isotopic in the ball to a surface of a
knot is a surface, of the same genus, of an isotopic knot. -/
theorem exists_isotopicB_isProperBallSurface (hS : IsProperBallSurface K S g)
    (h : SmoothlyIsotopicInBall S S') : ∃ K', K.IsotopicB K' ∧ IsProperBallSurface K' S' g := by
  obtain ⟨hSB, -, ψ, hψ, rfl⟩ := h
  obtain ⟨f, hf, hfs, h0⟩ := exists_sphere_family_of_isBallIsotopy hψ
  obtain ⟨Φ, f', hΦ, hB, hf'⟩ := exists_diffeomorph_of_isBallIsotopy hψ
  have hff : f' = f 1 := Diffeomorph.ext fun p => Subtype.ext
    ((hf' p).trans ((hΦ (sphere_subset_closedBall p.2)).trans (hf 1 p).symm))
  have hd : ∀ t (x : S3), Function.Injective (mfderiv (𝓡 3) (𝓡 3) (f t) x) := fun t x =>
    ((f t).mfderivToContinuousLinearEquiv (by simp) x).injective
  let F : ℝ → Link (𝓡 3) S3 1 := fun t => K.map (f t) (f t).contMDiff (f t).injective (hd t)
  refine ⟨F 1, ⟨F, fun i => ?_, ?_, rfl⟩, ?_⟩
  · exact hfs.comp (contMDiff_fst.prodMk ((K.contMDiff i).comp contMDiff_snd))
  · ext i t
    show ((f 0 (K i t) : S3) : E4) _ = _
    rw [h0]
    rfl
  · rw [← image_congr fun x hx => hΦ (hSB hx)]
    exact isProperBallSurface_image hB hf' (by rw [hff]; exact Link.carrier_map _ _ _ _ _) hS

/-- **Surfaces that are smoothly isotopic in the ball have equivalent boundary knots.** -/
theorem unorientedEquivalent_of_smoothlyIsotopicInBall {g' : ℕ} (hS : IsProperBallSurface K S g)
    (hS' : IsProperBallSurface K' S' g') (h : SmoothlyIsotopicInBall S S') :
    K.UnorientedEquivalent K' := by
  obtain ⟨K'', hK, h''⟩ := exists_isotopicB_isProperBallSurface hS h
  exact (Link.unorientedEquivalent_iff.2 (Or.inl hK)).trans
    (Link.unorientedEquivalent_of_carrier_eq_sphere _ _
      (image_injective.2 Subtype.val_injective (h''.2.1.symm.trans hS'.2.1)))

/-! ### A bowl and a cone -/

/-- The flat disc and the bowl `x₂ = (1 - r²) / 4`, `x₃ = 0` over it are smoothly isotopic rel
boundary. -/
theorem smoothlyIsotopicRelBoundary_bowl :
    SmoothlyIsotopicRelBoundary {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
      {x | x 2 = (1 - (x 0 ^ 2 + x 1 ^ 2)) / 4 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  have hs : ∀ t : ℝ, |t / (2 * (1 + t ^ 2))| * ‖(EuclideanSpace.single 2 1 : E4)‖ < 1 / 2 := by
    intro t
    rw [PiLp.norm_single, norm_one, mul_one, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + t ^ 2)),
      div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
  have hpush : ∀ x : E4, x 2 = 0 → x 3 = 0 →
      BallPush.push (EuclideanSpace.single 2 1) ((1 : ℝ) / (2 * (1 + 1 ^ 2))) x =
        !₂[x 0, x 1, (1 - (x 0 ^ 2 + x 1 ^ 2)) / 4, 0] := fun x h2 h3 => by
    rw [BallPush.push, BallCone.norm_eq h2 h3, Real.sq_sqrt (by positivity)]
    ext i
    fin_cases i <;> simp [h2, h3]
    ring
  have hψ := isBallIsotopy_push (s := fun t => t / (2 * (1 + t ^ 2)))
    (contDiff_id.div (contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2)))
      fun t => by positivity) (by simp) hs
  have himage : BallPush.push (EuclideanSpace.single 2 1) ((1 : ℝ) / (2 * (1 + 1 ^ 2))) ''
      {x : E4 | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} =
      {x | x 2 = (1 - (x 0 ^ 2 + x 1 ^ 2)) / 4 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
    ext y
    constructor
    · rintro ⟨x, ⟨h2, h3, h⟩, rfl⟩
      rw [hpush x h2 h3]
      simpa using h
    · rintro ⟨h2, h3, h⟩
      refine ⟨!₂[y 0, y 1, 0, 0], ⟨by simp, by simp, by simpa using h⟩, ?_⟩
      rw [hpush _ (by simp) (by simp)]
      ext i
      fin_cases i <;> simp [h2, h3]
  refine ⟨BallCone.flatDisc_subset, ?_, _, hψ,
    fun t x hx => BallPush.push_of_norm_eq (mem_sphere_zero_iff_norm.1 hx), himage⟩
  rw [← himage]
  rintro _ ⟨x, hx, rfl⟩
  exact BallPush.mapsTo_push (hs 1) (BallCone.flatDisc_subset hx)

/-- The flat disc and the cone over its boundary with its apex half way up the third axis are
topologically isotopic rel boundary. -/
theorem topologicallyIsotopicRelBoundary_cone :
    TopologicallyIsotopicRelBoundary {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
      {x | x 2 = (1 - √(x 0 ^ 2 + x 1 ^ 2)) / 2 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  refine FarFloer.HaydenSundberg.topologicallyIsotopicRelBoundary_iff_exists_homeomorph.2
    ⟨BallCone.flatDisc_subset, BallCone.cone_subset,
      BallLift.homeomorph BallCone.apex (BallCone.norm_apex.trans_lt one_half_lt_one),
      fun x hx => Subtype.ext (BallLift.lift_of_norm_eq hx), ?_⟩
  rw [← BallCone.image_lift_flatDisc]
  exact Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, BallCone.flatDisc_subset hx⟩, hx, rfl⟩)

/-- A curve on the cone `x₂ = (1 - r) / 2`, `x₃ = 0` that passes through the apex and has a
velocity there has velocity zero. -/
theorem eq_zero_of_hasDerivAt_cone {u : ℝ → E4} {D : E4} (hu : HasDerivAt u D 0)
    (h0 : u 0 0 = 0) (h1 : u 0 1 = 0)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), u s 2 = (1 - √(u s 0 ^ 2 + u s 1 ^ 2)) / 2 ∧ u s 3 = 0) : D = 0 := by
  have hc : ∀ i, HasDerivAt (fun s => u s i) (D i) 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hu
  have h2 : D 2 = 0 := by
    refine IsLocalMax.hasDerivAt_eq_zero (f := fun s => u s 2) ?_ (hc 2)
    have e := h.self_of_nhds.1
    filter_upwards [h] with s hs
    rw [e, hs.1, h0, h1]
    have := Real.sqrt_nonneg (u s 0 ^ 2 + u s 1 ^ 2)
    simp
    linarith
  have h3 : D 3 = 0 := (hc 3).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (h.mono fun s hs => hs.2))
  have hw : HasDerivAt (fun s => 1 - 2 * u s 2) 0 0 := by
    simpa [h2] using ((hc 2).const_mul 2).const_sub 1
  have hw0 : 1 - 2 * u 0 2 = 0 := by
    rw [h.self_of_nhds.1, h0, h1]
    simp
  have hi : ∀ i : Fin 4, u 0 i = 0 →
      (∀ s, |u s i| ≤ √(u s 0 ^ 2 + u s 1 ^ 2)) → D i = 0 := fun i hi hle => by
    refine (hc i).unique ((hasDerivAt_iff_isLittleO).2 ?_)
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_)
      ((hasDerivAt_iff_isLittleO).1 hw)
    filter_upwards [h] with s hs
    rw [hi, hw0]
    simp only [sub_zero, smul_zero, one_mul, Real.norm_eq_abs]
    refine (hle s).trans (le_of_eq ?_)
    rw [hs.1, abs_of_nonneg] <;> ring_nf
    exact Real.sqrt_nonneg _
  have h0' := hi 0 h0 fun s => Real.abs_le_sqrt (by nlinarith [sq_nonneg (u s 1)])
  have h1' := hi 1 h1 fun s => Real.abs_le_sqrt (by nlinarith [sq_nonneg (u s 0)])
  ext i
  fin_cases i <;> assumption

/-- The flat disc is not smoothly isotopic in the ball to the cone over its boundary. -/
theorem not_smoothlyIsotopicInBall_cone :
    ¬ SmoothlyIsotopicInBall {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}
      {x | x 2 = (1 - √(x 0 ^ 2 + x 1 ^ 2)) / 2 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  rintro ⟨hS, -, ψ, hψ, e⟩
  obtain ⟨Φ, f, hΦ, -, hf⟩ := exists_diffeomorph_of_isBallIsotopy hψ
  have himage : Φ '' {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} =
      {x | x 2 = (1 - √(x 0 ^ 2 + x 1 ^ 2)) / 2 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} :=
    (image_congr fun x hx => hΦ (hS hx)).trans e
  obtain ⟨p, hp, hpa⟩ : !₂[(0 : ℝ), 0, 1 / 2, 0] ∈
      Φ '' {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
    rw [himage]
    simp
  have hp1 : p 0 ^ 2 + p 1 ^ 2 < 1 := lt_of_le_of_ne hp.2.2 fun h => by
    have hn : ‖p‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [Fin.sum_univ_four, hp.1, hp.2.1, h]
    have h1 := (f ⟨p, mem_sphere_zero_iff_norm.2 hn⟩).2
    rw [mem_sphere_zero_iff_norm, hf, hpa, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
    simp [Fin.sum_univ_four] at h1
    norm_num at h1
  have hd : HasFDerivAt Φ (fderiv ℝ Φ p) p :=
    ((contMDiff_iff_contDiff.1 Φ.contMDiff).differentiable (by simp) p).hasFDerivAt
  have hd' : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm (Φ p)) (Φ p) :=
    ((contMDiff_iff_contDiff.1 Φ.symm.contMDiff).differentiable (by simp) _).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => p + s • (EuclideanSpace.single 0 1 : E4))
      (EuclideanSpace.single 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 1 : E4)).const_add p
  have hu : HasDerivAt (fun s : ℝ => Φ (p + s • (EuclideanSpace.single 0 1 : E4)))
      (fderiv ℝ Φ p (EuclideanSpace.single 0 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd) hline
  have hD : fderiv ℝ Φ p (EuclideanSpace.single 0 1) = 0 := by
    refine eq_zero_of_hasDerivAt_cone hu (by simp [hpa]) (by simp [hpa]) ?_
    have hc : ContinuousAt (fun s : ℝ => (p 0 + s) ^ 2 + p 1 ^ 2) 0 := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds (show _ < (1 : ℝ) by simpa using hp1))] with s hs
    have hm : Φ (p + s • (EuclideanSpace.single 0 1 : E4)) ∈
        {x : E4 | x 2 = (1 - √(x 0 ^ 2 + x 1 ^ 2)) / 2 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} :=
      himage.subset ⟨_, ⟨by simp [hp.1], by simp [hp.2.1], by simpa using hs.le⟩, rfl⟩
    exact ⟨hm.1, hm.2.1⟩
  have hid := (hd'.comp p hd).unique
    ((hasFDerivAt_id p).congr_of_eventuallyEq (Eventually.of_forall Φ.symm_apply_apply))
  have h1 := DFunLike.congr_fun hid (EuclideanSpace.single 0 1)
  rw [ContinuousLinearMap.comp_apply, hD, map_zero] at h1
  have h2 := congrArg (fun v : E4 => v 0) h1
  simp at h2

/-! ### Symmetries of a knot -/

/-- A knot is an embedded circle. -/
theorem exists_homeomorph_circle (K : Link (𝓡 3) S3 1) :
    ∃ e : Circle ≃ₜ K.carrier, ∀ t : ℝ, (e (Circle.exp t) : S3) = K 0 t := by
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  let k : C(ℝ, S3) := ⟨K 0, (K.contMDiff 0).continuous⟩
  have hfk : Function.FactorsThrough k Circle.exp := fun s t hst => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
    show K 0 s = K 0 t
    rw [hm]
    exact (show Function.Periodic (K 0) (2 * Real.pi) from K.periodic 0).int_mul m t
  let κ : C(Circle, S3) := hq.lift k hfk
  have hκ : ∀ t, κ (Circle.exp t) = K 0 t := fun t => DFunLike.congr_fun (hq.lift_comp k hfk) t
  have hinj : Function.Injective κ := fun u v huv => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    rw [hκ, hκ] at huv
    obtain ⟨-, m, hm⟩ := K.injective huv
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  have hr : range κ = K.carrier := by
    rw [Link.carrier, show (⋃ i, range (K i)) = range (K 0) from
      ext fun x => by simp [Fin.exists_fin_one]]
    exact Subset.antisymm
      (range_subset_iff.2 fun u => by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective u
        exact ⟨t, (hκ t).symm⟩)
      (range_subset_iff.2 fun t => ⟨Circle.exp t, hκ t⟩)
  exact ⟨(κ.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr), hκ⟩

/-- **A symmetry joined to the identity keeps the direction of the knot**: a smooth family of
diffeomorphisms of the sphere that keep the knot, from the identity on, does not end at one that
reverses the parameter of the knot. -/
theorem not_forall_apply_eq_neg_of_family {ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl (𝓡 3) S3 ∞) (hK : ∀ t, ψ t '' K.carrier = K.carrier) :
    ¬ ∀ t, ψ 1 (K 0 t) = K 0 (-t) := by
  intro h1
  obtain ⟨e, he⟩ := exists_homeomorph_circle K
  let F : C(unitInterval × Circle, Circle) :=
    ⟨fun p => e.symm ⟨ψ p.1 (e p.2), (hK p.1).subset (mem_image_of_mem _ (e p.2).2)⟩,
      e.symm.continuous.comp (Continuous.subtype_mk (hψ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (e.continuous.comp continuous_snd)))) _)⟩
  have hF : (ContinuousMap.id Circle).Homotopic ⟨fun z : Circle => z ^ (-1 : ℤ),
      continuous_zpow (-1)⟩ := by
    refine ⟨⟨F, fun z => ?_, fun z => ?_⟩⟩
    · refine e.symm_apply_eq.2 (Subtype.ext ?_)
      show ψ ((0 : unitInterval) : ℝ) (e z) = e z
      rw [Set.Icc.coe_zero, h0]
      rfl
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      refine e.symm_apply_eq.2 (Subtype.ext ?_)
      show ψ ((1 : unitInterval) : ℝ) (e (Circle.exp t)) = e (Circle.exp t ^ (-1 : ℤ))
      rw [Set.Icc.coe_one, he, h1, zpow_neg_one, ← Circle.exp_neg, he]
  have hd := Circle.degree_eq_of_homotopic hF
  rw [Circle.degree_id, Circle.degree_zpow] at hd
  norm_num at hd

/-- **A knot with trivial symmetry group is not invertible**: it is not isotopic to the knot with
the opposite orientation. -/
theorem not_isotopicB_reverse_of_hasTrivialSymmetryGroup (h : HasTrivialSymmetryGroup K) :
    ¬ K.IsotopicB K.reverse := fun hK => by
  obtain ⟨χ, -, -, h1⟩ := hK.exists_diffeomorph_family_sphere
  have h1' : ∀ t, χ 1 (K 0 t) = K 0 (-t) := fun t => h1 0 t
  have hc : χ 1 '' K.carrier = K.carrier := by
    have hr : K.carrier = range (K 0) := by
      rw [Link.carrier]
      exact ext fun x => by simp [Fin.exists_fin_one]
    rw [hr, ← range_comp]
    exact Subset.antisymm (range_subset_iff.2 fun t => ⟨-t, (h1' t).symm⟩)
      (range_subset_iff.2 fun t => ⟨-t, (h1' (-t)).trans (by rw [neg_neg])⟩)
  obtain ⟨ψ, hψ, h0, hψ1, hψK⟩ := h (χ 1) hc
  exact not_forall_apply_eq_neg_of_family hψ h0 hψK fun t => by rw [hψ1, h1']

end FurtherNotions.BallIsotopies

end
