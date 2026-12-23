/-
Straight lanes of sheets as pieces of sheets of moving strands.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SheetPieces
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Pieces

/-!
# Straight lanes

Where the sheets of a family are straight lanes over some radii, one for each strand and with its
direction, and a map `R` of `ℝ⁴` takes the lane of each strand to the strand moving along `γ`,
the images of their points, positive bases and fields are those of the sheets of the moving
strands.  At a lane the differential of the slice function is a multiple of the last coordinate,
so a positive basis of the lane is the image of a pair of positive determinant in the radius and
the angle of the strand.

## Main results

* `Lasagna.TwistModel.image_lanes`: the three sets.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The tangent map of a map between vector spaces. -/
private theorem tangentMap_vectorSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (v : TangentBundle 𝓘(ℝ, E) E) :
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) f v = ⟨f v.proj, fderiv ℝ f v.proj v.2⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f v.proj v.2 = _
  rw [mfderiv_eq_fderiv]
  rfl

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The differential of a lane along the radius and the angle of its strand. -/
private theorem fderiv_lane {P : Piece m} (hP : P.IsValid) {R : EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)} (hR : Differentiable ℝ R) {γ : Strand k → ℝ → ℂ} {e : Strand k}
    (hγ : ContDiff ℝ ∞ (γ e)) (hidx : P.idx = e.1) {r θ x : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) 1)
    (hmove : ∀ᶠ s in 𝓝 r, ∀ t, R (s • tubeFun T e.1 (t, P.coord x)) = s • tubeFun T e.1 (t, γ e s))
    (v : ℝ × ℝ) :
    fderiv ℝ R (sheetMap T P.idx P.dir P.coord (lift (lanePoint r P.dir (e.direction * θ) x)))
        (fderiv ℝ (sheetMap T P.idx P.dir P.coord)
          (lift (lanePoint r P.dir (e.direction * θ) x))
          (lift ((-v.1) • Complex.exp ((-P.dir * (e.direction * θ) : ℝ) * Complex.I) +
            (-P.dir * e.direction * v.2) • (Complex.I * (lanePoint r P.dir (e.direction * θ) x).1),
            0))) =
      fderiv ℝ (strandSheet T γ e) (r, θ) v := by
  set q := lanePoint r P.dir (e.direction * θ) x
  have hr2 : r < 2 := by linarith [hr.2]
  have hq : lift q ∈ radialDomain := by
    have h := norm_lanePoint hr2.le P.dir (e.direction * θ) x
    refine ⟨fun h0 => ?_, show ‖q.1‖ < 2 by rw [h]; linarith [hr.1]⟩
    rw [show q.1 = 0 from h0, norm_zero] at h
    linarith
  have hlin : ∀ c u : ℝ, HasDerivAt (fun s : ℝ => c + s * u) u 0 := fun c u => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add c
  have hrad : HasDerivAt (fun s : ℝ => ((2 - (r + s * v.1) : ℝ) : ℂ)) ((-v.1 : ℝ) : ℂ) 0 :=
    ((hlin r v.1).const_sub 2).ofReal_comp
  have hang : HasDerivAt
      (fun s : ℝ => Complex.exp ((-P.dir * (e.direction * (θ + s * v.2)) : ℝ) * Complex.I))
      (Complex.exp ((-P.dir * (e.direction * θ) : ℝ) * Complex.I) *
        (((-P.dir * (e.direction * v.2) : ℝ) : ℂ) * Complex.I)) 0 := by
    have h := ((((hlin θ v.2).const_mul e.direction).const_mul (-P.dir)).ofReal_comp.mul_const
      Complex.I).cexp
    simpa using h
  have hc : HasDerivAt
      (fun s : ℝ => lift (lanePoint (r + s * v.1) P.dir (e.direction * (θ + s * v.2)) x))
      (lift ((-v.1) • Complex.exp ((-P.dir * (e.direction * θ) : ℝ) * Complex.I) +
        (-P.dir * e.direction * v.2) • (Complex.I * q.1), 0)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => lanePoint (r + s * v.1) P.dir (e.direction * (θ + s * v.2)) x)
        ((-v.1) • Complex.exp ((-P.dir * (e.direction * θ) : ℝ) * Complex.I) +
          (-P.dir * e.direction * v.2) • (Complex.I * q.1), 0) 0 := by
      refine ((hrad.mul hang).congr_deriv ?_).prodMk (hasDerivAt_const _ x)
      simp only [q, lanePoint, shellArg, zero_mul, add_zero, Complex.real_smul]
      push_cast
      ring
    exact lift.hasFDerivAt.comp_hasDerivAt 0 h1
  have hg : HasFDerivAt (fun p => R (sheetMap T P.idx P.dir P.coord p))
      ((fderiv ℝ R (sheetMap T P.idx P.dir P.coord (lift q))).comp
        (fderiv ℝ (sheetMap T P.idx P.dir P.coord) (lift q))) (lift q) :=
    (hR _).hasFDerivAt.comp (lift q) ((contDiffAt_sheetMap (T := T) (i := P.idx) hP.dir_eq
      hP.contDiff_coord hq).differentiableAt (by simp)).hasFDerivAt
  have h1 := hg.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp [q])
  have hline : HasDerivAt (fun s : ℝ => ((r + s * v.1, θ + s * v.2) : ℝ × ℝ)) v 0 :=
    (hlin r v.1).prodMk (hlin θ v.2)
  have h2 := ((contDiff_strandSheet T e hγ).differentiable (by simp) (r, θ)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have hev : Tendsto (fun s : ℝ => r + s * v.1) (𝓝 0) (𝓝 r) := by
    simpa using (hlin r v.1).continuousAt.tendsto
  filter_upwards [hev.eventually (hmove.and (Iio_mem_nhds hr2))] with s hs
  show R (sheetMap T P.idx P.dir P.coord (lift (lanePoint _ _ _ _))) = strandSheet T γ e _
  rw [sheetMap_lanePoint hP.dir_eq hs.2, hidx]
  exact hs.1 _

variable {J : Type} {P : J → Piece m} {Jr : Set ℝ} {lane : Strand k → J × ℝ}

/-- **Straight lanes give pieces of sheets.**  If over the radii `Jr` the zeros of the sheets `P`
are straight lanes, one for each strand and of its direction, and `R` takes each lane to its strand
along `γ` and the field to the vectors `V`, then the images of the points, of the positive bases
and of the field are those of the sheets of the moving strands over `Jr`. -/
theorem image_lanes (hP : ∀ j, (P j).IsValid) (hJr : Jr ⊆ Icc (1 / 2) 1)
    (hmem : ∀ r ∈ Jr, ∀ j, ∀ q : Slice, ‖q.1‖ = 2 - r →
      ((P j).fn q = 0 ↔ ∃ e, lane e = (j, q.2)))
    (hidx : ∀ e, (P (lane e).1).idx = e.1)
    (hflat : ∀ e, ∀ r ∈ Jr, ∀ w : ℂ, ‖w‖ = 2 - r →
      (∀ v, fderiv ℝ (P (lane e).1).fn (w, (lane e).2) (v, 0) = 0) ∧
        0 < e.direction * (P (lane e).1).dir * fderiv ℝ (P (lane e).1).fn (w, (lane e).2) (0, 1))
    {R : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hR : Differentiable ℝ R)
    {γ V : Strand k → ℝ → ℂ} (hγ : ∀ e, ContDiff ℝ ∞ (γ e))
    (hmove : ∀ e, ∀ r ∈ Jr, ∀ᶠ s in 𝓝 r, ∀ t,
      R (s • tubeFun T e.1 (t, (P (lane e).1).coord (lane e).2)) = s • tubeFun T e.1 (t, γ e s))
    (hfield : ∀ e, ∀ r ∈ Jr, ∀ t,
      fderiv ℝ R (sheetMap T (P (lane e).1).idx (P (lane e).1).dir (P (lane e).1).coord
          (lift (lanePoint r (P (lane e).1).dir t (lane e).2)))
        (fderiv ℝ (sheetMap T (P (lane e).1).idx (P (lane e).1).dir (P (lane e).1).coord)
          (lift (lanePoint r (P (lane e).1).dir t (lane e).2))
          ((P (lane e).1).field (lanePoint r (P (lane e).1).dir t (lane e).2))) =
        r • fderiv ℝ (tubeFun T e.1) (t, γ e r) ((0 : ℝ), V e r)) :
    R '' (⋃ j, sheetMap T (P j).idx (P j).dir (P j).coord ''
        (lift '' {q ∈ window (P j).fn | 2 - ‖q.1‖ ∈ Jr})) = sheetPoints T γ Jr ∧
    Prod.map (tangentMap (𝓡 4) (𝓡 4) R) (tangentMap (𝓡 4) (𝓡 4) R) ''
        (⋃ j, Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T (P j).idx (P j).dir (P j).coord))
          (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T (P j).idx (P j).dir (P j).coord)) ''
            levelFrames (P j).fn {q ∈ window (P j).fn | 2 - ‖q.1‖ ∈ Jr}) = sheetBases T γ Jr ∧
    tangentMap (𝓡 4) (𝓡 4) R ''
        (⋃ j, (P j).fieldAt T '' {q ∈ window (P j).fn | 2 - ‖q.1‖ ∈ Jr}) =
      sheetVectors T γ V Jr := by
  set S := fun j => {q ∈ window (P j).fn | 2 - ‖q.1‖ ∈ Jr}
  have hdd : ∀ (e : Strand k) (t : ℝ), e.direction * (e.direction * t) = t := fun e t => by
    rcases e.direction_eq with hd | hd <;> simp [hd]
  have hin : ∀ (e : Strand k), ∀ r ∈ Jr, ∀ θ : ℝ,
      lanePoint r (P (lane e).1).dir (e.direction * θ) (lane e).2 ∈ S (lane e).1 :=
    fun e r hr θ => by
    obtain ⟨h1, h2⟩ := hJr hr
    have hn := norm_lanePoint (show r ≤ 2 by linarith) (P (lane e).1).dir (e.direction * θ)
      (lane e).2
    refine ⟨⟨(hmem r hr _ _ hn).2 ⟨e, rfl⟩, windowFun_nonneg_iff.2 ?_⟩, ?_⟩
    · rw [hn]
      exact ⟨by linarith, by linarith⟩
    · rwa [hn, sub_sub_cancel]
  have hout : ∀ j, ∀ q ∈ S j, ∃ (e : Strand k) (r θ : ℝ), r ∈ Jr ∧ (lane e).1 = j ∧
      q = lanePoint r (P j).dir (e.direction * θ) (lane e).2 := fun j q hq => by
    have hn : ‖q.1‖ = 2 - (2 - ‖q.1‖) := (sub_sub_cancel _ _).symm
    obtain ⟨e, he⟩ := (hmem _ hq.2 j q hn).1 hq.1.1
    obtain ⟨t, ht⟩ := exists_lanePoint (hP j).dir_eq hn
    exact ⟨e, _, e.direction * t, hq.2, by rw [he], by rw [hdd, he]; exact ht⟩
  have hpt : ∀ (e : Strand k), ∀ r ∈ Jr, ∀ θ : ℝ,
      R (sheetMap T (P (lane e).1).idx (P (lane e).1).dir (P (lane e).1).coord
        (lift (lanePoint r (P (lane e).1).dir (e.direction * θ) (lane e).2))) =
      strandSheet T γ e (r, θ) := fun e r hr θ => by
    rw [sheetMap_lanePoint (hP _).dir_eq (by linarith [(hJr hr).2] : r < 2), hidx]
    exact (hmove e r hr).self_of_nhds _
  refine ⟨?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨-, ⟨-, ⟨j, rfl⟩, -, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨e, r, θ, hr, rfl, rfl⟩ := hout j q hq
      exact ⟨e, r, θ, hr, hpt e r hr θ⟩
    · rintro ⟨e, r, θ, hr, rfl⟩
      exact ⟨_, mem_iUnion.2 ⟨(lane e).1, _, ⟨_, hin e r hr θ, rfl⟩, rfl⟩, hpt e r hr θ⟩
  · -- a vector of the lane is that of a pair in the radius and the angle
    let vec : Strand k → ℝ → ℝ → ℝ × ℝ → Slice := fun e r θ v =>
      ((-v.1) • Complex.exp ((-(P (lane e).1).dir * (e.direction * θ) : ℝ) * Complex.I) +
        (-(P (lane e).1).dir * e.direction * v.2) •
          (Complex.I * (lanePoint r (P (lane e).1).dir (e.direction * θ) (lane e).2).1), 0)
    have hvec : ∀ (e : Strand k), ∀ r ∈ Jr, ∀ (θ : ℝ) (v : ℝ × ℝ),
        tangentMap (𝓡 4) (𝓡 4) R (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4)
          (sheetMap T (P (lane e).1).idx (P (lane e).1).dir (P (lane e).1).coord)
          (liftVec (lanePoint r (P (lane e).1).dir (e.direction * θ) (lane e).2) (vec e r θ v))) =
        ⟨strandSheet T γ e (r, θ), fderiv ℝ (strandSheet T γ e) (r, θ) v⟩ := fun e r hr θ v => by
      rw [tangentMap_vectorSpace, tangentMap_vectorSpace]
      exact Bundle.TotalSpace.ext (hpt e r hr θ) (heq_of_eq
        (fderiv_lane (hP _) hR (hγ e) (hidx e) (hJr hr) (hmove e r hr) v))
    have hsign : ∀ (e : Strand k), ∀ r ∈ Jr, ∀ (θ : ℝ) (u v : ℝ × ℝ),
        let q := lanePoint r (P (lane e).1).dir (e.direction * θ) (lane e).2
        fderiv ℝ (P (lane e).1).fn q (vec e r θ u) = 0 ∧
          ((∀ n, 0 < fderiv ℝ (P (lane e).1).fn q n → 0 < sliceDet n (vec e r θ u) (vec e r θ v)) ↔
            0 < u.1 * v.2 - u.2 * v.1) := fun e r hr θ u v => by
      intro q
      obtain ⟨h1, h2⟩ := hJr hr
      obtain ⟨hz, hg⟩ := hflat e r hr q.1 (norm_lanePoint (by linarith) _ _ _)
      have hq0 : (P (lane e).1).fn q = 0 := (hin e r hr θ).1.1
      refine ⟨hz _, ?_⟩
      rw [sliceDet_pos_iff (fderiv_gradient_pos ((hP _).isSheet.regular q hq0)) (hz _) (hz _),
        sliceDet_apply]
      simp only [LevelSheet.gradient]
      rw [show fderiv ℝ (P (lane e).1).fn q (1, 0) = 0 from hz 1,
        show fderiv ℝ (P (lane e).1).fn q (Complex.I, 0) = 0 from hz Complex.I]
      set g := fderiv ℝ (P (lane e).1).fn (q.1, (lane e).2) (0, 1)
      rw [show fderiv ℝ (P (lane e).1).fn q (0, 1) = g from rfl]
      have key : g * ((vec e r θ u).1.re * (vec e r θ v).1.im -
          (vec e r θ u).1.im * (vec e r θ v).1.re) =
          e.direction * (P (lane e).1).dir * g * (2 - r) * (u.1 * v.2 - u.2 * v.1) := by
        simp only [vec, lanePoint, shellArg]
        set φ := -(P (lane e).1).dir * (e.direction * θ)
        simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.real_smul]
        linear_combination (e.direction * (P (lane e).1).dir * g * (2 - r) *
          (u.1 * v.2 - u.2 * v.1)) * Real.cos_sq_add_sin_sq φ
      simp only [zero_mul, mul_zero, sub_zero, zero_add]
      exact ⟨fun h => by
          by_contra hc
          nlinarith [mul_pos hg (show 0 < 2 - r by linarith), not_lt.1 hc],
        fun h => by have := mul_pos (mul_pos hg (show 0 < 2 - r by linarith)) h; linarith⟩
    ext p
    constructor
    · rintro ⟨-, ⟨-, ⟨j, rfl⟩, -, ⟨q, u, v, hq, -, hu, hv, hpos, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨e, r, θ, hr, rfl, rfl⟩ := hout j q hq
      obtain ⟨h1, h2⟩ := hJr hr
      set q := lanePoint r (P (lane e).1).dir (e.direction * θ) (lane e).2
      obtain ⟨hz, hg⟩ := hflat e r hr q.1 (norm_lanePoint (by linarith) _ _ _)
      have hrep : ∀ w, fderiv ℝ (P (lane e).1).fn q w = 0 → ∃ a, w = vec e r θ a := fun w hw => by
        have hw2 : w.2 = 0 := by
          rw [show w = ((w.1, 0) : Slice) + w.2 • ((0 : ℂ), (1 : ℝ)) by ext <;> simp, map_add,
            map_smul, show fderiv ℝ (P (lane e).1).fn q (w.1, 0) = 0 from hz _, zero_add,
            smul_eq_mul] at hw
          exact (mul_eq_zero.1 hw).resolve_right fun h => by
            rw [show fderiv ℝ (P (lane e).1).fn (q.1, (lane e).2) (0, 1) = 0 from h, mul_zero] at hg
            exact lt_irrefl _ hg
        set φ := -(P (lane e).1).dir * (e.direction * θ)
        set E := Complex.exp ((φ : ℝ) * Complex.I) with hE
        set c := (P (lane e).1).dir * e.direction * (2 - r) with hcdef
        have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero
          (by rcases (hP (lane e).1).dir_eq with h | h <;> simp [h]) e.direction_ne_zero)
          (by linarith)
        refine ⟨(-(w.1 / E).re, -(w.1 / E).im / c), Prod.ext ?_ hw2⟩
        simp only [vec, lanePoint, shellArg]
        rw [← hE, neg_neg,
          show (-(P (lane e).1).dir * e.direction * (-(w.1 / E).im / c)) •
            (Complex.I * (((2 - r : ℝ) : ℂ) * E)) = ((w.1 / E).im : ℂ) * Complex.I * E by
            have h : -(P (lane e).1).dir * e.direction * (-(w.1 / E).im / c) * (2 - r) =
                (w.1 / E).im := by
              field_simp
              rw [hcdef]
              ring
            calc _ = ((-(P (lane e).1).dir * e.direction * (-(w.1 / E).im / c) * (2 - r) : ℝ) : ℂ) *
                  Complex.I * E := by rw [Complex.real_smul]; push_cast; ring
              _ = _ := by rw [h],
          Complex.real_smul, ← add_mul, Complex.re_add_im,
          div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
      obtain ⟨a, rfl⟩ := hrep u hu
      obtain ⟨b, rfl⟩ := hrep v hv
      exact ⟨e, r, θ, a, b, hr, (hsign e r hr θ a b).2.1 hpos,
        Prod.ext (hvec e r hr θ a) (hvec e r hr θ b)⟩
    · rintro ⟨e, r, θ, a, b, hr, hpos, rfl⟩
      refine ⟨_, mem_iUnion.2 ⟨(lane e).1, _, ⟨_, vec e r θ a, vec e r θ b, hin e r hr θ,
        (hin e r hr θ).1.1, (hsign e r hr θ a b).1, (hsign e r hr θ b a).1,
        (hsign e r hr θ a b).2.2 hpos, rfl⟩, rfl⟩, ?_⟩
      exact Prod.ext (hvec e r hr θ a) (hvec e r hr θ b)
  · have hvf : ∀ (e : Strand k), ∀ r ∈ Jr, ∀ θ : ℝ,
        tangentMap (𝓡 4) (𝓡 4) R ((P (lane e).1).fieldAt T
          (lanePoint r (P (lane e).1).dir (e.direction * θ) (lane e).2)) =
        ⟨strandSheet T γ e (r, θ), strandSheetField T γ V e (r, θ)⟩ := fun e r hr θ => by
      rw [Piece.fieldAt, tangentMap_vectorSpace, tangentMap_vectorSpace]
      exact Bundle.TotalSpace.ext (hpt e r hr θ) (heq_of_eq (hfield e r hr _))
    ext y
    constructor
    · rintro ⟨-, ⟨-, ⟨j, rfl⟩, q, hq, rfl⟩, rfl⟩
      obtain ⟨e, r, θ, hr, rfl, rfl⟩ := hout j q hq
      exact ⟨e, r, θ, hr, hvf e r hr θ⟩
    · rintro ⟨e, r, θ, hr, rfl⟩
      exact ⟨_, mem_iUnion.2 ⟨(lane e).1, _, hin e r hr θ, rfl⟩, hvf e r hr θ⟩

end Lasagna.TwistModel

end
