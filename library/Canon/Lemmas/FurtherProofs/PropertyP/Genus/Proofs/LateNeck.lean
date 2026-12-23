/-
Necks around surfaces at late times of a covering with a plug.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.EmptyPlace
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SubNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.SheetFibres

/-!
# Necks at late times

A neck around a surface of higher genus is a covering.  Its outer part stays in place when odd tori
in it are replaced, so that it lies in the new covering at late times.  Copies of the surface there
are moved into the sheets.

## Main definitions

* `FurtherProofs.PropertyP.BandedSurface.IsLateNeck`: the neck at late times.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsModel.exists_isLateNeck`
* `FurtherProofs.PropertyP.BandedSurface.IsLateNeck.number_places`
-/

open scoped Manifold ContDiff ComplexConjugate Quaternion Topology
open Complex Filter Set Metric Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

/-- The neck `K` is the part of the covering at late times.  The coordinates in the plane differ by
the map `v` to the circle. -/
structure BandedSurface.IsLateNeck (B : BandedSurface) {V : ℂ → ℂ} {hV : IsPlaneFun V} {k : ℕ}
    [NeZero k] {K : SurfaceNeck} (v : K → ℂ) (e : K.piece → B.piece hV k) : Prop where
  plane_eq (x : K.piece) : subPlane 1 (K.plane x) =
    (B.base hV k (e x)).proj.1 / (B.base hV k (e x)).root * v (K.base x).2
  lt_time (x : K.piece) : 4 < B.time hV k (e x)
  exists_smul_eq (y : B.piece hV k) : Real.exp (1 / 3) < ‖(B.base hV k y).proj.1‖ →
    ∃ (g : Fin 2 → ℤˣ) (x : K.piece), g • e x = y

variable {K : SurfaceNeck} {B : BandedSurface} {k : ℕ} [NeZero k]
  {G : B.piece isPlaneFun_one k → K.piece} {v : K → ℂ} {V : ℂ → ℂ} {hV : IsPlaneFun V}
  {f : B.piece isPlaneFun_one k → B.piece hV k}

/-- A map of the coverings which respects the coordinates at early and at late times reaches all
points at these times, up to the group. -/
theorem BandedSurface.exists_smul_eq (hf : ∀ x, 4 < |B.time isPlaneFun_one k x| →
      (B.base hV k (f x)).proj = (B.base isPlaneFun_one k x).proj ∧
      (B.base hV k (f x)).root = (B.base isPlaneFun_one k x).root) {y : B.piece hV k}
    (hy : 4 < |B.time hV k y|) : ∃ (g : Fin 2 → ℤˣ) (x : B.piece isPlaneFun_one k),
      B.time isPlaneFun_one k x = B.time hV k y ∧ g • f x = y := by
  have h2 : B.hole isPlaneFun_one (B.base hV k y).proj = (B.base hV k y).root ^ k := by
    rw [RootSpace.root_pow]
    set p := (B.base hV k y).proj
    by_cases hs : p.2 ∈ range B.band
    · obtain ⟨q, hq⟩ := hs
      rw [← Prod.mk.eta (p := p), ← hq, BandedSurface.hole_band, BandedSurface.hole_band,
        hV.eq_one, Pi.one_apply]
      refine le_trans ?_ (abs_im_le_norm _)
      have h3 : 4 < |planeTime p.1| := hy
      simpa using (by linarith : (3 : ℝ) ≤ |planeTime p.1|)
    · exact (BandedSurface.hole_of_notMem _ p.1 hs).trans
        (BandedSurface.hole_of_notMem hV p.1 hs).symm
  obtain ⟨x, hx⟩ : ∃ x : B.piece isPlaneFun_one k, B.base isPlaneFun_one k x =
      RootSpace.mk _ _ (RootSpace.root_ne_zero _) h2 :=
    (IsLabelling.range_base (hA := B.isLabelling isPlaneFun_one k)
      (hE := SurfaceNeck.finrank_neck) (he := B.isLocalFrameOn isPlaneFun_one k)).ge
        (IsLabelling.base_mem y)
  have ht : B.time isPlaneFun_one k x = B.time hV k y := by
    rw [time, time, hx, RootSpace.proj_mk]
  obtain ⟨h3, h4⟩ := hf x (by rwa [ht])
  obtain ⟨g, hg⟩ := IsLabelling.base_eq_iff.1 (show B.base hV k (f x) = B.base hV k y from
    RootSpace.ext (h3.trans (by rw [hx, RootSpace.proj_mk]))
      (h4.trans (by rw [hx, RootSpace.root_mk])))
  exact ⟨g, x, ht, hg⟩

namespace SurfaceNeck.IsModel

variable (h : K.IsModel B G v)

include h

theorem norm_eq_one (s : K) : ‖v s‖ = 1 := by
  rcases h.eq_one_or with rfl | ⟨e, m, he, rfl, -⟩
  · exact norm_one
  · exact Circle.norm_coe _

theorem contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ v := by
  rcases h.eq_one_or with rfl | ⟨e, m, he, rfl, -⟩
  · exact contMDiff_const
  · exact he.contMDiff_dualMap

/-- **The outer part of the neck** in a covering which agrees with the neck at late times. -/
theorem exists_isLateNeck (hf : ∀ x, 4 < |B.time isPlaneFun_one k x| →
      (B.base hV k (f x)).proj = (B.base isPlaneFun_one k x).proj ∧
      (B.base hV k (f x)).root = (B.base isPlaneFun_one k x).root)
    {σ : K.piece → K.piece} (hσ : ∀ x, K.base (σ x) = (subPlane 1 (K.plane x), (K.base x).2)) :
    ∃ e : K.piece → B.piece hV k, B.IsLateNeck v e ∧
      ∀ x, ∃ x', 4 < B.time isPlaneFun_one k x' ∧ G x' = σ x ∧ f x' = e x := by
  choose τ hτ using fun x => h.surjective (σ x)
  have h1 (x : B.piece isPlaneFun_one k) :
      ‖(B.base isPlaneFun_one k x).proj.1‖ = ‖K.plane (G x)‖ := by
    rw [h.plane_eq, norm_mul, h.norm_eq_one, mul_one, norm_div,
      BandedSurface.norm_root_eq_one fun _ => rfl, div_one]
  have hexp : 3 / 2 < Real.exp (1 / 3) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h2 := Real.add_one_lt_exp (x := ((2 : ℕ) : ℝ) * (1 / 3)) (by norm_num)
    push_cast at h2 ⊢
    linarith
  have ht {W : ℂ → ℂ} {hW : IsPlaneFun W} {x : B.piece hW k}
      (hx : Real.exp (1 / 3) < ‖(B.base hW k x).proj.1‖) : 4 < B.time hW k x := by
    have h2 := pow_lt_pow_left₀ hx (Real.exp_pos _).le two_ne_zero
    show 4 < 8 * (‖(B.base hW k x).proj.1‖ ^ 2 - 1)
    linarith
  have hlog (x : K.piece) : Real.log ‖K.plane x‖ ∈ Ioo (-1) 1 := by
    have h2 := SurfaceNeck.base_mem x
    have h3 : 0 < ‖K.plane x‖ := norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x)
    exact ⟨(Real.lt_log_iff_exp_lt h3).2 h2.1, (Real.log_lt_iff_lt_exp h3).2 h2.2⟩
  have hσp (x : K.piece) : K.plane (σ x) = subPlane 1 (K.plane x) := congrArg Prod.fst (hσ x)
  have hτt (x : K.piece) : Real.exp (1 / 3) < ‖(B.base isPlaneFun_one k (τ x)).proj.1‖ := by
    have h2 := log_norm_subPlane (j := 1) (SurfaceNeck.plane_ne_zero x)
    rw [h1, hτ]
    rw [← hσp] at h2
    rw [← Real.lt_log_iff_exp_lt (norm_pos_iff.2 (SurfaceNeck.plane_ne_zero _)), h2]
    linarith [(hlog x).1]
  have hfτ (x : K.piece) := hf (τ x) (lt_abs.2 (.inl (ht (hτt x))))
  refine ⟨fun x => f (τ x), ⟨fun x => ?_, fun x => ht ?_, fun y hy => ?_⟩,
    fun x => ⟨τ x, ht (hτt x), hτ x, rfl⟩⟩
  · rw [(hfτ x).1, (hfτ x).2, ← hσp, ← hτ, h.plane_eq, hτ, hσ]
  · rw [(hfτ x).1]
    exact hτt x
  · obtain ⟨g₀, x₀, hx₀, rfl⟩ := BandedSurface.exists_smul_eq hf (lt_abs.2 (.inl (ht hy)))
    have h2 := hf x₀ (by rw [hx₀]; exact lt_abs.2 (.inl (ht hy)))
    rw [BandedSurface.base_smul, h2.1, h1] at hy
    -- the point of the neck
    obtain ⟨z, s, hzs⟩ : ∃ z s, K.base (G x₀) = (z, s) := ⟨_, _, rfl⟩
    have hz : K.plane (G x₀) = z := congrArg Prod.fst hzs
    have hL := hlog (G x₀)
    rw [hz] at hy hL
    have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans hy
    have hz1 : 1 / 3 < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hz0).2 hy
    set w : ℂ := Real.exp (2 * Real.log ‖z‖ - 2) * z with hwdef
    have hw : Real.log ‖w‖ = 3 * Real.log ‖z‖ - 2 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.log_mul (Real.exp_pos _).ne' hz0.ne', Real.log_exp]
      ring
    have hw0 : 0 < ‖w‖ := by
      rw [norm_mul, norm_real]
      exact mul_pos (norm_pos_iff.2 (Real.exp_pos _).ne') hz0
    have hwz : subPlane 1 w = z := by
      have h3 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply, sq, sq]
      have h4 : (2 * 1 - ((2 : ℕ) : ℝ) * (3 * Real.log ‖z‖ - 2)) / 3 +
          (2 * Real.log ‖z‖ - 2) = 0 := by
        push_cast
        ring
      rw [subPlane, h3, Real.log_pow, hw, hwdef, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, h4,
        Real.exp_zero, ofReal_one, one_mul]
    obtain ⟨x₁, hx₁⟩ : (w, s) ∈ range K.base := SurfaceNeck.range_base.ge
      ⟨(Real.lt_log_iff_exp_lt hw0).1 (by rw [hw]; linarith),
        (Real.log_lt_iff_lt_exp hw0).1 (by rw [hw]; linarith [hL.2])⟩
    obtain ⟨g, hg⟩ := SurfaceNeck.base_eq_iff.1 (show K.base (σ x₁) = K.base (G x₀) by
      rw [hσ, SurfaceNeck.plane, hx₁, hzs, hwz])
    have h3 : g • τ x₁ = x₀ := h.isPart.injective (by rw [h.isPart.map_smul, hτ, hg])
    have h4 : B.base isPlaneFun_one k (τ x₁) = B.base isPlaneFun_one k x₀ := by
      rw [← h3, BandedSurface.base_smul]
    obtain ⟨g', hg'⟩ := IsLabelling.base_eq_iff.1 (show B.base hV k (f (τ x₁)) =
      B.base hV k (g₀ • f x₀) by
        rw [BandedSurface.base_smul]
        exact RootSpace.ext ((hfτ x₁).1.trans (by rw [h4, h2.1]))
          ((hfτ x₁).2.trans (by rw [h4, h2.2])))
    exact ⟨g', x₁, hg'⟩

end SurfaceNeck.IsModel

/-- Copies of the surface in a late neck. -/
theorem BandedSurface.IsLateNeck.isLatePlace {K : SurfaceNeck} {B : BandedSurface} {k : ℕ}
    [NeZero k] {v : K → ℂ} {V : ℂ → ℂ} {hV : IsPlaneFun V} {e : K.piece → B.piece hV k}
    (he : B.IsLateNeck v e) (hv : ∀ s, ‖v s‖ = 1) {Y : TwistedSpace} {κ : B.piece hV k → Y.toPiece}
    (hκ : Piece.IsPart κ) (hk : Piece.IsPart (κ ∘ e)) {F : (K.slab.map hk).angles}
    (hF : ∀ x, F.1 (κ (e x)) = K.plane x / ‖K.plane x‖ * conj (v (K.base x).2)) {i m : ℕ}
    {p : Place Y.toPiece} (hp : p ∈ (K.slab.map hk).places i (List.replicate m F)) :
    IsLatePlace κ p := by
  have hS (x : K.piece) : (K.slab.map hk).time (κ (e x)) = (Real.log ‖K.plane x‖ + 1) / 2 :=
    hk.injective.extend_apply _ _ x
  have hr (x : K.piece) : κ (e x) ∈ (K.slab.map hk).region := ⟨x, trivial, rfl⟩
  have hF1 (x : K.piece) : ‖F.1 (κ (e x))‖ = 1 := F.2.norm_eq_one _ (hr x)
  let c := Function.extend κ (B.ratio hV k) 0
  have hc (x) : c (κ x) = B.ratio hV k x := hκ.injective.extend_apply _ _ x
  have key (x : K.piece) : B.ratio hV k (e x) =
      Real.exp ((Real.log ‖K.plane x‖ + 2) / 3) * conj (F.1 (κ (e x))) := by
    have h1 := SurfaceNeck.plane_ne_zero x
    have h2 : subPlane 1 (K.plane x) =
        Real.exp ((Real.log ‖K.plane x‖ + 2) / 3) * (K.plane x / ‖K.plane x‖) := by
      have h3 : (K.plane x).re ^ 2 + (K.plane x).im ^ 2 = ‖K.plane x‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply, sq, sq]
      have h4 : Real.exp ((Real.log ‖K.plane x‖ + 2) / 3) =
          Real.exp ((2 * 1 - Real.log (‖K.plane x‖ ^ 2)) / 3) * ‖K.plane x‖ := by
        nth_rw 3 [← Real.exp_log (norm_pos_iff.2 h1)]
        rw [← Real.exp_add, Real.log_pow]
        congr 1
        push_cast
        ring
      rw [subPlane, h3, h4]
      have h5 : (‖K.plane x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1)
      push_cast
      field_simp
    have h3 : v (K.base x).2 * conj (v (K.base x).2) = 1 := by
      rw [mul_conj', hv, ofReal_one, one_pow]
    have h4 : (B.base hV k (e x)).proj.1 / (B.base hV k (e x)).root =
        Real.exp ((Real.log ‖K.plane x‖ + 2) / 3) * F.1 (κ (e x)) := by
      rw [hF, ← mul_assoc, ← h2, he.plane_eq, mul_assoc, h3, mul_one]
    rw [ratio, h4, map_mul, conj_ofReal]
  let A : ℂ →L[ℝ] ℂ := ofRealCLM.comp ((2 / 3 : ℝ) • reCLM) + (ofRealCLM.comp imCLM).smulRight I
  have hA (u : ℂ) : A u = (2 / 3 * u.re : ℝ) + u.im * I := by simp [A]
  have hAt (t : ℝ) : -Complex.exp (A t + 1 / 3) = (-Real.exp ((2 * t + 1) / 3) : ℝ) := by
    rw [hA]
    push_cast
    congr 2
    simp
    ring
  obtain ⟨t, ht, h1⟩ := Slab.exists_isPoint_of_mem_places (c := c)
    (V := κ '' {x | 4 < B.time hV k x}) (κ := fun u => -Complex.exp (A u + 1 / 3))
    (fun t ht => by
      refine ⟨_, (A.hasStrictFDerivAt.add_const (1 / 3)).cexp.neg, ?_⟩
      have h1 := hAt t
      rw [ofReal_neg, neg_inj] at h1
      have h2 := Real.exp_pos ((2 * t + 1) / 3)
      rw [h1]
      generalize Real.exp ((2 * t + 1) / 3) = r at h2
      have h3 : A 1 = (2 / 3 : ℝ) ∧ A I = I := by simp [hA]
      have h4 : conj (-((r : ℂ) • ((2 / 3 : ℝ) : ℂ))) * -((r : ℂ) • I) =
          (2 / 3 * r ^ 2 : ℝ) * I := by
        simp only [smul_eq_mul, map_mul, map_neg, conj_ofReal]
        push_cast
        ring
      rw [neg_apply, neg_apply, smul_apply, smul_apply, h3.1, h3.2, h4, im_ofReal_mul, I_im,
        mul_one]
      positivity) (by
      rintro _ ⟨x, -, rfl⟩ -
      refine ⟨⟨e x, he.lt_time x, rfl⟩, ?_⟩
      filter_upwards [(K.slab.map hk).isOpen_region.mem_nhds (hr x)]
      rintro _ ⟨y, -, rfl⟩
      have h1 := congrArg conj (Complex.norm_mul_exp_arg_mul_I (-F.1 (κ (e y))))
      rw [norm_neg, hF1, ofReal_one, one_mul, ← exp_conj, map_neg, map_mul, conj_ofReal, conj_I,
        mul_neg] at h1
      have h2 : A ((K.slab.map hk).time (κ (e y)) - (-F.1 (κ (e y))).arg * I) + 1 / 3 =
          ((Real.log ‖K.plane y‖ + 2) / 3 : ℝ) + -((-F.1 (κ (e y))).arg * I) := by
        rw [hA, hS]
        apply Complex.ext <;> simp
        ring
      rw [Function.comp_apply, hc, key, h2, exp_add, h1, ofReal_exp]
      ring) (by
      rintro _ ⟨x, hx, rfl⟩ t ht hxt
      rw [hc, hAt] at hxt
      have h1 : ‖B.ratio hV k x‖ = ‖(B.base hV k x).proj.1‖ := by
        rw [ratio, RCLike.norm_conj, norm_div,
          norm_root_of_le (le_abs.2 (.inl (by linarith [mem_ofPred.1 hx]))), div_one]
      have h2 : Real.exp (1 / 3) < Real.exp ((2 * t + 1) / 3) :=
        Real.exp_lt_exp.2 (by linarith [ht.1])
      obtain ⟨g, y, rfl⟩ := he.exists_smul_eq x (by
        rwa [← h1, hxt, norm_real, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le])
      have h3 : κ (g • e y) = κ (e (g • y)) := (hκ.map_smul g _).trans (hk.map_smul g y).symm
      have h4 : B.ratio hV k (g • e y) = B.ratio hV k (e y) := by
        rw [ratio, ratio, base_smul]
      rw [h4, key] at hxt
      have h5 := congrArg norm hxt
      rw [norm_mul, RCLike.norm_conj, hF1, mul_one, norm_real, norm_real, norm_neg,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_eq_exp] at h5
      refine ⟨h3 ▸ hr _, ?_, ?_⟩
      · rw [h3, hS, SurfaceNeck.plane, SurfaceNeck.base_smul]
        change (Real.log ‖K.plane y‖ + 1) / 2 = t
        linarith
      · rw [hκ.map_smul, F.2.apply_smul g _ (hr y)]
        rw [h5, ofReal_neg, ← mul_neg_one] at hxt
        have h6 := mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') hxt
        exact (starRingEnd ℂ).injective (h6.trans (by simp))) hp
  rw [hAt] at h1
  have h2 : Real.exp (1 / 3) < Real.exp ((2 * t + 1) / 3) := Real.exp_lt_exp.2 (by linarith [ht.1])
  refine ⟨_, ⟨?_, Real.exp_pos _, Real.exp_lt_exp.2 (by linarith [ht.2])⟩, h1⟩
  have h3 := Real.add_one_lt_exp (x := ((2 : ℕ) : ℝ) * (1 / 3)) (by norm_num)
  have h4 := pow_lt_pow_left₀ h2 (Real.exp_pos _).le two_ne_zero
  rw [← Real.exp_nat_mul] at h4
  push_cast at h3 h4
  linarith

section Number

variable {n : Counting} (hn : IsInvariant n) (hv : VanishesOnTori n) {Y : TwistedSpace}
  (hY : Y.IsConnected) {K : SurfaceNeck} {B : BandedSurface} {k : ℕ} [NeZero k]
  {G : B.piece isPlaneFun_one k → K.piece} {v : K → ℂ} (h : K.IsModel B G v)

include hn hv hY h

/-- The map `v` may be dropped from the angle of a neck. -/
theorem SurfaceNeck.IsModel.exists_angle {d : K.piece → Y.toPiece} (hd : Piece.IsPart d) :
    ∃ F : (K.slab.map hd).angles,
      (∀ x, F.1 (d x) = K.plane x / ‖K.plane x‖ * conj (v (K.base x).2)) ∧
      ∀ l : List (Place Y.toPiece), IsSeparated l → (∀ p ∈ l, Disjoint p.zeros (range d)) → ∀ m,
        n Y (K.places hd m ++ l) =
          n Y ((K.slab.map hd).places 0 (List.replicate m F) ++ l) := by
  have hv2 : K.slab.IsAngle fun x => v (K.base x).2 :=
    ⟨(h.contMDiff.comp (contMDiff_snd.comp SurfaceNeck.contMDiff_base)).contMDiffOn,
      fun x _ => h.norm_eq_one _, fun g x _ => by rw [SurfaceNeck.base_smul]⟩
  have hv3 : K.slab.IsAngle fun x => conj (v (K.base x).2) :=
    ⟨conjCLE.contDiff.contMDiff.comp_contMDiffOn hv2.contMDiffOn,
      fun x hx => (RCLike.norm_conj _).trans (hv2.norm_eq_one x hx),
      fun g x hx => congrArg conj (hv2.apply_smul g x hx)⟩
  have hv4 := K.isAngle_slab.mul hv3
  set S := K.slab.map hd
  let F₁ : S.angles := ⟨_, hv4.map hd⟩
  let F₂ : S.angles := ⟨_, hv2.map hd⟩
  have hF : (⟨_, K.isAngle_slab.map hd⟩ : S.angles) = F₁ * F₂ := by
    refine Subtype.ext (Eq.trans ?_ (Function.extend_mul d _ _ _ _))
    show Function.extend d (fun x => K.plane x / ‖K.plane x‖) 0 = _
    rw [mul_zero]
    refine congrArg (fun f : K.piece → ℂ => Function.extend d f 0) (funext fun x => ?_)
    have h1 : conj (v (K.base x).2) * v (K.base x).2 = 1 := by
      rw [conj_mul', h.norm_eq_one, ofReal_one, one_pow]
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, h1, mul_one]
  refine ⟨F₁, fun x => hd.injective.extend_apply _ _ x, fun l hl hld m => ?_⟩
  show n Y (S.places 0 (List.replicate m _) ++ l) = _
  rw [hF]
  refine hn.places_replicate_mul hY (fun hab l hl hlf => ?_) hl (fun p hp x hx hxS _ =>
    disjoint_left.1 (hld p hp) hx (image_subset_range _ _ hxS)) m
  rcases h.eq_one_or with rfl | ⟨e, i, he, rfl, hi, he'⟩
  · refine hn.number_eq_zero hY (eq_empty_of_forall_notMem fun x ⟨hxS, hx⟩ => ?_) hl
    obtain ⟨y, -, rfl⟩ := hxS
    have h1 : S.placeFun F₂.1 _ _ (d y) = 0 := hx
    have h2 : F₂.1 (d y) = 1 :=
      hd.injective.extend_apply (fun x => (1 : K → ℂ) (K.base x).2) 0 y
    rw [Slab.placeFun, h2] at h1
    simp at h1
  · exact hv.place_dualMap_eq_zero hn he hi he' hY hd hv2 hab hl hlf

/-- **Copies of the surface in a late neck** become copies in the slices near time zero. -/
theorem BandedSurface.IsLateNeck.number_places {U : ℂ → ℂ} {hU : IsPlug U}
    {e : K.piece → B.piece hU.isPlaneFun k} (he : B.IsLateNeck v e)
    {κ : B.piece hU.isPlaneFun k → Y.toPiece} (hκ : Piece.IsPart κ) (hk : Piece.IsPart (κ ∘ e))
    {F : ((B.slab hU k).map hκ).angles} (hF : ∀ y ∈ (B.slab hU k).region, ∃ r : ℝ, 0 < r ∧
      (B.base hU.isPlaneFun k y).proj.1 / (B.base hU.isPlaneFun k y).root = r * F.1 (κ y))
    {l : List (Place Y.toPiece)} (hl : IsSeparated l) (hlκ : ∀ p ∈ l, Disjoint p.zeros (range κ))
    (m : ℕ) : n Y (K.places hk m ++ l) =
      n Y (((B.slab hU k).map hκ).places 0 (List.replicate m F) ++ l) := by
  have hld : ∀ p ∈ l, Disjoint p.zeros (range (κ ∘ e)) := fun p hp =>
    (hlκ p hp).mono_right (range_comp_subset_range e κ)
  obtain ⟨F₁, hF₁, h1⟩ := h.exists_angle hn hv hY hk
  have h2 := number_late hn hv hY hκ hF (P := (K.slab.map hk).places 0 (List.replicate m F₁))
    (fun p hp => he.isLatePlace h.norm_eq_one hκ hk hF₁ hp) (Slab.isSeparated_places hl
      fun p hp x hx hxS _ => disjoint_left.1 (hld p hp) hx (image_subset_range _ _ hxS)) hlκ
  rw [h1 l hl hld m, h2, Slab.length_places, List.length_replicate]

end Number

end FurtherProofs.PropertyP
