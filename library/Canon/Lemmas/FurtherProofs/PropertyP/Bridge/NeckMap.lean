/-
The neck around the first hole of a cylinder with holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PathMap

/-!
# The neck around the first hole

A cylinder with holes along fibres of maps to the circle contains the neck around the first of them,
the product of an annulus with the fibre.  This holds for every complex structure of the cylinder.

## Main results

* `FurtherProofs.PropertyP.isSquareTimes_stackHole`: later holes do not change the covering.
* `FurtherProofs.PropertyP.IsStack.exists_neckMap`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Later holes** do not change the covering. -/
theorem isSquareTimes_stackHole {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {W : Type*} [TopologicalSpace W] {U : Set W}
    {t : W → ℝ} {y : W → N} (ht : ContinuousOn t U) (hy : ContinuousOn y U)
    {L : List (ℝ × (N → ℂ))} (hL : ∀ h ∈ L, IsCircleMap h.2 ∧ ∀ w ∈ U, t w < h.1) :
    IsSquareTimes U (fun _ => 1) fun w => stackHole L (t w, y w) := by
  induction L with
  | nil => exact ⟨fun _ => 1, continuousOn_const, fun w _ => ⟨one_ne_zero, by simp [stackHole]⟩⟩
  | cons h L ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.1 hL
    have h4 : IsSquareTimes U (fun _ => 1) fun w =>
        (1 - (t w - h.1) : ℂ) - (1 + (t w - h.1)) * h.2 (y w) := by
      have := h1.contMDiff.continuous
      refine .of_slitPlane continuousOn_const (by fun_prop) fun w hw => .inl ?_
      have h5 := abs_le.1 ((Complex.abs_re_le_norm (h.2 (y w))).trans_eq (h1.norm_eq_one _))
      have h6 := h2 w hw
      have h7 : ((1 - (t w - h.1) : ℂ) - (1 + (t w - h.1)) * h.2 (y w)) / 1 =
          ((1 - (t w - h.1) : ℝ) : ℂ) - ((1 + (t w - h.1) : ℝ) : ℂ) * h.2 (y w) := by
        push_cast
        ring
      rw [h7, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
      rcases le_total 0 (1 + (t w - h.1)) with h8 | h8 <;> nlinarith
    simpa [stackHole] using h4.mul (ih h3)

/-- **The hole of a neck** in the coordinates of a collar. -/
theorem IsCollar.isSquareTimes_hole {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {E : N → ℂ} {J : S × ℝ → N} {ρ : ℝ}
    (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi) {U : Set (ℂ × S)} {ε : ℝ} (hε : 0 < ε)
    (hU : ∀ w ∈ U, w.1 ≠ 0 ∧ |ε * w.1.im| < ρ) :
    IsSquareTimes U (fun w => w.1) fun w =>
      (1 - (ε * w.1.re : ℝ)) - (1 + (ε * w.1.re : ℝ)) * E (J (w.2, ε * w.1.im)) := by
  have h1 : IsSquareTimes U (fun w => w.1) fun w =>
      (⟨ε * w.1.re * Real.cos (ε * w.1.im / 2), Real.sin (ε * w.1.im / 2)⟩ : ℂ) := by
    refine .of_im (by fun_prop) (by simp only [Complex.mk_eq_add_mul_I]; fun_prop) fun w hw => ?_
    obtain ⟨h0, h1⟩ := hU w hw
    have h2 := abs_lt.1 h1
    rcases lt_trichotomy w.1.im 0 with h3 | h3 | h3
    · have := mul_neg_of_pos_of_neg hε h3
      exact .inl (mul_pos_of_neg_of_neg h3
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)))
    · refine .inr ⟨h3, by simp [h3], ?_⟩
      have h4 : w.1.re ≠ 0 := fun h => h0 (Complex.ext h h3)
      simp only [h3, mul_zero, zero_div, Real.cos_zero, mul_one]
      rw [mul_left_comm]
      exact mul_pos hε (mul_self_pos.2 h4)
    · have := mul_pos hε h3
      exact .inl (mul_pos h3 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
  obtain ⟨r, hr, h⟩ := h1.trans (FurtherProofs.PropertyP.isSquareTimes_hole
    (fun w : ℂ × S => ε * w.1.re) (β := fun w => ε * w.1.im) (by fun_prop))
  refine ⟨r, hr, fun w hw => ⟨(h w hw).1, Eq.trans ?_ (h w hw).2⟩⟩
  exact congrArg ((1 - (ε * w.1.re : ℝ) : ℂ) - (1 + (ε * w.1.re : ℝ)) * ·)
    (hJ.apply_eq w.2 _ (abs_lt.1 (hU w hw).2))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S] {a b E : N → ℂ} {c : ℝ} {L : List (ℝ × (N → ℂ))}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {J : S × ℝ → N} {ρ : ℝ} {v : N → ℍ[ℝ]}
  (H : IsStack a b ((c, E) :: L)) (hc : 0 < c) (hL : ∀ h ∈ L, c < h.1)
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
  (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
  (hb : ∃ (o : Manifold.Orientation (𝓡 2) S) (u : S → ℂ) (m : ℤ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧
    (∀ s, ‖u s‖ = 1) ∧ Odd m ∧ circlePairing o u (fun s => b (J (s, 0))) = m)

include hc hL hρ in
/-- **The neck around the first hole.** -/
theorem IsStack.exists_neckMap (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ y, v y * v y = -1) :
    ∃ (k : (hJ.neck hf H.left H.right hb).piece → (H.cylinder hf).piece) (ε : ℝ),
      0 < ε ∧ ε * Real.exp 1 < min c ρ ∧ Piece.IsPart k ∧
      Piece.CarriesField k (fun x => v (J (((hJ.neck hf H.left H.right hb).base x).2, 0)))
        (fun x => v ((H.cylinder hf).base x).2) ∧
      ∀ x, (H.cylinder hf).base (k x) = (c + ε * ((hJ.neck hf H.left H.right hb).plane x).re,
        J (((hJ.neck hf H.left H.right hb).base x).2,
          ε * ((hJ.neck hf H.left H.right hb).plane x).im)) := by
  obtain ⟨ε, hε, hερ, hε1, hεL⟩ : ∃ ε > 0, ε * Real.exp 1 < min c ρ ∧ c + ε * Real.exp 1 < 1 ∧
      ∀ h ∈ L, c + ε * Real.exp 1 < h.1 := by
    have h1 : Tendsto (fun ε => ε * Real.exp 1) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_mul_const _).tendsto' _ _ (zero_mul _)).mono_left nhdsWithin_le_nhds
    have h2 : ∀ {m : ℝ}, c < m → ∀ᶠ ε in 𝓝[>] (0 : ℝ), c + ε * Real.exp 1 < m := fun {m} hm =>
      (h1.eventually_lt_const (sub_pos.2 hm)).mono fun ε h => lt_sub_iff_add_lt'.1 h
    obtain ⟨ε, h3, h4, h5, h6⟩ := ((h1.eventually_lt_const (lt_min hc hJ.pos)).and
      ((h2 (H.hole _ List.mem_cons_self).1.2).and (((List.finite_toSet L).eventually_all.2
        fun h hh => h2 (hL h hh)).and self_mem_nhdsWithin))).exists
    exact ⟨ε, h6, h3, h4, h5⟩
  obtain ⟨P, hP, hP0, hP1, hPe⟩ := hJ.exists_framePath hf c hε
  set K := hJ.neck hf H.left H.right hb
  set C := H.cylinder hf
  let g : ℂ × K → ℝ × C := fun w => (c + ε * w.1.re, J (w.2, ε * w.1.im))
  have hre : ∀ w ∈ K.region, |ε * w.1.re| < ε * Real.exp 1 := fun w hw => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_mul_of_pos_left ((Complex.abs_re_le_norm _).trans_lt hw.2) hε
  have him : ∀ w ∈ K.region, |ε * w.1.im| < ρ := fun w hw => by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_lt_mul_of_pos_left ((Complex.abs_im_le_norm _).trans_lt hw.2) hε).trans
      (lt_min_iff.1 hερ).2
  obtain ⟨r, hrc, hr⟩ : ∃ r : Fin 2 → ℂ × K → ℂ, (∀ i, ContinuousOn (r i) K.region) ∧
      ∀ i, ∀ w ∈ K.region, r i w ≠ 0 ∧ C.label i (g w) = r i w ^ 2 * K.label i w := by
    have h1 : ∀ {e : N → ℂ}, IsCircleMap e → IsSquareTimes (K.region : Set (ℂ × K))
        (fun w => e (J (w.2, 0))) fun w => e (J (w.2, ε * w.1.im)) := fun {e} he => by
      have h2 := he.contMDiff.continuous
      have h3 := hJ.contMDiff.continuous
      have h4 := IsSquareTimes.of_homotopy (U := (K.region : Set (ℂ × K)))
        (K := fun p => e (J (p.2.2, p.1 * (ε * p.2.1.im)))) (by fun_prop) fun t _ w _ h0 => by
          simpa [h0] using he.norm_eq_one (J (w.2, t * (ε * w.1.im)))
      simpa using h4
    have h2 := hJ.isSquareTimes_hole hρ (U := (K.region : Set (ℂ × K))) hε fun w hw =>
      ⟨SurfaceNeck.ne_zero_of_mem hw, him w hw⟩
    have h3 : IsSquareTimes (K.region : Set (ℂ × K)) (fun _ => 1) fun w => stackHole L (g w) :=
      isSquareTimes_stackHole (t := fun w : ℂ × K => c + ε * w.1.re)
        (y := fun w : ℂ × K => J (w.2, ε * w.1.im)) (by fun_prop)
        (hJ.contMDiff.continuous.comp (by fun_prop)).continuousOn fun h hh =>
          ⟨(H.hole _ (List.mem_cons_of_mem _ hh)).2, fun w hw =>
            (add_lt_add_right ((le_abs_self _).trans_lt (hre w hw)) c).trans (hεL h hh)⟩
    obtain ⟨r₀, hr₀, h₀⟩ := (h1 H.left).mul (h2.mul h3)
    obtain ⟨r₁, hr₁, h₁⟩ := h1 H.right
    refine ⟨![r₀, r₁], Fin.forall_fin_two.2 ⟨hr₀, hr₁⟩, Fin.forall_fin_two.2
      ⟨fun w hw => ⟨(h₀ w hw).1, Eq.trans ?_ ((h₀ w hw).2.trans ?_)⟩, h₁⟩⟩
    · show a (J (w.2, ε * w.1.im)) * stackHole ((c, E) :: L) (g w) = _
      simp [stackHole, g]
    · show _ = r₀ w ^ 2 * (a (J (w.2, 0)) * w.1)
      ring
  have hg : MapsTo g K.region C.part := fun w hw => by
    have h1 := abs_lt.1 (hre w hw)
    refine ⟨⟨⟨?_, (add_lt_add_right h1.2 c).trans hε1⟩, trivial⟩, fun h0 => ?_⟩
    · show -1 < c + ε * w.1.re
      linarith [(lt_min_iff.1 hερ).1]
    · obtain ⟨h2, h3⟩ := hr 0 w hw
      refine mul_ne_zero (pow_ne_zero 2 h2) (K.isLabelling.ne_zero 0 w hw) (h3.symm.trans ?_)
      exact mul_eq_zero_of_right _ h0
  have hre' : ContDiff ℝ ∞ fun z : ℂ => c + ε * z.re :=
    contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)
  have him' : ContDiff ℝ ∞ fun z : ℂ => ε * z.im := contDiff_const.mul Complex.imCLM.contDiff
  have hgs : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3)) ∞ g :=
    (hre'.contMDiff.comp contMDiff_fst).prodMk
      (hJ.contMDiff.comp (contMDiff_snd.prodMk (him'.contMDiff.comp contMDiff_fst)))
  have hgi : InjOn g K.region := fun w hw w' hw' h => by
    have h1 := congrArg Prod.fst h
    have h2 := hJ.injOn ⟨mem_univ _, abs_lt.1 (him w hw)⟩ ⟨mem_univ _, abs_lt.1 (him w' hw')⟩
      (congrArg Prod.snd h)
    exact Prod.ext (Complex.ext (mul_left_cancel₀ hε.ne' (add_left_cancel h1))
      (mul_left_cancel₀ hε.ne' (congrArg Prod.snd h2))) (congrArg Prod.fst h2)
  have hq : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod (𝓡 2))) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × (ℂ × K) => v (J (p.2.2, p.1 * (ε * p.2.1.im))) :=
    hv.comp (hJ.contMDiff.comp ((contMDiff_snd.comp contMDiff_snd).prodMk
      (contMDiff_fst.mul (him'.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)))))
  have h := IsLabelling.isPart_and_carriesField_map (hA := K.isLabelling)
    (hE := SurfaceNeck.finrank_neck) (he := K.isLocalFrameOn) (hA' := C.isLabelling)
    (hE' := HoledCylinder.finrank_cylinder) (he' := isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
    hg (fun i w hw => (hr i w hw).2) hgs.contMDiffOn hrc hgi (P := P)
    (fun i j => (hP i j).contMDiffOn) (fun t w hw => hP0 t w (him w hw)) (fun w _ => hP1 w)
    (fun i w _ => hPe i w)
    (q := fun p => v (J (p.2.2, p.1 * (ε * p.2.1.im)))) hq.contMDiffOn (fun _ _ _ => hv1 _)
    (s := fun w => v (J (w.2, 0))) (s' := fun p => v p.2) (fun w _ => by simp)
    fun w _ => by simp [g]
  exact ⟨_, ε, hε, hερ, h.1, h.2, fun x => IsLabelling.base_map hg (fun i w hw => (hr i w hw).2) x⟩

end FurtherProofs.PropertyP
