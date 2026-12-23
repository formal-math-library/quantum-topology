/-
Copies of the fibre in a neck beside a hole of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LastPlaces
import Mathlib.Analysis.Complex.Convex

/-!
# The fibres of a neck beside a hole

A cylinder with one hole contains a neck whose core is a fibre beside the hole.  The numbers with
copies of the fibre in the neck are those with insertions before the hole.

## Main results

* `FurtherProofs.PropertyP.IsStack.number_replicate_eq`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}

/-- Copies of the fibre in a neck beside the hole are moved to the insertions before the hole. -/
theorem IsStack.number_replicate_eq {n : Counting} (hn : IsInvariant n)
    (H : IsStack a b [(0, E)])
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {X : TwistedSpace}
    (hX : X.IsConnected) {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    {K : SurfaceNeck} {k : K.piece → X.toPiece} (hk : Piece.IsPart k) {δ d : ℝ} (hd : 0 < d)
    (hdδ : d < δ) (hδ : 3 * δ < Real.pi)
    (h : ∀ x, |Complex.arg (-K.plane x)| < 1 → ∃ x', j x' = k x ∧
      ((H.cylinder hf).base x').1 = Complex.arg (-K.plane x) ∧
        E ((H.cylinder hf).base x').2 =
          Complex.exp (-(2 * δ + d * Real.log ‖K.plane x‖) * Complex.I))
    (h' : ∀ x', ((H.cylinder hf).base x').1 = 0 →
      |Complex.arg (E ((H.cylinder hf).base x').2 * Complex.exp (2 * δ * Complex.I))| < d →
        ∃ x, |Complex.arg (-K.plane x)| < 1 ∧ k x = j x') (m : ℕ) :
    n X (K.places hk m ++ l) =
      H.number hf n hj l (List.replicate m ⟨E, (H.hole _ List.mem_cons_self).2⟩) := by
  have hE : IsCircleMap E := (H.hole _ List.mem_cons_self).2
  have hE' : IsCircleMap fun y => -E y := ⟨hE.contMDiff.neg, fun y => by
    rw [norm_neg, hE.norm_eq_one]⟩
  have hexp : ∀ y, -E y = Complex.exp ((-E y).arg * Complex.I) := fun y => by
    simpa [hE.norm_eq_one] using (Complex.norm_mul_exp_arg_mul_I (-E y)).symm
  have hE1 : ∀ y, (-E y).arg = 0 → E y = -1 := fun y hy => by
    have h := hexp y
    rw [hy, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
    rw [← neg_neg (E y), h]
  have harg : ∀ y s, |s| < d → (-E y).arg = Real.pi - 2 * δ - s →
      |Complex.arg (E y * Complex.exp (2 * δ * Complex.I))| < d := fun y s hs h1 => by
    have h2 : E y * Complex.exp (2 * δ * Complex.I) = Complex.exp ((-s : ℝ) * Complex.I) := by
      rw [← neg_neg (E y), hexp, h1, neg_mul, ← Complex.exp_add, ← Complex.exp_sub_pi_mul_I]
      congr 1
      push_cast
      ring
    have h3 := abs_lt.1 hs
    rw [h2, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩, abs_neg]
    exact hs
  obtain ⟨hW, hθ⟩ := hE'.contMDiffOn_arg le_rfl
  have hc := (HoledCylinder.isPlaneMap (C := H.cylinder hf) hW hθ
    fun K hK hK' => hE'.isCompact_arg le_rfl hK hK').map hj.isPart
  set C : X.toPiece → ℂ := Function.extend j (fun x =>
    (((-E ((H.cylinder hf).base x).2).arg : ℂ) + ((H.cylinder hf).base x).1 * Complex.I)) 0
  set V : Set X.toPiece := j '' {x | ((H.cylinder hf).base x).2 ∈ {y | |(-E y).arg| < Real.pi}}
  have hC : ∀ x, C (j x) = (-E ((H.cylinder hf).base x).2).arg +
      ((H.cylinder hf).base x).1 * Complex.I := fun x => hj.isPart.injective.extend_apply _ _ x
  have hP : (K.places hk m).length = m := by simp [SurfaceNeck.places, Slab.length_places]
  set S := K.slab.map hk
  have hS : ∀ x : K.piece, S.time (k x) = (Real.log ‖K.plane x‖ + 1) / 2 := fun x =>
    hk.injective.extend_apply _ _ x
  set F : S.angles := ⟨_, K.isAngle_slab.map hk⟩
  have hF : ∀ x : K.piece, F.1 (k x) = K.plane x / ‖K.plane x‖ := fun x =>
    hk.injective.extend_apply (fun x => K.plane x / ‖K.plane x‖) 0 x
  have hFa : ∀ x : K.piece, (-F.1 (k x)).arg = (-K.plane x).arg := fun x => by
    have h1 : -F.1 (k x) = (‖K.plane x‖⁻¹ : ℝ) * -K.plane x := by
      rw [hF]
      push_cast
      ring
    rw [h1, Complex.arg_real_mul _ (inv_pos.2 (norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x)))]
  have hlog : ∀ x : K.piece, Real.log ‖K.plane x‖ ∈ Ioo (-1) 1 := fun x => by
    have h1 := SurfaceNeck.base_mem x
    have h2 : 0 < ‖K.plane x‖ := norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x)
    exact ⟨(Real.lt_log_iff_exp_lt h2).2 h1.1, (Real.log_lt_iff_lt_exp h2).2 h1.2⟩
  -- the neck in the coordinates of the cylinder
  have hCk : ∀ x : K.piece, |(-K.plane x).arg| < 1 → k x ∈ V ∧ C (k x) =
      (Real.pi - 2 * δ - d * Real.log ‖K.plane x‖ : ℝ) + (-K.plane x).arg * Complex.I :=
    fun x hx => by
      obtain ⟨x', hx', hx1, hx2⟩ := h x hx
      have h1 : -(d : ℝ) < d * Real.log ‖K.plane x‖ ∧ d * Real.log ‖K.plane x‖ < d :=
        ⟨by nlinarith [(hlog x).1], by nlinarith [(hlog x).2]⟩
      have h2 : (-E ((H.cylinder hf).base x').2).arg =
          Real.pi - 2 * δ - d * Real.log ‖K.plane x‖ := by
        have h3 : -E ((H.cylinder hf).base x').2 = Complex.exp
            ((Real.pi - 2 * δ - d * Real.log ‖K.plane x‖ : ℝ) * Complex.I) := by
          rw [hx2, ← Complex.exp_add_pi_mul_I]
          congr 1
          push_cast
          ring
        rw [h3, Complex.arg_exp_mul_I, toIocMod_eq_self]
        constructor <;> linarith [h1.1, h1.2]
      rw [← hx', hC, h2, hx1]
      refine ⟨⟨x', ?_, rfl⟩, rfl⟩
      show |(-E ((H.cylinder hf).base x').2).arg| < Real.pi
      rw [h2, abs_lt]
      constructor <;> linarith [h1.1, h1.2]
  have hPz : ∀ p ∈ K.places hk m, ∃ t ∈ Ioo (-Real.pi) Real.pi, p.IsPoint C V (t : ℂ) :=
    fun p hp => by
    let A : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp ((-(2 * d)) • Complex.reCLM) -
      (Complex.ofRealCLM.comp Complex.imCLM).smulRight Complex.I
    obtain ⟨t, ht, h1⟩ := Slab.exists_isPoint_of_mem_places (S := S) (E := F) (c := C) (V := V)
      (κ := fun w => A w + (Real.pi - 2 * δ + d : ℝ)) (fun t ht =>
        ⟨A, A.hasStrictFDerivAt.add_const _, by simpa [A] using hd⟩)
      (by
        rintro _ ⟨x, -, rfl⟩ hx
        have h1 : (-K.plane x).arg = 0 := by
          rw [← hFa, hx]
          simp
        refine ⟨(hCk x (by simp [h1])).1, ?_⟩
        have h2 : ContinuousAt (fun y : K.piece => |(-K.plane y).arg|) x :=
          (ContinuousAt.comp (g := Complex.arg) (f := fun y => -K.plane y)
            (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨by
              rw [h1]
              exact Real.pi_pos.ne, neg_ne_zero.2 (SurfaceNeck.plane_ne_zero x)⟩))
            SurfaceNeck.contMDiff_plane.continuous.neg.continuousAt).abs
        rw [← hk.isOpenEmbedding.map_nhds_eq x, eventually_map]
        filter_upwards [h2.eventually_lt_const (show _ < (1 : ℝ) by simp [h1])] with y hy
        rw [(hCk y hy).2, hS, hFa]
        apply Complex.ext
        · simp [A]
          ring
        · simp [A]) (by
        rintro _ ⟨x', hx', rfl⟩ t ht hx
        rw [hC] at hx
        have h2 : (-E ((H.cylinder hf).base x').2).arg = Real.pi - 2 * δ - d * (2 * t - 1) := by
          have h2 := congrArg Complex.re hx
          simp [A] at h2
          linarith
        have h3 : ((H.cylinder hf).base x').1 = 0 := by simpa [A] using congrArg Complex.im hx
        have h4 : |d * (2 * t - 1)| < d := by
          rw [abs_lt]
          constructor <;> nlinarith [ht.1, ht.2]
        obtain ⟨x, hx1, hx2⟩ := h' x' h3 (harg _ _ h4 h2)
        have h5 := (hCk x hx1).2
        rw [hx2, hC, h2, h3] at h5
        have h6 : 2 * t - 1 = Real.log ‖K.plane x‖ := by
          have h6 : Real.pi - 2 * δ - d * (2 * t - 1) =
              Real.pi - 2 * δ - d * Real.log ‖K.plane x‖ := by simpa using congrArg Complex.re h5
          exact mul_left_cancel₀ hd.ne' (by linarith)
        have h7 : (-K.plane x).arg = 0 := by simpa using (congrArg Complex.im h5).symm
        rw [← hx2]
        refine ⟨⟨x, trivial, rfl⟩, ?_, ?_⟩
        · rw [hS, ← h6]
          ring
        · have h8 := Complex.norm_mul_exp_arg_mul_I (-K.plane x)
          rw [h7, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, norm_neg] at h8
          rw [hF, h8, div_neg, div_self (SurfaceNeck.plane_ne_zero x)]) hp
    refine ⟨Real.pi - 2 * δ - d * (2 * t - 1), ⟨?_, ?_⟩, ?_⟩
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]
    · convert h1 using 1
      simp [A]
      ring
  have key := H.number_append_replicate hf hn hX hj hl hlj hc (P := K.places hk m)
    (SurfaceNeck.isSeparated_places hk m) (E := ⟨E, hE⟩) (fun p hp x hx => by
      obtain ⟨t, ht, h2⟩ := hPz p hp
      rw [h2.zeros_eq] at hx
      obtain ⟨⟨x, hx, rfl⟩, h3⟩ := hx
      refine ⟨mem_range_self x, fun ⟨x', hx', h4⟩ => ?_⟩
      rw [hj.isPart.injective h4] at hx'
      rw [hC] at h3
      exact hx'.2.ne (by simpa using congrArg Complex.im h3)) (fun i p hp p' hp' => by
      obtain ⟨t, ht, h2⟩ := H.exists_isPoint_of_eventually hf hj ⟨E, hE⟩
        (κ := fun w => w * Complex.I) (c := C) (V := V) (fun t ht => exists_hasStrictFDerivAt
          ((hasStrictDerivAt_id _).mul_const Complex.I) (by simp)) (fun x hx hx1 => by
            refine ⟨⟨x, ?_, rfl⟩, .of_forall fun x => ?_⟩
            · exact (congrArg (fun z : ℂ => |(-z).arg|) hx1).trans_lt (by simpa using Real.pi_pos)
            · rw [hC]
              linear_combination (-E ((H.cylinder hf).base x).2).arg * Complex.I_sq)
        (by
          rintro _ ⟨x, hx, rfl⟩ t ht h3
          rw [hC] at h3
          have h4 := congrArg Complex.re h3
          have h5 := congrArg Complex.im h3
          simp at h4 h5
          exact ⟨x, h5, hE1 _ h4, rfl⟩) hp
      obtain ⟨t', ht', h3⟩ := hPz p' hp'
      refine ⟨_, _, ?_, h2, h3⟩
      rintro _ ⟨r, r', hr, hr', hrr, rfl⟩
      have h4 : (r • ((t : ℂ) * Complex.I) + r' • (t' : ℂ)).re = r' * t' := by simp
      have h5 : (r • ((t : ℂ) * Complex.I) + r' • (t' : ℂ)).im = r * t := by simp
      rw [mem_ofPred_eq, h4, h5]
      refine ⟨?_, fun y hy h6 => H.mem_part_of_forall hf ?_ fun h hh h7 => ?_⟩
      · simpa using (convex_Ioo (-Real.pi) Real.pi) ⟨by simpa using Real.pi_pos, Real.pi_pos⟩ ht' hr
          hr' hrr
      · simpa using (convex_Ioo (-1 : ℝ) 1) ⟨ht.1, ht.2.trans one_pos⟩
          ⟨neg_one_lt_zero, one_pos⟩ hr hr' hrr
      · rw [List.mem_singleton.1 hh] at h7
        have h8 : |(-E y).arg| < Real.pi := hy
        rw [show E y = 1 from h7, Complex.arg_neg_one, abs_of_pos Real.pi_pos] at h8
        exact h8.false.elim) []
  rw [hP] at key
  exact key.symm

end FurtherProofs.PropertyP
