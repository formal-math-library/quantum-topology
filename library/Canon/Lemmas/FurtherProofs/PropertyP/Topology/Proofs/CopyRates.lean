/-
The rates of functions along the vectors of a copy of a piece.
-/
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MappedCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SmallerSide

/-!
# Rates in copies

A copy of a piece carries vectors at the points of the piece to vectors at their images.  This keeps
the rates of functions that correspond to each other on the piece, on the edge it multiplies the
rate of the height by a positive number, and at the sutures that of the sign along the edge by a
number that is not zero.

## Main results

* `FurtherProofs.PropertyP.rateAlong_eq_of_eqOn_side`
* `FurtherProofs.PropertyP.IsMappedCopy.exists_rates`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The rate along the image of a vector. -/
theorem rateAlong_of_mfderiv_eq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {j : M → N} {g : N → ℝ} {p : M}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (j p)) (hj : MDifferentiableAt (𝓡 3) (𝓡 3) j p)
    {v w : EuclideanSpace ℝ (Fin 3)} (hv : mfderiv (𝓡 3) (𝓡 3) j p w = v) :
    rateAlong (fun _ => v) g (j p) = rateAlong (fun _ => w) (fun x => g (j x)) p := by
  subst hv
  exact (DFunLike.congr_fun (mfderiv_comp p hg hj) w).symm

/-- Functions that agree on a side have the same rates there. -/
theorem rateAlong_eq_of_eqOn_side [IsManifold (𝓡 3) ∞ N] [T2Space N] {h f g : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hfg : ∀ x, 0 ≤ h x → f x = g x) {x : N} (hx : 0 ≤ h x)
    (hreg : h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    rateAlong (fun _ => v) f x = rateAlong (fun _ => v) g x := by
  obtain ⟨V, hV, hVx⟩ : ∃ V : N → EuclideanSpace ℝ (Fin 3), ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) N)) ∧ V x = v := by
    obtain ⟨V, hV, hVx⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 3) x v
    exact ⟨fun y => V y, hV, hVx⟩
  have h1 : {y | 0 < h y} ⊆ {y | rateAlong V f y = rateAlong V g y} := fun y hy => by
    have h2 : f =ᶠ[𝓝 y] g := by
      filter_upwards [hh.continuous.continuousAt.eventually_const_lt hy] with z hz
      exact hfg z hz.le
    show rateAlong V f y = rateAlong V g y
    rw [rateAlong, h2.mfderiv_eq]
    rfl
  have h2 : x ∈ closure {y | 0 < h y} := by
    rcases hx.eq_or_lt with h3 | h3
    · have h4 := mem_closure_neg hh.neg (x := x) (by simp [← h3]) fun h5 => hreg h3.symm (by
        rw [show (fun x => -h x) = -h from rfl, mfderiv_neg] at h5
        exact neg_eq_zero.1 h5)
      simpa using h4
    · exact subset_closure h3
  have h3 : rateAlong V f x = rateAlong V g x := closure_minimal h1 (isClosed_eq
    (contMDiff_rateAlong hf hV).continuous (contMDiff_rateAlong hg hV).continuous) h2
  simpa only [rateAlong, hVx] using h3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {h : N → ℝ} {E : N → ℂ} {P : Piece M}
  {W : TopologicalSpace.Opens M} {j : W → N} {a : ℝ}

/-- **The rates in a copy.** -/
theorem IsMappedCopy.exists_rates (Hj : IsMappedCopy P W j a h E) (H : TurnsOutside h E) {p : W}
    (hp : (p : M) ∈ P.side) :
    ∃ T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ {g : N → ℝ} {g' : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g' → (∀ z : W, (z : M) ∈ P.side → g (j z) = g' z) →
        ∀ w, rateAlong (fun _ => T w) g (j p) = rateAlong (fun _ => w) g' p) ∧
      (h (j p) = 0 → ∃ q > 0, ∀ w, rateAlong (fun _ => T w) h (j p) =
        q * rateAlong (fun _ => w) P.height p) ∧
      (h (j p) = 0 → E (j p) = -1 → ∃ q ≠ 0, ∀ w, rateAlong (fun _ => w) P.height p = 0 →
        rateAlong (fun _ => T w) (fun y => (E y).im) (j p) =
          q * rateAlong (fun _ => w) P.sign p) := by
  have hh := H.isCompactSide
  have hmd : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      {g : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x :=
    fun hg x => (hg x).mdifferentiableAt (by simp)
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : W → M) := contMDiff_subtype_val
  have hjs := Hj.isLocalDiffeomorph.contMDiff
  have hvd : ∀ x : W, MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : W → M) x :=
    fun x => (hval x).mdifferentiableAt (by simp)
  have hjd : ∀ x : W, MDifferentiableAt (𝓡 3) (𝓡 3) j x :=
    fun x => (hjs x).mdifferentiableAt (by simp)
  have hdv : ∀ x : W, Bijective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → M) x) :=
    fun x => (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (n := ∞)
      (Manifold.isLocalDiffeomorph_subtype_val W x) (by simp)).bijective
  have hdj : ∀ x : W, Bijective (mfderiv (𝓡 3) (𝓡 3) j x) :=
    fun x => (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (Hj.isLocalDiffeomorph x)
      (by simp)).bijective
  have h1 : Chartwise.IsCompactSide fun x : W => P.height x := by
    refine ⟨P.isCompactSide.contMDiff.comp hval, fun x hx h0 => P.isCompactSide.regular x hx ?_,
      Hj.isCompact⟩
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (hdv x).2 v
    exact (rateAlong_of_mfderiv_eq (hmd P.isCompactSide.contMDiff _) (hvd x) rfl).trans
      (DFunLike.congr_fun h0 w)
  have h2 : Chartwise.IsCompactSide fun x : W => h (j x) := by
    refine ⟨hh.contMDiff.comp hjs, fun x hx h0 => hh.regular (j x) hx ?_, ?_⟩
    · refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨w, rfl⟩ := (hdj x).2 v
      exact (rateAlong_of_mfderiv_eq (hmd hh.contMDiff _) (hjd x) rfl).trans
        (DFunLike.congr_fun h0 w)
    · simp only [Hj.nonneg_iff]
      exact Hj.isCompact
  have hsig := signs_of_side h1 h2 (Set.ext fun x => (Hj.nonneg_iff x).symm)
  obtain ⟨q, -, hq, -, hqd⟩ := exists_pos_ratio h1.contMDiff h2.contMDiff h1.regular h2.regular
    (fun x => (hsig x).1) fun x => (hsig x).2.1
  -- the vectors
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (I := 𝓡 3) (J := 𝓡 3) (n := ∞)
      (Manifold.isLocalDiffeomorph_subtype_val W p) (by simp)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) j p
  have hT : ∀ w, ∃ u : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → M) p u = w ∧
        mfderiv (𝓡 3) (𝓡 3) j p u = (D.comp e.symm.toContinuousLinearMap) w := fun w =>
    ⟨e.symm w, e.apply_symm_apply w, rfl⟩
  refine ⟨D.comp e.symm.toContinuousLinearMap, fun {g g'} hg hg' hgg w => ?_, fun h0 =>
    ⟨q p, hq p, fun w => ?_⟩, fun h0 hE => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := hT w
    rw [rateAlong_of_mfderiv_eq (hmd hg _) (hjd p) hu',
      rateAlong_of_mfderiv_eq (j := (Subtype.val : W → M)) (hmd hg' _) (hvd p) hu]
    exact rateAlong_eq_of_eqOn_side h1.contMDiff (hg.comp hjs) (hg'.comp hval) hgg hp
      (h1.regular p) u
  · obtain ⟨u, hu, hu'⟩ := hT w
    rw [rateAlong_of_mfderiv_eq (hmd hh.contMDiff _) (hjd p) hu', rateAlong_of_mfderiv_eq
      (j := (Subtype.val : W → M)) (hmd P.isCompactSide.contMDiff _) (hvd p) hu]
    exact hqd p ((hsig p).2.1.2 h0) u
  · have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).im :=
      Complex.imCLM.contDiff.contMDiff.comp H.contMDiff
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z : W => -a * (E (j z)).im :=
      contMDiff_const.mul (him.comp hjs)
    have ha : a ≠ 0 := fun h3 => by
      have h4 := Hj.sq_eq_one
      norm_num [h3] at h4
    have hsign : ∀ z : W, P.height z = 0 → (0 < -a * (E (j z)).im ↔ 0 < P.sign z) ∧
        (-a * (E (j z)).im = 0 ↔ P.sign z = 0) := fun z hz => by
      obtain ⟨h3, h4⟩ := Hj.sign_iff z hz
      rw [neg_mul, neg_pos, neg_eq_zero, mul_eq_zero_iff_left ha]
      exact ⟨h3.symm, h4.symm⟩
    have hrate : ∀ (z : W) (u : EuclideanSpace ℝ (Fin 3)),
        rateAlong (fun _ => u) (fun z : W => -a * (E (j z)).im) z =
          -a * rateAlong (fun _ => u) (fun z : W => (E (j z)).im) z := fun z u =>
      DFunLike.congr_fun (const_smul_mfderiv (hmd (him.comp hjs) z) (-a)) u
    have ht : ∀ z : W, P.height z = 0 → -a * (E (j z)).im = 0 → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z : W => (P.height z, -a * (E (j z)).im)) z) :=
      fun z hz hsz => by
        have hi : (E (j z)).im = 0 := (mul_eq_zero_iff_left (neg_ne_zero.2 ha)).1 hsz
        have hj0 := (hsig z).2.1.1 hz
        obtain ⟨v, hv, hvh⟩ := H.exists_turn (j z) hj0.le
        obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) (𝓡 3) j z u = v :=
          (hdj z).2 v
        refine surjective_mfderiv_pair (hmd h1.contMDiff z) (hmd hs z) (h1.regular z hz)
          (v := u) ?_ fun h3 => ?_
        · have h3 : q z * rateAlong (fun _ => u) (fun x : W => P.height x) z = 0 := by
            rw [← hi, ← hvh hj0, rateAlong_of_mfderiv_eq (hmd hh.contMDiff _) (hjd z) hu]
            exact (hqd z hz u).symm
          exact (mul_eq_zero_iff_left (hq z).ne').1 h3
        · have h4 := (mul_eq_zero_iff_left (neg_ne_zero.2 ha)).1 ((hrate z u).symm.trans h3)
          rw [turnRate, rateAlong_of_mfderiv_eq (hmd him _) (hjd z) hu, h4, hi] at hv
          simp at hv
    have ht' : ∀ z : W, P.height z = 0 → P.sign z = 0 → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z : W => (P.height z, P.sign z)) z) :=
      fun z hz hsz => by
        refine (surjective_mfderiv_pair_iff (hmd h1.contMDiff z)
          (hmd (P.contMDiff_sign.comp hval) z)).2 fun b c => ?_
        obtain ⟨w, hw1, hw2⟩ := (surjective_mfderiv_pair_iff (hmd P.isCompactSide.contMDiff _)
          (hmd P.contMDiff_sign _)).1 (P.transverse z hz (by simp [hsz])) b c
        obtain ⟨u, hu⟩ := (hdv z).2 w
        exact ⟨u, (rateAlong_of_mfderiv_eq (hmd P.isCompactSide.contMDiff _) (hvd z) hu).symm.trans
          hw1, (rateAlong_of_mfderiv_eq (hmd P.contMDiff_sign _) (hvd z) hu).symm.trans hw2⟩
    obtain ⟨v, hv, -, hvs⟩ := exists_edge_ratio h1 hs (P.contMDiff_sign.comp hval) hsign ht ht'
    have hp0 : P.height p = 0 := (hsig p).2.1.2 h0
    refine ⟨-a * v ⟨p, hp0⟩, mul_ne_zero (neg_ne_zero.2 ha) (hv _).ne', fun w hw => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hT w
    rw [rateAlong_of_mfderiv_eq (j := (Subtype.val : W → M))
      (hmd P.isCompactSide.contMDiff _) (hvd p) hu] at hw
    rw [rateAlong_of_mfderiv_eq (hmd him _) (hjd p) hu', rateAlong_of_mfderiv_eq
      (j := (Subtype.val : W → M)) (hmd P.contMDiff_sign _) (hvd p) hu]
    have h3 : -a * rateAlong (fun _ => u) (fun z : W => (E (j z)).im) p =
        v ⟨p, hp0⟩ * rateAlong (fun _ => u) (fun z : W => P.sign z) p :=
      (hrate p u).symm.trans (hvs ⟨p, hp0⟩ (by simp [hE]) u hw)
    linear_combination (-a) * h3 -
      Hj.sq_eq_one * rateAlong (fun _ => u) (fun z : W => (E (j z)).im) p

end FurtherProofs.PropertyP

end
