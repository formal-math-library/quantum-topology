/-
The sphere of the trace of a slice knot.
-/
import Canon.Lemmas.Kirby.ExoticTrace.SliceSphere.DiscGerm
import Canon.Lemmas.Kirby.ExoticTrace.SphereModel
import Canon.Lemmas.Kirby.ZeroTrace.HandleGerm

/-!
# The sphere in the trace of a slice knot

In the trace of a slice knot, with any framing, the core of the handle and a slice disc make one
smoothly embedded sphere in the interior, which meets the open handle in the core alone.

## Main result

* `Kirby.ExoticTrace.exists_sliceSphere`: the sphere.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold InnerProductSpace ComplexConjugate

noncomputable section

namespace Kirby.ExoticTrace

/-- The inversion in the circle is the conjugate of the inverse. -/
theorem circleInv_inv (z : ℂ) : circleInv z⁻¹ = conj z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [circleInv]
  have h : ((‖z⁻¹‖ ^ 2)⁻¹ : ℝ) = Complex.normSq z := by
    rw [norm_inv, inv_pow, inv_inv, Complex.normSq_eq_norm_sq]
  rw [circleInv, h, Complex.real_smul, Complex.inv_def, mul_comm (conj z), ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (Complex.normSq_pos.2 hz).ne', Complex.ofReal_one,
    one_mul]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] (G : TraceGluing T W)

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A local diffeomorphism within a neighbourhood of the point is good there. -/
theorem goodAt_of_isLocalDiffeomorphWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → W} {s : Set E} {p : E} (h : IsLocalDiffeomorphWithinAt (𝓡∂ 4) g s p)
    (hs : s ∈ 𝓝 p) : GoodAt g p := by
  obtain ⟨hc, A, hA, hAb⟩ := h
  exact ⟨hc.contMDiffAt hs, by rw [(hA.hasMFDerivAt hs).mfderiv]; exact hAb.1⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- In the open ball the map of the ball is good. -/
theorem goodAt_ball {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) : GoodAt G.ball p := by
  refine goodAt_of_isLocalDiffeomorphWithinAt (G.ball_diffeo p ⟨mem_closedBall_zero_iff.2 hp.le,
    ?_⟩) (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)) ball_subset_closedBall)
  rintro ⟨y, -, rfl⟩
  exact hp.ne (mem_sphere_zero_iff_norm.1 y.2)

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- In the open handle the map of the handle is good. -/
theorem goodAt_handle {q : ℂ × ℂ} (h1 : ‖q.1‖ < 1) (h2 : ‖q.2‖ < 1) : GoodAt G.handle q := by
  have hmem : closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 ∈ 𝓝 q :=
    prod_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1))
      ball_subset_closedBall) (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2))
      ball_subset_closedBall)
  exact goodAt_of_isLocalDiffeomorphWithinAt (G.handle_diffeo q ⟨mem_of_mem_nhds hmem,
    fun h => h2.ne (mem_sphere_zero_iff_norm.1 h.2)⟩) hmem

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A good map into a manifold of the same dimension has values in the interior. -/
theorem GoodAt.isInteriorPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → W} {p : E} (hE : Module.finrank ℝ E = 4) (h : GoodAt g p) :
    (𝓡∂ 4).IsInteriorPoint (g p) := by
  refine (h.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv ?_
    BoundarylessManifold.isInteriorPoint
  let A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv 𝓘(ℝ, E) (𝓡∂ 4) g p).toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A)
    (by rw [hE, finrank_euclideanSpace_fin])).1 h.2

/-- The map `y ↦ (y, 0)` has injective differential. -/
theorem injective_fderiv_core (z : ℂ) :
    Injective (fderiv ℝ (fun y : ℂ => ((y, 0) : ℂ × ℂ)) z) := by
  have h : HasFDerivAt (fun y : ℂ => ((y, 0) : ℂ × ℂ)) _ z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)
  rw [h.fderiv]
  exact fun v w h => congrArg Prod.fst h

/-- The circle inversion has injective differential away from the origin. -/
theorem injective_fderiv_circleInv {z : ℂ} (hz : z ≠ 0) : Injective (fderiv ℝ circleInv z) := by
  have hne : circleInv z ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_circleInv]
    exact inv_ne_zero (norm_ne_zero_iff.2 hz)
  have h := fderiv_comp z ((contDiffAt_circleInv hne).differentiableAt (by simp))
    ((contDiffAt_circleInv hz).differentiableAt (by simp))
  rw [show circleInv ∘ circleInv = id from funext circleInv_circleInv, fderiv_id] at h
  exact LeftInverse.injective (g := fderiv ℝ circleInv (circleInv z)) fun v =>
    (DFunLike.congr_fun h v).symm

/-- Near a point off zero, the inverse is good. -/
theorem injective_fderiv_inv {w : ℂ} (hw : w ≠ 0) :
    Injective (fderiv ℝ (fun y : ℂ => y⁻¹) w) := by
  have h := fderiv_comp w (differentiableAt_inv (𝕜 := ℂ) (inv_ne_zero hw) |>.restrictScalars ℝ)
    (differentiableAt_inv (𝕜 := ℂ) hw |>.restrictScalars ℝ)
  rw [show (fun y : ℂ => y⁻¹) ∘ (fun y : ℂ => y⁻¹) = id from funext inv_inv, fderiv_id] at h
  exact LeftInverse.injective (g := fderiv ℝ (fun y : ℂ => y⁻¹) w⁻¹) fun v =>
    (DFunLike.congr_fun h v).symm

include G in
/-- **The sphere of the trace of a slice knot.** -/
theorem exists_sliceSphere (hK : Knot.IsSlice K) :
    ∃ S : InteriorSphere W, (∀ z : ℂ, ‖z‖ ≤ 1 → S.toFun z = G.handle (z, 0)) ∧
      ∀ x q, ‖q.1‖ < 1 → ‖q.2‖ ≤ 1 → S.toFun x = G.handle q → q.2 = 0 ∧ x = ↑q.1 := by
  classical
  have := G.t2Space
  have := G.compactSpace
  have : Nonempty W := ⟨G.ball 0⟩
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨L, O, hL, hO, hOint, hLi, hLd, hseam, hLg, hout⟩ := G.exists_seamInverse hhalf
  obtain ⟨Λ, U, hU, hΛ, hΛU, hΛeq, hΛT, hΛd⟩ :=
    G.exists_handleGerm hhalf hL hO hLd hseam hLg hout
  obtain ⟨e, he, hei, hed, hein, hee⟩ := exists_disc_eq_germ T hK (r := 1 / 2) (by norm_num) hΛ
    (fun a b hb => hΛT a b (hΛU a b hb) (hb.trans hhalf.le))
    fun a => (hΛd a 0 (by simp)).2
  set F : OnePoint ℂ → W := fun x => x.elim (G.ball (e 0))
    fun z => if ‖z‖ ≤ 1 then G.handle (z, 0) else G.ball (e (circleInv z)) with hFdef
  have hFin : ∀ z : ℂ, ‖z‖ ≤ 1 → F z = G.handle (z, 0) := fun z hz => if_pos hz
  have hFout : ∀ z : ℂ, 1 < ‖z‖ → F z = G.ball (e (circleInv z)) := fun z hz => if_neg hz.not_ge
  have hFinf : F OnePoint.infty = G.ball (e 0) := rfl
  have hsig : ∀ z : ℂ, 1 < ‖z‖ → ‖circleInv z‖ < 1 := fun z hz => by
    rw [norm_circleInv]; exact inv_lt_one_of_one_lt₀ hz
  -- near the seam the sphere is the germ
  have hseamEv : ∀ z : ℂ, ‖z‖ = 1 → ∀ᶠ y : ℂ in 𝓝 z, F y ∈ O ∧ L (F y) = Λ (y, 0) := by
    intro z hz
    let a : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
    have hcσ : ContinuousAt circleInv z := (contDiffAt_circleInv hz0).continuousAt
    have he1 : ∀ᶠ y in 𝓝 z, e (circleInv y) = Λ (y, 0) := by
      have h := hcσ.eventually (eventually_nhdsSet_iff_forall.1 hee (circleInv z)
        (by rw [circleInv_of_norm_eq_one hz]; exact mem_sphere_zero_iff_norm.2 hz))
      filter_upwards [h] with y hy
      rw [hy, circleInv_circleInv]
    have hU' : ∀ᶠ y : ℂ in 𝓝 z, ((y, 0) : ℂ × ℂ) ∈ U :=
      ((continuous_id.prodMk continuous_const).isOpen_preimage U hU).mem_nhds
        (hΛU a 0 (by simp))
    have hp : e (circleInv z) = tubePoint T (a, 0) := by
      rw [he1.self_of_nhds, ← hΛT a 0 (hΛU a 0 (by simp)) (by simp)]
    obtain ⟨V, hV, hVeq⟩ := (continuousOn_iff'.1 G.continuousOn_ball) O hO
    have hzV : e (circleInv z) ∈ V := by
      rw [hp]
      exact ((Set.ext_iff.1 hVeq _).1 ⟨hseam _ ⟨(a, 0), ⟨mem_univ _, mem_closedBall_self
        (by norm_num)⟩, rfl⟩, mem_closedBall_zero_iff.2 (norm_tubePoint T _).le⟩).1
    filter_upwards [he1, hU', (he.continuous.continuousAt.comp hcσ).preimage_mem_nhds
      (hV.mem_nhds hzV)] with y hy hyU hyV
    by_cases h : ‖y‖ ≤ 1
    · rw [hFin y h]
      obtain ⟨h1, h2⟩ := hΛeq _ hyU h (by simp)
      exact ⟨h1, h2.symm⟩
    · have hlt := not_le.1 h
      have hpc : e (circleInv y) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
        mem_closedBall_zero_iff.2 (hein _ (hsig y hlt)).le
      have hmem : G.ball (e (circleInv y)) ∈ O := ((Set.ext_iff.1 hVeq _).2 ⟨hyV, hpc⟩).1
      rw [hFout y hlt]
      exact ⟨hmem, by rw [hLg _ hpc hmem, hy]⟩
  have hgood : ∀ z : ℂ, GoodAt (fun z : ℂ => F z) z := by
    intro z
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · refine (GoodAt.comp (g := G.handle) (h := fun y : ℂ => ((y, 0) : ℂ × ℂ))
        (goodAt_handle G h (by simp)) (contDiff_id.prodMk contDiff_const).contDiffAt
        (injective_fderiv_core z)).congr ?_
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const h] with y hy
      exact hFin y hy.le
    · let a : Circle := ⟨z, mem_sphere_zero_iff_norm.2 h⟩
      obtain ⟨hzO, hzL⟩ := (hseamEv z h).self_of_nhds
      have hld := Manifold.isLocalDiffeomorphAt_invFunOn hO hLi hzO (hLd _ hzO)
      rw [hzL] at hld
      have hg : GoodAt (invFunOn L O) (Λ (z, 0)) :=
        ⟨hld.contMDiffAt, (hld.mfderivToContinuousLinearEquiv (by simp)).injective⟩
      refine (GoodAt.comp (h := fun y : ℂ => Λ (y, 0)) hg
        (hΛ.comp (contDiff_id.prodMk contDiff_const)).contDiffAt ?_).congr ?_
      · rw [show (fun y : ℂ => Λ (y, 0)) = Λ ∘ fun y : ℂ => ((y, 0) : ℂ × ℂ) from rfl,
          fderiv_comp z (hΛ.differentiable (by simp) _)
            (show DifferentiableAt ℝ (fun y : ℂ => ((y, 0) : ℂ × ℂ)) z from
              differentiableAt_id.prodMk (differentiableAt_const _))]
        exact (hΛd a 0 (by simp)).1.1.comp (injective_fderiv_core z)
      · filter_upwards [hseamEv z h] with y hy
        rw [comp_apply, ← hy.2, hLi.leftInvOn_invFunOn hy.1]
    · have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      have hes : ContDiffAt ℝ ∞ (e ∘ circleInv) z :=
        he.contDiffAt.comp z (contDiffAt_circleInv hz0)
      refine (GoodAt.comp (h := e ∘ circleInv) (goodAt_ball G (hein _ (hsig z h))) hes ?_).congr ?_
      · rw [fderiv_comp z (he.differentiable (by simp) _)
          ((contDiffAt_circleInv hz0).differentiableAt (by simp))]
        exact (hed _ (mem_closedBall_zero_iff.2 (hsig z h).le)).comp
          (injective_fderiv_circleInv hz0)
      · filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt h] with y hy
        exact hFout y hy
  have hgoodInf : GoodAt (F ∘ infChart) 0 := by
    have hc : ContDiffAt ℝ ∞ (fun y : ℂ => e (conj y)) 0 :=
      (he.comp Complex.conjCLE.contDiff).contDiffAt
    refine (GoodAt.comp (g := G.ball) (h := fun y : ℂ => e (conj y)) ?_ hc ?_).congr ?_
    · exact goodAt_ball G (by simpa using hein 0 (by simp))
    · rw [show (fun y : ℂ => e (conj y)) = e ∘ Complex.conjCLE from rfl,
        fderiv_comp (0 : ℂ) (he.differentiable (by simp) _) Complex.conjCLE.differentiableAt]
      rw [Complex.conjCLE.fderiv]
      exact (hed _ (by simp)).comp Complex.conjCLE.injective
    · filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
        (show ‖(0 : ℂ)‖ < 1 by simp)] with y hy
      rcases eq_or_ne y 0 with rfl | hy0
      · simp [infChart_zero, hFinf]
      · rw [comp_apply, infChart_of_ne_zero hy0, hFout, circleInv_inv]
        · rfl
        · rw [norm_inv]
          exact one_lt_inv₀ (norm_pos_iff.2 hy0) |>.2 hy
  -- separation of the ball and the handle
  have hcases : ∀ x : OnePoint ℂ, (∃ z : ℂ, ‖z‖ ≤ 1 ∧ x = z ∧ F x = G.handle (z, 0)) ∨
      ∃ y : ℂ, ‖y‖ < 1 ∧ F x = G.ball (e y) ∧ x = infChart (conj y) := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact Or.inr ⟨0, by simp, hFinf, by simp [infChart_zero]⟩
    | coe z =>
      rcases le_or_gt ‖z‖ 1 with h | h
      · exact Or.inl ⟨z, h, rfl, hFin z h⟩
      · have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
        have hcz : circleInv z = conj z⁻¹ := by rw [← circleInv_inv, inv_inv]
        refine Or.inr ⟨circleInv z, hsig z h, hFout z h, ?_⟩
        rw [hcz, Complex.conj_conj, infChart_of_ne_zero (inv_ne_zero hz0), inv_inv]
  have hne : ∀ z y : ℂ, ‖z‖ ≤ 1 → ‖y‖ < 1 → G.handle (z, 0) ≠ G.ball (e y) := by
    intro z y hz hy h
    rcases hz.lt_or_eq with hz1 | hz1
    · exact G.ball_ne_handle (hein y hy).le hz1 (by simp) h.symm
    · have h' := (G.ball_tubePoint (a := ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩) (b := 0)
        (by simp)).trans h
      have := G.injOn_ball (mem_closedBall_zero_iff.2 (norm_tubePoint T _).le)
        (mem_closedBall_zero_iff.2 (hein y hy).le) h'
      exact (hein y hy).ne (this ▸ norm_tubePoint T _)
  refine ⟨⟨F, hgood, hgoodInf, ?_, ?_⟩, hFin, fun x q h1 h2 hx => ?_⟩
  · intro x x' hxx
    rcases hcases x with ⟨z, hz, rfl, e1⟩ | ⟨y, hy, e1, rfl⟩ <;>
      rcases hcases x' with ⟨z', hz', rfl, e2⟩ | ⟨y', hy', e2, rfl⟩ <;> rw [e1, e2] at hxx
    · have hm : ∀ {w : ℂ}, ‖w‖ ≤ 1 → ((w, 0) : ℂ × ℂ) ∈
          closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun hw =>
        ⟨mem_closedBall_zero_iff.2 hw, mem_closedBall_self zero_le_one⟩
      obtain rfl : z = z' := congrArg Prod.fst (G.injOn_handle (hm hz) (hm hz') hxx)
      rfl
    · exact absurd hxx (hne z y' hz hy')
    · exact absurd hxx.symm (hne z' y hz' hy)
    · rw [hei (mem_closedBall_zero_iff.2 hy.le) (mem_closedBall_zero_iff.2 hy'.le)
        (G.injOn_ball (mem_closedBall_zero_iff.2 (hein y hy).le)
          (mem_closedBall_zero_iff.2 (hein y' hy').le) hxx)]
  · intro x
    rcases hcases x with ⟨z, hz, rfl, e1⟩ | ⟨y, hy, e1, rfl⟩
    · rcases hz.lt_or_eq with h | h
      · rw [e1]
        exact (goodAt_handle G h (by simp)).isInteriorPoint (by simp [Complex.finrank_real_complex])
      · exact hOint (hseamEv z h).self_of_nhds.1
    · rw [e1]
      exact (goodAt_ball G (hein y hy)).isInteriorPoint (by simp)
  · change F x = G.handle q at hx
    rcases hcases x with ⟨z, hz, rfl, e1⟩ | ⟨y, hy, e1, rfl⟩ <;> rw [e1] at hx
    · have h := G.injOn_handle (show ((z, 0) : ℂ × ℂ) ∈ _ from
        ⟨mem_closedBall_zero_iff.2 hz, mem_closedBall_self zero_le_one⟩)
        (show q ∈ _ from ⟨mem_closedBall_zero_iff.2 h1.le, mem_closedBall_zero_iff.2 h2⟩) hx
      subst h
      exact ⟨rfl, rfl⟩
    · exact absurd hx (G.ball_ne_handle (hein y hy).le h1 h2)

end Kirby.ExoticTrace

end
