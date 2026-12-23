/-
Isotopies supported inside a ball, read in the coordinates of the ball.
-/
import Canon.Lemmas.Lasagna.Cutting.Ball
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Isotopies supported inside a ball

An isotopy of a manifold which moves only points of a compact subset of the open part of a ball is
carried by the parametrisation of the ball to an isotopy of the closed unit ball rel boundary,
whose stages extend to orientation preserving diffeomorphisms of `ℝ⁴`.

## Main results

* `Lasagna.mem_iff_of_forall_eq`: a bijection fixing the outside of a set keeps every larger set.
* `Lasagna.Ball.exists_conjugate`: the isotopy of the unit ball.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna

/-- An injective map that fixes every point outside `C` keeps every set containing `C`. -/
theorem mem_iff_of_forall_eq {α : Type*} {f : α → α} (hf : Injective f) {C S : Set α}
    (hCS : C ⊆ S) (h : ∀ x ∉ C, f x = x) (x : α) : f x ∈ S ↔ x ∈ S := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · by_contra hne
    rw [h x fun hC => hne (hCS hC)] at hx
    exact hne hx
  · by_contra hne
    have e : f (f x) = f x := h _ fun hC => hne (hCS hC)
    exact hne (by rwa [hf e])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

/-- **An isotopy supported inside a ball** is, in the coordinates of the ball, an isotopy of the
closed unit ball rel boundary, with stages that extend to diffeomorphisms of `ℝ⁴`. -/
theorem Ball.exists_conjugate (b : Ball o) {θ : ℝ → W ≃ₘ^∞⟮I, I⟯ W}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × W => θ q.1 q.2) (h0 : ∀ x, θ 0 x = x)
    {C : Set W} (hCb : C ⊆ b.toFun '' Metric.ball 0 1) (hfix : ∀ u, ∀ x ∉ C, θ u x = x) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4), IsBallIsotopy f ∧
      (∃ Φ : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4), ⇑Φ = f 1 ∧
        (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ) ∧
      ∀ u, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        f u p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
          b.toFun (f u p) = θ u (b.toFun p) := by
  classical
  obtain ⟨U, V, F, hU, hcU, hV, hVU, hF, -, hFb, hVi, hbd, -, -, -⟩ := b.exists_inverse
  obtain ⟨U', hU', hcU', hbs, hinj, -, -⟩ := b.exists_open'
  -- shrink to a domain on which both hold
  have hUU : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆ U ∩ U' := subset_inter hcU hcU'
  have hbinj : InjOn b.toFun U := fun p hp q hq e => by rw [← hFb p hp, ← hFb q hq, e]
  have hBV : b.toFun '' Metric.ball 0 1 ⊆ V :=
    hVU ▸ image_mono (ball_subset_closedBall.trans hcU)
  have hbF : ∀ x ∈ V, b.toFun (F x) = x := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hVU.subset hx
    rw [hFb p hp]
  let conj : (ℝ → W → W) → ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun φ u p => if ‖p‖ < 1 then F (φ u (b.toFun p)) else p
  -- what both the isotopy and its inverse give
  have key : ∀ φ : ℝ → W → W, (∀ u, Injective (φ u)) → (∀ u, ∀ y ∉ C, φ u y = y) →
      (∀ u, ∀ y ∈ V, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry φ) (u, y)) →
      ContDiff ℝ ∞ (uncurry (conj φ)) ∧ (∀ u p, 1 ≤ ‖p‖ → conj φ u p = p) ∧
      ∀ u, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        conj φ u p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
          b.toFun (conj φ u p) = φ u (b.toFun p) := by
    intro φ hφi hφC hφs
    have hout : ∀ u p, 1 ≤ ‖p‖ → conj φ u p = p := fun u p hp => if_neg hp.not_gt
    have hnot : ∀ q ∈ U, 1 ≤ ‖q‖ → b.toFun q ∉ C := fun q hq h1 hC => by
      obtain ⟨q', hq', e⟩ := hCb hC
      rw [← hbinj (hcU (ball_subset_closedBall hq')) hq e] at h1
      exact h1.not_gt (mem_ball_zero_iff.1 hq')
    have hV' : ∀ u, ∀ q ∈ U, φ u (b.toFun q) ∈ V := fun u q hq =>
      (mem_iff_of_forall_eq (hφi u) (hCb.trans hBV) (hφC u) _).2 (hVU ▸ mem_image_of_mem _ hq)
    have hformula : ∀ u, ∀ q ∈ U, conj φ u q = F (φ u (b.toFun q)) := fun u q hq => by
      rcases lt_or_ge ‖q‖ 1 with h | h
      · exact if_pos h
      · rw [hout u q h, hφC u _ (hnot q hq h), hFb q hq]
    refine ⟨contDiff_iff_contDiffAt.2 ?_, hout, fun u p hp => ?_⟩
    · rintro ⟨u, p⟩
      by_cases hp : p ∈ U ∩ U'
      · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
            (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => F (φ q.1 (b.toFun q.2))) (u, p) := by
          refine (hF.contMDiffAt (hV.mem_nhds (hV' u p hp.1))).comp (u, p) ?_
          exact ContMDiffAt.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin 4) => (q.1, b.toFun q.2))
            (g := uncurry φ) (u, p) (hφs u (b.toFun p) (hVU ▸ mem_image_of_mem _ hp.1))
            (contMDiffAt_fst.prodMk ((hbs.contMDiffAt (hU'.mem_nhds hp.2)).comp (u, p)
              contMDiffAt_snd))
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
        refine h1.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hp.1)] with q hq
        exact hformula q.1 q.2 hq
      · have h1 : 1 < ‖p‖ := not_le.1 fun h => hp (hUU (mem_closedBall_zero_iff.2 h))
        refine contDiffAt_snd.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const
          (continuous_snd.norm)).mem_nhds (show (1 : ℝ) < ‖(u, p).2‖ from h1)] with q hq
        exact hout q.1 q.2 hq.le
    · have hp' := hcU hp
      refine ⟨?_, by rw [hformula u p hp', hbF _ (hV' u p hp')]⟩
      rcases lt_or_ge ‖p‖ 1 with h | h
      · obtain ⟨q, hq, e⟩ := (mem_iff_of_forall_eq (hφi u) hCb (hφC u) _).2
          (mem_image_of_mem b.toFun (mem_ball_zero_iff.2 h))
        rw [hformula u p hp', ← e, hFb q (hcU (ball_subset_closedBall hq))]
        exact ball_subset_closedBall hq
      · rw [hout u p h]
        exact hp
  have hsymm : ∀ u, ∀ y ∉ C, (θ u).symm y = y := fun u y hy =>
    (θ u).toEquiv.symm_apply_eq.2 (hfix u y hy).symm
  obtain ⟨hs, hso, hsb⟩ := key (fun u => θ u) (fun u => (θ u).injective) hfix
    fun u y _ => hθ.contMDiffAt
  obtain ⟨hs', hso', hsb'⟩ := key (fun u => (θ u).symm) (fun u => (θ u).symm.injective) hsymm
    fun u y hy => Manifold.contMDiffAt_symm_family hθ (by
      have hC : C ⊆ V := hCb.trans hBV
      exact hVi _ ((mem_iff_of_forall_eq (θ u).symm.injective hC (hsymm u) y).2 hy))
  set f := conj fun u => θ u
  set f' := conj fun u => (θ u).symm
  have hinv : ∀ u p, f' u (f u p) = p ∧ f u (f' u p) = p := fun u p => by
    rcases le_or_gt ‖p‖ 1 with h | h
    · have hp := mem_closedBall_zero_iff.2 h
      obtain ⟨h1, h2⟩ := hsb u p hp
      obtain ⟨h3, h4⟩ := hsb' u p hp
      refine ⟨(hbinj.mono hcU) (hsb' u _ h1).1 hp ?_, (hbinj.mono hcU) (hsb u _ h3).1 hp ?_⟩
      · rw [(hsb' u _ h1).2, h2, Diffeomorph.symm_apply_apply]
      · rw [(hsb u _ h3).2, h4, Diffeomorph.apply_symm_apply]
    · rw [hso u p h.le, hso' u p h.le, hso u p h.le]
      exact ⟨rfl, rfl⟩
  have hf0 : ∀ p, f 0 p = p := fun p => by
    rcases le_or_gt 1 ‖p‖ with h | h
    · exact hso 0 p h
    · have hp := mem_closedBall_zero_iff.2 h.le
      refine (hbinj.mono hcU) (hsb 0 p hp).1 hp ?_
      rw [(hsb 0 p hp).2, h0]
  have hfam : Manifold.IsSupportedFamily (Metric.ball 0 2) f :=
    ⟨hs, hf0, ⟨f', hs', hinv⟩, closedBall 0 1, isCompact_closedBall _ _,
      closedBall_subset_ball one_lt_two, fun u p hp =>
        hso u p (not_le.1 fun h => hp (mem_closedBall_zero_iff.2 h)).le⟩
  refine ⟨f, ⟨hs, hf0, fun u p hp => hso u p (mem_sphere_zero_iff_norm.1 hp).ge, fun u =>
    ⟨fun p hp => (hsb u p hp).1, (hfam.bijective u).1.injOn,
      fun p hp => ⟨f' u p, (hsb' u p hp).1, (hinv u p).2⟩⟩,
    fun u p _ => hfam.bijective_fderiv u p⟩,
    ⟨⟨⟨f 1, f' 1, fun p => (hinv 1 p).1, fun p => (hinv 1 p).2⟩,
      (hfam.contDiff 1).contMDiff,
      (hs'.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩, rfl, fun x => ?_⟩, hsb⟩
  show (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4) (f 1) x
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofBijective
      (fderiv ℝ (f 1) x : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (hfam.bijective_fderiv 1 x)).toContinuousLinearEquiv
  obtain ⟨B, hB, hBo⟩ := Manifold.Orientation.euclidean_preserves_of_det_pos A
    (hfam.det_fderiv_pos 1 x) x
  refine ⟨B, fun v => (hB v).trans ?_, hBo⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, A.fderiv]
  rfl

end Lasagna

end
