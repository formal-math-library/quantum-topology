/-
The boundary circle of an embedded disc, framed by the disc, is the small unknot.
-/
import Canon.Lemmas.FurtherTheory.Homfly.SplitCircle
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Skein.PlanarAnnuli
import Canon.Lemmas.Skein.StripTurn
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The boundary of an embedded disc

The small unknot of the framed skein is a flat circle in a coordinate ball, framed by the flat disc
which it bounds.  Every embedded disc of a connected oriented three-manifold gives the same class:
the disc shrinks within itself to a small one, and a small disc lies in a coordinate ball as the
flat disc does.

## Main results

* `Homfly.mk_append_circleBand_eq_of_disc`: the ring of an embedded disc off a link is the small
  unknot beside that link.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology Matrix
open Skein Skein.PlanarAnnuli FurtherTheory.SplitCircle

noncomputable section

namespace Homfly

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The point of the plane below a point of three-space. -/
private def shadow : E3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3)) +
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 3))

/-- The shadow in coordinates. -/
private theorem shadow_apply (x : E3) : shadow x = x 0 + Complex.I * x 1 := by
  simp [shadow]

/-- A surface in three-space which is immersed at the origin is near it the flat sheet of a
coordinate ball. -/
private theorem exists_ball_of_immersion {g : ℂ → E3} {V : Set ℂ} (hV : IsOpen V)
    (h0 : (0 : ℂ) ∈ V) (hg : ContDiffOn ℝ ∞ g V) (hL : Injective (fderiv ℝ g 0)) :
    ∃ (r : ℝ) (f : E3 → E3), 0 < r ∧ r ≤ 1 ∧
      IsOrientedBall (Manifold.Orientation.euclidean 3) f ∧
      ∀ x ∈ standardBall, (r : ℂ) * shadow x ∈ V ∧ (x 2 = 0 → f x = g (r * shadow x)) := by
  have hgd : ∀ z ∈ V, ContDiffAt ℝ ∞ g z := fun z hz => hg.contDiffAt (hV.mem_nhds hz)
  set L := fderiv ℝ g 0 with hLdef
  set n : E3 := WithLp.toLp 2 ((L 1 : Fin 3 → ℝ) ⨯₃ (L Complex.I : Fin 3 → ℝ)) with hn
  set A : E3 → E3 := fun x => g (shadow x) + x 2 • n with hA
  have hAd : ∀ x, shadow x ∈ V → ContDiffAt ℝ ∞ A x := fun x hx =>
    ((hgd _ hx).comp x shadow.contDiff.contDiffAt).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.smul contDiff_const).contDiffAt
  have hs0 : shadow 0 = 0 := map_zero _
  have hA0 : HasFDerivAt A (L.comp shadow +
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight n) 0 := by
    have h1 : HasFDerivAt g L (shadow 0) := by
      rw [hs0]
      exact ((hgd 0 h0).differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp 0 shadow.hasFDerivAt).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.smul_const n)
  -- the third direction is the vector product of the tangent directions
  have hn0 : n ≠ 0 := fun h => by
    have hli : LinearIndependent ℝ ![(L 1 : Fin 3 → ℝ), (L Complex.I : Fin 3 → ℝ)] := by
      have e : ![(L 1 : Fin 3 → ℝ), (L Complex.I : Fin 3 → ℝ)] =
          (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ (L : ℂ →ₗ[ℝ] E3) ∘
            Complex.basisOneI := by
        funext i
        fin_cases i <;> simp
      rw [e]
      exact (Complex.basisOneI.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 hL)).map' _
        (LinearEquiv.ker _)
    exact (crossProduct_ne_zero_iff_linearIndependent.2 hli) (by simpa [hn] using h)
  have hpos : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) A 0 := by
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hA0.fderiv, Module.Basis.det_apply,
      Matrix.det_fin_three]
    have h := norm_pos_iff.2 hn0
    have e : ‖n‖ ^ 2 = n 0 * n 0 + n 1 * n 1 + n 2 * n 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sq]
    have e0 : n 0 = L 1 1 * L Complex.I 2 - L 1 2 * L Complex.I 1 := by simp [hn, cross_apply]
    have e1 : n 1 = L 1 2 * L Complex.I 0 - L 1 0 * L Complex.I 2 := by simp [hn, cross_apply]
    have e2 : n 2 = L 1 0 * L Complex.I 1 - L 1 1 * L Complex.I 0 := by simp [hn, cross_apply]
    have h2 : 0 < ‖n‖ ^ 2 := by positivity
    have s0 : shadow (EuclideanSpace.single 0 1) = 1 := by simp [shadow_apply]
    have s1 : shadow (EuclideanSpace.single 1 1) = Complex.I := by simp [shadow_apply]
    have s2 : shadow (EuclideanSpace.single 2 1) = 0 := by simp [shadow_apply]
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    rw [e, e0, e1, e2] at h2
    simp [s0, s1, s2, e0, e1, e2]
    linarith
  -- near the origin the map is an embedding which preserves the orientation
  have hV' : ∀ᶠ x in 𝓝 (0 : E3), shadow x ∈ V :=
    shadow.continuous.continuousAt.eventually_mem (hV.mem_nhds (by rwa [hs0]))
  have hsm : ∀ᶠ x in 𝓝 (0 : E3), ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ A x :=
    hV'.mono fun x hx => (hAd x hx).contMDiffAt
  obtain ⟨Φ, hΦ0, hΦ⟩ := hpos.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint hsm
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hV'.and (hsm.and
    ((hpos.eventually (hsm.self_of_nhds.of_le (by simp))).and (Φ.open_source.mem_nhds hΦ0))))
  have hr : 0 < min 1 (δ / 7) := by positivity
  have hrx : ∀ x ∈ standardBall, dist (min 1 (δ / 7) • x) 0 < δ := fun x hx => by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    have := mul_le_mul_of_nonneg_left (norm_le_six_of_mem_standardBall hx) hr.le
    nlinarith [min_le_right 1 (δ / 7)]
  have hsmul : IsOrientedBall (Manifold.Orientation.euclidean 3) fun x : E3 =>
      min 1 (δ / 7) • x := by
    have h' := StripSurgery.isOrientedBall_loopChart 0 hr
    have e : StripSurgery.loopChart 0 (min 1 (δ / 7)) = fun x : E3 => min 1 (δ / 7) • x := by
      funext x; simp [StripSurgery.loopChart]
    rwa [e] at h'
  obtain ⟨f, hf, hfe⟩ := exists_isOrientedBall_of_contMDiffOn (Manifold.Orientation.euclidean 3)
    (W := {x : E3 | dist (min 1 (δ / 7) • x) 0 < δ}) (isOpen_lt (by fun_prop) continuous_const) hrx
    (ψ := fun x => A (min 1 (δ / 7) • x))
    (fun x hx => ((hball hx).2.1.comp x hsmul.1.contMDiffAt).contMDiffWithinAt)
    (fun x hx => (hball hx).2.2.1.comp (hsmul.2.1 x) ((hball hx).2.1.mdifferentiableAt (by simp))
      (hsmul.1.mdifferentiableAt (by simp)))
    fun x hx y hy hxy => hsmul.2.2 hx hy (Φ.injOn (hball (hrx x hx)).2.2.2 (hball (hrx y hy)).2.2.2
      (by rw [← hΦ (hball (hrx x hx)).2.2.2, ← hΦ (hball (hrx y hy)).2.2.2]; exact hxy))
  have hsh : ∀ x, shadow (min 1 (δ / 7) • x) = ((min 1 (δ / 7) : ℝ) : ℂ) * shadow x := fun x => by
    rw [map_smul, Complex.real_smul]
  refine ⟨_, f, hr, min_le_left _ _, hf, fun x hx => ⟨hsh x ▸ (hball (hrx x hx)).1, fun hx2 => ?_⟩⟩
  rw [hfe x hx, hA, ← hsh]
  simp [hx2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- A surface in an oriented three-manifold which is immersed at the origin is near it the flat
sheet of a coordinate ball. -/
private theorem exists_ball_of_surface (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {D : ℂ → M} (hD : ContMDiff 𝓘(ℝ, ℂ) I ∞ D)
    (h0 : Injective (mfderiv 𝓘(ℝ, ℂ) I D 0)) (hint : I.IsInteriorPoint (D 0)) {U : Set M}
    (hU : U ∈ 𝓝 (D 0)) :
    ∃ (r : ℝ) (φ : E3 → M), 0 < r ∧ r ≤ 1 ∧ IsOrientedBall o φ ∧ range φ ⊆ U ∧
      ∀ x ∈ standardBall, x 2 = 0 → φ x = D (r * shadow x) := by
  obtain ⟨ψ, hψ, hinj, hψo, hψ0, hψU⟩ := exists_contMDiff_injective_preserves o hE hint hU
  have hloc := isLocalDiffeomorph_of_preserves hψ hψo
  have hV : IsOpen (D ⁻¹' range ψ) :=
    hloc.isLocalHomeomorph.isOpenMap.isOpen_range.preimage hD.continuous
  have hVs : ∀ z ∈ D ⁻¹' range ψ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) ∞ (fun z => invFun ψ (D z)) z :=
    fun z hz => (Manifold.contMDiffAt_invFun_of_isLocalDiffeomorph hloc hinj hz).comp z (hD z)
  have h0V : (0 : ℂ) ∈ D ⁻¹' range ψ := ⟨0, hψ0⟩
  have hinv : ∀ z ∈ D ⁻¹' range ψ, ψ (invFun ψ (D z)) = D z := fun z hz => invFun_eq hz
  have hder : Injective (fderiv ℝ (fun z => invFun ψ (D z)) 0) := by
    have e : mfderiv 𝓘(ℝ, ℂ) I (ψ ∘ fun z => invFun ψ (D z)) 0 = mfderiv 𝓘(ℝ, ℂ) I D 0 :=
      (eventuallyEq_of_mem (hV.mem_nhds h0V) hinv).mfderiv_eq
    rw [mfderiv_comp 0 (hψ.mdifferentiableAt (by simp)) ((hVs 0 h0V).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv] at e
    rw [← e] at h0
    exact Injective.of_comp (f := mfderiv 𝓘(ℝ, E3) I ψ (invFun ψ (D 0))) h0
  obtain ⟨r, f, hr, hr1, hf, hfe⟩ := exists_ball_of_immersion hV h0V
    (fun z hz => (hVs z hz).contDiffAt.contDiffWithinAt) hder
  exact ⟨r, ψ ∘ f, hr, hr1, hf.comp hψ hinj hψo, (range_comp_subset_range f ψ).trans hψU,
    fun x hx hx2 => (congrArg ψ ((hfe x hx).2 hx2)).trans (hinv _ (hfe x hx).1)⟩

/-- The ring lies in the disc of radius `2`. -/
private theorem annulusBand_mem {s t : ℝ} (ht : |t| ≤ 1) :
    annulusBand 0 1 2 (s, t) ∈ closedBall (0 : ℂ) 2 := by
  have h := radius_mem ht (one_le_two : (1 : ℝ) ≤ 2)
  have e := norm_annulusBand_sub 0 1 2 s t
  rw [sub_zero, abs_of_nonneg (zero_le_one.trans h.1)] at e
  exact mem_closedBall_zero_iff.2 (e.trans_le h.2)

omit [IsManifold I ∞ M] in
/-- The ring of an embedded disc is a band. -/
private theorem isBandFamily_ring [BoundarylessManifold I M] {D : ℂ → M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) I ∞ D) (himm : ∀ z, ‖z‖ ≤ 2 → Injective (mfderiv 𝓘(ℝ, ℂ) I D z))
    (hinj : InjOn D (closedBall 0 2)) :
    IsBandFamily I fun _ : Fin 1 => fun p => D (annulusBand 0 1 2 p) := by
  have hsub : bandSet (fun _ : Fin 1 => annulusBand 0 1 2) ⊆ closedBall 0 2 := by
    rintro _ ⟨-, s, t, ht, rfl⟩
    exact annulusBand_mem ht
  exact (isBandFamily_annuli (n := 1) (c := fun _ => 0) (ρ₁ := fun _ => 1) (ρ₂ := fun _ => 2)
    (fun _ => one_pos) (fun _ => one_lt_two)
    fun i j _ _ _ _ _ => Subsingleton.elim i j).comp_of_injOn hD (hinj.mono hsub)
    (fun z hz => himm z (mem_closedBall_zero_iff.1 (hsub hz)))
    fun _ _ => BoundarylessManifold.isInteriorPoint

/-- **The small unknot is the boundary of an embedded disc, framed by that disc.**  Let the smooth
map `D` of the plane into a connected oriented three-manifold without boundary embed the disc of
radius `2` off the link `b`.  Beside this link the ring `1 ≤ ‖z‖ ≤ 2` of the disc, run once
counterclockwise, has the same class as the small unknot of any coordinate ball off the link. -/
theorem mk_append_circleBand_eq_of_disc [T2Space M] [BoundarylessManifold I M]
    [PreconnectedSpace M] (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) {φ : E3 → M}
    (hφ : IsOrientedBall o φ) (hd : Disjoint (φ '' standardBall) (bandSet b)) {D : ℂ → M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) I ∞ D) (himm : ∀ z, ‖z‖ ≤ 2 → Injective (mfderiv 𝓘(ℝ, ℂ) I D z))
    (hinj : InjOn D (closedBall 0 2)) (hDb : Disjoint (D '' closedBall 0 2) (bandSet b))
    (h₀ : IsBandFamily I (Fin.append b (circleBand φ)))
    (h₁ : IsBandFamily I (Fin.append b fun (_ : Fin 1) (p : ℝ × ℝ) =>
      D ((3 + p.2) / 2 * Complex.exp (2 * Real.pi * p.1 * Complex.I)))) :
    OrientedLinkClass.mk _ h₀ = OrientedLinkClass.mk _ h₁ := by
  have hcl : IsClosed (bandSet b) := FramedLink.isClosed_coe (⟨_, n, b, hb, rfl⟩ : FramedLink I M)
  obtain ⟨r, φ', hr, hr1, hφ', hU, he⟩ := exists_ball_of_surface o hE hD (himm 0 (by simp))
    BoundarylessManifold.isInteriorPoint (hcl.isOpen_compl.mem_nhds
      (disjoint_left.1 hDb (mem_image_of_mem D (mem_closedBall_self zero_le_two))))
  have hd' : Disjoint (φ' '' standardBall) (bandSet b) :=
    disjoint_left.2 fun x hx => hU (image_subset_range _ _ hx)
  have hring : ∀ p : ℝ × ℝ, annulusBand 0 1 2 p =
      (3 + p.2) / 2 * Complex.exp (2 * Real.pi * p.1 * Complex.I) := fun p => by
    simp only [annulusBand, radius, CircleBand.curve]
    push_cast
    ring
  -- smaller discs
  have hmul : ∀ {c : ℝ}, 0 < c → c ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 2 → ‖(c : ℂ) * z‖ ≤ 2 :=
    fun {c} hc hc1 z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans hz
  have hband : ∀ {c : ℝ}, 0 < c → c ≤ 1 → IsBandFamily I (Fin.append b fun (_ : Fin 1) p =>
      D (c * annulusBand 0 1 2 p)) := fun {c} hc hc1 => by
    have hcs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => (c : ℂ) * z :=
      (contDiff_const.mul contDiff_id).contMDiff
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    refine hb.append (isBandFamily_ring (D := fun z => D (c * z)) (hD.comp hcs) (fun z hz => ?_)
      fun z hz w hw h => mul_left_cancel₀ hc0
        (hinj (mem_closedBall_zero_iff.2 (hmul hc hc1 z (mem_closedBall_zero_iff.1 hz)))
          (mem_closedBall_zero_iff.2 (hmul hc hc1 w (mem_closedBall_zero_iff.1 hw))) h)) ?_
    · have e : mfderiv 𝓘(ℝ, ℂ) I (D ∘ fun z : ℂ => (c : ℂ) * z) z =
          (mfderiv 𝓘(ℝ, ℂ) I D (c * z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (c : ℂ) * z) z) :=
        mfderiv_comp z (hD.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp))
      have e' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (c : ℂ) * z) z =
          (c : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
        rw [mfderiv_eq_fderiv]
        exact ((hasFDerivAt_id z).const_mul (c : ℂ)).fderiv
      intro v w h
      have h' := himm _ (hmul hc hc1 z hz) ((congrArg (fun L => L v) e).symm.trans
        (h.trans (congrArg (fun L => L w) e)))
      rw [e'] at h'
      exact (mul_right_injective₀ hc0 : Injective fun v : ℂ => (c : ℂ) * v) h'
    · refine hDb.symm.mono_right ?_
      rintro _ ⟨-, s, t, ht, rfl⟩
      exact mem_image_of_mem D (mem_closedBall_zero_iff.2
        (hmul hc hc1 _ (mem_closedBall_zero_iff.1 (annulusBand_mem ht))))
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (((1 - p.1) + p.1 * r : ℝ) : ℂ) * annulusBand 0 1 2 p.2 :=
    (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (1 - p.1) + p.1 * r)).mul ((contDiff_annulusBand 0 1 2).comp contDiff_snd)
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) + u * r ∧ (1 - u) + u * r ≤ 1 := fun u hu => by
    refine ⟨?_, by linarith [mul_le_mul_of_nonneg_left hr1 hu.1]⟩
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · linarith [mul_pos h hr, hu.2]
  refine (mk_append_eq hE hb hφ hφ' hd hd').trans (Eq.symm (Eq.trans (b := OrientedLinkClass.mk _
    (hband hr hr1)) (Quotient.sound (OrientedFramedLink.isotopic_of_family _ _
      (F := fun u => Fin.append b fun (_ : Fin 1) p =>
        D ((((1 - u) + u * r : ℝ) : ℂ) * annulusBand 0 1 2 p))
      (contMDiff_append_family (G := fun _ => b) (G' := fun u (_ : Fin 1) p =>
        D ((((1 - u) + u * r : ℝ) : ℂ) * annulusBand 0 1 2 p))
        (fun i => contMDiff_const_family (hb.1 i)) fun _ => hD.comp hs.contMDiff)
      (fun u hu => hband (hc u hu).1 (hc u hu).2) ?_ ?_))
    (Quotient.sound (OrientedFramedLink.isotopic_of_eqOn_strip _ _ fun i s t ht => ?_))))
  · simp [hring]
  · simp
  · induction i using Fin.addCases with
    | left i => simp
    | right i =>
      simp only [Fin.append_right]
      refine (he _ (flatRing_mem_standardBall ht) (by simp [flatRing])).trans
        (congrArg (fun z => D (r * z)) ?_)
      rw [hring, shadow_apply, Complex.exp_mul_I]
      simp [flatRing]
      ring

end Homfly
