/-
Thin solid tori round a circle of a link which reach a ball by a tongue in a given place.
-/
import Canon.Lemmas.Manifold.ComplementCurvesBalls
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Scaled
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.ArcTube
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Host

/-!
# Tongues in a given place

An open set in a solid torus contains the core and a ball.  A thinner solid torus round the same
core reaches this ball by a tongue which stays in the open set.  A host for the solid torus is one
for the thinner solid torus as well.

## Main results

* `FurtherProofs.SingularCube.exists_isTongueEnd_subset`: the tongue.
* `FurtherProofs.SingularCube.IsHost.of_mul`: the host.
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

section Squeeze

/-- A space is squeezed along its rays into the ball of radius `b`.  The ball of radius `c` stays
fixed. -/
private theorem exists_squeeze (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b c : ℝ} (hc : 0 ≤ c) (hcb : c < b) :
    ∃ t : E → ℝ, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun w => t w • w) ∧
      Injective (fun w => t w • w) ∧ ∀ w, 0 < t w ∧ ‖t w • w‖ < b ∧ (‖w‖ ≤ c → t w = 1) := by
  classical
  obtain ⟨ψ, σ, hψ, hσ, hb, hσψ, hψσ, hψc, hr⟩ := exists_radialSqueeze (E := E) hc hcb
  choose r hr using hr
  have h (w : E) : (if ‖w‖ ≤ c then 1 else r w) • w = ψ w := by
    split_ifs with hw
    exacts [(one_smul ℝ w).trans (hψc w hw).symm, (hr w).2.symm]
  refine ⟨fun w => if ‖w‖ ≤ c then 1 else r w, ?_, ?_, fun w => ⟨?_, ?_, fun hw => if_pos hw⟩⟩
  · simp only [h]
    exact fun x => ⟨{
      toFun := ψ
      invFun := σ
      source := univ
      target := ball 0 b
      map_source' := fun w _ => mem_ball_zero_iff.2 (hb w)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun w _ => hσψ w
      right_inv' := fun w hw => hψσ w (mem_ball_zero_iff.1 hw)
      open_source := isOpen_univ
      open_target := isOpen_ball
      contMDiffOn_toFun := hψ.contMDiff.contMDiffOn
      contMDiffOn_invFun := hσ.contMDiffOn }, mem_univ x, fun _ _ => rfl⟩
  · simp only [h]
    exact LeftInverse.injective hσψ
  · dsimp only
    split_ifs
    exacts [one_pos, (hr w).1]
  · simp only [h]
    exact hb w

variable {s : ℝ} (hs : 0 < s)

/-- The solid torus is made thinner. -/
private def thin :
    (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne') : ℂ ≃L[ℝ] ℂ).toDiffeomorph

private theorem thin_apply (x : Circle × ℂ) : thin hs x = (x.1, s * x.2) :=
  rfl

/-- In the coordinates near the tongue a thinner solid torus is a shift. -/
private theorem thin_tonguePoint (p : EuclideanSpace ℝ (Fin 3)) :
    thin hs (tonguePoint 1 p) = tonguePoint 1 (EuclideanSpace.single 1 (Real.log s) + p) := by
  have h : (s : ℂ) = Complex.exp (Real.log s : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hs]
  rw [thin_apply]
  refine Prod.ext (by simp [tonguePoint]) ?_
  simp [tonguePoint, h, ← Complex.exp_add]
  ring_nf

/-- Near the tongue a map and its restriction to the thinner solid torus have the same
orientation. -/
private theorem preserves_comp_thin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {f : Circle × ℂ → M}
    (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ f)
    (ho : (Orientation.euclidean 3).Preserves o fun p => f (tonguePoint 1 p)) :
    (Orientation.euclidean 3).Preserves o fun p => f (thin hs (tonguePoint 1 p)) := fun p => by
  simp only [thin_tonguePoint]
  exact (ho _).comp (Orientation.euclidean_preserves_add_left _ p)
    ((hf.comp contMDiff_tonguePoint).mdifferentiable (by simp) _)
    (by fun_prop : Differentiable ℝ (_ + ·)).mdifferentiable.mdifferentiableAt

end Squeeze

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {Γ : Set Y} {Ψ₀ : Circle × ℂ → Y}

/-- The open solid torus of radius `3 * s`. -/
private theorem exists_thin (o : Manifold.Orientation (𝓡 3) Y)
    (hΨ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ₀) (hΨi : Injective Ψ₀)
    (hΨo : (Orientation.euclidean 3).Preserves o fun p => Ψ₀ (tonguePoint 1 p)) {s : ℝ}
    (hs : 0 < s) :
    ∃ τ : Circle × ℂ → Y, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ ∧ Injective τ ∧
      ((Orientation.euclidean 3).Preserves o fun p => τ (tonguePoint 1 p)) ∧
      (∀ x, ‖x.2‖ ≤ 2 → τ x = Ψ₀ (x.1, s * x.2)) ∧
      ∀ x, ∃ t : ℝ, 0 < t ∧ ‖t • x.2‖ < 3 * s ∧ τ x = Ψ₀ (x.1, t • x.2) := by
  obtain ⟨t, ht, hti, h⟩ := exists_squeeze ℂ (b := 3) (c := 2) zero_le_two (by norm_num)
  have h1 : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      fun x : Circle × ℂ => Ψ₀ (thin hs (x.1, t x.2 • x.2)) := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 3) Y (IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph x.1) (ht x.2))
      (IsLocalDiffeomorphAt.comp (𝓡 3) Y ((thin hs).isLocalDiffeomorph _) (hΨ _))
  have h2 (x : Circle × ℂ) (hx : ‖x.2‖ ≤ 2) :
      Ψ₀ (thin hs (x.1, t x.2 • x.2)) = Ψ₀ (thin hs x) := by
    rw [(h x.2).2.2 hx, one_smul]
  refine ⟨_, h1, fun x y hxy => ?_, fun p => ?_, h2, fun x => ⟨s * t x.2, mul_pos hs (h x.2).1, ?_,
    by rw [mul_smul]; rfl⟩⟩
  · have h3 := Prod.ext_iff.1 ((thin hs).injective (hΨi hxy))
    exact Prod.ext h3.1 (hti h3.2)
  · have h3 : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ‖(tonguePoint 1 p).2‖ < 2 := by
      refine ContinuousAt.eventually_lt contMDiff_tonguePoint.continuous.snd.norm.continuousAt
        continuousAt_const ?_
      rw [norm_tonguePoint, PiLp.zero_apply, add_zero, Real.exp_half, Real.sqrt_lt' two_pos]
      linarith [Real.exp_one_lt_three]
    exact Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun p _ => IsLocalDiffeomorphAt.comp (𝓡 3) Y
        (SingularInstanton.ArcLink.isLocalDiffeomorph_tonguePoint p) (h1 _)) (mem_univ 0)
      ((preserves_comp_thin hs hΨ.contMDiff hΨo 0).congr_of_eventuallyEq
        (h3.mono fun p hp => (h2 _ hp.le).symm)) (mem_univ p)
  · rw [mul_smul, norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith [(h x.2).2.1]

/-- The ball `B` is squeezed into a ball of radius `b`. -/
private theorem exists_squeezedBall (o : Manifold.Orientation (𝓡 3) Y)
    {B : EuclideanSpace ℝ (Fin 3) → Y}
    (hB : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ B)
    (hBi : InjOn B (closedBall 0 2)) (hBo : (Orientation.euclidean 3).Preserves o B) {b : ℝ}
    (hb : 1 < b) (hb' : b ≤ 3 / 2) :
    ∃ t : EuclideanSpace ℝ (Fin 3) → ℝ,
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (fun w => B (t w • w)) ∧
      Injective (fun w => B (t w • w)) ∧
      ((Orientation.euclidean 3).Preserves o fun w => B (t w • w)) ∧
      ∀ w, 0 < t w ∧ ‖t w • w‖ < b ∧ (‖w‖ ≤ 1 → t w = 1) ∧ (1 ≤ ‖w‖ → 1 ≤ ‖t w • w‖) := by
  obtain ⟨t, ht, hti, h⟩ := exists_squeeze (EuclideanSpace ℝ (Fin 3)) zero_le_one hb
  have h1 (w : EuclideanSpace ℝ (Fin 3)) : t w • w ∈ closedBall 0 2 :=
    mem_closedBall_zero_iff.2 (by linarith [(h w).2.1])
  have h2 : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ fun w => B (t w • w) :=
    fun w => IsLocalDiffeomorphAt.comp (𝓡 3) Y (ht w) (hB _)
  refine ⟨t, h2, fun w w' hw => hti (hBi (h1 w) (h1 w') hw), fun w => ?_, fun w =>
    ⟨(h w).1, (h w).2.1, (h w).2.2, fun hw => ?_⟩⟩
  · refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun w _ => h2 w) (mem_univ 0) ((hBo 0).congr_of_eventuallyEq ?_)
      (mem_univ w)
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) one_pos] with w hw
    rw [(h w).2.2 (mem_closedBall_zero_iff.1 hw), one_smul]
  · by_contra! h3
    have h4 : t w • w = w := hti (by simp only [(h _).2.2 h3.le, one_smul])
    exact hw.not_gt (h4 ▸ h3)

variable [T2Space Y]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A ball which is a little larger lies in the given place, and a solid torus which is thin enough
does not meet it. -/
private theorem exists_radii (hΨ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ₀)
    (hΨi : Injective Ψ₀) {O : Set (Circle × ℂ)} (hO : IsOpen O) (hO0 : {x | x.2 = 0} ⊆ O)
    {B : EuclideanSpace ℝ (Fin 3) → Y} (hB : Continuous B)
    (hBO : B '' closedBall 0 1 ⊆ Ψ₀ '' (O \ {x | x.2 = 0})) {W : Set Y} (hW : IsOpen W)
    (hBW : B '' closedBall 0 1 ⊆ W) {P : Circle × ℂ → Prop}
    (hP : ∀ᶠ x in 𝓝ˢ {x : Circle × ℂ | x.2 = 0}, P x) :
    ∃ b s : ℝ, 1 < b ∧ b ≤ 3 / 2 ∧ 0 < s ∧ s ≤ 1 / 3 ∧ B '' closedBall 0 b ⊆ Ψ₀ '' O ∩ W ∧
      ∀ x : Circle × ℂ, ‖x.2‖ ≤ 3 * s → (x ∈ O ∧ P x) ∧ Ψ₀ x ∉ B '' closedBall 0 b := by
  have h0 : IsClosed {x : Circle × ℂ | x.2 = 0} := isClosed_eq continuous_snd continuous_const
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    1).exists_cthickening_subset_open (((hΨ.isLocalHomeomorph.isOpenMap _ (hO.sdiff h0)).inter
      hW).preimage hB) (image_subset_iff.1 (subset_inter hBO hBW))
  rw [cthickening_closedBall hδ.le zero_le_one] at h
  set b := min (δ + 1) (3 / 2)
  have hb : B '' closedBall 0 b ⊆ Ψ₀ '' (O \ {x | x.2 = 0}) ∩ W :=
    image_subset_iff.2 ((closedBall_subset_closedBall (min_le_left _ _)).trans h)
  have hQ : IsClosed (B '' closedBall 0 b) := ((isCompact_closedBall _ _).image hB).isClosed
  obtain ⟨V, hV, hV0, hVP⟩ := mem_nhdsSet_iff_exists.1 hP
  obtain ⟨u, v, -, hv, hu', hv', huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℂ))) ((hO.inter hV).inter (hQ.isOpen_compl.preimage
      hΨ.contMDiff.continuous)) (fun x hx => ⟨⟨hO0 hx.2, hV0 hx.2⟩, fun h => by
        obtain ⟨y, hy, hyx⟩ := (hb h).1
        exact hy.2 (hΨi hyx ▸ hx.2)⟩)
  obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 hv 0 (hv' rfl)
  refine ⟨b, min (1 / 3) (ρ / 4), lt_min (by linarith) (by norm_num), min_le_right _ _,
    by positivity, min_le_left _ _, hb.trans (inter_subset_inter_left _ (image_mono sdiff_subset)),
    fun x hx => ?_⟩
  have h1 := huv ⟨hu' (mem_univ x.1), h (mem_ball_zero_iff.2
    (by linarith [min_le_right (1 / 3) (ρ / 4)] : ‖x.2‖ < ρ))⟩
  exact ⟨⟨h1.1.1, hVP h1.1.2⟩, h1.2⟩

/-- **Tongues in a place.**  In the open part `O` of a solid torus there is a thinner one round the
same circle which reaches the ball `B` by a tongue. -/
theorem exists_isTongueEnd_subset (o : Manifold.Orientation (𝓡 3) Y) (hΓ : IsClosed Γ)
    {ι : Type*} [Countable ι] {c : ι → ℝ → Y} {D : ι → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) (D i)) (hΓc : Γ ⊆ ⋃ i, c i '' D i)
    (hΨ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ₀) (hΨi : Injective Ψ₀)
    (hΨo : (Orientation.euclidean 3).Preserves o fun p => Ψ₀ (tonguePoint 1 p))
    (hΨΓ : ∀ᶠ x in 𝓝ˢ {x | x.2 = 0}, Ψ₀ x ∈ Γ → x.2 = 0) {O : Set (Circle × ℂ)} (hO : IsOpen O)
    (hO' : IsPreconnected O) (hO0 : {x | x.2 = 0} ⊆ O) {B : EuclideanSpace ℝ (Fin 3) → Y}
    (hB : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ B)
    (hBi : InjOn B (closedBall 0 2)) (hBo : (Orientation.euclidean 3).Preserves o B)
    (hBO : B '' closedBall 0 1 ⊆ Ψ₀ '' (O \ {x | x.2 = 0})) {W : Set Y} (hW : IsOpen W)
    (hBW : B '' closedBall 0 1 ⊆ W)
    (hBΓ : ∀ q, 1 ≤ ‖q‖ → ‖q‖ ≤ 2 → B q ∈ Γ → q 1 ^ 2 ≤ q 0 ^ 2 + q 2 ^ 2) {m : ℝ} (hm : 5 ≤ m) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ (Ψ : Circle × ℂ → Y) (r : EuclideanSpace ℝ (Fin 3) → ℝ),
        IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ ∧ Injective Ψ ∧
        ((Orientation.euclidean 3).Preserves o fun p => Ψ (tonguePoint 1 p)) ∧
        range Ψ ⊆ Ψ₀ '' O ∧ (∀ᶠ x in 𝓝ˢ {x | ‖x.2‖ ≤ 1}, Ψ x = Ψ₀ (x.1, s * x.2)) ∧
        IsTongueEnd B ε m Ψ r ∧ (∀ p, B (r p • p) ∈ W) ∧
        ∀ x ∈ place ε m, Ψ x ∈ Γ → x.2 = 0 ∨ x ∈ tonguePoint ε '' closedBall 0 m := by
  have hcΨ : Continuous Ψ₀ := hΨ.contMDiff.continuous
  have hV : IsOpen (Ψ₀ '' O) := hΨ.isLocalHomeomorph.isOpenMap _ hO
  obtain ⟨b, s, hb, hb', hs, hs', hbB, hsO⟩ :=
    exists_radii hΨ hΨi hO hO0 hB.contMDiff.continuous hBO hW hBW hΨΓ
  -- the ball and the solid torus
  obtain ⟨t, ht, hti, hto, h⟩ := exists_squeezedBall o hB hBi hBo hb hb'
  have htB (w : EuclideanSpace ℝ (Fin 3)) : B (t w • w) ∈ B '' closedBall 0 b :=
    mem_image_of_mem _ (mem_closedBall_zero_iff.2 (h w).2.1.le)
  obtain ⟨τ, hτ, hτi, hτo, hτ2, hτt⟩ := exists_thin o hΨ hΨi hΨo hs
  have hτO (x : Circle × ℂ) : τ x ∈ Ψ₀ '' O ∧ τ x ∉ B '' closedBall 0 b := by
    obtain ⟨k, -, hk, h1⟩ := hτt x
    exact h1 ▸ ⟨mem_image_of_mem _ (hsO _ hk.le).1.1, (hsO (x.1, k • x.2) hk.le).2⟩
  have hτc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun r => τ (Circle.exp r, 0) :=
    hτ.contMDiff.comp (contMDiff_circleExp.prodMk contMDiff_const)
  have hexp : (range fun a => τ (a, 0)) ⊆ (fun r => τ (Circle.exp r, 0)) '' univ := by
    rintro _ ⟨a, rfl⟩
    exact ⟨Complex.arg a, mem_univ _, by simp⟩
  -- a radius of the solid torus
  set A := (fun r : ℝ => Ψ₀ (1, r)) '' Icc 0 (3 * s)
  have hA : IsClosed A := (isCompact_Icc.image (by fun_prop)).isClosed
  have hAs (r : ℝ) (hr : r ∈ Icc 0 (3 * s)) : ‖(r : ℂ)‖ ≤ 3 * s := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2
  have hAO : Disjoint A (Ψ₀ '' O)ᶜ := disjoint_compl_right_iff_subset.2 (by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_image_of_mem _ (hsO _ (hAs r hr)).1.1)
  have hτC (x : Circle × ℂ) : τ x ∈ A ∪ (Ψ₀ '' O)ᶜ ↔ x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r := by
    obtain ⟨k, hk, hks, h1⟩ := hτt x
    refine (or_iff_left (not_not_intro (hτO x).1)).trans ?_
    rw [h1]
    constructor
    · rintro ⟨r, hr, hx⟩
      have h2 := Prod.ext_iff.1 (hΨi hx)
      refine ⟨h2.1.symm, k⁻¹ * r, mul_nonneg (inv_nonneg.2 hk.le) hr.1, ?_⟩
      rw [Complex.ofReal_mul, show (r : ℂ) = k • x.2 from h2.2, ← Complex.real_smul,
        inv_smul_smul₀ hk.ne']
    · rintro ⟨h2, r, hr, h3⟩
      simp only [h3, norm_smul, Complex.norm_real, Real.norm_of_nonneg, hk.le, hr] at hks
      exact ⟨k * r, ⟨mul_nonneg hk.le hr, hks.le⟩, by simp [h2, h3]⟩
  have hC : IsPreconnected (A ∪ (Ψ₀ '' O)ᶜ ∪ range fun a => τ (a, 0))ᶜ := by
    rw [union_right_comm, compl_union, compl_compl, inter_comm, ← Set.sdiff_eq]
    refine isPreconnected_sdiff_of_curves (I := 𝓡 3) (by simp) hV
      (hO'.image _ hcΨ.continuousOn) (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (c := ![fun r => Ψ₀ (1, r), fun r => τ (Circle.exp r, 0)]) (D := fun _ => univ)
      (fun _ => isOpen_univ) (fun i => ?_) (inter_subset_left.trans (union_subset
        ((image_mono (subset_univ _)).trans (subset_iUnion_of_subset 0 subset_rfl))
          (subset_iUnion_of_subset 1 hexp)))
    fin_cases i
    · exact ((hΨ.contMDiff.comp (contMDiff_const.prodMk
        Complex.ofRealCLM.contDiff.contMDiff)).of_le (by simp)).contMDiffOn
    · exact (hτc.of_le (by simp)).contMDiffOn
  -- the link and the core
  have hτΓ (x : Circle × ℂ) : (τ x ∈ Γ ∪ range fun a => τ (a, 0)) ↔ x.2 = 0 := by
    refine ⟨?_, fun h => .inr ⟨x.1, congrArg τ (Prod.ext rfl h.symm)⟩⟩
    rintro (h1 | ⟨a, h1⟩)
    · obtain ⟨k, hk, hks, h2⟩ := hτt x
      exact (smul_eq_zero_iff_right hk.ne').1 ((hsO (x.1, k • x.2) hks.le).1.2 (h2 ▸ h1))
    · exact (congrArg Prod.snd (hτi h1)).symm
  obtain ⟨ε₀, hε₀, H⟩ := exists_isTongueEnd o (Γ := Γ ∪ range fun a => τ (a, 0))
    (hΓ.union (isCompact_range (hτ.contMDiff.continuous.comp (by fun_prop))).isClosed)
    (c := fun i : Option ι => i.elim (fun r => τ (Circle.exp r, 0)) c)
    (D := fun i => i.elim univ D) (Option.forall.2 ⟨isOpen_univ, hD⟩)
    (Option.forall.2 ⟨hτc.contMDiffOn, hc⟩) (by
      rw [iUnion_option, union_comm]
      exact union_subset_union hexp hΓc) (hA.union hV.isClosed_compl) hτ hτi hτo hτΓ hτC ht
    hti.injOn hto (disjoint_left.2 <| by
      rintro _ ⟨w, -, rfl⟩ (⟨r, hr, h1⟩ | h1)
      · exact (hsO (1, (r : ℂ)) (hAs r hr)).2 (mem_of_eq_of_mem h1 (htB w))
      · exact h1 (hbB (htB w)).1) (disjoint_left.2 <| by
      rintro _ ⟨w, -, rfl⟩ ⟨x, h1⟩
      exact (hτO x).2 (h1 ▸ htB w)) (fun q h1 h2 h3 => by
      rcases h3 with h3 | ⟨a, h3⟩
      · have h4 : t q ^ 2 * q 1 ^ 2 ≤ t q ^ 2 * (q 0 ^ 2 + q 2 ^ 2) := by
          simpa [mul_pow, mul_add] using
            hBΓ (t q • q) ((h q).2.2.2 h1) (by linarith [(h q).2.1]) h3
        exact le_of_mul_le_mul_left h4 (pow_pos (h q).1 2)
      · exact absurd (mem_of_eq_of_mem h3 (htB q)) (hτO (a, 0)).2) hC hm
  refine ⟨s, hs, by linarith, ε₀, hε₀, fun ε hε hε' => ?_⟩
  obtain ⟨Ψ, r, hΨ1, hΨ2, hΨ3, hΨτ, hΨC, hr, hΨ4⟩ := H ε hε hε'
  refine ⟨Ψ, fun p => t (r p • p) * r p, hΨ1, hΨ2, hΨ3, ?_, ?_, ⟨fun p => ?_, fun p => ?_,
    fun {p} hp => ?_, fun {p} hp => ?_, ?_⟩, fun p => ?_, fun x hx h1 => hΨ4 x hx (.inl h1)⟩
  · refine disjoint_compl_right_iff_subset.1 (disjoint_range_of_mem_iff hA hV.isClosed_compl hAO
      hΨ1.contMDiff.continuous hτC hΨC ?_)
    rw [hΨτ.self_of_nhdsSet (1, 0) (by simp)]
    exact ((hτC _).2 ⟨rfl, 0, le_rfl, by simp⟩).resolve_right (not_not_intro (hτO _).1)
  · have h1 : ∀ᶠ x : Circle × ℂ in 𝓝ˢ {x | ‖x.2‖ ≤ 1}, ‖x.2‖ < 2 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhdsSet.2 fun x (hx : ‖x.2‖ ≤ 1) =>
        show ‖x.2‖ < 2 by linarith
    filter_upwards [hΨτ, h1] with x hx h2 using hx.trans (hτ2 x h2.le)
  · exact mul_pos (h _).1 (hr.pos p)
  · rw [mul_smul]
    exact (h _).2.1.trans_le hb'
  · have h1 := hr.eq_one hp
    rw [h1, one_smul, (h _).2.2.1 hp, one_mul]
  · rw [mul_smul]
    exact (h _).2.2.2 (hr.one_le hp)
  · simpa only [mul_smul] using hr.eventually_eq
  · rw [mul_smul]
    exact (hbB (htB _)).2

variable [SigmaCompactSpace Y] {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X]
  {T : MetricFrame (𝓡 3) X 3}

/-- A host is one for the thinner solid torus as well. -/
theorem IsHost.of_mul {F : QuaternionBundle T} {S : InstantonKnot.MetricFrame (𝓡 3) Y 3}
    {C : ConeStructure (𝓡 3) Y} {q : X ≃ₜ Y} {ε₀ m₀ : ℝ} (h : IsHost F S C q ε₀ m₀ Ψ₀)
    {Ψ : Circle × ℂ → Y} (hΨ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ)
    (hΨi : Injective Ψ) (hΨo : ∃ o : Manifold.Orientation (𝓡 3) Y, S.IsOriented o ∧
      (Orientation.euclidean 3).Preserves o fun p => Ψ (tonguePoint 1 p)) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1) (hΨs : ∀ᶠ x in 𝓝ˢ {x | ‖x.2‖ ≤ 1}, Ψ x = Ψ₀ (x.1, s * x.2)) {ε m : ℝ}
    (hΨC : ∀ x ∈ place ε m, Ψ x ∈ C.zeros → x.2 = 0 ∨ x ∈ tonguePoint ε '' closedBall 0 m)
    {O : Set X} (hO : IsOpen O) (hOF : T.formAlgebra.AgreesAlong F.toMetricBundle (.ofSet O hO))
    (hΨO : ∀ p, ‖p‖ ≤ m → q.symm (Ψ (tonguePoint ε p)) ∈ O) : IsHost F S C q ε m Ψ := by
  refine ⟨h.isLocalDiffeomorphAt, h.det_pos, hΨ, hΨi, hΨo, hΨC _, ?_, O, hO, hΨO, hOF⟩
  obtain ⟨j, hj, hjq, hjo⟩ := h.exists_isHopfAlong
  obtain ⟨V, hV, hVs, hVΨ⟩ := mem_nhdsSet_iff_exists.1 hΨs
  let e := (thin hs).toHomeomorph.toOpenPartialHomeomorph.restrOpen V hV
  refine ⟨e.trans j, fun x hx => ⟨⟨mem_univ x, hVs hx⟩, hj _ ?_⟩, fun x hx =>
    (hjq _ hx.2).trans (hVΨ hx.1.2).symm, fun o ho => ?_⟩
  · show ‖(s : ℂ) * x.2‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_one₀ hs' (norm_nonneg _) hx
  obtain ⟨_, T', F', U, A, h1, h2, h3, h4⟩ := hjo o ho
  -- positive factors of the functions do not matter
  have h5 := h1.isHopfSpace.smul (c := fun _ => (s, 1)) contMDiff_const fun _ => ⟨hs, one_pos⟩
  have h6 := h1.toIsHopfBy.smul (c := fun _ => (s, 1)) contMDiff_const fun _ => ⟨hs, one_pos⟩
  have h7 : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ e e.source :=
    (thin hs).contMDiff.contMDiffOn
  have h8 : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ e.symm e.target :=
    (thin hs).symm.contMDiff.contMDiffOn
  have h9 (x : Circle × ℂ) : ((e x).2, ((e x).1 : ℂ)) = (s • x.2, (1 : ℝ) • (x.1 : ℂ)) := by
    rw [one_smul]
    rfl
  have h10 (x : Circle × ℂ) : o.PreservesAt o e x :=
    Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => (thin hs).isLocalDiffeomorph x) (mem_univ (tonguePoint 1 0))
      (.of_comp_right (ho 0) (preserves_comp_thin hs contMDiff_id ho 0)
        ((thin hs).contMDiff.mdifferentiable (by simp) _)
        (contMDiff_tonguePoint.mdifferentiable (by simp) _)) (mem_univ x)
  refine QuaternionBundle.IsHopfAlong.trans ⟨_, T', F', U, _, h1, h1.isOver.isPositive h1.isHopfMap
    h1.isHopfSpace h5 h1.isOver h7 h8 (fun x _ => h9 x) fun x _ => h10 x, fun x p q => ?_,
    h6.isCovered h1.isHopfMap h1.isHopfSpace h5 h1.toIsHopfBy h7 h8 fun x _ => h9 x⟩ h2 h3 h4
  have h11 : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [h1.map_mul])
  simp [h11, h1.map_mul]

end FurtherProofs.SingularCube
