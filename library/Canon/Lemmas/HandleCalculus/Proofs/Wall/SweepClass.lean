/-
The classes swept out by maps which bring a circle back.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologySweepDisc
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.SelfMap

/-!
# The class swept by a returning circle

A map which fixes a circle pointwise sends a disc of the circle to a second one, and the two make
a sphere.  Its class adds under composition with maps homotopic to the identity and only depends
on the map up to homotopy relative to the circle.

## Main results

* `HandleCalculus.Wall.push₂_glueCaps_comp`: the class of a composite.
* `HandleCalculus.Wall.push₂_glueCaps_homotopicRel`: homotopy invariance.
* `HandleCalculus.Wall.IsCircleTube.exists_collarDiscs`: discs of the parallel circles.
* `HandleCalculus.Wall.IsCircleTube.exists_return`: every spherical class is swept by a map which
  brings a thin tube back as itself or as its twist.
* `HandleCalculus.Wall.IsCircleTube.exists_return_twist_twist`: two twisted returns compose to
  one which fixes a tube.
-/

open Set Function Filter Topology Metric Manifold
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {X : Type} [TopologicalSpace X]

/-- **The class of a composite** of maps fixing the boundary of a disc, the outer one homotopic to
the identity, is the sum of the classes. -/
theorem push₂_glueCaps_comp {D : C(R2, X)} (A B : C(X, X)) (hA : A.Homotopic (ContinuousMap.id X))
    (hAD : ∀ v, ‖v‖ = 1 → D v = A.comp D v) (hBD : ∀ v, ‖v‖ = 1 → D v = B.comp D v)
    (hABD : ∀ v, ‖v‖ = 1 → D v = (A.comp B).comp D v) (γ : H₂ S2) :
    push₂ (glueCaps D ((A.comp B).comp D) hABD) γ =
      push₂ (glueCaps D (A.comp D) hAD) γ + push₂ (glueCaps D (B.comp D) hBD) γ := by
  have h : ∀ v, ‖v‖ = 1 → A.comp D v = (A.comp B).comp D v := fun v hv =>
    (hAD v hv).symm.trans (hABD v hv)
  rw [← push₂_glueCaps_add hAD h γ]
  congr 1
  have e : glueCaps (A.comp D) ((A.comp B).comp D) h = A.comp (glueCaps D (B.comp D) hBD) := by
    ext p
    rcases le_total 0 ((p : R3) 2) with hp | hp
    · rw [glueCaps_of_nonneg _ hp, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        glueCaps_of_nonneg _ hp]
    · rw [glueCaps_of_nonpos _ hp, ContinuousMap.comp_apply]
      show _ = A (glueCaps D (B.comp D) hBD p)
      rw [glueCaps_of_nonpos _ hp]
      rfl
  rw [e, ← push₂_comp, push₂_congr hA, push₂_id]

/-- The class depends on a map only up to homotopy relative to a set holding the circle of the
disc. -/
theorem push₂_glueCaps_homotopicRel {D : C(R2, X)} {A B : C(X, X)} {K : Set X}
    (hH : ContinuousMap.HomotopicRel A B K) (hK : ∀ v, ‖v‖ = 1 → D v ∈ K)
    (hAD : ∀ v, ‖v‖ = 1 → D v = A.comp D v) (hBD : ∀ v, ‖v‖ = 1 → D v = B.comp D v) :
    push₂ (glueCaps D (A.comp D) hAD) = push₂ (glueCaps D (B.comp D) hBD) := by
  obtain ⟨H⟩ := hH
  refine push₂_glueCaps_homotopic ⟨fun x => D x.2, by fun_prop⟩
    ⟨fun x => H (x.1, D x.2), by fun_prop⟩ (fun s v hv => ?_) (fun _ _ => rfl)
    (fun v _ => H.apply_zero _) (fun _ _ => rfl) (fun v _ => H.apply_one _) hAD hBD
  exact (hAD v hv).trans (H.eq_fst s (hK v hv)).symm

variable {M : ClosedFour} {T : CircleModel → M.carrier}

/-- A point on the axis of the twist. -/
def twistPole : R3 := EuclideanSpace.single 2 1

/-- The twist fixes its axis. -/
theorem axialTwist_twistPole (z : Circle) (c : ℝ) :
    axialTwist z (c • twistPole) = c • twistPole := by
  rw [map_smul, axialTwist_apply]
  congr 1
  ext i
  fin_cases i <;> simp [twistPole, BordismB.axialRotation]

/-- **Discs of the parallel circles.**  From a disc off the core of one parallel, a family of
discs bounded by the parallels down to the core. -/
theorem IsCircleTube.exists_collarDiscs (hT : IsCircleTube M T) {D : C(R2, M.carrier)}
    (hD : ∀ v, D v ∉ circleCore T) (hDb : ∀ θ, D (circleVector θ) = T (twistPole, θ)) :
    ∃ A : C(I × R2, M.carrier),
      (∀ (t : I) θ, A (t, circleVector θ) = T ((t : ℝ) • twistPole, θ)) ∧
      ∀ t : I, (t : ℝ) ≠ 0 → ∀ v, A (t, v) ∉ circleCore T := by
  obtain ⟨g, hgc, hg⟩ := exists_angle
  have hgv : ∀ {c : ℝ}, 0 < c → ∀ θ, g (c • circleVector θ) = θ := fun {c} hc θ => by
    have hne : c • circleVector θ ≠ 0 := smul_ne_zero hc.ne' fun h => by
      simpa [h] using norm_circleVector θ
    have h := hg _ hne
    rw [norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg hc.le, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul] at h
    have h0 := congrArg (fun w : R2 => w 0) h
    have h1 := congrArg (fun w : R2 => w 1) h
    simp [circleVector] at h0 h1
    exact Subtype.ext (Complex.ext h0 h1)
  let c : I × R2 → ℝ := fun x =>
    (x.1 : ℝ) + (1 - (x.1 : ℝ)) * max 0 (min 1 (2 - 2 * ‖x.2‖))
  refine ⟨⟨fun x => if ‖x.2‖ ≤ 1 / 2 then D ((2 : ℝ) • x.2) else T (c x • twistPole, g x.2),
    continuous_if ?_ (by fun_prop) ?_⟩, fun t θ => ?_, fun t ht v => ?_⟩
  · intro x hx
    have hx' : ‖x.2‖ = 1 / 2 :=
      frontier_le_subset_eq (f := fun y : I × R2 => ‖y.2‖) (by fun_prop) continuous_const hx
    have hne : x.2 ≠ 0 := fun h => by simp [h] at hx'
    have hdb : D ((2 : ℝ) • x.2) = T (twistPole, g x.2) := by
      rw [← hDb, hg _ hne, hx']
      norm_num
    rw [hdb]
    simp [c, hx']
    norm_num
  · refine hT.isOpenEmbedding.continuous.comp_continuousOn (ContinuousOn.prodMk
      (Continuous.continuousOn (by fun_prop)) ?_)
    refine hgc.comp continuous_snd.continuousOn fun x hx => ?_
    have h2 : (1 : ℝ) / 2 ≤ ‖x.2‖ :=
      closure_minimal (fun y hy => (not_le.1 hy).le)
        (isClosed_le continuous_const (by fun_prop)) hx
    exact fun h => by simp [show x.2 = 0 from h] at h2; norm_num at h2
  · show (if ‖circleVector θ‖ ≤ 1 / 2 then _ else _) = _
    have hg1 : g (circleVector θ) = θ := by simpa using hgv one_pos θ
    rw [if_neg (by rw [norm_circleVector]; norm_num), hg1]
    simp [c, norm_circleVector]
  · show (if _ then _ else _) ∉ _
    split_ifs with hv
    · exact hD _
    · rw [hT.mem_core_iff]
      refine smul_ne_zero ?_ (by simp [twistPole])
      refine ne_of_gt ?_
      have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      have h1 : 0 ≤ max 0 (min 1 (2 - 2 * ‖v‖)) := le_max_left _ _
      have := mul_nonneg (sub_nonneg.2 t.2.2) h1
      show 0 < (t : ℝ) + (1 - (t : ℝ)) * max 0 (min 1 (2 - 2 * ‖v‖))
      linarith

/-- The core of a circle tube is an embedded smooth circle. -/
theorem IsCircleTube.isEmbeddedLoop_core (hT : IsCircleTube M T) :
    ContMDiff (𝓡 1) (𝓡∂ 4) ∞ (fun θ => T (0, θ)) ∧
      IsEmbeddedLoop (𝓡∂ 4) fun θ => T ((0 : R3), θ) := by
  have hc : ContMDiff (𝓡 1) ((𝓡 3).prod (𝓡 1)) ∞
      fun θ : Circle => (((0 : R3), θ) : CircleModel) :=
    contMDiff_const.prodMk contMDiff_id
  refine ⟨hT.isLocalDiffeomorph.contMDiff.comp hc,
    fun a b h => congrArg Prod.snd (hT.injective h), fun s => ?_⟩
  have hexp := Manifold.isLocalDiffeomorph_circleExp (n := ∞) s
  have hd : MDifferentiableAt 𝓘(ℝ) ((𝓡 3).prod (𝓡 1))
      (fun u => (((0 : R3), Circle.exp u) : CircleModel)) s :=
    (hc.mdifferentiableAt (by simp)).comp s (hexp.contMDiffAt.mdifferentiableAt (by simp))
  have hinj : Injective
      (mfderiv 𝓘(ℝ) ((𝓡 3).prod (𝓡 1)) (fun u => (((0 : R3), Circle.exp u) : CircleModel)) s) := by
    have h := mfderiv_comp (f := fun u => (((0 : R3), Circle.exp u) : CircleModel))
      (g := Prod.snd) (I'' := 𝓡 1) s mdifferentiableAt_snd hd
    have hi := (hexp.mfderivToContinuousLinearEquiv (by simp)).injective
    intro x y hxy
    refine hi ?_
    show mfderiv 𝓘(ℝ) (𝓡 1) (Prod.snd ∘ fun u => (((0 : R3), Circle.exp u) : CircleModel)) s x =
      mfderiv 𝓘(ℝ) (𝓡 1) (Prod.snd ∘ fun u => (((0 : R3), Circle.exp u) : CircleModel)) s y
    rw [h]
    exact congrArg
      (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 1) Prod.snd (((0 : R3), Circle.exp s) : CircleModel)) hxy
  show Injective (mfderiv 𝓘(ℝ) (𝓡∂ 4)
    (T ∘ fun u => (((0 : R3), Circle.exp u) : CircleModel)) s)
  rw [mfderiv_comp s (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)) hd]
  exact ((hT.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective.comp hinj

/-- A point near the core is one of a thinner tube. -/
theorem exists_squash_eq {r : ℝ} (hr : 0 < r) {a : R3} (ha : ‖a‖ < r) :
    ∃ x, squash r x = a := by
  refine ⟨(OpenPartialHomeomorph.univBall (0 : R3) r).symm a, ?_⟩
  rw [← univBall_eq_squash hr]
  refine (OpenPartialHomeomorph.univBall (0 : R3) r).right_inv ?_
  rw [OpenPartialHomeomorph.univBall_target _ hr]
  exact mem_ball_zero_iff.2 ha

/-- The turn does not change norms. -/
theorem norm_axialTwist (z : Circle) (a : R3) : ‖axialTwist z a‖ = ‖a‖ := by
  rw [axialTwist_apply, BordismB.norm_axialRotation]

/-- **Every spherical class is swept.**  A disc of the core and a sphere give a positive
diffeomorphism, homotopic to the identity and fixing the core, which sweeps the class of the sphere
and carries the tube, near the core, to itself or to its twist. -/
theorem IsCircleTube.exists_return [PathConnectedSpace M.carrier] (hT : IsCircleTube M T)
    {D : C(R2, M.carrier)} (hD : ∀ θ, D (circleVector θ) = T (0, θ)) (g : C(S2, M.carrier)) :
    ∃ (G : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier) (r : ℝ), 0 < r ∧
      M.orientation.Preserves M.orientation G ∧
      ContinuousMap.Homotopic (⟨G, G.continuous⟩ : C(M.carrier, M.carrier))
        (ContinuousMap.id M.carrier) ∧
      (∃ h : ∀ v, ‖v‖ = 1 → D v = (⟨G, G.continuous⟩ : C(M.carrier, M.carrier)).comp D v,
        ∀ γ, push₂ (glueCaps D ((⟨G, G.continuous⟩ : C(M.carrier, M.carrier)).comp D) h) γ =
          push₂ g γ) ∧
      ((∀ p : CircleModel, ‖p.1‖ < r → G (T p) = T p) ∨
        ∀ p : CircleModel, ‖p.1‖ < r → G (T p) = linearTube T axialTwist p) := by
  obtain ⟨hc, hce⟩ := hT.isEmbeddedLoop_core
  obtain ⟨Φ, hΦ, hfix, hbd, hcl⟩ := exists_sweep_of_sphere hc hce hD g
  obtain ⟨Ψ, r, hΨ, hr, hrel, hend⟩ := hT.exists_selfMap hΦ hfix
  have hfix' : ∀ θ, Ψ 1 (T (0, θ)) = T (0, θ) := fun θ => by
    obtain ⟨H⟩ := hrel
    have hmem : T ((0 : R3), θ) ∈ circleCore T := ⟨_, rfl, rfl⟩
    exact ((H.eq_fst 1 hmem).symm.trans (H.apply_one _)).symm.trans (hfix θ)
  have hK : ∀ v, ‖v‖ = 1 → D v ∈ circleCore T := fun v hv => by
    obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
    exact ⟨((0 : R3), θ), rfl, (hD θ).symm⟩
  have hbd' : ∀ v, ‖v‖ = 1 →
      D v = (⟨Ψ 1, (Ψ 1).continuous⟩ : C(M.carrier, M.carrier)).comp D v := fun v hv => by
    obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
    show _ = Ψ 1 (D (circleVector θ))
    rw [hD, hfix']
  refine ⟨Ψ 1, r, hr, hΨ.preserves 1, hΨ.homotopic_id 1, ⟨hbd', fun γ => ?_⟩, ?_⟩
  · rw [← hcl γ, push₂_glueCaps_homotopicRel hrel hK hbd hbd']
  · refine hend.imp (fun h p hp => ?_) fun h p hp => ?_
    all_goals
      obtain ⟨x, hx⟩ := exists_squash_eq hr hp
      have e := h (x, p.2)
      simp only [thinCircle, hx] at e
      exact e

/-- **Two twisted returns make one return.**  If two maps fixing the core carry the tube to its
twist near the core, their composite followed by an untwisting fixes a thinner tube and sweeps
the sum of the classes. -/
theorem IsCircleTube.exists_return_twist_twist (hT : IsCircleTube M T) {D : C(R2, M.carrier)}
    (hD : ∀ θ, D (circleVector θ) = T (0, θ))
    {A B : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier} (hA : M.orientation.Preserves M.orientation A)
    (hB : M.orientation.Preserves M.orientation B)
    (hAi : ContinuousMap.Homotopic (⟨A, A.continuous⟩ : C(M.carrier, M.carrier))
      (ContinuousMap.id M.carrier))
    (hBi : ContinuousMap.Homotopic (⟨B, B.continuous⟩ : C(M.carrier, M.carrier))
      (ContinuousMap.id M.carrier))
    {r : ℝ} (hr : 0 < r)
    (hAT : ∀ p : CircleModel, ‖p.1‖ < r → A (T p) = linearTube T axialTwist p)
    (hBT : ∀ p : CircleModel, ‖p.1‖ < r → B (T p) = linearTube T axialTwist p)
    (hAD : ∀ v, ‖v‖ = 1 → D v = (⟨A, A.continuous⟩ : C(M.carrier, M.carrier)).comp D v)
    (hBD : ∀ v, ‖v‖ = 1 → D v = (⟨B, B.continuous⟩ : C(M.carrier, M.carrier)).comp D v) :
    ∃ (G : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier) (ε : ℝ), 0 < ε ∧
      M.orientation.Preserves M.orientation G ∧
      ContinuousMap.Homotopic (⟨G, G.continuous⟩ : C(M.carrier, M.carrier))
        (ContinuousMap.id M.carrier) ∧
      (∃ h : ∀ v, ‖v‖ = 1 → D v = (⟨G, G.continuous⟩ : C(M.carrier, M.carrier)).comp D v,
        ∀ γ, push₂ (glueCaps D ((⟨G, G.continuous⟩ : C(M.carrier, M.carrier)).comp D) h) γ =
          push₂ (glueCaps D ((⟨A, A.continuous⟩ : C(M.carrier, M.carrier)).comp D) hAD) γ +
          push₂ (glueCaps D ((⟨B, B.continuous⟩ : C(M.carrier, M.carrier)).comp D) hBD) γ) ∧
      ∀ p : CircleModel, ‖p.1‖ < ε → G (T p) = T p := by
  obtain ⟨Θ, ε, hΘ, hΘfix, hε, hΘT⟩ := hT.exists_isotopy_twist_twist isOpen_univ (subset_univ _)
  let Θ₁ : C(M.carrier, M.carrier) := ⟨Θ 1, (Θ 1).continuous⟩
  let A₁ : C(M.carrier, M.carrier) := ⟨A, A.continuous⟩
  let B₁ : C(M.carrier, M.carrier) := ⟨B, B.continuous⟩
  have hAB : ∀ v, ‖v‖ = 1 → D v = (A₁.comp B₁).comp D v := fun v hv =>
    (hAD v hv).trans (congrArg A (hBD v hv))
  have hΘD : ∀ v, ‖v‖ = 1 → D v = Θ₁.comp D v := fun v hv => by
    obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
    show _ = Θ 1 (D (circleVector θ))
    rw [hD, hΘfix]
  have hG : ∀ v, ‖v‖ = 1 → D v = (Θ₁.comp (A₁.comp B₁)).comp D v := fun v hv =>
    (hΘD v hv).trans (congrArg (Θ 1) (hAB v hv))
  have hrel : ContinuousMap.HomotopicRel Θ₁ (ContinuousMap.id M.carrier) (circleCore T) := by
    refine ContinuousMap.HomotopicRel.symm ⟨⟨⟨⟨fun x => Θ (x.1 : ℝ) x.2,
      hΘ.contMDiff.continuous.comp (f := fun x : I × M.carrier => ((x.1 : ℝ), x.2))
        (by fun_prop)⟩, fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
    · simp [hΘ.zero]
    · rfl
    · obtain ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩ := hx
      exact hΘfix t θ
  have hK : ∀ v, ‖v‖ = 1 → D v ∈ circleCore T := fun v hv => by
    obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
    exact ⟨((0 : R3), θ), rfl, (hD θ).symm⟩
  refine ⟨(B.trans A).trans (Θ 1), min ε r, lt_min hε hr,
    fun x => ((hB.diffeomorph_trans hA).diffeomorph_trans (hΘ.preserves 1)) x, ?_,
    ⟨hG, fun γ => ?_⟩,
    fun p hp => ?_⟩
  · have h :=
      ContinuousMap.Homotopic.comp (hΘ.homotopic_id 1) (ContinuousMap.Homotopic.comp hAi hBi)
    simp only [ContinuousMap.id_comp] at h
    exact h
  · show push₂ (glueCaps D ((Θ₁.comp (A₁.comp B₁)).comp D) hG) γ = _
    rw [push₂_glueCaps_comp Θ₁ _ (hΘ.homotopic_id 1) hΘD hAB hG,
      push₂_glueCaps_comp A₁ B₁ hAi hAD hBD hAB,
      push₂_glueCaps_homotopicRel hrel hK hΘD fun _ _ => rfl]
    exact add_eq_right.2 (push₂_glueCaps_self D γ)
  · obtain ⟨hpε, hpr⟩ := lt_min_iff.1 hp
    show Θ 1 (A (B (T p))) = T p
    rw [hBT p hpr]
    show Θ 1 (A (T (axialTwist p.2 p.1, p.2))) = T p
    rw [hAT _ (by rw [norm_axialTwist]; exact hpr), ← hΘT p hpε.le]
    rfl

end HandleCalculus.Wall
