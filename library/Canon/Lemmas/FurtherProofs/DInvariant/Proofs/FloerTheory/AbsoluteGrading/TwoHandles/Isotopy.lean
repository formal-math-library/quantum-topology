import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.CurveSystem
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.NormalCurveDisc
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.SmoothIsotopyHomotopy
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer

/-!
# Small translates and ambient isotopies

A circle that does not separate a closed Riemann surface and is homotopic to a second circle in
the complement of a closed set is carried onto it by an isotopy of the surface with compact
support in this complement.  In a triple subordinate to a framed link, the partner of a circle of
the second family that is not a meridian is such a circle, off the basepoint and all other circles
of the last two families.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_ambientIsotopy_of_homotopic`: the
  isotopy.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_ambientIsotopy_translate`: the case
  of a small translate. -/

open Set Function Topology TopologicalSpace

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

open _root_.FloerAnalysis HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A smoothly embedded circle that misses the complement of an open set is smoothly embedded in
the open set. -/
theorem isSmoothEmbedding_codRestrict {U : Opens S} {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (h : ∀ u, c u ∈ U) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u => (⟨c u, h u⟩ : U)) := by
  have := SmoothEmbedding.isManifold_real S
  have := SmoothEmbedding.isManifold_real U
  obtain ⟨h₁, h₂, h₃⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u => (⟨c u, h u⟩ : U)) := fun u =>
    (ContMDiffAt.subtypeVal_comp_iff U _ u).1 (h₁ u)
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hs, fun u v e => h₂ (congrArg Subtype.val e), fun u => ?_⟩
  have hd := h₃ u
  rw [show c = Subtype.val ∘ fun u => (⟨c u, h u⟩ : U) from rfl, mfderiv_comp u
    ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
    (hs.mdifferentiable (by simp) u)] at hd
  exact fun v w e => hd (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → S) _) e)

/-- An embedded circle of an open set is an embedded circle of the surface. -/
theorem isSmoothEmbedding_coe_comp {U : Opens S} {c : Circle → U}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u => (c u : S)) := by
  have := SmoothEmbedding.isManifold_real S
  have := SmoothEmbedding.isManifold_real U
  obtain ⟨h₁, h₂, h₃⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨contMDiff_subtype_val.comp h₁, Subtype.val_injective.comp h₂, fun u => ?_⟩
  have hv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → S) (c u) :=
    (contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)
  have he : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → S) (c u)) :=
    (show Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : U → S) from
      Manifold.IsSmoothEmbedding.of_opens U).isImmersion.injective_mfderiv (by simp) (c u)
  rw [show (fun u => (c u : S)) = Subtype.val ∘ c from rfl,
    mfderiv_comp u hv (h₁.mdifferentiable (by simp) u)]
  exact he.comp (h₃ u)

/-- A smooth circle of a surface, read over the half-plane and run once forwards or backwards in
unit time, is a curve system. -/
theorem isCurveSystem_speed {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡∂ 2⟯ M) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {k : ℝ}
    (hk : k = 2 * Real.pi ∨ k = -(2 * Real.pi)) :
    Surface.IsCurveSystem fun (_ : Fin 1) s => Φ (c (Circle.exp (k * s))) := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨hs, -, hne, -⟩ := hc.comp_circleExp (by simp)
  have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> simp [Real.pi_ne_zero]
  refine ⟨fun _ => Φ.contMDiff.comp (hs.comp (contDiff_const.mul contDiff_id).contMDiff),
    fun _ s => congrArg (fun u => Φ (c u)) ?_, fun _ t h0 => hne (k * t) ?_,
    fun i j t t' he => ⟨Subsingleton.elim i j, ?_⟩,
    fun _ t => ((Φ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint⟩
  · rcases hk with rfl | rfl <;>
      simp [mul_add, Circle.exp_add, Circle.exp_two_pi, Circle.exp_neg]
  · -- the velocity is a nonzero multiple of that of the circle, seen by the diffeomorphism
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => k * s) t
        (k • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (𝕜 := ℝ) t).const_mul k).hasMFDerivAt
    have hd : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ((⇑Φ ∘ (c ∘ Circle.exp)) ∘ fun s : ℝ => k * s) t) = 0 := h0
    rw [mfderiv_comp t ((Φ.contMDiff.comp hs).mdifferentiableAt (by simp))
      hlin.mdifferentiableAt, hlin.mfderiv,
      mfderiv_comp (k * t) (Φ.mdifferentiable (by simp) _) (hs.mdifferentiableAt (by simp))] at hd
    refine ContinuousLinearMap.ext fun v => ?_
    have hv := DFunLike.congr_fun hd (k⁻¹ • v)
    refine ((Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    rw [← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
    refine Eq.trans ?_ (map_zero _).symm
    refine Eq.trans ?_ hv
    exact congrArg (fun w => mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Φ _ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (c ∘ Circle.exp) (k * t) w)) (smul_inv_smul₀ hk0 v).symm
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.isEmbedding.injective (Φ.injective he))
    rcases hk with rfl | rfl
    · exact ⟨-m, mul_left_cancel₀ hk0 (by push_cast; linarith)⟩
    · exact ⟨m, mul_left_cancel₀ hk0 (by linarith)⟩

/-- A circle that does not separate the surface is not null-homotopic in an open set of it that
leaves out a point. -/
theorem not_loopHomotopic_const {U : Opens S} (hne : (U : Set S)ᶜ.Nonempty)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] (o : Manifold.Orientation (𝓡∂ 2) M)
    (Φ : U ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡∂ 2⟯ M) {c : Circle → U}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hsep : IsPreconnected (range fun u => (c u : S))ᶜ) (x : M) :
    ¬ Surface.LoopHomotopic (fun s => Φ (c (Circle.exp (2 * Real.pi * s)))) fun _ => x :=
  fun h => by
  set γ : Fin 1 → ℝ → M := fun _ s => Φ (c (Circle.exp (2 * Real.pi * s)))
  have hγ : Surface.IsCurveSystem γ := isCurveSystem_speed Φ hc (.inl rfl)
  by_cases hb : Surface.BoundsSmoothDisk (range (γ 0))
  · obtain ⟨e, -, -, hball, hC⟩ := hb
    set f : EuclideanSpace ℝ (Fin 2) → S := fun y => (Φ.symm (e.symm y) : S)
    have hf : ContinuousOn f e.target :=
      (continuous_subtype_val.comp Φ.symm.continuous).comp_continuousOn e.symm.continuousOn
    have hfi : InjOn f e.target := fun a ha b hb' hab =>
      e.symm.injOn ha hb' (Φ.symm.injective (Subtype.ext hab))
    have hr : (range fun u => (c u : S)) = f '' Metric.sphere 0 1 := by
      rw [show f = (fun y => (Φ.symm y : S)) ∘ e.symm from rfl, image_comp, ← hC, ← range_comp]
      refine ((Circle.exp_surjective.comp
        (mul_left_surjective₀ Real.two_pi_pos.ne')).range_comp _).symm.trans
          (congrArg range (funext fun s => ?_))
      simp [γ]
    obtain ⟨w, hw⟩ := hne
    have hK : IsClosed (f '' Metric.closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (hf.mono hball)).isClosed
    have hD : IsOpen (f '' Metric.ball 0 1) := by
      rw [show f = (Subtype.val ∘ ⇑Φ.symm.toHomeomorph) ∘ e.symm from rfl, image_comp]
      exact (U.isOpen.isOpenMap_subtype_val.comp Φ.symm.toHomeomorph.isOpenMap) _
        (e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
          (Metric.ball_subset_closedBall.trans hball))
    have hw' : w ∉ f '' Metric.closedBall 0 1 := fun ⟨y, _, hy⟩ =>
      hw (hy ▸ (Φ.symm (e.symm y)).2)
    have h0 : f 0 ∉ range fun u => (c u : S) := fun h0 => by
      rw [hr] at h0
      obtain ⟨a, ha, ha0⟩ := h0
      have := hfi (hball (Metric.sphere_subset_closedBall ha))
        (hball (Metric.mem_closedBall_self zero_le_one)) ha0
      simp [this] at ha
    have hcov : (range fun u => (c u : S))ᶜ ⊆
        f '' Metric.ball 0 1 ∪ (f '' Metric.closedBall 0 1)ᶜ := fun y hy => by
      by_cases hyK : y ∈ f '' Metric.closedBall 0 1
      · rw [← Metric.ball_union_sphere, image_union] at hyK
        exact Or.inl (hyK.resolve_right fun h => hy (hr.symm ▸ h))
      · exact Or.inr hyK
    obtain ⟨y, -, hyD, hyK⟩ := hsep _ _ hD hK.isOpen_compl hcov
      ⟨f 0, h0, mem_image_of_mem f (Metric.mem_ball_self one_pos)⟩
      ⟨w, fun hwc => hw' (image_mono Metric.sphere_subset_closedBall (hr ▸ hwc)), hw'⟩
    exact hyK (image_mono Metric.ball_subset_closedBall hyD)
  · exact CurveIsotopy.not_nullHomotopic o hγ ⟨1, fun i => range (γ i),
      fun i => ⟨hγ.isSmoothSimpleClosedCurve i, Subsingleton.elim i 0 ▸ hb⟩,
      hγ.pairwise_disjoint_range, rfl⟩ 0 x h

/-- **Homotopic circles differ by an isotopy of the surface.**  Let the circle `c` not separate a
closed surface and be joined to the circle `c'`, in the complement of the closed set `W`, by a
family of closed curves which starts and ends as injective parametrisations of them.  Then an
isotopy of the surface of compact support off `W` carries `c` onto `c'`. -/
theorem exists_ambientIsotopy_of_homotopic [CompactSpace S] {W : Set S} (hW : IsClosed W)
    (hWne : W.Nonempty) {c c' : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hc' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c') (hsep : IsPreconnected (range c)ᶜ)
    {F : I × Circle → S} (hF : Continuous F) (hi0 : Injective fun u => F (0, u))
    (hi1 : Injective fun u => F (1, u)) (hr0 : (range fun u => F (0, u)) = range c)
    (hr1 : (range fun u => F (1, u)) = range c') (hFW : ∀ p, F p ∉ W) :
    ∃ L : Set S, IsCompact L ∧ Disjoint L W ∧ ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      A.map 1 '' range c = range c' := by
  set U : Opens S := ⟨Wᶜ, hW.isOpen_compl⟩
  have hcU : ∀ u, c u ∈ U := fun u => by
    obtain ⟨v, hv⟩ := hr0.symm.subset (mem_range_self u)
    exact hv ▸ hFW (0, v)
  have hcU' : ∀ u, c' u ∈ U := fun u => by
    obtain ⟨v, hv⟩ := hr1.symm.subset (mem_range_self u)
    exact hv ▸ hFW (1, v)
  set d : Circle → U := fun u => ⟨c u, hcU u⟩
  set d' : Circle → U := fun u => ⟨c' u, hcU' u⟩
  have hd := isSmoothEmbedding_codRestrict hc hcU
  have hd' := isSmoothEmbedding_codRestrict hc' hcU'
  obtain ⟨oU, -⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation U
  obtain ⟨M, _, _, _, o, Φ, -⟩ :=
    Manifold.exists_overHalfSpace (m := 2) Complex.finrank_real_complex oU
  have : T2Space M := Φ.toHomeomorph.t2Space
  -- the ends of the family are the two circles, run in some direction
  set G : I → ℝ → M := fun r s => Φ ⟨F (r, Circle.exp (2 * Real.pi * s)), hFW _⟩
  have hGp : ∀ r, Periodic (G r) 1 := fun r s => by
    simp [G, mul_add, Circle.exp_add, Circle.exp_two_pi]
  have hGc : ∀ r, Continuous (G r) := fun r =>
    Φ.continuous.comp ((hF.comp (by fun_prop)).subtype_mk _)
  have hend : ∀ (r : I) (e : Circle → U), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e →
      Injective (fun u => F (r, u)) → (range fun u => F (r, u)) = range (fun u => (e u : S)) →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Surface.LoopHomotopic (G r)
        fun s => Φ (e (Circle.exp (2 * Real.pi * (ε * s)))) := by
    intro r e he hi hre
    have hC := isCurveSystem_speed Φ he (.inl rfl)
    refine Surface.LoopHomotopic.of_range_subset_range (hGc r) (hGp r) (fun s s' hss => ?_)
      (hC.contMDiff 0).continuous (hC.periodic 0) (fun s s' h => (hC.eq_imp 0 0 s s' h).2) ?_
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi (congrArg Subtype.val (Φ.injective hss)))
      exact ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linarith)⟩
    · rintro _ ⟨s, rfl⟩
      obtain ⟨u, hu⟩ := hre.subset (mem_range_self (Circle.exp (2 * Real.pi * s)))
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      refine ⟨θ / (2 * Real.pi), congrArg Φ (Subtype.ext ?_)⟩
      rw [mul_div_cancel₀ θ Real.two_pi_pos.ne']
      exact hu
  obtain ⟨ε₀, hε₀, h0⟩ := hend 0 d hd hi0 hr0
  obtain ⟨ε₁, hε₁, h1⟩ := hend 1 d' hd' hi1 hr1
  have h01 : Surface.LoopHomotopic (G 0) (G 1) :=
    ⟨fun p => G (projIcc 0 1 zero_le_one p.1) p.2, Φ.continuous.comp ((hF.comp
      ((continuous_projIcc.comp continuous_fst).prodMk (by fun_prop))).subtype_mk _),
      fun s => by simp, fun s => by simp, fun r => hGp (projIcc 0 1 zero_le_one r)⟩
  set k : ℝ := 2 * Real.pi * (ε₁ * ε₀)
  have hk : k = 2 * Real.pi ∨ k = -(2 * Real.pi) := by
    rcases hε₀ with rfl | rfl <;> rcases hε₁ with rfl | rfl <;> simp [k]
  have hh : Surface.LoopHomotopic (fun s => Φ (d (Circle.exp (2 * Real.pi * s))))
      fun s => Φ (d' (Circle.exp (k * s))) := by
    have h := ((h0.symm.trans h01).trans h1).comp_mul hε₀
    have hsq : ∀ s, ε₀ * (ε₀ * s) = s := fun s => by rcases hε₀ with rfl | rfl <;> ring
    simpa only [hsq, k, mul_assoc] using h
  -- a homotopy of essential circles of the open set gives an isotopy
  obtain ⟨-, Ψ, hΨ1, hΨ0, hΨ⟩ := CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic o
      (isCurveSystem_speed Φ hd (.inl rfl)) (isCurveSystem_speed Φ hd' hk)
      (fun _ x => not_loopHomotopic_const (hWne.mono (by simp [U])) o Φ hd hsep x) fun _ => hh
  let ψ : ℝ → M ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ M := fun t =>
    { toFun := fun x => (Ψ (t, x)).2
      invFun := fun x => (Ψ.symm (t, x)).2
      left_inv := fun x => by
        dsimp only
        rw [show (t, (Ψ (t, x)).2) = Ψ (t, x) from Prod.ext (hΨ1 (t, x)).symm rfl]
        simp
      right_inv := fun x => by
        have ht : (Ψ.symm (t, x)).1 = t := by simpa using (hΨ1 (Ψ.symm (t, x))).symm
        dsimp only
        rw [show (t, (Ψ.symm (t, x)).2) = Ψ.symm (t, x) from Prod.ext ht.symm rfl]
        simp
      contMDiff_toFun := contMDiff_snd.comp (Ψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      contMDiff_invFun :=
        contMDiff_snd.comp (Ψ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) }
  set g : ℝ × Circle → U := fun p => Φ.symm (ψ p.1 (Φ (d p.2)))
  have hS : IsSmoothCircleIsotopy W (fun _ : Fin 1 => c) fun _ : Fin 1 => c' := by
    refine ⟨fun _ p => (g p : S), fun _ => contMDiff_subtype_val.comp (Φ.symm.contMDiff.comp
      (contMDiff_snd.comp (Ψ.contMDiff.comp (contMDiff_fst.prodMk
        (Φ.contMDiff.comp (hd.contMDiff.comp contMDiff_snd)))))), ?_, ?_,
      fun t _ => ⟨fun _ => ⟨isSmoothEmbedding_coe_comp
        (hd.diffeomorph_comp ((Φ.trans (ψ t)).trans Φ.symm)), disjoint_left.2 ?_⟩,
        fun i j hij => absurd (Subsingleton.elim i j) hij⟩⟩
    · refine congrArg range (funext fun _ => congrArg range (funext fun u => ?_))
      show (Φ.symm (Ψ (0, Φ (d u))).2 : S) = _
      simp [hΨ0, d]
    · refine congrArg range (funext fun _ => ?_)
      have hsur : ∀ l : ℝ, l ≠ 0 → ∀ e : Circle → S,
          (range fun s => e (Circle.exp (l * s))) = range e := fun l hl e =>
        (Circle.exp_surjective.comp (mul_left_surjective₀ hl)).range_comp e
      simp only [iUnion_const] at hΨ
      have hΨ' := congrArg (image fun y => (Φ.symm y : S)) hΨ
      simp only [← range_comp, comp_def, Φ.symm_apply_apply] at hΨ'
      exact (hsur _ Real.two_pi_pos.ne' fun u => (g (1, u) : S)).symm.trans (hΨ'.trans
        (hsur k (by rcases hk with h | h <;> simp [h, Real.pi_ne_zero]) c'))
    · rintro _ ⟨u, rfl⟩
      exact (g (t, u)).2
  obtain ⟨D, hD, hD', hD0, hfix, hcarry⟩ :=
    BP.exists_diffeotopy_of_isSmoothCircleIsotopy hW isCompact_univ (subset_univ _) hS
  let A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) W := ⟨D, hD, hD', hD0, hfix⟩
  obtain ⟨L, hL, hLW, B, hB⟩ := A.exists_clear hW (n := 1) (c := fun _ => c) (fun _ => hc)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => disjoint_left.2 fun _ ⟨u, hu⟩ h => hcU u (hu ▸ h))
  refine ⟨L, hL, hLW, B, ?_⟩
  simp only [comp_def, range_unique, singleton_eq_singleton_iff] at hcarry
  rw [← hcarry, ← range_comp, ← range_comp]
  exact congrArg range (funext fun u => hB 0 u)

/-- One circle of a system of attaching circles does not separate. -/
theorem isPreconnected_compl_range {d : ℕ} {g : Fin d → Circle → S} {z : S}
    (hg : IsAttachingFamily g z) (i : Fin d) : IsPreconnected (range (g i))ᶜ := by
  obtain ⟨hs, hd, hconn, -⟩ := hg
  refine hconn.subset_closure (compl_subset_compl.2 (subset_iUnion_of_subset i subset_rfl)) ?_
  rw [Manifold3.circleSet, (FloerAnalysis.dense_compl_iUnion_range (Diag.isCurveFamily_of_isSmoothEmbedding hs
    hd)).closure_eq]
  exact subset_univ _

/-- **Small translates.**  In subordinate position each circle of the second family is, after the
renumbering, a meridian, meeting its partner once, or is carried onto its partner by an isotopy of
the surface whose support is compact and misses the basepoint and all other circles of the two
families. -/
theorem exists_ambientIsotopy_translate [CompactSpace S] {d n : ℕ} {b c : Fin d → Circle → S}
    {z : S} (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z)
    (h : HasSubordinatePosition b c z n) :
    ∃ (τ : Equiv.Perm (Fin d)) (M : Finset (Fin d)), M.card = n ∧
      (∀ i j, j ≠ τ i → Disjoint (range (b i)) (range (c j))) ∧
      (∀ i ∈ M, (range (b i) ∩ range (c (τ i))).ncard = 1) ∧
      ∀ i ∉ M, (range (b i) ∩ range (c (τ i))).ncard = 2 ∧
        ∃ L : Set S, IsCompact L ∧ z ∉ L ∧ (∀ j ≠ i, Disjoint L (range (b j))) ∧
          (∀ j ≠ τ i, Disjoint L (range (c j))) ∧
          ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
            A.map 1 '' range (b i) = range (c (τ i)) := by
  obtain ⟨τ, M, hM, hdis, hone, htwo⟩ := h
  refine ⟨τ, M, hM, hdis, hone, fun i hi => ?_⟩
  obtain ⟨hcard, F, hF, hF0, hF1, hr1, hFW⟩ := htwo i hi
  have hclosed : ∀ {g : Fin d → Circle → S}, IsAttachingFamily g z → ∀ k,
      IsClosed (otherCircles g ∅ k) := fun hg k =>
    isClosed_empty.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_range (hg.1 j).isEmbedding.continuous).isClosed)
  have hW : IsClosed (insert z (otherCircles b ∅ i ∪ otherCircles c ∅ (τ i))) :=
    isClosed_singleton.union ((hclosed hb i).union (hclosed hc (τ i)))
  obtain ⟨L, hL, hLW, A, hA⟩ := exists_ambientIsotopy_of_homotopic hW
    ⟨z, mem_insert z _⟩ (hb.1 i) (hc.1 (τ i)) (isPreconnected_compl_range hb i) hF
    (by simpa only [hF0] using (hb.1 i).isEmbedding.injective) hF1 (by simp only [hF0]) hr1 hFW
  refine ⟨hcard, L, hL, fun h => disjoint_left.1 hLW h (mem_insert z _),
    fun j hj => hLW.mono_right fun x hx => ?_, fun j hj => hLW.mono_right fun x hx => ?_, A, hA⟩
  · exact mem_insert_of_mem _ (Or.inl (Or.inr (mem_biUnion (x := j) hj hx)))
  · exact mem_insert_of_mem _ (Or.inr (Or.inr (mem_biUnion (x := j) hj hx)))

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
