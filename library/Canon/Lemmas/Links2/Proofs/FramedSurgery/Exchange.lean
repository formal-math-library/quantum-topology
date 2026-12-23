/-
Surgery along tubes in a 3-manifold: the exchanges of the proofs and the official relation.
-/
import Canon.Lemmas.Links2.Proofs.FramedSurgery.Equivalence
import Canon.Lemmas.Links2.Proofs.FramedSurgery.SphereLink

/-!
# Surgery along tubes in a 3-manifold in the two forms

The proofs describe surgery on an oriented 3-manifold by `Canon.IsSurgeryExchange`: disjoint open
tubes `τ i : ℝ × ℂ → M` of period `1` are exchanged for tubes `σ i : ℝ × ℂ → N`, and `ψ` identifies
the complements of their cores.  It is compared with the official relation `Clasper.IsFramedSurgery`
for all data, as in the case of a link of the 3-sphere.

## Main result

* `Published2.Links.FramedSurgery.isSurgeryExchange_iff`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff Real
open Canon.Link (discFlip angleFlip onSolidTorus tubeCover)

namespace Published2.Links.FramedSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  {τ : Fin n → ℝ × ℂ → M} {σ : Fin n → ℝ × ℂ → N} {ψ : M → N}

/-- Open tubes remain open tubes when some of them are turned over. -/
theorem isTubeSystem_discFlip (h : Canon.IsTubeSystem τ) (b : Fin n → Bool) :
    Canon.IsTubeSystem fun i p => τ i (p.1, discFlip (b i) p.2) where
  isLocalDiffeomorph i p := (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (discFlip (b i))).toDiffeomorph.isLocalDiffeomorph p).comp _ _ (h.isLocalDiffeomorph i _)
  periodic i t _ := h.periodic i t _
  eq_imp i j p q e := by
    obtain ⟨rfl, hz, hk⟩ := h.eq_imp i j _ _ e
    exact ⟨rfl, (discFlip (b i)).injective hz, hk⟩

/-- Open tubes remain open tubes when some of them are run backwards. -/
theorem isTubeSystem_angleFlip (h : Canon.IsTubeSystem τ) (b : Fin n → Bool) :
    Canon.IsTubeSystem fun i p => τ i (angleFlip (b i) p.1, p.2) where
  isLocalDiffeomorph i p := (((angleFlip (b i)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorph.isLocalDiffeomorph p).comp _ _
      (h.isLocalDiffeomorph i _)
  periodic i t z := Canon.Link.periodic_angleFlip (f := fun t => τ i (t, z))
    (fun t => h.periodic i t z) (b i) t
  eq_imp i j p q e := by
    obtain ⟨rfl, hz, k, hk⟩ := h.eq_imp i j _ _ e
    refine ⟨rfl, hz, ?_⟩
    simp only [Canon.Link.angleFlip_apply] at hk
    split_ifs at hk
    · exact ⟨-k, by push_cast; linarith⟩
    · exact ⟨k, hk⟩

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N]

/-- The old tubes of an exchange may be turned over, if the new ones are run backwards. -/
theorem isSurgeryExchange_flip {o : Canon.ManifoldOrientation (𝓡 3) M}
    {o' : Canon.ManifoldOrientation (𝓡 3) N} (h : Canon.IsSurgeryExchange o o' τ σ ψ)
    (b : Fin n → Bool) :
    Canon.IsSurgeryExchange o o' (fun i p => τ i (p.1, discFlip (b i) p.2))
      (fun i p => σ i (angleFlip (b i) p.1, p.2)) ψ := by
  have h1 : Canon.tubeCores (fun i p => τ i (p.1, discFlip (b i) p.2)) = Canon.tubeCores τ :=
    iUnion_congr fun i => by simp only [map_zero]
  have h2 : Canon.tubeCores (fun i p => σ i (angleFlip (b i) p.1, p.2)) = Canon.tubeCores σ :=
    iUnion_congr fun i => (angleFlip (b i)).surjective.range_comp fun t => σ i (t, 0)
  exact
    { source_tubes := isTubeSystem_discFlip h.source_tubes b
      target_tubes := isTubeSystem_angleFlip h.target_tubes b
      isLocalDiffeomorphAt := h1 ▸ h.isLocalDiffeomorphAt
      injOn := h1 ▸ h.injOn
      image_compl := h1 ▸ h2 ▸ h.image_compl
      preservesOrientation := h1 ▸ h.preservesOrientation
      exchange := fun i t u r hr => by rw [h.exchange i _ u r hr, Canon.Link.discFlip_polar] }

/-- Turning over some of them makes open tubes preserve orientation. -/
theorem exists_preservesOrientationAt_discFlip (h : Canon.IsTubeSystem τ)
    (o : Canon.ManifoldOrientation (𝓡 3) M) :
    ∃ b : Fin n → Bool, ∀ i p, Canon.PreservesOrientationAt
      Canon.SolidTorus.coverManifoldOrientation o (fun p => τ i (p.1, discFlip (b i) p.2)) p := by
  have h1 : ∀ i, ∃ b, ∀ p, Canon.PreservesOrientationAt Canon.SolidTorus.coverManifoldOrientation o
      (fun p => τ i (p.1, discFlip b p.2)) p := fun i => by
    rcases h.positive_or_negative o i with hi | hi
    · exact ⟨false, hi⟩
    · refine ⟨true, fun p => ?_⟩
      have h2 := Canon.preservesOrientationAt_neg_neg_iff.2 (hi (Canon.discReflection p))
      rw [neg_neg] at h2
      exact h2.comp (Canon.preservesOrientationAt_neg_cover Canon.det_discReflection_neg p)
        ((h.isLocalDiffeomorph i _).mdifferentiableAt (by simp))
        (Canon.discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  choose b hb using h1
  exact ⟨b, hb⟩

/-- Open tubes form a framed link as soon as the official condition on their orientation holds on
the open unit tubes. -/
theorem isFramedLinkTubes_onSolidTorus {o : Manifold.Orientation (𝓡 3) M}
    (hτ : Canon.IsTubeSystem τ) (h : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt o
        (Canon.solidTorusCover (onSolidTorus (τ i))) q) :
    Canon.IsFramedLinkTubes o.toOther fun i => onSolidTorus (τ i) := by
  have hl := hτ.isLocalDiffeomorph_onSolidTorus
  refine ⟨fun i => ⟨.of_continuous_injective_isOpenMap (hl i).contMDiff.continuous
    (hτ.injective_onSolidTorus i) (hl i).isOpenMap, hl i, rfl,
    fun v => (exists_isPositiveFrame_iff (hl i) v).2 ?_⟩,
    fun i j hij => disjoint_left.2 ?_, inferInstance⟩
  · exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_univ
      (fun x _ => isLocalDiffeomorphAt_solidTorusCover_iff.2 (hl i _))
      (mem_univ ((0 : ℝ), (0 : ℂ))) (h i _ ⟨mem_univ _, mem_ball_self one_pos⟩) (mem_univ _)
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (hτ.eq_imp _ _ _ _ hq).1.symm

/-- **Surgery along tubes in a 3-manifold: the two relations agree.**  The exchanges
`Canon.IsSurgeryExchange` of the proofs and the official `Clasper.IsFramedSurgery` are compared for
all maps `τ`, `ψ`, `σ`.  The maps are an exchange exactly when

* the `τ i` are disjoint open tubes, and the `σ i` have period `1`;
* the gluing formula, which the official relation states for radii `0 < r < 1`, holds for `1 ≤ r`
  too;
* when the tubes that reverse orientation are turned over, `ψ` and the `σ i`, run backwards, present
  `N` as the result of the official surgery on `M` along the `τ i`, both with an angle as first
  coordinate. -/
theorem isSurgeryExchange_iff [T2Space M] (o : Manifold.Orientation (𝓡 3) M)
    (o' : Manifold.Orientation (𝓡 3) N) :
    Canon.IsSurgeryExchange o.toOther o'.toOther τ σ ψ ↔
      Canon.IsTubeSystem τ ∧ (∀ i t z, σ i (t + 1, z) = σ i (t, z)) ∧
      (∀ i t u, ∀ r : ℝ, 1 ≤ r → σ i (t, r * Canon.unitPoint u) =
        ψ (τ i (u, r * Canon.unitPoint t))) ∧
      ∃ b : Fin n → Bool, Clasper.IsFramedSurgery o
        (fun i q => τ i (q.1 / (2 * π), discFlip (b i) q.2)) o' ψ
        fun i q => σ i (angleFlip (b i) (-q.1 / (2 * π)), q.2) := by
  have hτσ : ∀ b : Fin n → Bool, Canon.IsTubeSystem τ → (∀ i t z, σ i (t + 1, z) = σ i (t, z)) →
      ((fun i => Canon.solidTorusCover (onSolidTorus fun p => τ i (p.1, discFlip (b i) p.2))) =
        fun i q => τ i (q.1 / (2 * π), discFlip (b i) q.2)) ∧
      (fun i => Manifold3.reversedCover (onSolidTorus fun p => σ i (angleFlip (b i) p.1, p.2))) =
        fun i q => σ i (angleFlip (b i) (-q.1 / (2 * π)), q.2) := fun b hτ hσ =>
    ⟨funext fun i => funext fun q => onSolidTorus_exp (f := fun p => τ i (p.1, discFlip (b i) p.2))
      (fun t _ => hτ.periodic i t _) q.1 q.2, funext fun i => funext fun q =>
        onSolidTorus_exp (f := fun p => σ i (angleFlip (b i) p.1, p.2))
          (fun t z => Canon.Link.periodic_angleFlip (f := fun t => σ i (t, z))
            (fun t => hσ i t z) (b i) t) (-q.1) q.2⟩
  constructor
  · intro g
    obtain ⟨b, hb⟩ := exists_preservesOrientationAt_discFlip g.source_tubes o.toOther
    obtain ⟨h1, h2⟩ := hτσ b g.source_tubes g.target_tubes.periodic
    refine ⟨g.source_tubes, g.target_tubes.periodic, fun i t u r hr => g.exchange i t u r
      (by linarith), b, ?_⟩
    rw [← h1, ← h2]
    exact isFramedSurgery (isFramedSurgeryGluing_onSolidTorus (isSurgeryExchange_flip g b) hb)
  · rintro ⟨hτ, hσ, hout, b, h⟩
    obtain ⟨h1, h2⟩ := hτσ b hτ hσ
    rw [← h1, ← h2] at h
    have hτ' := isTubeSystem_discFlip hτ b
    have g := (isFramedSurgeryGluing (isFramedLinkTubes_onSolidTorus hτ' h.1.2.2.1) h ?_
      fun p _ hp => absurd hp (Canon.not_isBoundaryPoint _)).isSurgeryExchange
    · have h3 : ∀ b t, angleFlip b (angleFlip b t) = t := fun b t => by
        cases b <;> simp [Canon.Link.angleFlip_apply]
      have h4 : ∀ i p, onSolidTorus (fun p => τ i (p.1, discFlip (b i) p.2)) (tubeCover p) =
          τ i (p.1, discFlip (b i) p.2) := fun i => Canon.Link.onSolidTorus_tubeCover
        (f := fun p => τ i (p.1, discFlip (b i) p.2)) (hτ'.periodic i)
      have h5 : ∀ i p, onSolidTorus (fun p => σ i (angleFlip (b i) p.1, p.2)) (tubeCover p) =
          σ i (angleFlip (b i) p.1, p.2) := fun i => Canon.Link.onSolidTorus_tubeCover
        (f := fun p => σ i (angleFlip (b i) p.1, p.2)) fun t z =>
          Canon.Link.periodic_angleFlip (f := fun t => σ i (t, z)) (fun t => hσ i t z) _ t
      simpa only [comp_def, h3, h4, h5, Canon.Link.discFlip_discFlip, Prod.mk.eta] using
        isSurgeryExchange_flip g b
    · rintro i ⟨z, x⟩ (hx : 1 ≤ ‖x‖)
      have h1 := hout i (angleFlip (b i) (Complex.arg (Circle.exp x.arg) / (2 * π)))
        (Complex.arg z / (2 * π)) ‖x‖ hx
      rw [← Canon.Link.discFlip_polar, Canon.Link.unitPoint_arg, Canon.Link.unitPoint_arg,
        Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] at h1
      exact h1.symm

end Published2.Links.FramedSurgery
