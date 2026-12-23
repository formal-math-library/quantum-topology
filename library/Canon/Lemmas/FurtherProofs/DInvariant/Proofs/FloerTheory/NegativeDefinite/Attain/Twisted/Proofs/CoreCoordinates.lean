import Canon.Bridge.Proofs.Heegaard.CappedPants
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Twisted.Proofs.CoreTunnels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Twisted.TubeRotation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleCoordinates

/-!
# Coordinates round the new core

Let `g (u + 1) = g u + N`.  In the surgery with coefficient `N` along a tube, the tube round the
new core, rooted by the rotation through `2 π g`, has on the same surface the coordinates
`x ↦ A (x.2 + g x.1, -x.1)`, where `A` are those of the old tube.  Its surgery with coefficient
`0` is the old manifold, that with coefficient `1` the old surgery with coefficient `N - 1`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_coreCoordinates`: the tube, the
  tunnels and the coordinates. -/

open scoped Manifold ContDiff Topology Real

open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Diag FloerAnalysis.Surgery
  FurtherProofs.DInvariant.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- The derivative of the shear `x ↦ (x.2 + g x.1, -x.1)`. -/
theorem hasFDerivAt_shear {g : ℝ → ℝ} {x : ℝ × ℝ} {d : ℝ} (hd : HasDerivAt g d x.1) :
    HasFDerivAt (fun y : ℝ × ℝ => (y.2 + g y.1, -y.1))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ + d • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (-ContinuousLinearMap.fst ℝ ℝ ℝ)) x :=
  (hasFDerivAt_snd.add (hd.comp_hasFDerivAt x hasFDerivAt_fst)).prodMk hasFDerivAt_fst.neg

/-- The shear is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_shear {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y => (y.2 + g y.1, -y.1)) x :=
  isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun _ =>
      ((contDiff_snd.add (hg.comp contDiff_fst)).prodMk contDiff_fst.neg).contDiffAt)
    (hasFDerivAt_shear ((hg.differentiable (by simp)) x.1).hasDerivAt)
    ⟨fun u v e => by
      simp at e
      exact Prod.ext e.2 (by rw [e.2] at e; linarith [e.1]),
    fun v => ⟨(-v.2, v.1 + deriv g x.1 * v.2), by simp⟩⟩

/-- A shear keeps positive coordinates positive. -/
theorem signedArea_shear_pos {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {A : ℝ × ℝ → S}
    {g : ℝ → ℝ} {x : ℝ × ℝ} {d : ℝ} (hd : HasDerivAt g d x.1)
    (hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) A (x.2 + g x.1, -x.1))
    (hpos : 0 < signedArea
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) A (x.2 + g x.1, -x.1) ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) A (x.2 + g x.1, -x.1) ((0 : ℝ), (1 : ℝ)))) :
    0 < signedArea
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y => A (y.2 + g y.1, -y.1)) x ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y => A (y.2 + g y.1, -y.1)) x ((0 : ℝ), (1 : ℝ))) := by
  have hd' := hasFDerivAt_shear hd
  rw [show (fun y : ℝ × ℝ => A (y.2 + g y.1, -y.1)) = A ∘ fun y => (y.2 + g y.1, -y.1) from rfl,
    mfderiv_comp x hA hd'.hasMFDerivAt.mdifferentiableAt, hd'.hasMFDerivAt.mfderiv]
  refine (?_ : (0 : ℝ) < _).trans_eq (Isotopy.signedArea_map
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) A (x.2 + g x.1, -x.1)) _ _).symm
  refine mul_pos ?_ hpos
  show (0 : ℝ) < (0 + d * 1) * -0 - -1 * (1 + d * 0)
  norm_num

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {t : ℕ}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {a₀ θ₀ R : ℝ}
  {G : Fin t → ℝ × ℝ → S} {A : ℝ × ℝ → S}

omit [RiemannSurface S] in
/-- **The coordinates round the new core.** -/
theorem exists_coreCoordinates (hT : T.PreservesOrientation oY)
    (hφ : IsTunnelCharts T.closedTube φ) (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hC : SurfaceCollar oY T φ oX C)
    (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {N : ℤ} (hper : ∀ u, g (u + 1) = g u + N)
    {R' : ℝ} (hR' : 0 < R') (hR2 : R' < 1 / 2)
    (hcross : ∀ x ∈ cross R', (x.2 + g x.1, -x.1) ∈ cross R)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery oY T (fun _ => N) (fun _ => 1) oM) :
    ∃ (K' : Knot.Link (𝓡 3) M 1) (T' : Knot.Tube K') (ψ : Fin t → E3 → M) (C' : X × ℝ → M),
      T'.PreservesOrientation oM ∧
      (∃ (E : Filling oM T' 0 1 (-1) 0 Y oY) (γ : ℝ → ℝ), range E.e = (K.complement : Set Y) ∧
        ContDiff ℝ ∞ γ ∧ (∀ a, γ (a + 2 * π) = γ a + N * (2 * π)) ∧
        ∀ a w, E.h (a, w) =
          T 0 (-a, Complex.exp ((γ (-a) : ℂ) * Complex.I) * (starRingEnd ℂ) w)) ∧
      (∀ {M₁ : Type} [TopologicalSpace M₁] [ChartedSpace E3 M₁] [IsManifold (𝓡 3) ∞ M₁]
        (o₁ : Manifold.Orientation (𝓡 3) M₁),
        IsOrientedDehnSurgery oY T (fun _ => N - 1) (fun _ => 1) o₁ →
          IsOrientedDehnSurgery oM T' (fun _ => 1) (fun _ => 1) o₁) ∧
      IsTunnelCharts T'.closedTube ψ ∧ IsSmoothHandlebody (t + 1) (tunnelExterior T' ψ) ∧
      SurfaceCollar oM T' ψ oX C' ∧
      IsTriangleCoordinates T' ψ (level C' ∘ Φ) (-θ₀) a₀ R' G
        (fun x => A (x.2 + g x.1, -x.1)) ∧
      ∀ s : Set S, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' s) →
        Bridge.BoundsSingularDisc (tunnelExterior T' ψ) ((level C' ∘ Φ) '' s) := by
  -- the rotated tube
  have h2π : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
  set γ : ℝ → ℝ := fun a => 2 * π * g ((a - a₀) / (2 * π)) with hγ
  have hγc : ContDiff ℝ ∞ γ :=
    contDiff_const.mul (hg.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hγp : ∀ a, γ (a + 2 * π) = γ a + N * (2 * π) := fun a => by
    simp only [hγ]
    rw [show (a + 2 * π - a₀) / (2 * π) = (a - a₀) / (2 * π) + 1 by field_simp; ring, hper]
    ring
  obtain ⟨T₁, hT₁, hT₁v, hT₁c, hT₁b, hT₁s⟩ := exists_rotatedTube T hT hγc (c := N) hγp
  have hφ₁ : IsTunnelCharts T₁.closedTube φ := hT₁c.symm ▸ hφ
  have hext : tunnelExterior T₁ φ = tunnelExterior T φ := by
    simp only [tunnelExterior, tunnelBody_eq hφ₁, tunnelBody_eq hφ, hT₁c]
  have hC₁ : SurfaceCollar oY T₁ φ oX C := by
    refine ⟨hC.isLocalDiffeomorph, hC.injective, hC.preserves, hC.mem_complement, ?_, ?_, ?_⟩
    · intro x u
      rw [hext]
      exact hC.mem_exterior_iff x u
    · intro x u
      rw [tunnelBody_eq hφ₁, hT₁c, ← tunnelBody_eq hφ]
      exact hC.mem_body_iff x u
    · rw [tunnelBody_eq hφ₁, hT₁c, ← tunnelBody_eq hφ]
      exact hC.range_level
  obtain ⟨F₀⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := -1) (s := 0)
    ((hT₁s oM 0).2 (by simpa using hM)) (by norm_num)
  obtain ⟨K', T', ψ, hT'o, hT', hbd, hψ, hψeq, hψext, hψH, hC', hY, hsurg⟩ :=
    exists_coreTunnels F₀ hT₁ hφ₁ (hext.symm ▸ hH) hC₁
  obtain ⟨E, hEr, hEh⟩ := hY
  -- the filling back, its solid torus turned half round
  let E' : Filling oM T' 0 1 (-1) 0 Y oY :=
    ⟨E.e, T₁.rev 0, E.isOpenEmbedding, E.contMDiff_e, E.orientation, T₁.rev.contMDiff_self 0,
      Knot.Tube.rev_preserves (hT₁ 0), eq_univ_of_forall fun y => by
        rcases (E.cover.symm ▸ mem_univ y : y ∈ range E.e ∪ range E.h) with hy | ⟨⟨a, w⟩, hy⟩
        · exact Or.inl hy
        · refine Or.inr ⟨(-a, (starRingEnd ℂ) w), ?_⟩
          rw [Knot.Tube.rev_apply, neg_neg, Complex.conj_conj, ← hEh, hy],
      by norm_num, fun y a u θ hy => by
        rw [E.glue y (-a) u (-θ) (by rw [hy]; norm_num), hEh, Knot.Tube.rev_apply,
          ← Complex.exp_conj]
        simp⟩
  refine ⟨K', T', ψ, F₀.extend ∘ C, hT'o, ⟨E', γ, hEr, hγc, hγp, fun a w => hT₁v _ _⟩,
    fun {M₁} _ _ _ o₁ h₁ => hsurg 1 1 o₁ ?_, hψ, hψH, hC', ?_, fun s hs e he hre => ?_⟩
  · have h := (hT₁s o₁ (-1)).2 (by
      simpa [show (-1 : ℤ) + N = N - 1 by ring] using h₁)
    simpa using h
  -- the coordinates
  · have hι : ∀ z, (level (F₀.extend ∘ C) ∘ Φ) z = F₀.extend ((level C ∘ Φ) z) := fun _ => rfl
    have hmem : ∀ z, (level C ∘ Φ) z ∈ K.complement := fun z => hC.mem_complement _
    have hplane : ∀ x : ℝ × ℝ, torusPlane T' (-θ₀) a₀ x =
        F₀.extend (torusPlane T a₀ θ₀ (x.2 + g x.1, -x.1)) := fun x => by
      have hm : torusPlane T a₀ θ₀ (x.2 + g x.1, -x.1) ∈ K.complement :=
        apply_mem_complement T (Circle.coe_ne_zero _)
      rw [F₀.extend_apply ⟨_, hm⟩, F₀.glue ⟨_, hm⟩ (-θ₀ - 2 * π * x.2) 0 (a₀ + 2 * π * x.1)]
      · simp only [torusPlane, Surgery.torusCoord, hT', Complex.ofReal_zero, zero_add,
          ← Circle.coe_exp]
      · simp only [torusPlane, Surgery.torusCoord, Int.cast_zero, Int.cast_one, Int.cast_neg,
          zero_mul, one_mul, zero_add, add_zero, Complex.ofReal_zero, hT₁v, ← Circle.coe_exp]
        refine congrArg (T 0) (Prod.ext (by ring) ?_)
        dsimp only
        rw [← Circle.coe_mul, ← Circle.exp_add]
        congr 2
        simp only [hγ]
        rw [show (a₀ + 2 * π * x.1 - a₀) / (2 * π) = x.1 by field_simp; ring]
        ring
    have hcyl : ∀ i z, z ∈ closedFeet → ψ i z = F₀.extend (φ i z) := fun i z hz =>
      hψeq i z hz.2 hz.1.le
    refine ⟨hR', hR2, H.isBand, H.band_pos, H.band_disjoint, fun i p hp hm => ?_, fun i => ?_,
      fun x m n => ?_, fun x hx => ?_, fun x hx y hy e => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx hm => ?_⟩
    · rw [hι, hbd _ (hmem _), hT₁b] at hm
      exact H.band_notMem i p hp hm
    · rw [show (level (F₀.extend ∘ C) ∘ Φ) = F₀.extend ∘ (level C ∘ Φ) from rfl, image_comp,
        H.range_core i, ← range_comp]
      refine congrArg range (funext fun u => (hψeq i _ ?_ ?_).symm)
      · rw [sidePoint_sq]
        exact (sideSq_mem 0).2
      · simp [sidePoint_two]
    · show A (x.2 + n + g (x.1 + m), -(x.1 + m)) = A (x.2 + g x.1, -x.1)
      have hk : ∀ (k : ℤ) (u : ℝ), g (u + k) = g u + k * N := fun k => by
        induction k using Int.induction_on with
        | zero => simp
        | succ i ih =>
          intro u
          rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
          ring
        | pred i ih =>
          intro u
          have := hper (u + ((-(i : ℤ) - 1 : ℤ) : ℝ))
          rw [show u + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = u + (-(i : ℤ) : ℤ) by push_cast; ring,
            ih] at this
          push_cast at this ⊢
          linarith
      rw [← H.periodic (x.2 + g x.1, -x.1) (n + m * N) (-m)]
      congr 1
      ext
      · rw [hk]; push_cast; ring
      · push_cast; ring
    · exact (isLocalDiffeomorphAt_shear hg x).comp _ _ (H.isLocalDiffeomorphAt _ (hcross x hx))
    · refine (torusPlane_eq_iff T' (-θ₀) a₀).1 ?_
      rw [hplane, hplane, ← H.level_torus _ (hcross x hx), ← H.level_torus _ (hcross y hy)]
      exact congrArg (F₀.extend ∘ (level C ∘ Φ)) e
    · exact signedArea_shear_pos ((hg.differentiable (by simp)) x.1).hasDerivAt
        ((H.isLocalDiffeomorphAt _ (hcross x hx)).mdifferentiableAt (by simp))
        (H.torus_pos _ (hcross x hx))
    · rw [hι, H.level_torus _ (hcross x hx), hplane]
    · obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hm
      rw [hplane, hcyl i z hz] at e
      refine H.notMem_feet _ (hcross x hx) (mem_iUnion.2 ⟨i, z, hz, F₀.extend_injOn ?_ ?_ e⟩)
      · exact apply_mem_complement_of_abs_le T (continuous_chart hφ i) (hφ.2.2 i) hz.1.le
      · exact apply_mem_complement T (Circle.coe_ne_zero _)
  -- the discs
  · have hιC : Topology.IsEmbedding (level C ∘ Φ) := by
      have : T2Space S := Φ.symm.toHomeomorph.t2Space
      have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
      exact (((contMDiff_level hC.isLocalDiffeomorph).continuous.comp
        Φ.continuous).isClosedEmbedding fun x y h => Φ.injective
          (congrArg Prod.fst (hC.injective h))).isEmbedding
    have hin : ∀ u, ∃ z ∈ s, (level (F₀.extend ∘ C) ∘ Φ) z = e u := fun u =>
      (hre ▸ mem_range_self u : e u ∈ (level (F₀.extend ∘ C) ∘ Φ) '' s)
    choose z hz hze using hin
    have he' : Topology.IsEmbedding ((level C ∘ Φ) ∘ z) := by
      have hzc : Topology.IsEmbedding z := by
        refine (Topology.IsEmbedding.of_comp_iff (g := level (F₀.extend ∘ C) ∘ Φ) ?_).1 ?_
        · have : T2Space S := Φ.symm.toHomeomorph.t2Space
          have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
          exact (((contMDiff_level hC'.isLocalDiffeomorph).continuous.comp
            Φ.continuous).isClosedEmbedding fun x y h => Φ.injective
              (congrArg Prod.fst (hC'.injective h))).isEmbedding
        · rwa [show ((level (F₀.extend ∘ C) ∘ Φ) ∘ z) = e from funext hze]
      exact hιC.comp hzc
    have hrz : range ((level C ∘ Φ) ∘ z) = (level C ∘ Φ) '' s := by
      rw [range_comp]
      refine congrArg _ (Subset.antisymm (range_subset_iff.2 hz) fun y hy => ?_)
      obtain ⟨u, hu⟩ := (hre.symm ▸ mem_image_of_mem _ hy :
        (level (F₀.extend ∘ C) ∘ Φ) y ∈ range e)
      exact ⟨u, Φ.injective (congrArg Prod.fst (hC'.injective
        (a₁ := (Φ (z u), (0 : ℝ))) (a₂ := (Φ y, 0)) ((hze u).trans hu)))⟩
    obtain ⟨D, hD, hDT, hDu⟩ := hs _ he' hrz
    have hDK : ∀ w, D w ∈ K.complement := fun w => tunnelExterior_subset_complement (hDT w)
    refine ⟨F₀.extend ∘ D, continuous_iff_continuousAt.2 fun w => ?_, fun w => ?_, fun w u hw => ?_⟩
    · exact (F₀.isLocalDiffeomorphAt_extend (hDK w)).contMDiffAt.continuousAt.comp hD.continuousAt
    · rw [hψext, hext]
      exact mem_image_of_mem _ (hDT w)
    · rw [← hze u]
      exact congrArg F₀.extend (hDu w u hw)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
