/-
One energy bound for the spheres of the nearby structures of a trivialised family.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.SphereEnergy
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DiffeoMultiplicity
import Canon.Lemmas.FloerAnalysis.CONT.UniformEnergy

/-!
# The energy of spheres near a parameter

Let `F i` be nearly symmetric structures for the surfaces `T (τ i)` of a trivialised family, with
`τ i` tending to the base parameter, whose pullbacks tend to the complex structure of the fixed
surface.  A sphere of `F i` of the positive class, read in the fixed surface by the map of the
surfaces, has non-negative area density for the fixed area form, and meets the divisor of almost
every point with signed count one.  So one constant bounds the energy of all these spheres.

## Main results

* `FurtherTheory.FloerNaturality.exists_eventually_energy_le_of_spheres`: the bound.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal NNReal
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  Metric MeasureTheory SymmetricProductSpace FloerAnalysis FloerTheory.GenericPaths
  FloerAnalysis.SymFamily

namespace FurtherTheory.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The derivative of a translate of a map of the plane. -/
theorem planeDeriv_comp_add (f : ℂ → SymmetricProductSpace S d) (ζ : ℂ) :
    planeDeriv (fun y => f (y + ζ)) 0 = planeDeriv f ζ := by
  have hadd : ∀ a b : ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : ℂ => y + a) b
      (ContinuousLinearMap.id ℝ ℂ) := fun a b =>
    ((hasFDerivAt_id b).add_const a).hasMFDerivAt
  by_cases hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f ζ
  · have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f (0 + ζ) (planeDeriv f ζ) := by
      rw [zero_add]
      exact hf.hasMFDerivAt
    exact (h.comp 0 (hadd ζ 0)).mfderiv
  · have hf' : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y => f (y + ζ)) 0 := by
      intro h
      have h' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y => f (y + ζ)) (ζ + -ζ) := by
        rwa [add_neg_cancel]
      refine hf ((h'.comp ζ (hadd (-ζ) ζ).mdifferentiableAt).congr_of_eventuallyEq ?_)
      exact Eventually.of_forall fun y => by simp
    exact (mfderiv_zero_of_not_mdifferentiableAt hf').trans
      (mfderiv_zero_of_not_mdifferentiableAt hf).symm

/-- A map of the plane that is holomorphic for a field on another symmetric product, carried back
by a diffeomorphism, is holomorphic for the field carried back. -/
theorem planeDeriv_symm_comp {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S']
    (φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    {F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    {w : ℂ → SymmetricProductSpace S' d} {ζ : ℂ}
    (hw : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) w ζ)
    (heq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) w ζ Complex.I =
      F (w ζ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) w ζ (1 : ℂ))) :
    planeDeriv (fun y => φ.symm (w y)) ζ Complex.I =
      pullbackPath φ (fun _ => F) 0 (φ.symm (w ζ)) (planeDeriv (fun y => φ.symm (w y)) ζ 1) := by
  have hcomp : ∀ ξ : ℂ, planeDeriv (fun y => φ.symm (w y)) ζ ξ = (show Fin d → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm (w ζ)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) w ζ ξ)) := fun ξ =>
    ContinuousLinearMap.ext_iff.1 (mfderiv_comp ζ (φ.symm.mdifferentiable (by simp) _) hw) ξ
  rw [hcomp, hcomp, heq]
  exact (intertwines_pullbackPath φ fun _ => F).symm 0 (w ζ) _

omit [Nonempty S] in
/-- A point off the tuple where a sphere begins is met in a compact part of the other chart. -/
theorem isCompact_setOf_mem_points_of_glue {u v : C(ℂ, SymmetricProductSpace S d)}
    (hglue : ∀ ζ : ℂ, ζ ≠ 0 → u ζ = v ζ⁻¹) {q : S} (hq : q ∉ points (u 0)) :
    IsCompact {ζ ∈ (univ : Set ℂ) | q ∈ points (v ζ)} := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (u.continuous.continuousAt.eventually
      ((isClosed_setOf_mem_points q).isOpen_compl.mem_nhds hq))
  refine (isCompact_closedBall (0 : ℂ) r⁻¹).of_isClosed_subset ?_ fun ζ hζ => ?_
  · simpa using (isClosed_setOf_mem_points q).preimage v.continuous
  · rw [mem_closedBall_zero_iff]
    by_contra hlt
    have hne : ζ ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hr).trans (not_le.1 hlt))
    refine hball (show dist ζ⁻¹ 0 < r from ?_) ?_
    · rw [dist_zero_right, norm_inv]
      exact inv_lt_of_inv_lt₀ hr (not_le.1 hlt)
    · show q ∈ points (u ζ⁻¹)
      rw [hglue _ (inv_ne_zero hne), inv_inv]
      exact hζ.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {V W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W) [CompactSpace S] [ConnectedSpace S]
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

include hF

/-- **The energy of spheres near a parameter.**  One constant bounds, eventually, the energy of
all spheres of the positive class of the structures `F i`, read by `Φ (τ i)`, that begin at a
tuple of distinct points. -/
theorem exists_eventually_energy_le_of_spheres (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : IsInvariantI g) (hWV : W ⊆ V) {ι : Type*} {l : Filter ι} {τ : ι → E}
    (hτ : Tendsto τ l (𝓝 a₀))
    {F : ∀ i, EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T (τ i)) d)}
    (hFi : ∀ i, IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ (τ i) '' V) (g' (τ i))
      fun _ => F i)
    (hlim : Tendsto (fun i => pullbackPath (Φ (τ i)) fun _ => F i) l
      (𝓝 (complexStructurePath (SymmetricProductSpace S d)))) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ (z : T (τ i)) (u v : C(ℂ, SymmetricProductSpace (T (τ i)) d)),
      GenericPaths.IsUnitSphere SymmetricProductSpace.mk z (F i) u v → (points (u 0)).Nodup →
      energy G univ (fun ζ => (Φ (τ i)).symm (v ζ)) ≤ C := by
  classical
  have hPac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ)
      (pullbackPath (Φ (τ i)) fun _ => F i) := fun i =>
    isAlmostComplexPath_of_intertwines (intertwines_pullbackPath (Φ (τ i)) fun _ => F i).symm
      (hFi i).1
  obtain ⟨CG, hCG0, hCG⟩ := exists_eventually_inner_mfderiv_le (g := g) G hF.isOpen_params
    hF.base_mem hF.contMDiffOn_tupleMap
  obtain ⟨C₁, hC₁0, hC₁⟩ := hF.exists_eventually_sum_sq_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_eventually_path_sum_sq_le (g := g) hV hdiag
    (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag g)
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_sum_sq_le_inner_mkDeriv (g := g) G hV hdiag
  obtain ⟨A, hA⟩ := exists_lintegral_areaDensity_le g hg
  set D : ℝ := CG * (C₁ + C₂) with hDdef
  refine ⟨D.toNNReal * A, ?_⟩
  filter_upwards [hτ.eventually hCG, hτ.eventually hC₁,
    (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hPac⟩).eventually hC₂,
    hτ.eventually (hF.isOpen_params.mem_nhds hF.base_mem)] with i hG hsq htame ht z u v huv hu0
  obtain ⟨hglue, hhol, P, Q, hPQ, hP, hQ, hz, hm⟩ := huv
  set σ := h (τ i)
  set f : ℂ → SymmetricProductSpace S d := fun ζ => (Φ (τ i)).symm (v ζ) with hfdef
  have hsm : ∀ w ∈ ({u, v} : Set C(ℂ, SymmetricProductSpace (T (τ i)) d)),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ fun ζ => (Φ (τ i)).symm (w ζ) := fun w hw =>
    (Φ (τ i)).symm.contMDiff.comp (hhol w hw).1
  have hfs := hsm v (by simp)
  have hΦf : ∀ ζ, Φ (τ i) (f ζ) = v ζ := fun ζ => (Φ (τ i)).apply_symm_apply _
  have heq : ∀ ζ, planeDeriv f ζ Complex.I =
      pullbackPath (Φ (τ i)) (fun _ => F i) 0 (f ζ) (planeDeriv f ζ 1) := fun ζ =>
    planeDeriv_symm_comp (Φ (τ i)) ((hhol v (by simp)).1.mdifferentiableAt (by simp))
      ((hhol v (by simp)).2 ζ)
  have hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, pullbackPath (Φ (τ i)) (fun _ => F i) s x =
      pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (T (τ i)) d)) s x :=
    fun s hs x hx => ContinuousLinearMap.ext fun ξ => mfderiv_injective (Φ (τ i)) x
      (((intertwines_pullbackPath (Φ (τ i)) (fun _ => F i) s x ξ).trans
        ((hFi i).2.1 s hs _ (mem_image_of_mem _ hx) _)).trans
          (intertwines_pullbackPath (Φ (τ i))
            (complexStructurePath (SymmetricProductSpace (T (τ i)) d)) s x ξ).symm)
  -- the sphere read in the fixed surface by the map of the surfaces
  set u' : C(ℂ, SymmetricProductSpace S d) := (symmetricMap σ.symm).comp u
  set v' : C(ℂ, SymmetricProductSpace S d) := (symmetricMap σ.symm).comp v
  have hfv : ∀ ζ, comparisonMap h Φ (τ i) (f ζ) = v' ζ := fun ζ =>
    congrArg (SymmetricProductSpace.map σ.symm) (hΦf ζ)
  have hv'f : (fun ζ => comparisonMap h Φ (τ i) (f ζ)) = v' := funext hfv
  have hpts : ∀ (w : C(ℂ, SymmetricProductSpace (T (τ i)) d)) (q : S) (ζ : ℂ),
      q ∈ points (((symmetricMap σ.symm).comp w) ζ) ↔ σ q ∈ points (w ζ) := fun w q ζ => by
    show q ∈ points (SymmetricProductSpace.map σ.symm (w ζ)) ↔ _
    rw [points_map, Multiset.mem_map]
    exact ⟨fun ⟨y, hy, hyq⟩ => by rwa [← hyq, σ.apply_symm_apply], fun hq =>
      ⟨σ q, hq, σ.symm_apply_apply q⟩⟩
  have hnd : ∀ (w : C(ℂ, SymmetricProductSpace (T (τ i)) d)) (ζ : ℂ),
      (points (((symmetricMap σ.symm).comp w) ζ)).Nodup ↔ (points (w ζ)).Nodup := fun w ζ => by
    show (points (SymmetricProductSpace.map σ.symm (w ζ))).Nodup ↔ _
    rw [points_map]
    exact Multiset.nodup_map_iff_of_injective σ.symm.injective
  -- the exceptional points
  have hZ : {ζ ∈ (univ : Set ℂ) | ¬ (points (v' ζ)).Nodup}.Countable := by
    simp only [v', hnd]
    refine countable_diagonalPreimage ((Φ (τ i)).toHomeomorph.isOpenMap V hV) ?_ isOpen_univ
      isPreconnected_univ (hhol v (by simp)).1.contMDiffOn
      (fun ζ _ hζ => ((hhol v (by simp)).2 ζ).trans
        ((hFi i).2.1 0 (left_mem_Icc.2 zero_le_one) _ hζ _)) ?_
    · rintro _ ⟨q, hq, rfl⟩
      have hp : ¬ Injective fun k => σ.symm (q k) := fun hi => hq fun j k hjk => hi (by
        simp only [hjk])
      have := hF.mk_comp_mem_image ht hWV (hdiag ⟨_, hp, rfl⟩)
      simp only [σ, (h (τ i)).apply_symm_apply] at this
      exact this
    · have ho : ∀ᶠ ζ in 𝓝 (0 : ℂ), (points (u ζ)).Nodup :=
        u.continuous.continuousAt.eventually
          (SymmetricProductSpace.isOpen_setOf_nodup.mem_nhds hu0)
      obtain ⟨ζ, hζ, hζ0⟩ :=
        ((eventually_nhdsWithin_of_eventually_nhds ho).and (eventually_mem_nhdsWithin
          (s := {(0 : ℂ)}ᶜ))).exists
      exact ⟨ζ⁻¹, mem_univ _, by rwa [← hglue ζ hζ0]⟩
  have hlift : ∀ ζ ∈ (univ : Set ℂ), (points (v' ζ)).Nodup →
      ∃ W P, ζ ∈ W ∧ IsLocalLift v' W P := by
    intro ζ hζ hn
    obtain ⟨p, hp⟩ := mk_surjective (v' ζ)
    obtain ⟨W', P, hzW, hP, -, -⟩ := exists_isLocalLift_comparisonMap (h := h) (Φ := Φ) (τ i)
      isOpen_univ hfs.contMDiffOn hζ (hp.trans (hfv ζ).symm) (nodup_points_mk.1 (hp ▸ hn))
    exact ⟨W', P, hzW, hv'f ▸ hP⟩
  set e : ℂ → ℝ := fun ζ => G.inner (f ζ) (planeDeriv f ζ 1) (planeDeriv f ζ 1) +
    G.inner (f ζ) (planeDeriv f ζ Complex.I) (planeDeriv f ζ Complex.I) with hedef
  have henergy : energy G univ f = 2⁻¹ * ∫⁻ ζ in univ, ENNReal.ofReal (e ζ) := rfl
  have hkey : ∀ ζ ∈ (univ : Set ℂ), ∀ (p : Fin d → S) (w w' : Fin d → ℂ),
      IsVectorLift v' ζ p w w' →
      0 ≤ ∑ k, g.inner (p k) (Complex.I * w k) (w' k) ∧
      e ζ ≤ D * ∑ k, g.inner (p k) (Complex.I * w k) (w' k) ∧
      ∑ k, ENNReal.ofReal (-g.inner (p k) (Complex.I * w k : ℂ) (w' k)) ≤
        ENNReal.ofReal C₃ * ENNReal.ofReal (e ζ) := by
    intro ζ _ p w w' hl
    have hft : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun y => f (y + ζ)) (ball 0 1) :=
      (hfs.comp (contDiff_id.add contDiff_const).contMDiff).contMDiffOn
    have hl' : IsVectorLift (fun y => comparisonMap h Φ (τ i) (f (y + ζ))) 0 p w w' := by
      obtain ⟨hp, hinj, hw, hw'⟩ := hl
      have hd : planeDeriv (fun y => comparisonMap h Φ (τ i) (f (y + ζ))) 0 = planeDeriv v' ζ :=
        (planeDeriv_comp_add (fun y => comparisonMap h Φ (τ i) (f y)) ζ).trans (by rw [hv'f])
      exact ⟨hp.trans (by simp only [zero_add, hfv]), hinj, hd ▸ hw, hd ▸ hw'⟩
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    obtain ⟨h0, hle, hnn⟩ := hF.sum_sq_le_of_isVectorLift ht hWV hC₁0 hC₂0 hsq htame hJV h0b hft
      (by rw [planeDeriv_comp_add, zero_add]; exact heq ζ) hl'
    obtain ⟨hv, hv'⟩ := mfderiv_tupleMap_of_isVectorLift (τ i) isOpen_ball hft h0b hl'
    rw [planeDeriv_comp_add] at hv hv'
    rw [zero_add] at hnn
    have hcmp : comparisonMap h Φ (τ i) (f ζ) = SymmetricProductSpace.mk p :=
      (hfv ζ).trans hl.1.symm
    have hpu : tupleMap h Φ (τ i) p = f ζ := tupleMap_eq_of_comparisonMap hcmp
    refine ⟨h0, ?_, ?_⟩
    · have h1 : G.inner (f ζ) (planeDeriv f ζ 1) (planeDeriv f ζ 1) ≤
          CG * ∑ k, g.inner (p k) (w k) (w k) := by
        rw [← hv, ← hpu]
        exact hG p w
      have h2 : G.inner (f ζ) (planeDeriv f ζ Complex.I) (planeDeriv f ζ Complex.I) ≤
          CG * ∑ k, g.inner (p k) (w' k) (w' k) := by
        rw [← hv', ← hpu]
        exact hG p w'
      rw [hDdef, mul_assoc]
      refine (add_le_add h1 h2).trans ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left hle hCG0
    by_cases hζV : f ζ ∈ V
    · exact (Finset.sum_eq_zero fun k _ =>
        ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 (hnn hζV k))).trans_le zero_le
    · have hp : SymmetricProductSpace.mk p = f ζ :=
        hcmp.symm.trans (hF.comparisonMap_of_notMem ht fun hW' => hζV (hWV hW'))
      have hpW : SymmetricProductSpace.mk p ∉ W := fun hW' => hζV (hp ▸ hWV hW')
      rw [hF.mfderiv_tupleMap_of_notMem ht hpW] at hv hv'
      have h1 := hC₃ p (hp ▸ hζV) w
      have h2 := hC₃ p (hp ▸ hζV) w'
      rw [hv, hp] at h1
      rw [hv', hp] at h2
      set s : Fin d → ℝ := fun k => g.inner (p k) (w k) (w k) + g.inner (p k) (w' k) (w' k)
        with hs
      have hs0 : ∀ k, 0 ≤ s k := fun k =>
        add_nonneg (inner_surface_self_nonneg g _ _) (inner_surface_self_nonneg g _ _)
      calc ∑ k, ENNReal.ofReal (-g.inner (p k) (Complex.I * w k : ℂ) (w' k))
          ≤ ∑ k, ENNReal.ofReal (s k) := Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal
            ((neg_inner_I_mul_le hg (p k) (w k) (w' k)).trans (half_le_self (hs0 k)))
        _ = ENNReal.ofReal (∑ k, s k) := (ENNReal.ofReal_sum_of_nonneg fun k _ => hs0 k).symm
        _ ≤ ENNReal.ofReal (C₃ * e ζ) := ENNReal.ofReal_le_ofReal (by
            simp only [hs, Finset.sum_add_distrib, hedef, mul_add]
            exact add_le_add h1 h2)
        _ = ENNReal.ofReal C₃ * ENNReal.ofReal (e ζ) := ENNReal.ofReal_mul hC₃0
  have hD : ∀ ζ ∈ (univ : Set ℂ), 0 ≤ areaDensity g v' ζ := fun ζ hζ => by
    by_cases hn : (points (v' ζ)).Nodup
    · obtain ⟨p, hp⟩ := mk_surjective (v' ζ)
      obtain ⟨w, w', hl⟩ := exists_isVectorLift hp (nodup_points_mk.1 (hp ▸ hn))
      rw [areaDensity_eq_of_lift hl]
      exact (hkey ζ hζ p w w' hl).1
    · exact (areaDensity_eq_zero_of_not_nodup hn).ge
  have hfin : energy G univ f ≠ ⊤ := energy_ne_top_of_glue G
    (u := fun ζ => (Φ (τ i)).symm (u ζ)) (fun ζ hζ => congrArg (Φ (τ i)).symm (hglue ζ hζ))
    (hsm u (by simp)) hfs
  have hint : ∫⁻ ζ in univ, ENNReal.ofReal C₃ * ENNReal.ofReal (e ζ) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top fun h' => hfin ?_
    rw [henergy, h', ENNReal.mul_top (by simp)]
  -- the points met by the sphere away from `0`
  have hglue' : ∀ ζ : ℂ, ζ ≠ 0 → u' ζ = v' ζ⁻¹ := fun ζ hζ =>
    congrArg (symmetricMap σ.symm) (hglue ζ hζ)
  have hNfin : {w : S | w ∈ points (u' 0)}.Finite := by
    obtain ⟨p, hp⟩ := mk_surjective (u' 0)
    exact (finite_range p).subset fun w hw => mem_points_mk.1 (hp.symm ▸ hw)
  have hpos : GenericPaths.IsPositiveClass SymmetricProductSpace.mk (σ.symm z) u' v' := by
    refine ⟨(symmetricMap σ.symm).comp P, (symmetricMap σ.symm).comp Q,
      fun t ζ hζ => congrArg (symmetricMap σ.symm) (hPQ t ζ hζ), ?_, ?_, fun ζ hζ p hp k hk => ?_,
      hasMultiplicity_symmetricMap σ.symm
        (MOV.isOrientationPreservingOn_symm (hF.isOrientationPreservingOn ht hg)) hm⟩
    · simp only [u', ← hP]
      rfl
    · simp only [v', ← hQ]
      rfl
    · have hmem : σ.symm z ∈ points (((symmetricMap σ.symm).comp (P.curry 1)) ζ) := by
        rw [show ((symmetricMap σ.symm).comp (P.curry 1)) ζ = SymmetricProductSpace.mk p from
          hp.symm]
        exact mem_points_mk.2 ⟨k, hk⟩
      rw [hpts, σ.apply_symm_apply] at hmem
      obtain ⟨p', hp'⟩ := mk_surjective (P (1, ζ))
      obtain ⟨k', hk'⟩ := mem_points_mk.1
        (hp'.symm ▸ hmem : z ∈ points (SymmetricProductSpace.mk p'))
      exact hz ζ hζ p' hp' k' hk'
  have hcount := hA d univ v' isOpen_univ hZ hlift hD _ hint
    (fun ζ hζ p w w' hl => (hkey ζ hζ p w w' hl).2.2) _ (isChartNull_of_finite hNfin)
    (fun w hw => isCompact_setOf_mem_points_of_glue hglue' hw) 1
    fun w hw T ε hT hε => (sum_sign_eq_one_of_sphere hglue' hpos hw
      (fun η => by simpa using hT η) hε).le
  have hae : ∫⁻ ζ in univ, ENNReal.ofReal (e ζ) ≤ ∫⁻ ζ in univ,
      (D.toNNReal : ℝ≥0∞) * ENNReal.ofReal (areaDensity g v' ζ) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hZ.measure_zero volume))]
      with ζ hζZ
    obtain ⟨p, hp⟩ := mk_surjective (v' ζ)
    have hn : (points (v' ζ)).Nodup := not_not.1 fun hn => hζZ ⟨mem_univ _, hn⟩
    obtain ⟨w, w', hl⟩ := exists_isVectorLift hp (nodup_points_mk.1 (hp ▸ hn))
    rw [areaDensity_eq_of_lift hl, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      Real.coe_toNNReal _ (mul_nonneg hCG0 (add_nonneg hC₁0.le hC₂0.le))]
    exact ENNReal.ofReal_le_ofReal (hkey ζ (mem_univ _) p w w' hl).2.1
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top] at hae
  rw [henergy, ENNReal.coe_mul]
  calc 2⁻¹ * ∫⁻ ζ in univ, ENNReal.ofReal (e ζ)
      ≤ 1 * ((D.toNNReal : ℝ≥0∞) * ∫⁻ ζ in univ, ENNReal.ofReal (areaDensity g v' ζ)) :=
        mul_le_mul' (ENNReal.inv_le_one.2 (by norm_num)) hae
    _ ≤ D.toNNReal * A := by
        rw [one_mul]
        exact mul_le_mul' le_rfl (by simpa using hcount)

end FurtherTheory.FloerNaturality
