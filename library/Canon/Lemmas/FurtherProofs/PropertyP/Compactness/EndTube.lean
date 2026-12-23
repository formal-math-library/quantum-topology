/-
The ends of a twisted framed four-manifold contain tubes which go to infinity.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.OuterExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.End

/-!
# Tubes in the ends

A small square in the three-torus, times the half line, is a tube in an end which goes to infinity
and is disjoint from its translates.  So on a connected manifold with an end, functions to the unit
quaternions extend from a neighbourhood of a small hole to its whole complement.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.isLocalDiffeomorphAt`: the coordinates of an end are a local
  diffeomorphism.
* `FurtherProofs.PropertyP.exists_isTube`: the tube.
* `FurtherProofs.PropertyP.IsTorusTime.hasOuterExtension`: extension from small holes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The differential of the coordinates of an end is bijective. -/
theorem TorusEnd.bijective_mfderiv (Φ : TorusEnd e G) (he : IsLocalFrameOn I E ∞ e univ) {t : ℝ}
    (ht : 0 < t) (x : Fin 3 → ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (t, x)) := by
  let L : (ℝ × (Fin 3 → ℝ)) →L[ℝ] TangentSpace I (Φ.toFun (t, x)) :=
    mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (t, x)
  have hL : ∀ i, L (endBasis i) =
      (Fin.cons 1 Φ.length : Fin 4 → ℝ) i • ∑ j, Φ.turn x i j • e j (Φ.toFun (t, x)) := fun i =>
    Φ.mfderiv_toFun t x i ht
  set b := he.toBasisAt (mem_univ (Φ.toFun (t, x)))
  have hlen : ∀ i, (Fin.cons 1 Φ.length : Fin 4 → ℝ) i ≠ 0 := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using (Φ.length_pos i).ne'
  have hT : (Φ.turn x).transpose * Φ.turn x = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (Φ.turn_mem x)).1
  have hsurj : Function.Surjective L.toLinearMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨∑ i, ((Fin.cons 1 Φ.length : Fin 4 → ℝ) i)⁻¹ • Φ.turn x i j • endBasis i, ?_⟩
    show L _ = _
    have h1 : ∀ i, L (((Fin.cons 1 Φ.length : Fin 4 → ℝ) i)⁻¹ • Φ.turn x i j • endBasis i) =
        ∑ k, (Φ.turn x i j * Φ.turn x i k) • e k (Φ.toFun (t, x)) := fun i => by
      rw [map_smul, map_smul, hL, smul_comm (Φ.turn x i j), inv_smul_smul₀ (hlen i),
        Finset.smul_sum]
      simp only [smul_smul]
    have h2 : ∀ k, ∑ i, Φ.turn x i j * Φ.turn x i k = (1 : Matrix (Fin 4) (Fin 4) ℝ) j k :=
      fun k => by rw [← hT, Matrix.mul_apply]; rfl
    rw [map_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    simp only [← Finset.sum_smul, h2, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (he.toBasisAt_coe _ _).symm
  have hrank : Module.finrank ℝ (ℝ × (Fin 3 → ℝ)) =
      Module.finrank ℝ (TangentSpace I (Φ.toFun (t, x))) := by
    rw [Module.finrank_eq_card_basis b]
    simp
  have : FiniteDimensional ℝ (TangentSpace I (Φ.toFun (t, x))) := Module.Finite.of_basis b
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hsurj, hsurj⟩

omit [BoundarylessManifold I M] in
/-- **The coordinates of an end are a local diffeomorphism.** -/
theorem TorusEnd.isLocalDiffeomorphAt (Φ : TorusEnd e G) (he : IsLocalFrameOn I E ∞ e univ)
    {p : ℝ × (Fin 3 → ℝ)} (hp : 0 < p.1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I ∞ Φ.toFun p := by
  have ho : IsOpen {p : ℝ × (Fin 3 → ℝ) | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint ?_
    (Φ.bijective_mfderiv he hp p.2)
  filter_upwards [ho.mem_nhds hp] with y hy
  exact Φ.contMDiffOn_toFun.contMDiffAt (ho.mem_nhds hy)

variable [T2Space M] [Finite G] {q : G → ℍ[ℝ]}

omit [BoundarylessManifold I M] in
/-- **An end contains a tube.** -/
theorem exists_isTube (he : IsLocalFrameOn I E ∞ e univ) (h : IsTwist e q) {κ : Type*} {τ : M → ℝ}
    {Φ : κ → TorusEnd e G} (hΦ : IsTorusTime τ Φ) (k : κ) :
    ∃ j : OpenPartialHomeomorph M (ℝ × (Fin 3 → ℝ)), IsTube I G j ∧
      j.symm 0 = (Φ k).toFun (2, 0) := by
  set f := (Φ k).toFun
  have hfc : ∀ p : ℝ × (Fin 3 → ℝ), 0 < p.1 → ContinuousAt f p := fun p hp =>
    ((Φ k).isLocalDiffeomorphAt he hp).contMDiffAt.continuousAt
  -- a small square in the torus with disjoint translates
  obtain ⟨V, -, hVo, hV0, hV⟩ := exists_disjoint_translates h (x := f (2, 0)) univ_mem
  obtain ⟨ρ, hρ, hρ1, hρV⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∀ y : Fin 3 → ℝ, ‖y‖ < ρ → f (2, y) ∈ V := by
    have h1 : ContinuousAt (fun y : Fin 3 → ℝ => f (2, y)) 0 :=
      ContinuousAt.comp (f := fun y : Fin 3 → ℝ => ((2 : ℝ), y)) (hfc _ two_pos)
        (by fun_prop)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (h1 (hVo.mem_nhds hV0))
    refine ⟨min ρ (1 / 2), by positivity, min_le_right _ _, fun y hy => ?_⟩
    exact hball (by simpa using hy.trans_le (min_le_left _ _))
  set a : ℝ × (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ) := fun p => (2 + p.1, ρ • p.2) with ha
  set U : Set (ℝ × (Fin 3 → ℝ)) := {p | -1 < p.1 ∧ ‖p.2‖ < 1}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have haU : ∀ p ∈ U, 0 < (a p).1 := fun p hp => by
    have := hp.1
    simp only [ha]
    linarith
  have hloc : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I ∞ (f ∘ a) p := by
    intro p hp
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) ∞ a p := by
      have h2 : HasFDerivAt a ((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).prod
          (ρ • ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))) p :=
        (hasFDerivAt_fst.const_add 2).prodMk (hasFDerivAt_snd.const_smul ρ)
      refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => ?_) ?_
      · have h3 : ContDiff ℝ ∞ a :=
          (contDiff_const.add contDiff_fst).prodMk (contDiff_snd.const_smul ρ)
        exact h3.contMDiff y
      · rw [mfderiv_eq_fderiv, h2.fderiv]
        refine ⟨fun (x y : ℝ × (Fin 3 → ℝ)) hxy => ?_, fun (y : ℝ × (Fin 3 → ℝ)) =>
          ⟨(y.1, ρ⁻¹ • y.2), Prod.ext rfl (smul_inv_smul₀ hρ.ne' y.2)⟩⟩
        have h3 : (x.1, ρ • x.2) = (y.1, ρ • y.2) := hxy
        exact Prod.ext (Prod.mk.inj h3).1 (smul_right_injective _ hρ.ne' (Prod.mk.inj h3).2)
    exact IsLocalDiffeomorphAt.comp I M h1 (g := f) ((Φ k).isLocalDiffeomorphAt he (haU p hp))
  have hnorm : ∀ p ∈ U, ‖ρ • p.2‖ < ρ := fun p hp => by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hp.2
  have hshift : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • f (a p) = f (a p') → g = 1 := by
    intro p hp p' hp' g hg
    rw [(Φ k).smul_toFun g _ _ (haU p hp)] at hg
    obtain ⟨-, n, hn⟩ := ((Φ k).toFun_eq_iff _ _ _ _ (haU p hp) (haU p' hp')).1 hg
    refine hV g (f (2, ρ • p.2)) (hρV _ (hnorm p hp)) ?_
    rw [(Φ k).smul_toFun g _ _ two_pos, ((Φ k).toFun_eq_iff _ _ _ _ two_pos two_pos).2 ⟨rfl, n, hn⟩]
    exact hρV _ (hnorm p' hp')
  have hinj : InjOn (f ∘ a) U := by
    intro p hp p' hp' hpp
    obtain ⟨h1, n, hn⟩ := ((Φ k).toFun_eq_iff _ _ _ _ (haU p hp) (haU p' hp')).1 hpp
    refine Prod.ext (by simpa [ha] using h1) (smul_right_injective _ hρ.ne' (funext fun i => ?_))
    have h2 := hn i
    have h3 := abs_lt.1 ((norm_le_pi_norm (ρ • p.2) i).trans_lt (hnorm p hp))
    have h4 := abs_lt.1 ((norm_le_pi_norm (ρ • p'.2) i).trans_lt (hnorm p' hp'))
    have h5 : |(n i : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    have h6 : n i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
    simpa [h6] using h2
  obtain ⟨j, hjs, hjt, hjf, hj, hj'⟩ := exists_openPartialHomeomorph_of_injOn hUo hinj hloc
  refine ⟨j.symm, ⟨hj', by simpa using hj, hjs.symm.subset, fun r hr hr1 => ?_,
    fun g y hy hgy => ?_⟩, by simp [hjf, f, a]⟩
  · -- the part of the image below a level of the exhaustion is compact
    have hτ : ∀ p ∈ U, τ (f (a p)) = 2 + p.1 := fun p hp => hΦ.height k _ _ (haU p hp)
    set Z := j.symm.symm '' {p | -r ≤ p.1 ∧ ‖p.2‖ ≤ r}
    have hZU : {p : ℝ × (Fin 3 → ℝ) | -r ≤ p.1 ∧ ‖p.2‖ ≤ r} ⊆ U := fun p hp =>
      ⟨by linarith [hp.1], by linarith [hp.2]⟩
    refine isClosed_of_closure_subset fun x hx => ?_
    have hK : IsCompact (f ∘ a '' (Icc (-r) (τ x + 1) ×ˢ Metric.closedBall 0 r)) := by
      refine (isCompact_Icc.prod (isCompact_closedBall 0 r)).image_of_continuousOn fun p hp => ?_
      exact (hloc p (hZU ⟨hp.1.1, by simpa using hp.2⟩)).contMDiffAt.continuousAt.continuousWithinAt
    have hO : IsOpen {y | τ y < τ x + 1} := isOpen_lt hΦ.contMDiff.continuous continuous_const
    have hsub : {y | τ y < τ x + 1} ∩ Z ⊆
        f ∘ a '' (Icc (-r) (τ x + 1) ×ˢ Metric.closedBall 0 r) := by
      rintro _ ⟨hy, p, hp, rfl⟩
      have hy' : τ (j p) < τ x + 1 := hy
      rw [hjf, Function.comp_apply, hτ p (hZU hp)] at hy'
      refine ⟨p, ⟨⟨hp.1, by linarith⟩, by simpa using hp.2⟩, ?_⟩
      rw [← hjf]
      rfl
    obtain ⟨p, hp, hpx⟩ := closure_minimal hsub hK.isClosed
      (hO.inter_closure ⟨by simp, hx⟩)
    exact ⟨p, ⟨hp.1.1, by simpa using hp.2⟩, by rw [← hpx, ← hjf]; rfl⟩
  · have h1 : y ∈ f ∘ a '' U := hjt ▸ hy
    have h2 : g • y ∈ f ∘ a '' U := hjt ▸ hgy
    obtain ⟨p, hp, rfl⟩ := h1
    obtain ⟨p', hp', h3⟩ := h2
    exact hshift p hp p' hp' g h3.symm

/-- **Unit functions extend from small holes** at all points of a manifold with an end and connected
quotient. -/
theorem IsTorusTime.hasOuterExtension [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
    (he : IsLocalFrameOn I E ∞ e univ) (h : IsTwist e q) {κ : Type*} {τ : M → ℝ}
    {Φ : κ → TorusEnd e G} (hΦ : IsTorusTime τ Φ) (k : κ) (s : M) : HasOuterExtension I q s := by
  obtain ⟨j, hj, -⟩ := exists_isTube he h hΦ k
  exact (hj.hasOuterExtension h).of_preconnectedSpace h s

end FurtherProofs.PropertyP
