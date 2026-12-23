/-
Charts of a surface are moved along the surface.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceChart

/-!
# Charts of a surface move along the surface

The centre of a chart which straightens a surface may be any point of the same component of the
surface.  If the component is taken off a closed set, the image of the chart stays off this set, and
it may keep a given closed set.

## Main results

* `FurtherProofs.KuperbergFramed.eventually_exists_diffeomorph_sign`: a point of a surface is
  moved to every nearby one.
* `FurtherProofs.KuperbergFramed.exists_isSurfaceChart_of_mem_connectedComponentIn`: charts with
  other centres.
-/

open Set Filter Metric Kuperberg Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

/-- Every small vector is the image of the origin under a diffeomorphism with small support which
moves all points in its direction. -/
theorem eventually_exists_diffeomorph_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : U ∈ 𝓝 0) :
    ∀ᶠ v in 𝓝 (0 : E), ∃ (T : E ≃ₘ[ℝ] E) (C : Set E), IsCompact C ∧ C ⊆ U ∧ (∀ x ∉ C, T x = x) ∧
      T 0 = v ∧ ∀ x, ∃ c : ℝ, T x = x + c • v := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  let f : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨K, hK⟩ := (f.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport f.hasCompactSupport
    one_ne_zero
  have h1 : Tendsto (fun v : E => K * ‖v‖₊) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_nnnorm).tendsto' _ _ (by simp)
  filter_upwards [h1.eventually_lt_const one_pos] with v hv
  have hL : LipschitzWith (K * ‖v‖₊) fun x => f x • v := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnnorm,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hK.dist_le_mul x y) (norm_nonneg v)
  have hs : ContDiff ℝ ∞ fun x => f x • v := f.contDiff.smul contDiff_const
  refine ⟨⟨(LipschitzPerturbation.homeomorph _ hL hv).toEquiv,
    (LipschitzPerturbation.contDiff_homeomorph hL hv hs).contMDiff,
    (LipschitzPerturbation.contDiff_homeomorph_symm hL hv (by simp) hs).contMDiff⟩,
    closedBall 0 r, isCompact_closedBall _ _, hrU, fun x hx => ?_, ?_, fun x => ⟨f x, rfl⟩⟩
  · refine (LipschitzPerturbation.homeomorph_apply _ hL hv x).trans ?_
    rw [f.zero_of_le_dist (not_le.1 hx).le, zero_smul, add_zero]
  · refine (LipschitzPerturbation.homeomorph_apply _ hL hv 0).trans ?_
    rw [f.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le), one_smul, zero_add]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {p : M}
  {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- The centre of a chart of a surface may be any point of the surface in its image. -/
theorem exists_isSurfaceChart_range_eq (hχ : IsSurfaceChart o h χ) (hp : p ∈ range χ)
    (h0 : h p = 0) : ∃ χ', IsSurfaceChart o h χ' ∧ χ' 0 = p ∧ range χ' = range χ := by
  obtain ⟨hs, hi, ho, hsign⟩ := hχ
  obtain ⟨v, rfl⟩ := hp
  have hv2 : v 2 = 0 := by
    rw [← sign_eq_zero_iff, ← hsign, h0, sign_zero]
  have hv : ContMDiff (𝓡 3) (𝓡 3) ∞ (v + ·) := (contDiff_const.add contDiff_id).contMDiff
  refine ⟨fun u => χ (v + u), ⟨hs.comp hv, hi.comp (add_right_injective v),
    ho.comp (Orientation.euclidean_preserves_add_left v) (hs.mdifferentiable (by simp))
      (hv.mdifferentiable (by simp)), fun u => ?_⟩, congrArg χ (add_zero v),
    (Equiv.addLeft v).surjective.range_comp χ⟩
  rw [hsign, PiLp.add_apply, hv2, zero_add]

variable [T2Space M]

/-- **A point of a surface is moved to every nearby one** by a diffeomorphism with small support
which keeps the two sides of the surface. -/
theorem eventually_exists_diffeomorph_sign (o : Manifold.Orientation (𝓡 3) M)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hp : h p = 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, h q = 0 → ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o Φ ∧
      (∀ x, SignType.sign (h (Φ x)) = SignType.sign (h x)) ∧ (∀ x ∉ U, Φ x = x) ∧ Φ p = q := by
  obtain ⟨χ, ⟨hs, hi, ho, hsign⟩, rfl⟩ := exists_isSurfaceChart o hh hp hreg
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := ho.isLocalDiffeomorph hs
  filter_upwards [hloc.isOpenMap.image_mem_nhds (eventually_exists_diffeomorph_add_smul
    (hs.continuous.continuousAt.preimage_mem_nhds hU))]
  rintro _ ⟨v, ⟨T, C, hC, hCU, hTC, hT0, hT⟩, rfl⟩ hv
  have hv2 : v 2 = 0 := by
    rw [← sign_eq_zero_iff, ← hsign, hv, sign_zero]
  obtain ⟨Φ, hΦ, hΦT, hΦC⟩ := exists_diffeomorph_extend_ball hloc hi T hC hTC
  refine ⟨Φ, hΦ o, fun x => ?_, fun x hx => hΦC x fun ⟨u, hu, e⟩ => hx (e ▸ hCU hu), ?_⟩
  · by_cases hx : x ∈ χ '' C
    · obtain ⟨u, -, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hT u
      rw [hΦT, hsign, hsign, hc, PiLp.add_apply, PiLp.smul_apply, hv2, smul_zero, add_zero]
    · rw [hΦC x hx]
  · rw [hΦT, hT0]

/-- **A chart of a surface moves along the surface.** Its centre may be any point of the same
component of the surface off a closed set `K`, so that its image stays off `K` and keeps a given
closed set `A`. -/
theorem exists_isSurfaceChart_of_mem_connectedComponentIn (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : IsSurfaceChart o h χ)
    {A K : Set M} (hA : IsClosed A) (hK : IsClosed K) (hAχ : A ⊆ range χ)
    (hχK : Disjoint (range χ) K) (hp : χ 0 ∈ connectedComponentIn ({x | h x = 0} \ K) p) :
    ∃ χ', IsSurfaceChart o h χ' ∧ χ' 0 = p ∧ Disjoint (range χ') K ∧ A ⊆ range χ' := by
  let P : M → Prop := fun x =>
    ∃ χ', IsSurfaceChart o h χ' ∧ χ' 0 = x ∧ Disjoint (range χ') K ∧ A ⊆ range χ'
  have hmove : ∀ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o Φ →
      (∀ x, SignType.sign (h (Φ x)) = SignType.sign (h x)) → (∀ x ∈ A ∪ K, Φ x = x) → ∀ x, P x →
        P (Φ x) := by
    rintro Φ hΦ hΦh hΦA _ ⟨χ', ⟨h1, h2, h3, h4⟩, rfl, h5, h6⟩
    refine ⟨fun v => Φ (χ' v), ⟨Φ.contMDiff.comp h1, Φ.injective.comp h2,
      hΦ.comp h3 (Φ.contMDiff.mdifferentiable (by simp)) (h1.mdifferentiable (by simp)),
      fun v => (hΦh _).trans (h4 v)⟩, rfl, disjoint_left.2 ?_, fun x hx => ?_⟩
    · rintro _ ⟨v, rfl⟩ hv
      have h7 : Φ (χ' v) = χ' v := Φ.injective (hΦA _ (.inr hv))
      exact disjoint_left.1 h5 (mem_range_self v) (h7 ▸ hv)
    · obtain ⟨v, rfl⟩ := h6 hx
      exact ⟨v, hΦA _ (.inl hx)⟩
  have key := isPreconnected_connectedComponentIn.induction₂ (fun x y => P x ↔ P y) ?_
    (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h1 => h1.symm) hp
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hp⟩))
  · exact key.1 ⟨χ, hχ, rfl, hχK, hAχ⟩
  intro x hx
  obtain ⟨hx0, hxK⟩ := connectedComponentIn_subset _ _ hx
  by_cases hxA : x ∈ A
  · have h1 : ∀ y ∈ range χ, h y = 0 → P y := fun y hy hy0 => by
      obtain ⟨χ', h1, h2, h3⟩ := exists_isSurfaceChart_range_eq hχ hy hy0
      exact ⟨χ', h1, h2, h3 ▸ hχK, h3 ▸ hAχ⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hχ.2.2.1.isLocalDiffeomorph hχ.1).isOpen_range.mem_nhds (hAχ hxA))] with y hy hyχ
    exact iff_of_true (h1 x (hAχ hxA) hx0) (h1 y hyχ (connectedComponentIn_subset _ _ hy).1)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (eventually_exists_diffeomorph_sign o hh hx0 (hreg x hx0)
        ((hA.union hK).isOpen_compl.mem_nhds fun h => h.elim hxA hxK))] with y hy hyΦ
    obtain ⟨Φ, hΦ, hΦh, hΦA, rfl⟩ := hyΦ (connectedComponentIn_subset _ _ hy).1
    have h1 : ∀ z ∈ A ∪ K, Φ z = z := fun z hz => hΦA z fun h => h hz
    refine ⟨hmove Φ hΦ hΦh h1 x, fun h2 => ?_⟩
    rw [← Φ.symm_apply_apply x]
    refine hmove Φ.symm (hΦ.of_inverse Φ.apply_symm_apply (Φ.contMDiff.mdifferentiable (by simp))
      (Φ.symm.contMDiff.mdifferentiable (by simp))) (fun z => ?_) (fun z hz => ?_) _ h2
    · rw [← hΦh, Φ.apply_symm_apply]
    · exact (congrArg Φ.symm (h1 z hz)).symm.trans (Φ.symm_apply_apply z)

end FurtherProofs.KuperbergFramed
