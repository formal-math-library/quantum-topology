/-
Split webs can be moved into given open sets.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.Manifold.DiscTheoremLarge
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherProofs.TightWeb.Basic
import Canon.Manifold.Orientation.Sphere

/-!
# Places for split webs

A sphere divides a closed set in the three-sphere into two parts.  Some diffeomorphism of the
three-sphere moves them into two given open sets: both parts are squeezed into small balls, and
their centres are moved to two points of these sets.

## Main result

* `FurtherProofs.TightWeb.exists_diffeomorph_of_split`
-/

open scoped Manifold ContDiff
open Set Metric Function Topology

namespace FurtherProofs.TightWeb

section Balls

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {i : EuclideanSpace ℝ (Fin n) → M}

/-- A closed set in an open ball of an embedded space lies in the closed unit ball of a space which
is embedded into this ball. -/
theorem exists_isLocalDiffeomorph_of_subset_image_ball (hi : IsLocalDiffeomorph (𝓡 n) I ∞ i)
    (hinj : Injective i) {b : ℝ} (hb : 0 < b) {L : Set M} (hL : IsClosed L)
    (hLb : L ⊆ i '' ball 0 b) :
    ∃ j : EuclideanSpace ℝ (Fin n) → M, IsLocalDiffeomorph (𝓡 n) I ∞ j ∧ Injective j ∧
      (∀ v, j v ∈ i '' ball 0 b) ∧ L ⊆ j '' closedBall 0 1 := by
  obtain ⟨r, ⟨hr, hrb⟩, hLr⟩ := exists_pos_lt_subset_ball hb
    (hL.preimage hi.contMDiff.continuous) (x := 0) fun v hv => by
      obtain ⟨u, hu, huv⟩ := hLb hv
      rwa [← hinj huv]
  obtain ⟨φ, hφ, hφi, -, hφb, hφr⟩ := Manifold.exists_isLocalDiffeomorph_smul (n := n) hr hrb
  refine ⟨i ∘ φ, fun v => .comp _ _ (hφ v) (hi _), hinj.comp hφi, fun v => ⟨_, hφb v, rfl⟩,
    fun x hx => ?_⟩
  obtain ⟨v, -, rfl⟩ := hLb hx
  have h : r⁻¹ • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (inv_mul_le_one₀ hr).2 (mem_ball_zero_iff.1 (hLr hx)).le
  exact ⟨_, h, by rw [comp_apply, hφr _ h, smul_inv_smul₀ hr.ne']⟩

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-- The closed unit ball of an embedded space is squeezed into a neighbourhood of its centre by a
diffeomorphism which is fixed away from a compact set of the space. -/
theorem exists_diffeomorph_squeeze (hi : IsLocalDiffeomorph (𝓡 n) I ∞ i) (hinj : Injective i)
    {O : Set M} (hO : O ∈ 𝓝 (i 0)) :
    ∃ g : M ≃ₘ^∞⟮I, I⟯ M, (∀ o : Manifold.Orientation I M, o.Preserves o g) ∧
      (∃ C, IsCompact C ∧ ∀ x ∉ i '' C, g x = x) ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g (i v) ∈ O := by
  obtain ⟨δ, hδ, hδO⟩ := nhds_basis_closedBall.mem_iff.1 (hi.contMDiff.continuous.continuousAt hO)
  have hd (x : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin n) => δ • v) x =
      δ • ContinuousLinearMap.id ℝ _ := ((hasFDerivAt_id x).const_smul δ).fderiv
  obtain ⟨ρ, C, hC, hρC, hρ⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball
    (f := fun v : EuclideanSpace ℝ (Fin n) => δ • v) isOpen_univ (subset_univ _)
    (contDiff_id.const_smul δ).contDiffOn (smul_right_injective _ hδ.ne').injOn
    (fun x _ => by
      rw [hd]
      exact ⟨smul_right_injective _ hδ.ne', fun y => ⟨δ⁻¹ • y, smul_inv_smul₀ hδ.ne' y⟩⟩)
    (by
      rw [hd]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hδ _)
  obtain ⟨g, hg, hgi, hgC⟩ := Manifold.exists_diffeomorph_extend_ball hi hinj ρ hC hρC
  refine ⟨g, hg, ⟨C, hC, hgC⟩, fun v hv => ?_⟩
  rw [hgi, hρ v hv]
  refine hδO ?_
  rw [mem_closedBall_zero_iff] at hv ⊢
  rw [norm_smul, Real.norm_of_nonneg hδ.le]
  exact mul_le_of_le_one_right hδ.le hv

end Balls

open InstantonWeb (ThreeSphere)

/-- Any two points of the three-sphere are moved to any two points by a diffeomorphism. -/
theorem exists_diffeomorph_apply_eq_apply_eq {a b p q : ThreeSphere} (hab : b ≠ a) (hpq : q ≠ p) :
    ∃ g : ThreeSphere ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere,
      (∀ o : Manifold.Orientation (𝓡 3) ThreeSphere, o.Preserves o g) ∧ g a = p ∧ g b = q := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have := Manifold.connectedSpace_sphere 3
  have h (p : ThreeSphere) := (Manifold.isConnected_compl_singleton_sphere 3 p).isPreconnected
  obtain ⟨f, hf, hfo, -⟩ := Manifold.exists_diffeomorph_apply_eq_compactlySupported
    (I := 𝓡 3) isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (mem_univ a) (mem_univ p)
  obtain ⟨g, hg, hgo, C, -, hC, hgC⟩ := Manifold.exists_diffeomorph_apply_eq_compactlySupported
    (I := 𝓡 3) (isOpen_compl_singleton (x := p)) (h p)
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (a := f b) (b := q)
        (fun hb => hab (f.injective (hb.trans hf.symm))) hpq
  refine ⟨f.trans g, fun o => (hgo o).comp (hfo o) (g.contMDiff.mdifferentiable (by simp))
    (f.contMDiff.mdifferentiable (by simp)), ?_, hg⟩
  exact (congrArg g hf).trans (hgC p fun hp => hC hp rfl)

/-- **Split sets can be moved** into two given open sets. -/
theorem exists_diffeomorph_of_split {K : Set ThreeSphere} (hK : IsClosed K)
    {Φ : OpenPartialHomeomorph ThreeSphere Space} (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target) (ht : Φ.target = univ)
    (hd : Disjoint (Φ.symm '' sphere 0 1) K) {O₁ O₂ : Set ThreeSphere} (h₁ : IsOpen O₁)
    (h₁' : O₁.Nonempty) (h₂ : IsOpen O₂) (h₂' : O₂.Nonempty) (hO : Disjoint O₁ O₂) :
    ∃ g : ThreeSphere ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
      g '' (K ∩ Φ.symm '' ball 0 1) ⊆ O₁ ∧ g '' (K ∩ (Φ.symm '' closedBall 0 1)ᶜ) ⊆ O₂ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨p, hp⟩ := h₁'
  obtain ⟨q, hq⟩ := h₂'
  have hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ.symm := fun v =>
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn Φ.symm hΦ' (by simpa using hΦ)
      (show v ∈ Φ.target from ht ▸ mem_univ v)
  have hinj : Injective Φ.symm := injOn_univ.1 (ht ▸ Φ.symm.injOn)
  have hb : Φ.symm '' closedBall 0 1 = Φ.symm '' ball 0 1 ∪ Φ.symm '' sphere 0 1 := by
    rw [← image_union, ball_union_sphere]
  have hK₁ : IsClosed (K ∩ Φ.symm '' ball 0 1) := by
    have h : K ∩ Φ.symm '' ball 0 1 = K ∩ Φ.symm '' closedBall 0 1 := by
      rw [hb, inter_union_distrib_left, hd.symm.inter_eq, union_empty]
    rw [h]
    exact hK.inter ((isCompact_closedBall 0 1).image hi.contMDiff.continuous).isClosed
  have hK₂ : IsClosed (K ∩ (Φ.symm '' closedBall 0 1)ᶜ) := by
    have h : K ∩ (Φ.symm '' closedBall 0 1)ᶜ = K ∩ (Φ.symm '' ball 0 1)ᶜ := by
      rw [hb, compl_union, ← inter_assoc]
      exact inter_eq_left.2 fun x hx h => disjoint_left.1 hd h hx.1
    rw [h]
    exact hK.inter (hi.isOpenMap _ isOpen_ball).isClosed_compl
  obtain ⟨i, hi, hii, hib, hiK⟩ :=
    exists_isLocalDiffeomorph_of_subset_image_ball hi hinj one_pos hK₁ inter_subset_right
  have hib' (v) : i v ∈ Φ.symm '' closedBall 0 1 := image_mono ball_subset_closedBall (hib v)
  let e := Manifold.sphereBall (n := 3) (i 0)
  have he := Manifold.isLocalDiffeomorph_sphereBall (n := 3) (i 0)
  have hei := Manifold.injective_sphereBall (n := 3) (i 0)
  have her (v) : e v ≠ i 0 := (Manifold.range_sphereBall (n := 3) (i 0)).le (mem_range_self v)
  have heK : K ∩ (Φ.symm '' closedBall 0 1)ᶜ ⊆ range e := fun x hx =>
    (Manifold.range_sphereBall (n := 3) (i 0)).ge fun h => hx.2 (h ▸ hib' 0)
  obtain ⟨b, hb0, hbK⟩ := ((IsOpenEmbedding.of_continuous_injective_isOpenMap
    he.contMDiff.continuous hei he.isOpenMap).isInducing.isCompact_preimage' hK₂.isCompact
      heK).isBounded.subset_ball_lt 0 0
  obtain ⟨j, hj, hji, hjb, hjK⟩ :=
    exists_isLocalDiffeomorph_of_subset_image_ball he hei hb0 hK₂ fun x hx => by
      obtain ⟨v, rfl⟩ := heK hx
      exact mem_image_of_mem _ (hbK hx)
  have hjr (v) : j v ≠ i 0 := by
    obtain ⟨u, -, hu⟩ := hjb v
    exact hu ▸ her u
  obtain ⟨f, hf, hfp, hfq⟩ := exists_diffeomorph_apply_eq_apply_eq (hjr 0)
    fun h : q = p => disjoint_left.1 hO hp (h ▸ hq)
  obtain ⟨g₂, hg₂, ⟨C₂, hC₂, hgC₂⟩, hgO₂⟩ := exists_diffeomorph_squeeze hj hji (O := f ⁻¹' O₂)
    ((h₂.preimage f.continuous).mem_nhds (show f (j 0) ∈ O₂ from hfq ▸ hq))
  obtain ⟨g₁, hg₁, ⟨C₁, -, hgC₁⟩, hgO₁⟩ :=
    exists_diffeomorph_squeeze hi hii (O := f ⁻¹' O₁ ∩ (j '' C₂)ᶜ) (Filter.inter_mem
      ((h₁.preimage f.continuous).mem_nhds (show f (i 0) ∈ O₁ from hfp ▸ hp))
      ((hC₂.image hj.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨v, _, hv⟩ => hjr v hv))
  refine ⟨(g₁.trans g₂).trans f, ?_, ?_, ?_⟩
  · have hg {g : ThreeSphere ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere} := g.contMDiff.mdifferentiable (by simp)
    exact (hf _).comp ((hg₂ _).comp (hg₁ _) hg hg) hg hg
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hiK hx
    have h := hgO₁ v hv
    show f (g₂ (g₁ (i v))) ∈ O₁
    rw [hgC₂ _ h.2]
    exact h.1
  · rintro _ ⟨x, hx, rfl⟩
    show f (g₂ (g₁ x)) ∈ O₂
    rw [hgC₁ x fun ⟨u, _, hu⟩ => hx.2 (hu ▸ hib' u)]
    obtain ⟨v, hv, rfl⟩ := hjK hx
    exact hgO₂ v hv

end FurtherProofs.TightWeb
