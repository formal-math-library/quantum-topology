import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.Newman.Complement
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Raised

/-!
# Complements of cells in spheres

A manifold that forms a sphere together with a cell, attached along the whole boundary, is a cell.
The cell is replaced by a cone over the boundary of the manifold.  What lies below a small height is
the complement of a neighbourhood of a point of the sphere, a cell.  It is the manifold with a
collar, which is pushed into the manifold.

## Main results

* `PLTopology.isPLCell_of_union`.
-/

open Set Geometry Canon Canon.Ends HandleCalculus

namespace PLTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

/-- The boundary of a triangulated manifold is a union of cells. -/
theorem isCellUnion_plBoundary {n : ℕ} [NeZero n] {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hM : IsPLManifoldSet n K.space) : IsCellUnion K (plBoundary n K.space) := by
  classical
  refine ⟨fun _ h ↦ h.1, fun s hs ⟨y, hy, hyA⟩ ↦ ?_⟩
  obtain ⟨t, ht, hyt, htA⟩ := exists_face_subset_plBoundary hK hM hyA
  exact (convexHull_mono (Finset.coe_subset.2 (face_subset_of_mem hs ht hy hyt))).trans htA

/-- If a manifold and a cell that meet in the boundary of both form a sphere, then the manifold is a
cell, too. -/
theorem isPLCell_of_union {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hM : IsPLManifoldSet (m + 1) K.space) {P : Set E}
    (hP : IsPLCell m P (plBoundary (m + 1) K.space))
    (hKP : K.space ∩ P ⊆ plBoundary (m + 1) K.space) {ψ : (Fin (m + 2) → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere (m + 1)) (K.space ∪ P)) :
    IsPLCell m K.space (plBoundary (m + 1) K.space) := by
  classical
  set A := plBoundary (m + 1) K.space
  set o : E × ℝ := ((0 : E), (1 : ℝ)) with ho
  have hAK : A ⊆ K.space := fun x hx ↦ hx.1
  have hAc : IsCompact A := hP.isCompact_boundary
  have hKc := isClosed_space hK
  obtain ⟨j, hj, hjA⟩ := id hP
  -- the cell is replaced by a cone
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : (Fin (m + 2) → ℝ) → E × ℝ,
      IsPiecewiseAffineBijOn ψ' (plSphere (m + 1)) (capped K.space A) := by
    have hflat (S : Set E) : IsPiecewiseAffineBijOn flatten S (flatten '' S) :=
      ⟨isPiecewiseAffineOn_continuousAffineMap flatten S, flatten_injective.injOn.bijOn_image⟩
    have h0 := zero_mem_plBall_sdiff m
    obtain ⟨g, hg, hgA, -⟩ := hP.exists_extend_cone (hflat A) (hj.bijOn.mapsTo h0.1)
      (fun h ↦ by
        rw [← hjA] at h
        obtain ⟨z, hz, hz0⟩ := h
        exact h0.2 (hj.bijOn.injOn (plSphere_subset_plBall m hz) h0.1 hz0 ▸ hz)) o
      fun y hy z hz s hs t ht h ↦ capCone_ray_unique hy hz hs h
    obtain ⟨k, hk, -⟩ := (hflat K.space).exists_union hKc hP.isCompact.isClosed hg
      (fun x hx ↦ (hgA (hKP hx)).symm) (by
        rintro _ ⟨⟨y, hy, rfl⟩, hy'⟩
        obtain ⟨z, hz, hzy⟩ := mem_image_of_mem_capCone hy' rfl
        exact ⟨z, ⟨hAK hz, hP.subset hz⟩, hzy⟩)
    exact ⟨k ∘ ψ, hk.comp hψ⟩
  -- the part below a small height is a cell
  obtain ⟨Q, hQ, hQs, -, hQv, -⟩ := exists_capComplex hK (isCellUnion_plBoundary hK hM)
  rw [← hQs] at hψ'
  have hmem {p : E × ℝ} : p ∈ Q.space ↔ (∃ y ∈ K.space, p = (y, 0)) ∨
      ∃ h ∈ Icc (0 : ℝ) 1, ∃ y ∈ A, p = ((1 - h) • y, h) := by
    rw [hQs, ← mem_capCone_iff]
    exact or_congr_left (exists_congr fun y ↦ and_congr_right fun _ ↦ eq_comm)
  have hQv' (v) (hv : {v} ∈ Q.faces) : v = o ∨ v.2 = 0 :=
    (hQv _ hv v (Finset.mem_singleton_self v)).imp_right fun ⟨_, _, a, _, h⟩ ↦ congrArg Prod.snd h
  have hoQ : {o} ∈ Q.faces := by
    obtain ⟨y, hy⟩ : A.Nonempty := hjA ▸ ⟨_, mem_image_of_mem j
      (show (fun _ ↦ (1 : ℝ)) ∈ plSphere m from ⟨fun _ ↦ by simp, 0, by simp⟩)⟩
    have ho : o ∈ Q.space := hmem.2 (.inr ⟨1, ⟨zero_le_one, le_rfl⟩, y, hy, by simp [ho]⟩)
    obtain ⟨w, hw, how⟩ := SimplicialComplex.mem_space_iff.1 ho
    refine Q.down_closed hw (Finset.singleton_subset_iff.2 ?_) (Finset.singleton_nonempty o)
    by_contra hne
    refine one_ne_zero (α := ℝ) (convexHull_min (fun p hp ↦ ?_)
      (convex_hyperplane (LinearMap.snd ℝ E ℝ).isLinear 0) how)
    exact (hQv' p (Q.down_closed hw (Finset.singleton_subset_iff.2 hp)
      (Finset.singleton_nonempty p))).resolve_left fun h ↦ hne (h ▸ hp)
  obtain ⟨θ₀, hθ₀, hθ⟩ := exists_derivedNhd_eq_raised hQ (fun p hp ↦ by
    rcases hmem.1 hp with ⟨y, -, rfl⟩ | ⟨h, hh, y, -, rfl⟩
    exacts [le_rfl, hh.1])
  obtain ⟨ε, hε, hpush⟩ := exists_collar_push hK hAc subset_rfl isOpen_univ (subset_univ A)
  obtain ⟨θ, h0, hle, h1, hθε⟩ : ∃ θ, 0 < θ ∧ θ ≤ θ₀ ∧ θ < 1 ∧ θ / (1 - θ) ≤ ε := by
    refine ⟨min θ₀ (min (1 / 2) (ε / 2)), by positivity, min_le_left _ _, ?_, ?_⟩
    · exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
    · have h2 : min θ₀ (min (1 / 2) (ε / 2)) ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : min θ₀ (min (1 / 2) (ε / 2)) ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  obtain ⟨e, he, hnhd⟩ := hθ θ h0 hle
  have hcell : ∃ B, IsPLCell m {p ∈ Q.space | p.2 ≤ θ} B := by
    rw [← hnhd, ← derivedNhd_congr (V := {o}ᶜ) fun v hv ↦ ?_]
    · exact ⟨_, (isPLCell_derivedNhd hQ hψ' he (.single hoQ)).2⟩
    · refine ⟨fun h ↦ (hQv' v hv).resolve_left h, ?_⟩
      rintro h rfl
      exact one_ne_zero (α := ℝ) h
  -- the cone becomes a collar, which is pushed into the manifold
  obtain ⟨B, hB⟩ := hcell
  obtain ⟨M, hM', hMs⟩ := hB.exists_complex
  rw [← hMs] at hB
  have hraise : IsPiecewiseAffineBijOn (vertexMap M fun p ↦ (1 - p.2)⁻¹ • p) M.space
      (raised K.space (A.indicator fun _ ↦ θ / (1 - θ))) := by
    have hlt {p : E × ℝ} (hp : p ∈ M.space) : 0 < 1 - p.2 := by
      rw [hMs] at hp
      linarith [hp.2]
    convert isPiecewiseAffineBijOn_projective hM' (q := fun p ↦ (1 - p.2)⁻¹ • p)
      (ContinuousAffineMap.const ℝ (E × ℝ) 1 -
        (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap) (ContinuousAffineMap.id ℝ (E × ℝ))
      (fun p hp ↦ hlt hp) (fun _ _ ↦ rfl) (fun p hp p' hp' h ↦ ?_) using 1
    · ext ⟨x, t⟩
      constructor
      · rintro ⟨hx, ht, htδ⟩
        by_cases hxA : x ∈ A
        · rw [indicator_of_mem hxA, le_div_iff₀ (by linarith)] at htδ
          have ht' : 0 < 1 + t := by linarith
          refine ⟨((1 - t / (1 + t)) • x, t / (1 + t)), ?_, ?_⟩
          · rw [hMs]
            have h : t / (1 + t) ≤ θ := (div_le_iff₀ ht').2 (by linarith)
            exact ⟨hmem.2 (.inr ⟨_, ⟨by positivity, by linarith⟩, x, hxA, rfl⟩), h⟩
          · have h : 1 - t / (1 + t) = (1 + t)⁻¹ := by field_simp; ring
            simp only [h, inv_inv, Prod.smul_mk, smul_smul, mul_inv_cancel₀ ht'.ne', one_smul,
              smul_eq_mul, mul_div_cancel₀ _ ht'.ne']
        · rw [indicator_of_notMem hxA] at htδ
          obtain rfl := le_antisymm htδ ht
          exact ⟨(x, 0), hMs ▸ ⟨hmem.2 (.inl ⟨x, hx, rfl⟩), h0.le⟩, by simp⟩
      · rintro ⟨p, hp, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have hp1 := hlt hp
        rw [hMs] at hp
        obtain ⟨hp, hpθ⟩ := hp
        rcases hmem.1 hp with ⟨y, hy, rfl⟩ | ⟨h, hh, y, hy, rfl⟩
        · simpa [raised, hy] using indicator_nonneg (fun _ _ ↦ by positivity) y
        · have hpθ : h ≤ θ := hpθ
          have hp1 : 0 < 1 - h := hp1
          simp only [raised, mem_ofPred_eq, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul,
            indicator_of_mem hy, smul_eq_mul]
          refine ⟨hAK hy, mul_nonneg (inv_nonneg.2 hp1.le) hh.1, ?_⟩
          rw [inv_mul_eq_div, div_le_div_iff₀ hp1 (by linarith)]
          nlinarith
    · have hp1 := hlt hp
      have hp1' := hlt hp'
      have h2 : (1 - p.2)⁻¹ * p.2 = (1 - p'.2)⁻¹ * p'.2 := congrArg Prod.snd h
      have h1 : (1 - p.2)⁻¹ • p.1 = (1 - p'.2)⁻¹ • p'.1 := congrArg Prod.fst h
      have h3 : p.2 = p'.2 := by
        field_simp at h2
        linarith
      rw [h3] at h1
      exact Prod.ext (smul_right_injective E (inv_ne_zero hp1'.ne') h1) h3
  have hθ' : 0 ≤ θ / (1 - θ) := div_nonneg h0.le (by linarith)
  obtain ⟨g, hg, -⟩ := hpush (A.indicator fun _ ↦ θ / (1 - θ))
    ⟨indicator_nonneg fun _ _ ↦ hθ', fun x hx ↦ indicator_of_notMem hx _,
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E _) A).congr
        fun x hx ↦ indicator_of_mem hx _⟩ fun x ↦ (indicator_le_self' (fun _ _ ↦ hθ') x).trans hθε
  have h := (hB.image hraise).image hg
  rwa [← h.plBoundary_eq] at h

end PLTopology
