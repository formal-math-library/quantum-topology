import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.SimplexCells
import Canon.Lemmas.FurtherNotions.LinkInvariance.BallSphereLink
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LocallyCube
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.Newman.Cells
import Canon.Lemmas.StatementNotions.PLCollar.Parts
import Canon.FurtherTheorems.TuraevShadow.Proofs.BoundaryPoints

/-!
# Newman's theorem

The closure of the complement of a ball in a sphere of the same dimension is a ball.  So the closure
of the complement of a manifold in a closed manifold of the same dimension is a manifold.

## Main results

* `PLTopology.isCombinatorialBall_restComplex`: Newman's theorem.
* `PLTopology.isLocallyCube_closure_diff`: complements of manifolds.
-/

open Set Geometry Canon Canon.Ends HandleCalculus PLBlob

namespace PLTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
  {T K : SimplicialComplex ℝ E}

/-- The closure of the complement of a manifold in a closed manifold is a manifold, if the
corresponding claim holds for balls in spheres of one dimension less. -/
theorem isCombinatorialManifoldWithBoundary_restComplex_of [DecidableEq E] (hT : T.faces.Finite)
    (hKT : K.faces ⊆ T.faces) (hTl : ∀ v ∈ T.vertices, (T.link {v}).IsCombinatorialSphere m)
    (hK : K.IsCombinatorialManifoldWithBoundary (m + 1))
    (ih : ∀ {T K : SimplicialComplex ℝ E}, T.faces.Finite → K.faces ⊆ T.faces →
      T.IsCombinatorialSphere m → K.IsCombinatorialBall m →
        (restComplex T K).IsCombinatorialBall m) :
    (restComplex T K).IsCombinatorialManifoldWithBoundary (m + 1) := by
  refine ⟨finite_restComplex hT, fun v hv ↦ ?_⟩
  have hvT : {v} ∈ T.faces := hv.1
  have hvl := hTl v hvT
  show ((restComplex T K).link {v}).IsCombinatorialSphere m ∨
    ((restComplex T K).link {v}).IsCombinatorialBall m
  by_cases hvK : {v} ∈ K.faces
  · rcases hK.2 v hvK with h | h
    · have hgerm {S : SimplicialComplex ℝ E} (hS : S.faces.Finite) (hvS : {v} ∈ S.faces)
          (h : (S.link {v}).IsCombinatorialSphere m) :
          SameGerm S.space v (univ : Set (Fin (m + 1) → ℝ)) 0 :=
        let ⟨_, hφ⟩ := (isCombinatorialSphere_iff_bijOn (finite_link hS _)).1 h
        exists_sameGerm_of_link hS hvS (.inl rfl) hφ
      have hvR := (restComplex T K).convexHull_subset_space hv
        (subset_convexHull ℝ _ (Finset.mem_singleton_self v))
      rw [space_restComplex hT hKT, mem_closure_diff_iff] at hvR
      exact absurd (mem_nhdsWithin_of_sameGerm_univ (biUnion_subset_biUnion_left hKT)
        (hgerm hK.1 hvK h) (hgerm hT hvT hvl)) hvR
    · rw [link_restComplex]
      exact .inr (ih (finite_link hT _)
        (fun s (hs : s ∈ (K.link {v}).faces) ↦ ⟨hKT hs.1, hs.2.1, hKT hs.2.2⟩) hvl h)
  · rw [link_restComplex, restComplex_of_faces_eq_empty (K := K.link {v})
      (eq_empty_of_forall_notMem fun s ⟨_, _, hs⟩ ↦ hvK
        (K.down_closed hs Finset.subset_union_left (Finset.singleton_nonempty v)))]
    exact .inl hvl

/-- **Newman's theorem**: the closure of the complement of a ball in a sphere of the same dimension
is a ball. -/
theorem isCombinatorialBall_restComplex (hT : T.faces.Finite) (hKT : K.faces ⊆ T.faces)
    (hTs : T.IsCombinatorialSphere m) (hKb : K.IsCombinatorialBall m) :
    (restComplex T K).IsCombinatorialBall m := by
  classical
  induction m generalizing T K with
  | zero =>
    obtain ⟨φ, hφ⟩ := (isCombinatorialSphere_iff_bijOn hT).1 hTs
    obtain ⟨χ, hχ⟩ := (isCombinatorialBall_iff_bijOn (hT.subset hKT)).1 hKb
    have hconst (z : Fin 1 → ℝ) : ∃ c : ℝ, z = fun _ ↦ c := ⟨z 0, eq_const_of_unique z⟩
    have hball : HandleCalculus.orthant 1 ∩ Metric.sphere (0 : Fin 1 → ℝ) 1 = {1} := by
      ext z
      obtain ⟨c, rfl⟩ := hconst z
      rw [mem_inter_iff, mem_sphere_zero_iff_norm, pi_norm_const, Real.norm_eq_abs]
      refine ⟨fun ⟨h, h'⟩ ↦ funext fun _ ↦ (abs_of_nonneg (h 0)).symm.trans h', fun h ↦ ?_⟩
      obtain rfl : c = 1 := congrFun h 0
      exact ⟨fun _ ↦ zero_le_one, abs_one⟩
    have hsphere {z w : Fin 1 → ℝ} (hz : z ∈ Metric.sphere 0 1) (hw : w ∈ Metric.sphere 0 1) :
        z = w ∨ z = -w := by
      obtain ⟨c, rfl⟩ := hconst z
      obtain ⟨d, rfl⟩ := hconst w
      rw [mem_sphere_zero_iff_norm, pi_norm_const, Real.norm_eq_abs] at hz hw
      exact (abs_eq_abs.1 (hz.trans hw.symm)).imp (fun h ↦ funext fun _ ↦ h)
        fun h ↦ funext fun _ ↦ h
    rw [hball] at hχ
    rw [univ_inter] at hφ
    obtain ⟨a, ha, ha1⟩ := hχ.bijOn.surjOn (mem_singleton 1)
    have haT : a ∈ T.space := biUnion_subset_biUnion_left hKT ha
    have hφa := hφ.bijOn.mapsTo haT
    obtain ⟨b, hb, hba⟩ := hφ.bijOn.surjOn (show -φ a ∈ Metric.sphere 0 1 by simpa using hφa)
    have hKa (x) (hx : x ∈ K.space) : x = a :=
      hχ.bijOn.injOn hx ha ((hχ.bijOn.mapsTo hx).trans ha1.symm)
    have hTK : T.space \ K.space = {b} := by
      refine eq_singleton_iff_unique_mem.2 ⟨⟨hb, fun h ↦ ?_⟩, fun x hx ↦ ?_⟩
      · rw [hKa b h, eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero]
          at hba
        simp [hba] at hφa
      · rcases hsphere (hφ.bijOn.mapsTo hx.1) hφa with h | h
        · exact absurd (hφ.bijOn.injOn hx.1 haT h ▸ ha) hx.2
        · exact hφ.bijOn.injOn hx.1 hb (h.trans hba.symm)
    have hR := space_restComplex hT hKT
    rw [hTK, closure_singleton] at hR
    refine (isCombinatorialBall_iff_bijOn (finite_restComplex hT)).2 ⟨fun _ ↦ 1,
      isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E 1) _, ?_⟩
    rw [hR, hball]
    exact bijOn_singleton.2 rfl
  | succ m ih =>
    have hK := hT.subset hKT
    have hsub : K.space ⊆ T.space := biUnion_subset_biUnion_left hKT
    have hTM := isCombinatorialManifoldWithBoundary_sphere_or_ball hT (.inl hTs)
    have hKM := isCombinatorialManifoldWithBoundary_sphere_or_ball hK (.inr hKb)
    have hRM := isCombinatorialManifoldWithBoundary_restComplex_of hT hKT
      (fun v hv ↦ FurtherNotions.LinkInvariance.isCombinatorialSphere_link hTs hv) hKM ih
    have hR := space_restComplex hT hKT
    obtain ⟨ψ, hψ⟩ := exists_bijOn_plSphere hT hTs
    have hb {S : SimplicialComplex ℝ E} (hS : S.IsCombinatorialManifoldWithBoundary (m + 1)) :
        plBoundary (m + 1) S.space = rimSet (m + 1) S.space :=
      FurtherTheorems.ShadowExistence.plBoundary_eq_boundarySet (isPLManifoldSet_space hS)
    have hTc (x) (hx : x ∈ T.space) :
        ∃ z, SameGerm T.space x (univ : Set (Fin (m + 1) → ℝ)) z := by
      refine exists_sameGerm_univ
        ((isCombinatorialManifoldWithBoundary_iff_isLocallyCube hT).1 hTM x hx) hx ?_
      rw [← hb hTM, plBoundary_eq_empty_of_plSphere hψ]
      exact notMem_empty x
    have hKc := (isCombinatorialManifoldWithBoundary_iff_isLocallyCube hK).1 hKM
    have hRb := inter_eq_rimSet_closure (k := m + 1) hTc (isClosed_space hT) hsub
      (isClosed_space hK) hKc
      ((isCombinatorialManifoldWithBoundary_iff_isLocallyCube hRM.1).1 hRM) hR
    have hKb' := inter_eq_rimSet (k := m + 1) hTc hsub hKc hR
    have hP := ShadowRow.isPLCell_of_isCombinatorialBall hK hKb
    rw [← hP.plBoundary_eq, hb hKM, ← hKb', hRb, ← hb hRM] at hP
    have hunion : (restComplex T K).space ∪ K.space = T.space := by
      rw [hR]
      exact Subset.antisymm (union_subset (closure_minimal sdiff_subset (isClosed_space hT)) hsub)
        fun x hx ↦ (em (x ∈ K.space)).symm.imp_left fun h ↦ subset_closure ⟨hx, h⟩
    have hcell := isPLCell_of_union hRM.1 (isPLManifoldSet_space hRM) hP
      (by rw [hb hRM, ← hRb, inter_comm]) (hunion.symm ▸ hψ)
    obtain ⟨j, p, -, hp, -⟩ := hcell.exists_chart
    obtain ⟨i, hi, -⟩ := ShadowRow.isPLCell_faceComplex m
    exact (isCombinatorialBall_iff hRM.1).2 ⟨_, hi.comp hp⟩

/-- The closure of the complement of a compact manifold in a closed manifold of the same dimension
is a manifold. -/
theorem isLocallyCube_closure_diff {k : ℕ} {N Y : Set E} (hNc : IsCompact N)
    (hN : ∀ x ∈ N, ∃ z, SameGerm N x (univ : Set (Fin k → ℝ)) z) (hYN : Y ⊆ N) (hYc : IsCompact Y)
    (hY : ∀ x ∈ Y, IsLocallyCube k Y x) :
    ∀ x ∈ closure (N \ Y), IsLocallyCube k (closure (N \ Y)) x := by
  classical
  have hN' (x) (hx : x ∈ N) : IsPLManifoldAt k N x :=
    let ⟨_, hz⟩ := hN x hx
    (isPLManifoldAt_model (.inl rfl) trivial).of_sameGerm hz
  obtain ⟨S, hS, rfl⟩ := isCompactPolyhedron_of_isLocallyCube hNc
    fun x hx ↦ (isLocallyCube_iff hx).2 (hN' x hx)
  obtain ⟨L, hL, rfl⟩ := isCompactPolyhedron_of_isLocallyCube hYc hY
  obtain ⟨T, hT, hTS, -, hTL⟩ := GluingSpines.exists_subdivision_restrict hS hL hYN
  have hKT : (GluingSpines.restrict T L.space).faces ⊆ T.faces := fun _ h ↦ h.1
  generalize GluingSpines.restrict T L.space = K at hTL hKT
  rw [← hTL.space_eq] at hY ⊢
  rw [← hTS.space_eq] at hN hN' ⊢
  rw [← space_restComplex hT hKT]
  refine (isCombinatorialManifoldWithBoundary_iff_isLocallyCube (finite_restComplex hT)).1 ?_
  cases k with
  | zero =>
    refine ⟨finite_restComplex hT, fun v hv ↦ subset_eq_empty (fun s hs ↦ ?_)
      (((isCombinatorialManifoldWithBoundary_iff hT).2 hN').2 v hv.1)⟩
    exact ⟨hs.1.1, hs.2.1, hs.2.2.1⟩
  | succ m =>
    refine isCombinatorialManifoldWithBoundary_restComplex_of hT hKT (fun v hv ↦ ?_)
      ((isCombinatorialManifoldWithBoundary_iff_isLocallyCube (hT.subset hKT)).2 hY)
      isCombinatorialBall_restComplex
    obtain ⟨z, hz⟩ := hN v (T.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp)))
    have hz0 : SameGerm (univ : Set (Fin (m + 1) → ℝ)) z (univ : Set (Fin (m + 1) → ℝ)) 0 :=
      ⟨fun w ↦ w - z, fun w ↦ w + z, .of_affine trivial (sub_self z)
        ⟨univ, Filter.univ_mem, isPLOn_continuousAffineMap
          (ContinuousAffineMap.id ℝ _ - ContinuousAffineMap.const ℝ _ z) _⟩
        ⟨univ, Filter.univ_mem, isPLOn_continuousAffineMap
          (ContinuousAffineMap.id ℝ _ + ContinuousAffineMap.const ℝ _ z) _⟩
        (.of_forall fun w _ ↦ ⟨trivial, sub_add_cancel w z⟩)
        (.of_forall fun w _ ↦ ⟨trivial, add_sub_cancel_right w z⟩)⟩
    exact (isCombinatorialSphere_iff_bijOn (finite_link hT {v})).2
      (exists_link_of_sameGerm hT hv (.inl rfl) (hz.trans hz0))

end PLTopology
