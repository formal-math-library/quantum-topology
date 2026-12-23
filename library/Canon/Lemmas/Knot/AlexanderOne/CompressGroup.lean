/-
The group of the complement of a surface compressed along several tubes.
-/
import Canon.Lemmas.Knot.AlexanderOne.CompressModel
import Canon.Lemmas.Knot.AlexanderOne.DiscNegligible

/-!
# The group of the complement after compressing along several tubes

Compressing a closed set along finitely many tubes with disjoint targets gives a set whose
complement has the fundamental group of the complement of the set and the core discs.  The proof
compresses one tube at a time.

## Main results

* `TopManifold.Compression.compressedGroup_fin`
-/

open Set Metric Topology

namespace TopManifold.Compression

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The sets of the model, written as products. -/
theorem modelBand_eq_prod : modelBand =
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := by
  ext p
  simp [modelBand]

/-- The caps of the model, written as a product. -/
theorem modelCaps_eq_prod : modelCaps =
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (({-1, 1} : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
  ext p
  simp [modelCaps, or_comm]

/-- The annulus of the model, written as a product. -/
theorem modelAnnulus_eq_prod : modelAnnulus =
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (univ ×ˢ ({0} : Set ℝ)) := by
  ext p
  simp [modelAnnulus]

omit [T2Space M] in
/-- A tube meets its surface in the image of the annulus. -/
theorem IsTube.target_inter {e : OpenPartialHomeomorph Coords M} {F : Set M} (he : IsTube e F) :
    e.target ∩ F = e '' modelAnnulus := by
  ext x
  constructor
  · rintro ⟨hx, hxF⟩
    have hp : e.symm x ∈ tubeDomain := he.source_eq ▸ e.map_target hx
    exact ⟨e.symm x, (he.mem_iff _ hp).1 (by rwa [e.right_inv hx]), e.right_inv hx⟩
  · rintro ⟨p, hp, rfl⟩
    have hpT : p ∈ tubeDomain := mem_tubeDomain_iff.2 (by linarith [hp.1])
    exact ⟨e.map_source (he.source_eq.symm ▸ hpT), (he.mem_iff p hpT).2 hp⟩

/-- The core disc `D² × 0 × 0` lies in the tube domain. -/
theorem core_subset_tubeDomain :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ)) ⊆
      tubeDomain := fun _ hp =>
  mem_tubeDomain_iff.2 (by linarith [mem_closedBall_zero_iff.1 hp.1])

/-- **The group of the complement after compressing.**  Let `e` be finitely many tubes of a closed
set `F` with disjoint targets.  The complement of `F` and all core discs is path connected if and
only if the complement of the compressed set is, and then their groups are isomorphic. -/
theorem compressedGroup_fin : ∀ (g : ℕ) {F : Set M} (e : Fin g → OpenPartialHomeomorph Coords M),
    IsClosed F → (∀ i, IsTube (e i) F) →
    (Pairwise fun i j => Disjoint (e i).target (e j).target) →
    (IsPathConnected
        (F ∪ ⋃ i, e i '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ ↔
      IsPathConnected (compressed e F)ᶜ) ∧
    (IsPathConnected
        (F ∪ ⋃ i, e i '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ →
      ∀ (x : ((F ∪ ⋃ i, e i '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ : Set M))
        (y : ((compressed e F)ᶜ : Set M)),
        Nonempty (FundamentalGroup _ x ≃* FundamentalGroup _ y)) := by
  intro g
  induction g with
  | zero =>
    intro F e _ _ _
    have h1 : compressed e F = F := by simp [compressed, iUnion_of_empty]
    have h2 : (F ∪ ⋃ i, e i '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ)))) = F := by
      simp [iUnion_of_empty]
    rw [h1, h2]
    refine ⟨Iff.rfl, fun h x y => ?_⟩
    have := isPathConnected_iff_pathConnectedSpace.1 h
    exact ⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y⟩
  | succ n ih =>
    intro F e hF he hd
    set core := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))
      with hcore
    set R := ⋃ i : Fin n, e i.succ '' core with hR
    have hsubT : ∀ i, ∀ A ⊆ tubeDomain, e i '' A ⊆ (e i).target := fun i A hA =>
      (he i).image_subset_target hA
    have hRc : IsClosed R := isClosed_iUnion_of_finite fun i =>
      ((he i.succ).isCompact_image ((isCompact_closedBall _ _).prod
        (isCompact_singleton.prod isCompact_singleton)) core_subset_tubeDomain).isClosed
    have hRd : Disjoint (e 0).target R := disjoint_iUnion_right.2 fun i =>
      (hd (Fin.succ_ne_zero i).symm).mono_right (hsubT _ _ core_subset_tubeDomain)
    have hbT : modelBand ⊆ tubeDomain := modelBand_subset_modelSlab.trans modelSlab_subset_tubeDomain
    have hcT : modelCaps ⊆ tubeDomain := modelCaps_subset_modelSlab.trans modelSlab_subset_tubeDomain
    have hband_d : Disjoint (e 0 '' modelBand) R := hRd.mono_left (hsubT 0 _ hbT)
    -- the first tube
    have hstep := Knot.AlexanderOne.compressedGroup (e 0) ((he 0).source_eq.trans (by simp [tubeDomain])) (hF.union hRc) (by
      rw [inter_union_distrib_left, hRd.inter_eq, union_empty, (he 0).target_inter,
        modelAnnulus_eq_prod])
    dsimp only at hstep
    rw [← modelBand_eq_prod, ← modelCaps_eq_prod, ← hcore] at hstep
    set F₁ := (F \ e 0 '' modelBand) ∪ e 0 '' modelCaps with hF₁
    have hF₁eq : F₁ = compressed (fun _ : Fin 1 => e 0) F := by
      simp [hF₁, compressed, iUnion_const]
    have hF₁c : IsClosed F₁ := hF₁eq ▸ isClosed_compressed (fun _ => he 0) hF
    have hA : F ∪ ⋃ i, e i '' core = F ∪ R ∪ e 0 '' core := by
      rw [hR]
      ext x
      simp only [mem_union, mem_iUnion, Fin.exists_fin_succ]
      rw [or_comm (a := x ∈ e 0 '' core), or_assoc]
    have hB : ((F ∪ R) \ e 0 '' modelBand) ∪ e 0 '' modelCaps = F₁ ∪ R := by
      rw [union_sdiff_distrib, hband_d.symm.sdiff_eq_left, hF₁, union_right_comm]
    -- the remaining tubes are tubes of the first compression
    have he' : ∀ i : Fin n, IsTube (e i.succ) F₁ := fun i => ⟨(he i.succ).source_eq, fun p hp => by
      have hmem : e i.succ p ∈ (e i.succ).target :=
        (e i.succ).map_source ((he i.succ).source_eq.symm ▸ hp)
      have hnot : ∀ A ⊆ tubeDomain, e i.succ p ∉ e 0 '' A := fun A hA h =>
        disjoint_left.1 (hd (Fin.succ_ne_zero i)) hmem (hsubT 0 A hA h)
      rw [hF₁, ← (he i.succ).mem_iff p hp]
      simp [hnot _ hbT, hnot _ hcT]⟩
    have hd' : Pairwise fun i j : Fin n => Disjoint (e i.succ).target (e j.succ).target :=
      fun i j hij => hd fun h => hij (Fin.succ_injective _ h)
    have hrest := ih (fun i => e i.succ) hF₁c he' hd'
    have hC : compressed (fun i : Fin n => e i.succ) F₁ = compressed e F := by
      have hdj : ∀ i : Fin n, Disjoint (e 0 '' modelCaps) (e i.succ '' modelBand) := fun i =>
        (hd (Fin.succ_ne_zero i).symm).mono (hsubT 0 _ hcT) (hsubT _ _ hbT)
      ext x
      simp only [compressed, hF₁, mem_union, mem_sdiff, mem_iUnion, Fin.exists_fin_succ,
        not_exists, not_or]
      have h1 : x ∈ e 0 '' modelCaps → ∀ i : Fin n, x ∉ e i.succ '' modelBand := fun h i =>
        disjoint_left.1 (hdj i) h
      by_cases hc : x ∈ e 0 '' modelCaps
      · simp [hc, h1 hc]
      · simp [hc, and_assoc]
    rw [hB, ← hA] at hstep
    rw [hC] at hrest
    refine ⟨hstep.1.trans hrest.1, fun h x y => ?_⟩
    obtain ⟨z, hz⟩ := (hstep.1.1 h).nonempty
    obtain ⟨a⟩ := hstep.2 h x ⟨z, hz⟩
    obtain ⟨b⟩ := hrest.2 (hstep.1.1 h) ⟨z, hz⟩ y
    exact ⟨a.trans b⟩

end TopManifold.Compression
