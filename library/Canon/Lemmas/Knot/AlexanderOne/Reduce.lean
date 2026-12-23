/-
From negligible framed discs to a slice disc with infinite cyclic group.
-/
import Canon.Lemmas.Knot.AlexanderOne.CompressGroup
import Canon.TopManifold.SliceDisc

/-!
# Slice discs from negligible framed discs

Let `F` be a proper surface of a 4-manifold whose complement is path connected with infinite
cyclic fundamental group, and let finitely many tubes of `F` with disjoint targets have meridian
circles that are null-homotopic away from `F` and all core discs.  Then the core discs are
negligible, and if compressing `F` along the tubes gives a disc, this disc is a slice disc whose
complement has infinite cyclic fundamental group.

## Main results

* `TopManifold.Compression.negligible_fin`
* `TopManifold.Compression.exists_sliceDisc_pi_one_int_of_tubes`
-/

open Set Metric Topology

namespace TopManifold.Compression

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Removing the core disc of one tube keeps the complement path connected. -/
theorem isPathConnected_compl_union_core {F : Set M} {e : OpenPartialHomeomorph Coords M}
    (he : IsTube e F) (hF : IsClosed F) (hFc : IsPathConnected Fᶜ) :
    IsPathConnected (F ∪ e '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ := by
  set D := e '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ)))
    with hD
  set P : Set Coords := ball 0 1 ×ˢ univ with hP
  set P₀ : Set Coords := ball 0 1 ×ˢ {(0 : ℝ × ℝ)}ᶜ with hP₀
  have hPT : P ⊆ tubeDomain := fun p hp =>
    mem_tubeDomain_iff.2 (by linarith [mem_ball_zero_iff.1 hp.1])
  have hPs : P ⊆ e.source := he.source_eq.symm ▸ hPT
  have hDc : IsClosed D := (he.isCompact_image ((isCompact_closedBall _ _).prod
    (isCompact_singleton.prod isCompact_singleton)) core_subset_tubeDomain).isClosed
  have hVo : IsOpen (e '' P) :=
    e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_univ) hPs
  have hPF : ∀ p ∈ P, e p ∉ F := fun p hp h =>
    (ne_of_lt (mem_ball_zero_iff.1 hp.1)) ((he.mem_iff p (hPT hp)).1 h).1
  have hW : (F ∪ D)ᶜ ∩ e '' P = e '' P₀ := by
    ext a
    constructor
    · rintro ⟨ha, p, hp, rfl⟩
      refine ⟨p, ⟨hp.1, fun h => ha (Or.inr ⟨p, ?_, rfl⟩)⟩, rfl⟩
      rw [mem_singleton_iff] at h
      exact ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hp.1).le, congrArg Prod.fst h,
        congrArg Prod.snd h⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, p, ⟨hp.1, mem_univ _⟩, rfl⟩
      rintro (h | ⟨q, hq, hqe⟩)
      · exact hPF p ⟨hp.1, mem_univ _⟩ h
      · rw [← e.injOn (he.source_eq.symm ▸ core_subset_tubeDomain hq)
          (hPs ⟨hp.1, mem_univ _⟩) hqe] at hp
        exact hp.2 (Prod.ext hq.2.1 hq.2.2)
  have hP₀c : IsPathConnected (e '' P₀) := by
    refine IsPathConnected.image' ?_ (e.continuousOn.mono fun p hp => hPs ⟨hp.1, mem_univ _⟩)
    exact ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
      ⟨0, mem_ball_self one_pos⟩).prod
      (isPathConnected_compl_singleton_of_one_lt_rank (by rw [← Module.finrank_eq_rank]; simp) 0)
  have : PathConnectedSpace ↥Fᶜ := isPathConnected_iff_pathConnectedSpace.1 hFc
  have hsub : (F ∪ D)ᶜ ⊆ Fᶜ := compl_subset_compl.2 subset_union_left
  have h := HandleCalculus.isPathConnected_left_of_union (X := ↥Fᶜ)
    (U := Subtype.val ⁻¹' (F ∪ D)ᶜ) (V := Subtype.val ⁻¹' (e '' P))
    ((hF.union hDc).isOpen_compl.preimage continuous_subtype_val)
    (hVo.preimage continuous_subtype_val) (eq_univ_of_forall fun ⟨a, ha⟩ => by
      by_cases haD : a ∈ D
      · obtain ⟨p, hp, rfl⟩ := haD
        refine Or.inr ⟨p, ⟨mem_ball_zero_iff.2 ?_, mem_univ _⟩, rfl⟩
        refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hp.1) fun h => ha ?_
        exact (he.mem_iff p (core_subset_tubeDomain hp)).2 ⟨h, hp.2.2⟩
      · exact Or.inl fun h => h.elim ha haD) (by
      rw [← preimage_inter]
      refine IsInducing.subtypeVal.isPathConnected_iff.2 ?_
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 (inter_subset_left.trans hsub), hW])
  have h' := IsInducing.subtypeVal.isPathConnected_iff.1 h
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hsub] at h'

/-- **Core discs with null-homotopic meridians are negligible, all at once.**  If `Fᶜ` is path
connected and the meridian of every core disc is null-homotopic away from `F` and all core discs,
then that complement is path connected and has the fundamental group of `Fᶜ`. -/
theorem negligible_fin : ∀ (g : ℕ) {F : Set M} (e : Fin g → OpenPartialHomeomorph Coords M),
    IsClosed F → (∀ i, IsTube (e i) F) →
    (Pairwise fun i j => Disjoint (e i).target (e j).target) → IsPathConnected Fᶜ →
    (∀ i, ∃ m : C(Circle,
        ((F ∪ ⋃ j, e j '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ : Set M)),
      (∀ z : Circle, (m z : M) = e i (0, (z : ℂ).re, (z : ℂ).im)) ∧ m.Nullhomotopic) →
    IsPathConnected (F ∪ ⋃ j, e j '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ ∧
      ∀ (x : ((F ∪ ⋃ j, e j '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ : Set M))
        (y : (Fᶜ : Set M)), Nonempty (FundamentalGroup _ x ≃* FundamentalGroup _ y) := by
  intro g
  induction g with
  | zero =>
    intro F e _ _ _ hFc _
    have h : (F ∪ ⋃ j, e j '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ)))) = F := by
      simp [iUnion_of_empty]
    rw [h]
    refine ⟨hFc, fun x y => ?_⟩
    have := isPathConnected_iff_pathConnectedSpace.1 hFc
    exact ⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y⟩
  | succ n ih =>
    intro F e hF he hd hFc hm
    set core := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))
      with hcore
    set F₁ := F ∪ e 0 '' core with hF₁
    have hcoreT : ∀ i, e i '' core ⊆ (e i).target := fun i =>
      (he i).image_subset_target core_subset_tubeDomain
    have hF₁c : IsClosed F₁ := hF.union ((he 0).isCompact_image ((isCompact_closedBall _ _).prod
      (isCompact_singleton.prod isCompact_singleton)) core_subset_tubeDomain).isClosed
    have hpc₁ : IsPathConnected F₁ᶜ := isPathConnected_compl_union_core (he 0) hF hFc
    have he₁ : ∀ i : Fin n, IsTube (e i.succ) F₁ := fun i =>
      ⟨(he i.succ).source_eq, fun p hp => by
        have hno : e i.succ p ∉ e 0 '' core := fun h => disjoint_left.1 (hd (Fin.succ_ne_zero i))
          ((e i.succ).map_source ((he i.succ).source_eq.symm ▸ hp)) (hcoreT 0 h)
        rw [hF₁, ← (he i.succ).mem_iff p hp, mem_union, or_iff_left hno]⟩
    have hall : F₁ ∪ ⋃ j : Fin n, e j.succ '' core = F ∪ ⋃ j, e j '' core := by
      ext x
      simp only [hF₁, mem_union, mem_iUnion, Fin.exists_fin_succ, or_assoc]
    have hd₁ : Pairwise fun i j : Fin n => Disjoint (e i.succ).target (e j.succ).target :=
      fun i j hij => hd fun h => hij (Fin.succ_injective _ h)
    have hrest := ih (fun i => e i.succ) hF₁c he₁ hd₁ hpc₁ (fun i => by
      rw [hall]
      exact hm i.succ)
    rw [hall] at hrest
    obtain ⟨m, hm0, hmnull⟩ := hm 0
    have hsub : (F ∪ ⋃ j, e j '' core)ᶜ ⊆ F₁ᶜ := compl_subset_compl.2
      (union_subset_union_right F (subset_iUnion (fun j => e j '' core) 0))
    obtain ⟨-, hbij⟩ := Knot.AlexanderOne.bijective_map_inclusion_of_meridian (e 0)
      ((he 0).source_eq.trans (by simp [tubeDomain])) hF
      ((he 0).target_inter.trans (by rw [modelAnnulus_eq_prod])) hpc₁
      ((ContinuousMap.inclusion hsub).comp m) hm0 (hmnull.comp_right _)
    refine ⟨hrest.1, fun x y => ?_⟩
    obtain ⟨z, hz⟩ := hpc₁.nonempty
    obtain ⟨a⟩ := hrest.2 x ⟨z, hz⟩
    have := isPathConnected_iff_pathConnectedSpace.1 hFc
    exact ⟨(a.trans (MulEquiv.ofBijective _ (hbij ⟨z, hz⟩))).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ y)⟩

/-- **A slice disc with infinite cyclic group from framed discs.**  Let `F` be a proper surface
whose complement is path connected with infinite cyclic fundamental group, and `e` finitely many
tubes of `F` with disjoint targets whose meridians are null-homotopic away from `F` and the core
discs.  If the compressed surface is a disc bounded by `C`, it is a slice disc with path connected
complement of infinite cyclic fundamental group. -/
theorem exists_sliceDisc_pi_one_int_of_tubes {g : ℕ} {F C : Set M}
    (e : Fin g → OpenPartialHomeomorph Coords M) (hF : IsProperSubmanifold 4 2 F)
    (he : ∀ i, IsTube (e i) F) (hd : Pairwise fun i j => Disjoint (e i).target (e j).target)
    (hFc : IsPathConnected Fᶜ)
    (hπ : ∀ y : (Fᶜ : Set M), Nonempty (FundamentalGroup _ y ≃* Multiplicative ℤ))
    (hm : ∀ i, ∃ m : C(Circle,
        ((F ∪ ⋃ j, e j '' (closedBall 0 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))ᶜ : Set M)),
      (∀ z : Circle, (m z : M) = e i (0, (z : ℂ).re, (z : ℂ).im)) ∧ m.Nullhomotopic)
    (hdisc : ∃ h : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ compressed e F,
      (fun p => ((h p : compressed e F) : M)) ''
        {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} = C) :
    ∃ D : Set M, IsSliceDisc D C ∧ PathConnectedSpace ↥Dᶜ ∧
      ∀ x : ↥Dᶜ, Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ) := by
  obtain ⟨hA, hAπ⟩ := negligible_fin g e hF.2.1 he hd hFc hm
  obtain ⟨hiff, hiso⟩ := compressedGroup_fin g e hF.2.1 he hd
  refine ⟨compressed e F, ⟨isProperSubmanifold_compressed he hd hF, hdisc⟩,
    isPathConnected_iff_pathConnectedSpace.1 (hiff.1 hA), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨z, hz⟩ := hFc.nonempty
  obtain ⟨a⟩ := hiso hA ⟨x, hx⟩ y
  obtain ⟨b⟩ := hAπ ⟨x, hx⟩ ⟨z, hz⟩
  obtain ⟨c⟩ := hπ ⟨z, hz⟩
  exact ⟨a.symm.trans (b.trans c)⟩

end TopManifold.Compression
