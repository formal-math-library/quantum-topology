/-
Systems of disjoint essential curves of a surface, no two of them parallel.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Essential
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Completion
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.Existence
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.Checks.SurfaceCurves.Smoothing
import Canon.Lemmas.Manifold.InteriorPush

/-!
# Systems of curves

A system of curves of a compact oriented surface of negative Euler characteristic consists of
finitely many disjoint curves of the interior, essential there and no two of them parallel.  It is
a part of the curves of a decomposition into pairs of pants, which bounds the number of its curves
and gives the types of the pieces between them.

## Main definitions and results

* `FurtherTheorems.FibredClass.IsPantsSystem`.
* `FurtherTheorems.FibredClass.IsPantsSystem.exists_marking`, `isPantsSystem_of_subset_curves`: these
  are the parts of the decompositions.
* `FurtherTheorems.FibredClass.IsPantsSystem.exists_isOfType`: the types of the pieces.
-/

open scoped Manifold ContDiff
open Set Function Topology Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace FurtherTheorems.FibredClass

variable {S : Type*} [TopologicalSpace S]

/-- A homeomorphism carries the inner curves of a set to those of the image. -/
theorem isInnerCurve_image_homeomorph (p : S ≃ₜ S) {R c : Set S} (h : IsInnerCurve R c) :
    IsInnerCurve (p '' R) (p '' c) := by
  have h1 := isInnerCurve_image_val (h.2.image (p.image R))
  rwa [image_image, show (fun x : R => ((p.image R x : ↥(p '' R)) : S)) = p ∘ Subtype.val from rfl,
    image_comp, image_val_preimage h.1] at h1

/-- A homeomorphism carries compatible curves of a set to compatible curves of the image. -/
theorem compat_image_homeomorph (p : S ≃ₜ S) {R c d : Set S} (h : Compat R c d) :
    Compat (p '' R) (p '' c) (p '' d) := by
  refine ⟨(disjoint_image_iff p.injective).2 h.1, fun ⟨φ, hφ⟩ => h.2 ⟨p.symm ∘ φ,
    p.symm.isOpenEmbedding.comp hφ.isOpenEmbedding, ?_, ?_, ?_⟩⟩
  · rw [range_comp]
    refine (image_mono hφ.range_subset).trans ?_
    rw [← image_comp, p.symm_comp_self, image_id]
  · rw [image_comp, hφ.image_zero, ← image_comp, p.symm_comp_self, image_id]
  · rw [image_comp, hφ.image_one, ← image_comp, p.symm_comp_self, image_id]

variable [ChartedSpace (EuclideanHalfSpace 2) S] {𝒞 : Set (Set S)} {g n : ℕ}

/-- Finitely many disjoint simple closed curves of the interior of the surface, essential there and
no two of them parallel. -/
structure IsPantsSystem (𝒞 : Set (Set S)) : Prop where
  /-- There are finitely many curves. -/
  finite : 𝒞.Finite
  /-- The curves are essential in the interior. -/
  isInnerCurve : ∀ c ∈ 𝒞, IsInnerCurve ((𝓡∂ 2).interior S) c
  /-- The curves are disjoint and not parallel. -/
  compat : 𝒞.Pairwise (Compat ((𝓡∂ 2).interior S))

/-- A homeomorphism carries a system to a system. -/
theorem IsPantsSystem.image_homeomorph (h : IsPantsSystem 𝒞) (f : S ≃ₜ S) :
    IsPantsSystem (image f '' 𝒞) := by
  have hf : f '' (𝓡∂ 2).interior S = (𝓡∂ 2).interior S :=
    Brouwer.image_interior_of_homeomorph (𝓡∂ 2) (𝓡∂ 2) f
  refine ⟨h.finite.image _, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact (h.isInnerCurve c hc).image f hf
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd
    exact (h.compat hc hd fun e => hcd (e ▸ rfl)).image f hf

/-- A homeomorphism which permutes the curves permutes the pieces. -/
theorem isCutComponent_image_homeomorph (p : S ≃ₜ S) (hp : image p '' 𝒞 = 𝒞) {R : Set S}
    (hR : IsCutComponent (𝓡∂ 2) 𝒞 R) : IsCutComponent (𝓡∂ 2) 𝒞 (p '' R) := by
  have hr : p '' region (𝓡∂ 2) 𝒞 = region (𝓡∂ 2) 𝒞 := by
    have hb : p '' (𝓡∂ 2).boundary S = (𝓡∂ 2).boundary S := by
      rw [← ModelWithCorners.compl_interior, image_compl_eq p.bijective,
        Brouwer.image_interior_of_homeomorph (𝓡∂ 2) (𝓡∂ 2) p]
    rw [region, image_compl_eq p.bijective, image_union, hb, image_sUnion, hp]
  obtain ⟨x, hx, rfl⟩ := hR
  refine ⟨p x, hr.subset (mem_image_of_mem p hx), ?_⟩
  rw [p.image_connectedComponentIn hx]
  exact congrArg (connectedComponentIn · (p x)) hr

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- A system is a part of a decomposition into pairs of pants. -/
theorem IsPantsSystem.exists_marking (h : IsPantsSystem 𝒞) (X : ESurface (𝓡∂ 2) S)
    (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) : ∃ M : Marking X, 𝒞 ⊆ M.curves := by
  obtain ⟨M, -⟩ := exists_isStandard X hS hgn
  have := hS.connectedSpace
  have hne : ∀ c ∈ 𝒞, ∃ x, x ∈ c := fun c hc =>
    (h.isInnerCurve c hc).isSimpleClosedCurve.isConnected.nonempty
  choose! p hp using hne
  obtain ⟨N, -, hN⟩ := exists_agreeOutside_carrying hS
    (isAdapted_interior (isConnected_interior X hS) M) h.finite
    (fun c hc => (h.isInnerCurve c hc).1) (fun c hc d hd hcd => (h.compat hc hd hcd).1)
    (fun c hc => (h.isInnerCurve c hc).2) (fun c hc d hd hcd => (h.compat hc hd hcd).2) p hp
  exact ⟨N, fun c hc => (hN c hc).1⟩

variable [T2Space S]

/-- Different curves of a decomposition into pairs of pants are not parallel. -/
theorem not_isParallelIn_of_mem_curves {X : ESurface (𝓡∂ 2) S} {M : Marking X} {c d : Set S}
    (hc : c ∈ M.curves) (hd : d ∈ M.curves) :
    ¬ IsParallelIn ((𝓡∂ 2).interior S) c d := by
  rintro ⟨φ, hφ⟩
  have hsub : openStrip φ ⊆ region (𝓡∂ 2) {c, d} := fun x hx => mem_region.2 ⟨fun hb => ?_, ?_⟩
  · have hconn : IsConnected (openStrip φ) :=
      ((isConnected_univ (α := Circle)).prod (isConnected_Ioo zero_lt_one)).image φ
        hφ.isOpenEmbedding.continuous.continuousOn
    obtain ⟨x, hx⟩ := hconn.nonempty
    have hU : M.IsAdapted (openStrip φ) := by
      refine ⟨{c, d}, insert_subset hc (singleton_subset_iff.2 hd), x, hsub hx,
        (hconn.isPreconnected.subset_connectedComponentIn hx hsub).antisymm ?_⟩
      have hoff : ∀ e ∈ ({c, d} : Set (Set S)),
          Disjoint (connectedComponentIn (region (𝓡∂ 2) {c, d}) x) e := fun e he =>
        disjoint_left.2 fun y hy => (mem_region.1 (connectedComponentIn_subset _ _ hy)).2 e he
      refine (hφ.subset_or_disjoint isPreconnected_connectedComponentIn (hoff c (by simp))
        (hoff d (by simp))).resolve_right fun h => disjoint_left.1 h
          (mem_connectedComponentIn (hsub hx)) (hφ.closedStrip_eq.symm.subset (.inl hx))
    have := three_le_of_isOfType hU hφ.isOfType_band
    omega
  · have hi : x ∈ (𝓡∂ 2).interior S := hφ.range_subset (image_subset_range _ _ hx)
    rw [← ModelWithCorners.compl_boundary] at hi
    exact hi hb
  · have := disjoint_left.1 hφ.disjoint_openStrip hx
    simpa [not_or] using this

/-- A part of a decomposition into pairs of pants is a system. -/
theorem isPantsSystem_of_subset_curves {X : ESurface (𝓡∂ 2) S} (hS : IsOfType S g n 0)
    {M : Marking X} (h : 𝒞 ⊆ M.curves) : IsPantsSystem 𝒞 where
  finite := M.finite_curves.subset h
  isInnerCurve _ hc := ⟨curve_subset_interior M (h hc),
    isEssentialCurve_of_mem_inner (isAdapted_interior (isConnected_interior X hS) M)
      ⟨h hc, curve_subset_interior M (h hc)⟩⟩
  compat _ hc _ hd hcd := ⟨M.pairwise_disjoint (h hc) (h hd) hcd,
    not_isParallelIn_of_mem_curves (h hc) (h hd)⟩

variable [CompactSpace S]

/-- A compact oriented surface has a marked point on each boundary circle. -/
theorem exists_eSurface (o : Manifold.Orientation (𝓡∂ 2) S) :
    ∃ X : ESurface (𝓡∂ 2) S, X.orientation = o := by
  classical
  rcases isEmpty_or_nonempty S with h | h
  · exact ⟨⟨o, by simp, inferInstance, inferInstance, ∅, empty_subset _, fun x => h.elim x⟩, rfl⟩
  let f : Set S → S := fun C => if h : C.Nonempty then h.some else Classical.arbitrary S
  have hf : ∀ {C : Set S}, C.Nonempty → f C ∈ C := fun {C} h => by
    simp only [f, dif_pos h]
    exact h.some_mem
  let B := (𝓡∂ 2).boundary S
  refine ⟨⟨o, by simp, inferInstance, inferInstance,
    {p ∈ B | f (connectedComponentIn B p) = p}, fun p hp => hp.1, fun x hx => ?_⟩, rfl⟩
  have hx' : f (connectedComponentIn B x) ∈ connectedComponentIn B x :=
    hf ⟨x, mem_connectedComponentIn hx⟩
  refine ⟨f (connectedComponentIn B x), ⟨⟨connectedComponentIn_subset _ _ hx', ?_⟩, hx'⟩,
    fun q hq => ?_⟩
  · rw [← connectedComponentIn_eq hx']
  · rw [connectedComponentIn_eq hq.2, hq.1.2]

/-- The number of curves of a system is bounded. -/
theorem IsPantsSystem.ncard_le (h : IsPantsSystem 𝒞) (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) : 𝒞.ncard ≤ 3 * g + n := by
  obtain ⟨X, -⟩ := exists_eSurface o
  obtain ⟨M, hM⟩ := h.exists_marking X hS hgn
  obtain ⟨a, b, hab, hn⟩ := exists_isOfType (isAdapted_interior (isConnected_interior X hS) M)
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType (hS.interior (𝓡∂ 2) X.finrank_eq_two) hab
  have hin : inner M ((𝓡∂ 2).interior S) = M.curves :=
    sep_eq_self_iff_mem_true.2 fun c hc => curve_subset_interior M hc
  rw [hin] at hn
  have := ncard_le_ncard hM M.finite_curves
  omega

/-- The piece between the curves of a system has negative Euler characteristic. -/
theorem IsPantsSystem.exists_isOfType (h : IsPantsSystem 𝒞) (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) {R : Set S} (hR : IsCutComponent (𝓡∂ 2) 𝒞 R) :
    ∃ a b, IsOfType R a 0 b ∧ 2 < 2 * a + b := by
  obtain ⟨X, -⟩ := exists_eSurface o
  obtain ⟨M, hM⟩ := h.exists_marking X hS hgn
  have hU : M.IsAdapted R := ⟨𝒞, hM, hR⟩
  obtain ⟨a, b, hab, -⟩ := Markings.exists_isOfType hU
  refine ⟨a, b, hab, ?_⟩
  have h3 := three_le_of_isOfType hU hab
  by_contra hlt
  obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 := by omega
  -- a closed torus in the surface is the surface
  have := hS.connectedSpace
  have : CompactSpace R := hab.compactSpace
  have hRu : R = univ := IsClopen.eq_univ
    ⟨(isCompact_iff_compactSpace.2 this).isClosed, isOpen_of_isAdapted hU⟩
    (isConnected_of_isCutComponent hR).nonempty
  have hi : (𝓡∂ 2).interior S = R := by
    refine Subset.antisymm (hRu ▸ subset_univ _) fun x hx => ?_
    rw [← ModelWithCorners.compl_boundary]
    exact notMem_boundary_of_isAdapted hU hx
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType (hi ▸ hS.interior (𝓡∂ 2) X.finrank_eq_two) hab
  omega

/-- The curves of a system are not contractible in the surface. -/
theorem IsPantsSystem.not_isContractibleCurve (h : IsPantsSystem 𝒞) {c : Set S} (hc : c ∈ 𝒞) :
    ¬ IsContractibleCurve c := by
  rintro ⟨γ, hγ, hγc, x, hx⟩
  have hi : ∀ z, γ z ∈ (𝓡∂ 2).interior S := fun z =>
    (h.isInnerCurve c hc).1 (hγc ▸ mem_range_self z)
  -- a map of the surface into its interior which fixes the curve
  obtain ⟨k, hk, -, hkL, -, -, hkK⟩ := Manifold.exists_interiorPush_fixing (I := 𝓡∂ 2)
    (isCompact_range γ.continuous).isClosed (range_subset_iff.2 hi) (isCompact_univ (X := S))
  let U : TopologicalSpace.Opens S :=
    ⟨(𝓡∂ 2).interior S, (𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp)⟩
  let P : C(S, U) := ⟨fun y => ⟨k (1, y), hkK y (mem_univ y)⟩, by fun_prop⟩
  have hP : ∀ z, (P (γ z) : S) = γ z := fun z => hkL 1 _ (mem_range_self z)
  refine (h.isInnerCurve c hc).2.2.1 ((Checks.boundsDisk_iff_isContractibleCurve (S := U)).2
    ⟨P.comp γ, .of_comp (P.comp γ).continuous continuous_subtype_val ?_, ?_, P x, ?_⟩)
  · rwa [show Subtype.val ∘ ⇑(P.comp γ) = γ from funext hP]
  · ext y
    rw [mem_preimage, ← hγc]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, (hP z).symm.trans (congrArg Subtype.val hz)⟩,
      fun ⟨z, hz⟩ => ⟨z, Subtype.ext ((hP z).trans hz)⟩⟩
  · exact (ContinuousMap.Homotopic.refl P).comp hx

/-- **Extending a system along a cycle of pieces.**  Let a homeomorphism `p` permute the curves of a
system and let `R, p R, …, p^[k - 1] R` be different pieces.  Disjoint curves of `R`, essential
there and not parallel to each other there, and their images under `p, …, p^[k - 1]`, extend the
system. -/
theorem IsPantsSystem.union_iterate (h : IsPantsSystem 𝒞) (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) (p : S ≃ₜ S) (hp : image p '' 𝒞 = 𝒞) {R : Set S}
    (hR : IsCutComponent (𝓡∂ 2) 𝒞 R) {k : ℕ}
    (hk : ∀ i < k, ∀ j < k, p^[i] '' R = p^[j] '' R → i = j) {𝒟 : Set (Set S)} (hDf : 𝒟.Finite)
    (hD : ∀ D ∈ 𝒟, IsInnerCurve R D) (hDc : 𝒟.Pairwise (Compat R)) :
    IsPantsSystem (𝒞 ∪ ⋃ i < k, image p^[i] '' 𝒟) := by
  obtain ⟨X, -⟩ := exists_eSurface o
  have := hS.connectedSpace
  -- the pieces and the curves in them
  have key : ∀ i, IsCutComponent (𝓡∂ 2) 𝒞 (p^[i] '' R) ∧
      (∀ D ∈ image p^[i] '' 𝒟, IsInnerCurve (p^[i] '' R) D) ∧
      (image p^[i] '' 𝒟).Pairwise (Compat (p^[i] '' R)) := fun i => by
    induction i with
    | zero => simpa using ⟨hR, hD, hDc⟩
    | succ i ih =>
      have e : ∀ A : Set S, p^[i + 1] '' A = p '' (p^[i] '' A) := fun A => by
        rw [iterate_succ', image_comp]
      have e' : image p^[i + 1] '' 𝒟 = image p '' (image p^[i] '' 𝒟) := by
        rw [image_image]
        exact image_congr fun A _ => e A
      rw [e, e']
      refine ⟨isCutComponent_image_homeomorph p hp ih.1, ?_, ?_⟩
      · rintro _ ⟨D, hD, rfl⟩
        exact isInnerCurve_image_homeomorph p (ih.2.1 D hD)
      · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd
        exact compat_image_homeomorph p (ih.2.2 hc hd fun e => hcd (e ▸ rfl))
  suffices hN : ∀ m ≤ k, ∃ N : Marking X, 𝒞 ∪ ⋃ i < m, image p^[i] '' 𝒟 ⊆ N.curves by
    obtain ⟨N, hN⟩ := hN k le_rfl
    exact isPantsSystem_of_subset_curves hS hN
  intro m
  induction m with
  | zero =>
    obtain ⟨M, hM⟩ := h.exists_marking X hS hgn
    exact fun _ => ⟨M, by simpa using hM⟩
  | succ m ih =>
    intro hm
    obtain ⟨M, hM⟩ := ih (by omega)
    obtain ⟨hRm, hDm, hDcm⟩ := key m
    have hne : ∀ c ∈ image p^[m] '' 𝒟, ∃ x, x ∈ c := fun c hc =>
      (hDm c hc).isSimpleClosedCurve.isConnected.nonempty
    choose! q hq using hne
    obtain ⟨N, hMN, hN⟩ := exists_agreeOutside_carrying hS
      (M := M) ⟨𝒞, subset_union_left.trans hM, hRm⟩ (hDf.image _) (fun c hc => (hDm c hc).1)
      (fun c hc d hd hcd => (hDcm hc hd hcd).1) (fun c hc => (hDm c hc).2)
      (fun c hc d hd hcd => (hDcm hc hd hcd).2) q hq
    -- the curves off the piece are kept
    have hkeep : ∀ c ∈ M.curves, IsSimpleClosedCurve c → Disjoint c (p^[m] '' R) →
        c ∈ N.curves := fun c hc hs hd => by
      have h1 : c ∈ {c ∈ M.curves | ¬ c ⊆ p^[m] '' R} := ⟨hc, fun hsub => by
        obtain ⟨x, hx⟩ := hs.isConnected.nonempty
        exact disjoint_left.1 hd hx (hsub hx)⟩
      rw [hMN.2.2.1] at h1
      exact h1.1
    refine ⟨N, union_subset (fun c hc => hkeep c (hM (.inl hc))
      (h.isInnerCurve c hc).isSimpleClosedCurve ?_) (iUnion₂_subset fun i hi c hc => ?_)⟩
    · exact disjoint_left.2 fun x hx hxR => (mem_region.1 (subset_region hRm hxR)).2 c hc hx
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · refine hkeep c (hM (.inr (mem_biUnion hi hc))) ((key i).2.1 c hc).isSimpleClosedCurve
          (((eq_or_disjoint hRm (key i).1).resolve_left fun e => ?_).mono_left
            ((key i).2.1 c hc).1)
        exact hi.ne (hk i (by omega) m (by omega) e)
      · exact (hN c hc).1

end FurtherTheorems.FibredClass
