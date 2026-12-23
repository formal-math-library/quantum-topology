import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.EssentialCurves
import Canon.Lemmas.Links.Proofs.Surface.PseudoAnosov.EssentialCurve
import Canon.Lemmas.Links.Proofs.Surface.PseudoAnosov.MarkedPoints
import Canon.Lemmas.Links.Proofs.Surface.PseudoAnosov.PuncturedPower

/-!
# Classes with a reducible power

On a closed surface with finitely many marked points a mapping class with a reducible positive power
is reducible or periodic. This is a form of the Nielsen–Thurston trichotomy for marked points. The
trichotomy itself is known for the punctured surface, the complement of the marked points.

## Main result

* `Published.Links.PseudoAnosov.isReducible_or_isPeriodic_of_pow`
-/

noncomputable section

open Set Function Topology TopologicalSpace Surface
open scoped Manifold ContDiff

namespace Published.Links.PseudoAnosov

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {o : Manifold.Orientation (𝓡 2) M} {P : Set M} {U : Opens M}

omit [T2Space M] in
/-- Diffeomorphisms that preserve the marked points restrict to the complement, and so do their
isotopies. -/
theorem exists_restrict (hUP : (U : Set M) = Pᶜ) :
    ∃ r : diffeoGroup o P →* diffeoGroup (o.restrictOpens U) (∅ : Set U),
      (∀ f, (r f : U ≃ₜ U) = (f : M ≃ₜ M).subtype (mem_iff_of_mem_diffeoGroup hUP f.2)) ∧
      ∀ f g, (QuotientGroup.mk f : Mod o P) = QuotientGroup.mk g →
        (QuotientGroup.mk (r f) : Mod (o.restrictOpens U) (∅ : Set U)) =
          QuotientGroup.mk (r g) := by
  refine ⟨⟨⟨fun f => ⟨_, subtype_mem_diffeoGroup f.2 (mem_iff_of_mem_diffeoGroup hUP f.2)⟩,
    rfl⟩, fun f g => rfl⟩, fun f => rfl, fun f g h => ?_⟩
  obtain ⟨F, hF, hFs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 h
  refine Mod.mk_eq_mk_iff.2 (smoothIsotopicThrough_comap (o := o) (j := Subtype.val) (F := F)
    Subtype.val_injective (Manifold.isLocalDiffeomorph_subtype_val U) (o.restrictOpens_preserves U)
    (fun t => by rw [image_empty]; exact ⟨(hF t).1, image_empty _⟩) hFs (fun t y => ?_)
    (fun x => ?_) fun x => ?_)
  · simpa using (mem_iff_of_mem_diffeoGroup hUP (hF t) y).symm
  · rw [h0]; rfl
  · rw [h1]; rfl

/-- A homeomorphism that preserves a finite set has a positive power that fixes it pointwise. -/
theorem exists_pow_apply_eq_self {X : Type*} [TopologicalSpace X] {P : Set X} (hP : P.Finite)
    {f : X ≃ₜ X} (hf : f '' P = P) : ∃ l, 0 < l ∧ ∀ p ∈ P, (f ^ l) p = p := by
  have := hP.to_subtype
  let σ : Equiv.Perm P := Equiv.Perm.subtypePerm f.toEquiv fun x => by
    conv_lhs => rw [← hf]
    exact f.injective.mem_set_image
  have hσ : ∀ k (p : P), ((σ ^ k) p : X) = (f ^ k) p := fun k p => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact congrArg f ih
  obtain ⟨l, hl, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite σ)
  exact ⟨l, hl, fun p hp => by rw [← hσ l ⟨p, hp⟩, h]; rfl⟩

/-- A diffeomorphism is periodic up to isotopy if its restriction to the complement of the marked
points is. -/
theorem isPeriodic_of_restrict [CompactSpace M] (hP : P.Finite) (hUP : (U : Set M) = Pᶜ)
    {r : diffeoGroup o P →* diffeoGroup (o.restrictOpens U) (∅ : Set U)}
    (hr : ∀ f, (r f : U ≃ₜ U) = (f : M ≃ₜ M).subtype (mem_iff_of_mem_diffeoGroup hUP f.2))
    {f : diffeoGroup o P}
    (h : Mod.IsPeriodic (QuotientGroup.mk (r f) : Mod (o.restrictOpens U) (∅ : Set U))) :
    Mod.IsPeriodic (QuotientGroup.mk f : Mod o P) := by
  obtain ⟨k, hk, hfk⟩ := (Mod.isPeriodic_mk_iff _).1 h
  rw [← diffeoGroup_eq_of_boundaryless] at hfk
  obtain ⟨l, hl, hfl⟩ := exists_pow_apply_eq_self hP f.2.2
  refine (Mod.isPeriodic_mk_iff _).2 ⟨l * k, Nat.mul_ne_zero hl.ne' hk, ?_⟩
  have h1 := hfk.pow l
  rw [one_pow, ← pow_mul, mul_comm, ← Subgroup.coe_pow, ← map_pow, hr] at h1
  refine (smoothIsotopicThrough_one_of_opens hP (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (fun x hx => hUP.symm.subset hx) (eq_empty_of_forall_notMem fun x hx => hUP.subset x.2 hx)
    (f ^ (l * k)).2 (fun p hp => ?_) (fun _ => rfl) h1).mono diffeoGroup_le
  show ((f : M ≃ₜ M) ^ (l * k)) p = p
  rw [pow_mul]
  generalize (f : M ≃ₜ M) ^ l = g at hfl ⊢
  clear * - hfl hp
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    exact (congrArg g ih).trans (hfl p hp)

/-- A sphere with at most three marked points has no essential curves. -/
theorem three_lt_ncard_of_sphere (o : Manifold.Orientation (𝓡 2) M) (hM : IsOfType M 0 0 0)
    (hP : P.Finite) {x : Canon.SimpleClosedCurve (𝓡 2) M}
    (hx : IsEssentialCurveSystem (𝓡 2) P x.range) : 3 < P.ncard := by
  classical
  let Sg : ClosedOriented M 0 := ⟨o, hM⟩
  obtain ⟨T, Φ, -, hT⟩ := Sg.exists_model_other
  obtain ⟨T, -, hTx⟩ := Checks.SphereFour.exists_diffeomorph_image_equator o
    (hT.of_homeomorph Φ.symm.toHomeomorph) x
  lift P to Finset M using hP
  rw [ncard_coe_finset]
  have hc : ∀ ε : ℝ, ε * ε = 1 →
      1 < (P.filter fun p => T.symm p ∈ Checks.SphereFour.halfSphere ε).card := fun ε hε =>
    Checks.SphereFour.one_lt_card_halfSphere T.toHomeomorph (hTx ▸ hx) hε fun p => Finset.mem_filter
  have h3 : Disjoint (P.filter fun p => T.symm p ∈ Checks.SphereFour.halfSphere 1)
      (P.filter fun p => T.symm p ∈ Checks.SphereFour.halfSphere (-1)) :=
    Finset.disjoint_filter.2 fun p _ h1 h2 => by
      have h1' : 0 < 1 * (T.symm p : EuclideanSpace ℝ (Fin 3)) 2 := h1
      have h2' : 0 < -1 * (T.symm p : EuclideanSpace ℝ (Fin 3)) 2 := h2
      linarith
  have h4 := (Finset.card_union_of_disjoint h3).symm.trans_le (Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ P) (Finset.filter_subset _ P)))
  have := hc 1 (by norm_num)
  have := hc (-1) (by norm_num)
  omega

omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
/-- An embedding onto the complement of the marked points identifies the essential systems. -/
theorem isEssentialCurveSystem_image_iff_of_range {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {j : S → M} (hj : IsEmbedding j)
    (hr : range j = Pᶜ) {C : Set S} :
    IsEssentialCurveSystem (𝓡 2) P (j '' C) ↔ IsEssentialCurveSystem (𝓡 2) (∅ : Set S) C :=
  isEssentialCurveSystem_image_iff hj (by
    rw [ModelWithCorners.interior_eq_univ, ModelWithCorners.interior_eq_univ, sdiff_empty,
      image_univ, hr, compl_eq_univ_sdiff])

/-- **Classes with a reducible power.** On a closed surface with finitely many marked points a
mapping class with a reducible positive power is reducible or periodic. -/
theorem isReducible_or_isPeriodic_of_pow [CompactSpace M] {g : ℕ} (hM : IsOfType M g 0 0)
    (hP : P.Finite) {φ : Mod o P} {m : ℕ} (hm : 0 < m) (h : Mod.IsReducible (φ ^ m)) :
    Mod.IsReducible φ ∨ Mod.IsPeriodic φ := by
  obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective φ
  let U : Opens M := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩
  have hUP : (U : Set M) = Pᶜ := rfl
  obtain ⟨r, hr, hrm⟩ := exists_restrict (o := o) hUP
  have hrange : (range (Subtype.val : U → M))ᶜ = P := by
    rw [Subtype.range_coe]
    exact compl_compl P
  -- the number of marked points
  have hgn : 2 < 2 * g + P.ncard ∨ 1 ≤ g ∧ P.ncard = 0 := by
    obtain ⟨k, f, x, -, -, hx, -⟩ := Checks.KeptCurve.exists_pow_image_eq o hP h
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have := three_lt_ncard_of_sphere o hM hP hx
      omega
    · omega
  -- a punctured standard surface
  have hU : IsOfType U g 0 P.ncard :=
    IsPuncturedSurface.isOfType (ι := (Subtype.val : U → M)) ⟨hM, U.2.isOpenEmbedding_subtypeVal,
      by rwa [hrange], by rw [hrange]⟩
  obtain ⟨P', U', Φ, hP', hUP', hΦ⟩ := hU.exists_diffeomorph_opens_standard (o.restrictOpens U)
  have hstd : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hstd.t2Space
  have := hstd.compactSpace
  have hpun : IsPuncturedSurface (Subtype.val : U' → standard g) g P.ncard :=
    ⟨hstd, U'.2.isOpenEmbedding_subtypeVal,
      by simp [hUP'], by simp [hUP', hP']⟩
  have hred : Mod.IsReducible
      (QuotientGroup.mk (r ψ) ^ m : Mod (o.restrictOpens U) (∅ : Set U)) := by
    obtain ⟨f, hf, C, hC, hfC⟩ := h
    have hCU : Subtype.val '' (Subtype.val ⁻¹' C : Set U) = C := by
      refine image_preimage_eq_of_subset (Subtype.range_coe.symm ▸ fun x hx => ?_)
      exact (hC.subset hx).2
    refine ⟨r f, (hrm f (ψ ^ m) hf).trans (by rw [map_pow]; rfl), Subtype.val ⁻¹' C, ?_,
      Subtype.val_injective.image_injective ?_⟩
    · rwa [← isEssentialCurveSystem_image_iff_of_range (S := U) .subtypeVal Subtype.range_coe,
        hCU]
    · conv_rhs => rw [hCU, ← hfC, ← hCU]
      simp only [image_image, hr]
      rfl
  obtain ⟨C, k, hC, hk, hkC⟩ | hper := exists_reduction_or_isPeriodic hpun hgn
    (diffeoGroupCongr Φ hΦ (r ψ)) hm (by
      have := (Mod.isReducible_modCongr_iff Φ hΦ _).2 hred
      rwa [map_pow, modCongr_mk] at this)
  · left
    let j : U' → M := fun x => Φ.symm x
    have hjr : range j = Pᶜ := (Φ.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
    obtain ⟨k₁, hk₁, hkj⟩ := FurtherProofs.CurveIsotopy.exists_isotopy_of_injective (f := j)
      (fun x => IsLocalDiffeomorphAt.comp (𝓡 2) M (Φ.symm.isLocalDiffeomorph x)
        (Manifold.isLocalDiffeomorph_subtype_val U (Φ.symm x)))
      (Subtype.val_injective.comp Φ.symm.injective) hk
    rw [image_univ, hjr] at hk₁
    obtain ⟨F, hF, -, hF0, rfl, K, -, hKP, hFK⟩ := hk₁
    have hk1 := smoothIsotopicThrough_one_of_family (o := o) (P := P) hF hF0 fun t x hx =>
      hFK t x fun hK => hKP hK (hx.resolve_left fun hx =>
        ((𝓡 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 BoundarylessManifold.isInteriorPoint hx)
    refine ⟨⟨_, hk1.mem_left⟩ * ψ, ?_, j '' C, ?_, ?_⟩
    · rw [QuotientGroup.mk_mul, show (QuotientGroup.mk (⟨_, hk1.mem_left⟩ : diffeoGroup o P) :
        Mod o P) = 1 from Mod.mk_eq_mk_iff.2 hk1, one_mul]
    · refine (isEssentialCurveSystem_image_iff_of_range ?_ hjr).2 hC
      exact IsEmbedding.subtypeVal.comp Φ.symm.toHomeomorph.isEmbedding
    · conv_rhs => rw [← hkC]
      simp only [image_image, ← hkj]
      refine image_congr fun x _ => congrArg (F 1) ?_
      simp [j, diffeoGroupCongr_apply, hr]
  · right
    refine isPeriodic_of_restrict hP hUP hr ?_
    rwa [← modCongr_mk, Mod.isPeriodic_modCongr_iff] at hper

end Published.Links.PseudoAnosov
