/-
The topology of the cusp compactification of a complete hyperbolic manifold.
-/
import Canon.Lemmas.Hyperbolic.CuspBasisHoroballs
import Canon.Lemmas.Hyperbolic.CuspidalLifts
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres

/-!
# The topology of the cusp compactification

A set of the enlarged half-space is open when its trace on hyperbolic space is open and contains a
horoball at each of its added points. For a group of orientation preserving isometries the
projection onto the cusp compactification is open, the compactification has closed points, and
the manifold is an open subspace of it.

## Main definitions and results

* `Hyperbolic.exists_horoball_eq_of_infty_eq`: horoballs at one point are nested.
* `Hyperbolic.CuspidalHalfSpace.isOpen_iff`
* `Hyperbolic.CuspCompactification.isOpenMap_mk`
* `Hyperbolic.CompleteStructure.t1Space_cuspCompactification`
* `Hyperbolic.CompleteStructure.toCompactification`: the manifold in its compactification.
-/

noncomputable section

open Set Matrix Topology
open scoped MatrixGroups OnePoint

namespace Hyperbolic

open UpperHalfSpace

/-- A coordinate keeps infinity exactly when it is upper triangular. -/
theorem moebiusAtInfinity_infty_eq_iff (A B : SL(2, ℂ)) :
    moebiusAtInfinity A ∞ = moebiusAtInfinity B ∞ ↔ (B⁻¹ * A) 1 0 = 0 := by
  constructor
  · intro h
    have e : moebiusAtInfinity (B⁻¹ * A) ∞ = ∞ := by
      rw [moebiusAtInfinity_mul, h, moebiusAtInfinity_inv_apply]
    exact OnePoint.smul_infty_eq_self_iff.1 e
  · intro h
    have e : moebiusAtInfinity (B⁻¹ * A) ∞ = ∞ := OnePoint.smul_infty_eq_self_iff.2 h
    conv_lhs => rw [show A = B * (B⁻¹ * A) by group]
    rw [moebiusAtInfinity_mul, e]

/-- Horoballs at one point are nested. -/
theorem exists_horoball_eq_of_infty_eq {A B : SL(2, ℂ)}
    (h : moebiusAtInfinity A ∞ = moebiusAtInfinity B ∞) :
    ∃ c : ℝ, 0 < c ∧ horoball A = (fun p : UpperHalfSpace => B • p) '' {p | c < p.t} := by
  have hc := (moebiusAtInfinity_infty_eq_iff A B).1 h
  refine ⟨Complex.normSq ((B⁻¹ * A) 0 0), Complex.normSq_pos.2 fun h0 => ?_, ?_⟩
  · have := diag_mul_eq_one_of_lower_left_eq_zero _ hc
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · unfold horoball
    rw [← image_smul_setOf_one_lt_t _ hc, image_image]
    exact image_congr fun p _ => by rw [smul_smul, mul_inv_cancel_left]

/-- A smaller horoball at the point of a coordinate. -/
theorem moebiusAtInfinity_mul_dilationMatrix (A : SL(2, ℂ)) (c : ℝ) (hc : 0 < c) :
    moebiusAtInfinity (A * dilationMatrix c hc) ∞ = moebiusAtInfinity A ∞ := by
  rw [moebiusAtInfinity_mul, show moebiusAtInfinity (dilationMatrix c hc) ∞ = ∞ from
    OnePoint.smul_infty_eq_self_iff.2 (dilationMatrix_lower_left c hc)]

/-- Two horoballs at one point contain a third. -/
theorem exists_horoball_subset_inter {A B : SL(2, ℂ)}
    (h : moebiusAtInfinity A ∞ = moebiusAtInfinity B ∞) :
    ∃ C : SL(2, ℂ), moebiusAtInfinity C ∞ = moebiusAtInfinity B ∞ ∧
      horoball C ⊆ horoball A ∩ horoball B := by
  obtain ⟨c, hc, e⟩ := exists_horoball_eq_of_infty_eq h
  refine ⟨B * dilationMatrix (max c 1) (hc.trans_le (le_max_left c 1)),
    moebiusAtInfinity_mul_dilationMatrix _ _ _, ?_⟩
  rw [horoball_mul_dilationMatrix, e]
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨⟨q, (le_max_left c 1).trans_lt hq, rfl⟩, ⟨q, (le_max_right c 1).trans_lt hq, rfl⟩⟩

namespace CuspidalHalfSpace

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- **Open sets**: the trace is open and contains a horoball at each added point of the set. -/
theorem isOpen_iff {U : Set (CuspidalHalfSpace Γ)} :
    IsOpen U ↔ IsOpen (ofPoint ⁻¹' U) ∧ ∀ p, ofCusp p ∈ U →
      ∃ A : SL(2, ℂ), moebiusAtInfinity A ∞ = p.1 ∧ horoball A ⊆ ofPoint ⁻¹' U := by
  constructor
  · intro hU
    refine ⟨hU.preimage isOpenEmbedding_ofPoint.continuous, fun p hp => ?_⟩
    induction hU with
    | basic U hU =>
      rcases hU with ⟨V, -, rfl⟩ | ⟨A, q, hA, rfl⟩
      · obtain ⟨v, -, hv⟩ := hp
        exact (Sum.inl_ne_inr hv).elim
      · rcases hp with hp | ⟨y, -, hy⟩
        · exact ⟨A, hA.trans (congrArg Subtype.val (Sum.inr_injective hp)).symm,
            fun x hx => Or.inr ⟨x, hx, rfl⟩⟩
        · exact (Sum.inl_ne_inr hy).elim
    | univ =>
      exact (exists_moebiusAtInfinity_infty_eq p.1).imp fun A hA => ⟨hA, fun _ _ => trivial⟩
    | inter U V _ _ ihU ihV =>
      obtain ⟨A, hA, hAU⟩ := ihU hp.1
      obtain ⟨B, hB, hBV⟩ := ihV hp.2
      obtain ⟨C, hC, hCAB⟩ := exists_horoball_subset_inter (hA.trans hB.symm)
      exact ⟨C, hC.trans hB, fun x hx => ⟨hAU (hCAB hx).1, hBV (hCAB hx).2⟩⟩
    | sUnion 𝒞 _ ih =>
      obtain ⟨U, hU, hpU⟩ := hp
      obtain ⟨A, hA, hAU⟩ := ih U hU hpU
      exact ⟨A, hA, fun x hx => ⟨U, hU, hAU hx⟩⟩
  · rintro ⟨hopen, hcusp⟩
    choose A hA hAU using hcusp
    have e : U = ofPoint '' (ofPoint ⁻¹' U) ∪
        ⋃ (p) (hp : ofCusp p ∈ U), insert (ofCusp p) (ofPoint '' horoball (A p hp)) := by
      refine Subset.antisymm (fun y hy => ?_) ?_
      · rcases y with x | p
        · exact Or.inl ⟨x, hy, rfl⟩
        · exact Or.inr (mem_iUnion₂.2 ⟨p, hy, Or.inl rfl⟩)
      · refine union_subset (image_preimage_subset _ _) (iUnion₂_subset fun p hp => ?_)
        exact insert_subset hp (image_subset_iff.2 (hAU p hp))
    rw [e]
    exact (isOpenEmbedding_ofPoint.isOpenMap _ hopen).union
      (isOpen_iUnion fun p => isOpen_iUnion fun hp => isOpen_insert_horoball _ p (hA p hp))

end CuspidalHalfSpace

namespace CuspCompactification

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The projection is continuous. -/
theorem continuous_mk : Continuous (mk : CuspidalHalfSpace Γ → CuspCompactification Γ) :=
  continuous_quot_mk

/-- For orientation preserving isometries points are identified by translations. -/
theorem mk_eq_mk_iff (hΓ : Γ ≤ moebius.range) {x y : CuspidalHalfSpace Γ} :
    mk x = mk y ↔ ∃ (g : SL(2, ℂ)) (hg : moebius g ∈ Γ),
      CuspidalHalfSpace.translate g hg x = y := by
  refine ⟨fun h => ?_, fun ⟨g, hg, e⟩ => by rw [← e, CuspidalHalfSpace.mk_translate]⟩
  have h' := CuspCompactification.equivalence_orbitRel.quot_mk_eq_iff x y |>.1 h
  rcases x with x | p <;> rcases y with y | q
  · obtain ⟨γ, hγ, rfl⟩ := h'
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.1 (hΓ hγ)
    exact ⟨g, hγ, rfl⟩
  · exact h'.elim
  · exact h'.elim
  · obtain ⟨g, hg, e⟩ := h'
    exact ⟨g, hg, congrArg Sum.inr (Subtype.ext e)⟩

/-- **The projection is open.** -/
theorem isOpenMap_mk (hΓ : Γ ≤ moebius.range) :
    IsOpenMap (mk : CuspidalHalfSpace Γ → CuspCompactification Γ) := fun U hU => by
  have e : mk ⁻¹' (mk '' U) = ⋃ (g : SL(2, ℂ)) (hg : moebius g ∈ Γ),
      CuspidalHalfSpace.translate g hg ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨g, hg, rfl⟩ := (mk_eq_mk_iff hΓ).1 e.symm
      exact ⟨g, hg, hy⟩
    · rintro ⟨g, hg, hx⟩
      exact ⟨_, hx, CuspidalHalfSpace.mk_translate g hg x⟩
  show IsOpen (mk ⁻¹' (mk '' U))
  rw [e]
  exact isOpen_iUnion fun g => isOpen_iUnion fun hg => hU.preimage (ContinuousMap.continuous _)

end CuspCompactification

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- Some horoball at a parabolic fixed point misses the orbit of a given point. -/
theorem exists_horoball_forall_notMem {p : OnePoint ℂ} (hp : IsParabolicFixedPoint S.Γ p)
    (x : UpperHalfSpace) :
    ∃ A : SL(2, ℂ), moebiusAtInfinity A ∞ = p ∧ ∀ γ ∈ S.Γ, γ x ∉ horoball A := by
  obtain ⟨B, hB, hBp, hfix⟩ := hp
  obtain ⟨H, w, hH, hw, hshift⟩ := SiteCells.exists_eq_shift_of_isParabolic hBp hfix
  obtain ⟨T, hT, hnot⟩ :=
    S.exists_forall_lt_t_apply_notMem (m := ⟨_, hB⟩) hw hshift (isCompact_singleton (x := x))
  refine ⟨H * dilationMatrix T (one_pos.trans_le hT),
    (moebiusAtInfinity_mul_dilationMatrix _ _ _).trans hH, fun γ hγ hmem => ?_⟩
  rw [horoball_mul_dilationMatrix] at hmem
  obtain ⟨q, hq, hqx⟩ := hmem
  refine hnot q hq γ⁻¹ (S.Γ.inv_mem hγ) ?_
  change γ.symm (H • q) ∈ ({x} : Set UpperHalfSpace)
  rw [show H • q = γ x from hqx, γ.symm_apply_apply]
  exact rfl

/-- The cusp compactification has closed points. -/
theorem t1Space_cuspCompactification : T1Space (CuspCompactification S.Γ) := by
  refine ⟨fun c => isOpen_compl_iff.1 ?_⟩
  obtain ⟨y, rfl⟩ := CuspCompactification.surjective_mk c
  show IsOpen (CuspCompactification.mk ⁻¹' ({CuspCompactification.mk y}ᶜ))
  refine CuspidalHalfSpace.isOpen_iff.2 ⟨?_, fun q hq => ?_⟩
  · rcases y with x | p
    · have e : CuspidalHalfSpace.ofPoint ⁻¹' (CuspCompactification.mk ⁻¹'
          {CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) x)}ᶜ) =
          S.proj ⁻¹' {S.proj x}ᶜ := by
        ext z
        simp only [mem_preimage, mem_compl_iff, mem_singleton_iff,
          CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff, S.proj_eq_iff_exists_apply_eq]
        exact not_congr ⟨fun ⟨γ, hγ, e⟩ => ⟨γ⁻¹, S.Γ.inv_mem hγ, e ▸ γ.symm_apply_apply z⟩,
          fun ⟨γ, hγ, e⟩ => ⟨γ⁻¹, S.Γ.inv_mem hγ, e ▸ γ.symm_apply_apply x⟩⟩
      have := S.t2Space_quotient
      exact e.symm ▸
        (isOpen_compl_singleton.preimage S.proj_continuous : IsOpen (S.proj ⁻¹' {S.proj x}ᶜ))
    · have e : CuspidalHalfSpace.ofPoint ⁻¹' (CuspCompactification.mk ⁻¹'
          {CuspCompactification.mk (CuspidalHalfSpace.ofCusp (Γ := S.Γ) p)}ᶜ) = univ :=
        eq_univ_of_forall fun z h =>
          CuspCompactification.mk_ofCusp_ne_mk_ofPoint z p h.symm
      exact e.symm ▸ (isOpen_univ : IsOpen (univ : Set UpperHalfSpace))
  · rcases y with x | p
    · obtain ⟨A, hA, hnot⟩ := S.exists_horoball_forall_notMem q.2 x
      refine ⟨A, hA, fun z hz h => ?_⟩
      obtain ⟨γ, hγ, e⟩ := (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff z x).1 h
      exact hnot γ⁻¹ (S.Γ.inv_mem hγ) (by rw [← e]; exact (γ.symm_apply_apply z).symm ▸ hz)
    · obtain ⟨A, hA⟩ := exists_moebiusAtInfinity_infty_eq q.1
      exact ⟨A, hA, fun z _ h => CuspCompactification.mk_ofCusp_ne_mk_ofPoint z p h.symm⟩

/-- The manifold in its cusp compactification. -/
def toCompactification : C(X, CuspCompactification S.Γ) where
  toFun x := Quotient.lift (fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint p))
    (fun p q h => by
      obtain ⟨γ, rfl⟩ := MulAction.orbitRel_apply.1 h
      exact ((CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff q (γ • q)).2 ⟨γ, γ.2, rfl⟩).symm)
    (S.homeomorph x)
  continuous_toFun := by
    exact (continuous_quot_lift _ (CuspCompactification.continuous_mk.comp
      CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous) :).comp S.homeomorph.continuous

/-- The image of a point of hyperbolic space. -/
theorem toCompactification_proj (p : UpperHalfSpace) :
    S.toCompactification (S.proj p) = CuspCompactification.mk (CuspidalHalfSpace.ofPoint p) := by
  simp [toCompactification, proj]

/-- **The manifold is an open subspace of its compactification.** -/
theorem isOpenEmbedding_toCompactification (hΓ : S.IsOriented) :
    IsOpenEmbedding S.toCompactification := by
  refine .of_continuous_injective_isOpenMap S.toCompactification.continuous (fun x y h => ?_)
    fun U hU => ?_
  · obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨q, rfl⟩ := S.proj_surj y
    rw [toCompactification_proj, toCompactification_proj,
      CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff] at h
    obtain ⟨γ, hγ, e⟩ := h
    exact (S.proj_eq_iff_exists_apply_eq.2 ⟨γ, hγ, e⟩).symm
  · have e : S.toCompactification '' U =
        CuspCompactification.mk '' (CuspidalHalfSpace.ofPoint '' (S.proj ⁻¹' U)) := by
      ext c
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨p, rfl⟩ := S.proj_surj x
        exact ⟨_, ⟨p, hx, rfl⟩, (S.toCompactification_proj p).symm⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨S.proj p, hp, S.toCompactification_proj p⟩
    rw [e]
    exact CuspCompactification.isOpenMap_mk hΓ _
      (CuspidalHalfSpace.isOpenEmbedding_ofPoint.isOpenMap _ (hU.preimage S.proj_continuous))

/-- An added point is not in the manifold. -/
theorem mk_ofCusp_notMem_range (p : {p : OnePoint ℂ // IsParabolicFixedPoint S.Γ p}) :
    CuspCompactification.mk (CuspidalHalfSpace.ofCusp p) ∉ range S.toCompactification := by
  rintro ⟨x, hx⟩
  obtain ⟨q, rfl⟩ := S.proj_surj x
  rw [toCompactification_proj] at hx
  exact CuspCompactification.mk_ofCusp_ne_mk_ofPoint q p hx.symm

end CompleteStructure

end Hyperbolic
