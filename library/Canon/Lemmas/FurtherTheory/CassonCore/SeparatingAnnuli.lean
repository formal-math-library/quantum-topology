/-
Separating annuli of a closed surface and the types of their cores.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistAnnulus
import Canon.Lemmas.StableMappingClass.SeparatingCurve.SeamAnnulus
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSides
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Surface.SeparatingCurveType
import Canon.Surface.SeparatingTwist

/-!
# Separating annuli of a closed surface

A disc with `h` handles and a disc with `k` handles glued along their boundaries form the closed
surface of genus `h + k`, and the bicollar of the seam is an annulus about a curve of type `(h, k)`.
Conversely the core of an annulus that separates a closed surface has a type, and the genera of the
two sides of a curve add up to the genus.

## Main results

* `Surface.exists_annulus_of_type`: curves of every type, with an annulus.
* `Surface.exists_isPositiveDehnTwist_of_type`: twists of every type.
* `Surface.exists_isSeparatingCurveOfType_of_annulus`: the core of a separating annulus has a type.
* `Surface.IsSeparatingCurveOfType.add_eq`: the sum of the genera.
* `Surface.IsSeparatingCurveOfType.image`: homeomorphisms keep the type.
-/

open Set Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Surface

open BordismB BordismB.ClosedOrientedManifold StableMappingClass

/-- Two discs with handles, of the right types, whose gluing is closed of genus `h + k`. -/
private theorem exists_closed_model (h k : ℕ) :
    ∃ (W₁ : BordismB (ClosedOrientedManifold.empty 1) circle)
      (W₂ : BordismB circle (ClosedOrientedManifold.empty 1)),
      IsOfType W₁.carrier h 1 0 ∧ IsOfType W₂.carrier k 1 0 ∧
      IsOfType (glue W₁ W₂).carrier (h + k) 0 0 := by
  obtain ⟨W₁, h₁⟩ := Hom.exists_rep
    ((Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h)
  obtain ⟨W₂, h₂⟩ := Hom.exists_rep
    (handlePow k ≫ (Hom.mk cap : circle ⟶ 𝟙_ (BordismB.ClosedOrientedManifold 1)))
  have hc : Hom.compCount
      (handlePow k ≫ (Hom.mk cap : circle ⟶ 𝟙_ (BordismB.ClosedOrientedManifold 1))) = 1 :=
    Hom.compCount_comp_eq_one (compCount_handlePow k) isInSurjective_mk_cap
  have hs : Hom.genusSum
      (handlePow k ≫ (Hom.mk cap : circle ⟶ 𝟙_ (BordismB.ClosedOrientedManifold 1))) = k := by
    have key := Hom.genusSum_comp (handlePow k)
      (Hom.mk cap : circle ⟶ 𝟙_ (BordismB.ClosedOrientedManifold 1))
    rw [hc, compCount_handlePow, compCount_mk_cap, genusSum_handlePow, genusSum_mk_cap,
      card_circles_circle] at key
    omega
  refine ⟨W₁, W₂, ?_, ?_, ?_⟩
  · exact isOfType_carrier_of_hom (m := 0) (n := 1) W₁
      (by rw [h₁]; exact compCount_mk_disc_comp_handlePow h)
      (by rw [h₁]; exact genusSum_mk_disc_comp_handlePow h) card_circles_unit card_circles_circle
  · exact isOfType_carrier_of_hom (m := 1) (n := 0) W₂ (by rw [h₂]; exact hc)
      (by rw [h₂]; exact hs) card_circles_circle card_circles_unit
  · have hX : (Hom.mk (glue W₁ W₂) : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶
        𝟙_ (BordismB.ClosedOrientedManifold 1)) = closedSurface (h + k) := by
      rw [closedSurface, handlePow_add, Category.assoc, Category.assoc, ← Category.assoc, ← h₁,
        ← h₂]
      exact (Hom.comp_eq_of_isComp
        ⟨W₁, W₂, _, _, _, rfl, rfl, rfl, isGluing_glue W₁ W₂⟩).symm
    exact isOfType_carrier_of_hom (m := 0) (n := 0) (glue W₁ W₂)
      (by rw [hX]; exact compCount_closedSurface _)
      (by rw [hX]; exact genusSum_closedSurface _) card_circles_unit card_circles_unit

/-- A homeomorphism carries a curve of some type to one of the same type. -/
theorem IsSeparatingCurveOfType.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {c : Set X} {h k : ℕ} (hc : IsSeparatingCurveOfType c h k) (u : X ≃ₜ Y) :
    IsSeparatingCurveOfType (u '' c) h k := by
  obtain ⟨⟨γ, hγ, rfl⟩, A, B, hA, hB, hcov, hAB, hAt, hBt⟩ := hc
  exact ⟨⟨u ∘ γ, u.isEmbedding.comp hγ, range_comp u γ⟩, u '' A, u '' B, u.isClosed_image.2 hA,
    u.isClosed_image.2 hB, by rw [← image_union, hcov, image_univ_of_surjective u.surjective],
    by rw [← image_inter u.injective, hAB], hAt.of_homeomorph (u.image A),
    hBt.of_homeomorph (u.image B)⟩

/-- The core of an annulus is a simple closed curve. -/
theorem isSimpleClosedCurve_core {X : Type*} [TopologicalSpace X]
    {e : Circle × Icc (0 : ℝ) 1 → X} (he : IsEmbedding e) :
    IsSimpleClosedCurve (e '' {p | (p.2 : ℝ) = 1 / 2}) := by
  refine ⟨fun z => e (z, ⟨1 / 2, by norm_num⟩), he.comp (isEmbedding_prodMkLeft _), ?_⟩
  ext y
  exact ⟨fun ⟨z, hz⟩ => ⟨(z, ⟨1 / 2, by norm_num⟩), rfl, hz⟩,
    fun ⟨p, hp, hpy⟩ => ⟨p.1, hpy ▸ congrArg e (Prod.ext rfl (Subtype.ext hp.symm))⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {g : ℕ}

/-- **Curves of every type.**  A closed oriented surface of genus `h + k` contains an annulus about
a curve of type `(h, k)`. -/
theorem exists_annulus_of_type (o : Manifold.Orientation I S) {h k : ℕ}
    (hS : IsOfType S (h + k) 0 0) :
    ∃ e : Circle × Icc (0 : ℝ) 1 → S, IsEmbedding e ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e ∧
      IsSeparatingCurveOfType (e '' {p | (p.2 : ℝ) = 1 / 2}) h k := by
  obtain ⟨W₁, W₂, hW₁, hW₂, hX⟩ := exists_closed_model h k
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_isOfType_punctured (glue W₁ W₂).orientation o hX hS
  have hg := isGluing_glue W₁ W₂
  have hl : IsClosedEmbedding (glueInl W₁ W₂) := hg.continuous_left.isClosedEmbedding
    hg.injective_left
  have hr : IsClosedEmbedding (glueInr W₁ W₂) := hg.continuous_right.isClosedEmbedding
    hg.injective_right
  obtain ⟨e, hemb, hsm, hor, -, -, hmid, -⟩ := exists_annulus_of_seam W₁ W₂
    (glue W₁ W₂).orientation (Diffeomorph.refl (𝓡∂ 2) _ ∞)
    (i := (id : Circle → circle.carrier)) injective_id contMDiff_id
    fun z => by
      have h : mfderiv (𝓡 1) (𝓡 1) (id : Circle → circle.carrier) z =
          ContinuousLinearMap.id ℝ _ := mfderiv_id
      exact h ▸ bijective_id
  have hcap : range (glueInl W₁ W₂) ∩ range (glueInr W₁ W₂) = e '' {p | (p.2 : ℝ) = 1 / 2} := by
    rw [hmid]
    ext x
    constructor
    · rintro ⟨⟨w₁, rfl⟩, w₂, hw⟩
      obtain ⟨y, rfl, -⟩ := (hg.eq_iff w₁ w₂).1 hw.symm
      refine ⟨y, mem_univ _, ?_⟩
      refine (IsGluing.bicollar_of_nonpos (W₁ := W₁) (W₂ := W₂) (X := glue W₁ W₂)
        (j₁ := glueInl W₁ W₂) (j₂ := glueInr W₁ W₂) le_rfl y).trans ?_
      rw [neg_zero]
    · rintro ⟨z, -, rfl⟩
      exact ⟨(hg.bicollar_mem_range_left_iff (0, z)).2 le_rfl,
        (hg.bicollar_mem_range_right_iff (0, z)).2 le_rfl⟩
  have hΦe := Φ.toHomeomorph.isEmbedding
  refine ⟨Φ ∘ e, hΦe.comp hemb, Φ.contMDiff.comp hsm, fun p => (hΦ (e p)).comp (hor p)
      (Φ.mdifferentiable (by simp) _) (hsm.mdifferentiableAt (by simp)),
    isSimpleClosedCurve_core (hΦe.comp hemb),
    Φ '' range (glueInl W₁ W₂), Φ '' range (glueInr W₁ W₂),
    Φ.toHomeomorph.isClosed_image.2 hl.isClosed_range,
    Φ.toHomeomorph.isClosed_image.2 hr.isClosed_range, ?_, ?_,
    (hW₁.of_homeomorph hl.isEmbedding.toHomeomorph).of_homeomorph (Φ.toHomeomorph.image _),
    (hW₂.of_homeomorph hr.isEmbedding.toHomeomorph).of_homeomorph (Φ.toHomeomorph.image _)⟩
  · exact (image_union ..).symm.trans ((congrArg (Φ '' ·) hg.range_union).trans
      (image_univ_of_surjective Φ.surjective))
  · exact (image_inter Φ.injective).symm.trans ((congrArg (Φ '' ·) hcap).trans
      (image_comp ..).symm)

variable [T2Space S]

/-- The curve consists of boundary points of its two sides. -/
private theorem not_isPlanarAt_of_mem_curve (hS : IsOfType S g 0 0) {γ : Circle → S}
    (hγ : IsEmbedding γ) {A B : Set S} {n : ℕ} (hB : IsClosed B) (hcov : A ∪ B = univ)
    (hAB : A ∩ B = range γ) (hAt : IsOfType ↥A n 1 0) (x : ↥A) (hx : (x : S) ∈ range γ) :
    ¬ IsPlanarAt x := by
  obtain ⟨_, hx'⟩ := x
  obtain ⟨z, rfl⟩ := hx
  refine hAt.not_isPlanarAt_of_isOpen_diff hS.isPlanarAt hγ.continuous hγ.injective
    (fun y hy => (hAB.symm.subset hy).1) ?_ z
  rw [← hAB, show A \ (A ∩ B) = Bᶜ from Set.ext fun y => ⟨fun hy hy' => hy.2 ⟨hy.1, hy'⟩,
    fun hy => ⟨((eq_univ_iff_forall.1 hcov) y).resolve_right hy, fun hy' => hy hy'.2⟩⟩]
  exact hB.isOpen_compl

/-- **The genera of the two sides** of a curve in a closed surface add up to its genus. -/
theorem IsSeparatingCurveOfType.add_eq (hS : IsOfType S g 0 0) {c : Set S} {h k : ℕ}
    (hc : IsSeparatingCurveOfType c h k) : h + k = g := by
  obtain ⟨⟨γ, hγ, rfl⟩, A, B, hA, hB, hcov, hAB, hAt, hBt⟩ := hc
  have hU := IsOfType.union_of_inter_eq_range hAt hBt hγ.continuous hγ.injective hAB
    (not_isPlanarAt_of_mem_curve hS hγ hB hcov hAB hAt)
    (not_isPlanarAt_of_mem_curve hS hγ hA (union_comm A B ▸ hcov) (inter_comm A B ▸ hAB) hBt)
  exact (hU.of_homeomorph
    ((Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ S))).genus_unique hS

/-- **Twists of every type** lie in the subgroup which the separating twists generate. -/
theorem exists_isPositiveDehnTwist_of_type (o : Manifold.Orientation I S) {h k : ℕ}
    (hS : IsOfType S (h + k) 0 0) :
    ∃ (c : Set S) (a : separatingTwistSubgroup o),
      IsSeparatingCurveOfType c h k ∧ IsPositiveDehnTwist o ∅ c a := by
  have := hS.connectedSpace
  obtain ⟨e, he, hsm, hor, ht⟩ := exists_annulus_of_type o hS
  obtain ⟨f, hfe, hfo⟩ := AnnulusExtension.exists_twist o he.injective hsm
    (AnnulusExtension.bijective_mfderiv_of_preserves hor) (disjoint_empty _)
  have hf : IsPositiveDehnTwist o ∅ (e '' {p | (p.2 : ℝ) = 1 / 2}) (QuotientGroup.mk f)⁻¹ := by
    rw [IsPositiveDehnTwist, inv_inv]
    exact ⟨e, f, he, hsm, hor, disjoint_empty _, rfl, hfe, hfo, rfl⟩
  refine ⟨_, ⟨_, Subgroup.subset_closure ⟨_, ht.1, ?_, hf⟩⟩, ht, hf⟩
  obtain ⟨⟨γ, hγ, hc⟩, A, B, hA, hB, hcov, hAB, hAt, hBt⟩ := ht
  rw [← hc] at hAB ⊢
  have hx : ∀ {A B : Set S} {n : ℕ}, IsClosed B → A ∪ B = univ → A ∩ B = range γ →
      IsOfType ↥A n 1 0 → ∃ x ∈ A, x ∉ range γ := fun hB hcov hAB hAt => by
    obtain ⟨⟨x, hx⟩⟩ := hAt.setOf_isPlanarAt.connectedSpace.toNonempty
    exact ⟨x, x.2, fun h => not_isPlanarAt_of_mem_curve hS hγ hB hcov hAB hAt x h hx⟩
  refine ⟨γ 1, mem_range_self 1, fun hpre => ?_⟩
  obtain ⟨a, ha, hac⟩ := hx hB hcov hAB hAt
  obtain ⟨b, hb, hbc⟩ := hx hA (union_comm A B ▸ hcov) (inter_comm A B ▸ hAB) hBt
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hpre
  obtain ⟨x, hxc, hxA, hxB⟩ := isPreconnected_closed_iff.1 hpre A B hA hB
    (by simp [hcov]) ⟨a, ⟨mem_univ a, hac⟩, ha⟩ ⟨b, ⟨mem_univ b, hbc⟩, hb⟩
  exact hxc.2 (hAB ▸ ⟨hxA, hxB⟩)

/-- A reparametrisation of the annulus which puts the core at the height `1 / 6`. -/
private theorem exists_reparametrisation :
    ∃ r : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1, IsEmbedding r ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ r ∧
      (∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) r p)) ∧
      r '' {p | (p.2 : ℝ) = 1 / 6} = {p | (p.2 : ℝ) = 1 / 2} := by
  have hmk : ∀ φ : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ φ t) →
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
        fun p : Circle × Icc (0 : ℝ) 1 => (p.1, projIcc (0 : ℝ) 1 zero_le_one (φ p.2)) := by
    intro φ hφ hs
    refine contMDiff_fst.prodMk (contMDiffOn_projIcc.comp_contMDiff (fun p => ?_)
      fun p => hφ _ p.2.2)
    exact (hs _ p.2.2).contMDiffAt.comp p (contMDiff_subtypeVal_Icc.comp contMDiff_snd p)
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, 5 * t / (1 + 4 * t) ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have h1 : 0 < 1 + 4 * t := by linarith [ht.1]
    exact ⟨div_nonneg (by linarith [ht.1]) h1.le, (div_le_one h1).2 (by linarith [ht.2])⟩
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, t / (5 - 4 * t) ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have h1 : 0 < 5 - 4 * t := by linarith [ht.2]
    exact ⟨div_nonneg ht.1 h1.le, (div_le_one h1).2 (by linarith [ht.2])⟩
  let r : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := fun p =>
    (p.1, projIcc (0 : ℝ) 1 zero_le_one (5 * p.2 / (1 + 4 * p.2)))
  let l : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := fun p =>
    (p.1, projIcc (0 : ℝ) 1 zero_le_one (p.2 / (5 - 4 * p.2)))
  have hrs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ r :=
    hmk (fun t => 5 * t / (1 + 4 * t)) hr fun t ht =>
      (contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.add
        (contDiffAt_const.mul contDiffAt_id)) (by linarith [ht.1] : (0 : ℝ) < 1 + 4 * t).ne'
  have hls : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ l :=
    hmk (fun t => t / (5 - 4 * t)) hl fun t ht =>
      contDiffAt_id.div (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
        (by linarith [ht.2] : (0 : ℝ) < 5 - 4 * t).ne'
  have hr2 : ∀ p, ((r p).2 : ℝ) = 5 * p.2 / (1 + 4 * p.2) := fun p =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (hr _ p.2.2))
  have hl2 : ∀ p, ((l p).2 : ℝ) = p.2 / (5 - 4 * p.2) := fun p =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (hl _ p.2.2))
  have hlr : ∀ p, l (r p) = p := fun p => Prod.ext rfl (Subtype.ext (by
    have h1 : (1 : ℝ) + 4 * p.2 ≠ 0 := by linarith [p.2.2.1]
    rw [hl2, hr2, show (5 : ℝ) - 4 * (5 * p.2 / (1 + 4 * p.2)) = 5 / (1 + 4 * p.2) by
      field_simp; ring, div_div_div_cancel_right₀ h1, mul_div_cancel_left₀ _ (by norm_num)]))
  have hrl : ∀ p, r (l p) = p := fun p => Prod.ext rfl (Subtype.ext (by
    have h1 : (5 : ℝ) - 4 * p.2 ≠ 0 := by linarith [p.2.2.2]
    rw [hr2, hl2, show (1 : ℝ) + 4 * (p.2 / (5 - 4 * p.2)) = 5 / (5 - 4 * p.2) by
      field_simp; ring, ← mul_div_assoc, div_div_div_cancel_right₀ h1,
      mul_div_cancel_left₀ _ (by norm_num)]))
  refine ⟨r, (hrs.continuous.isClosedEmbedding (LeftInverse.injective hlr)).isEmbedding, hrs,
    fun p => Manifold.bijective_mfderiv_of_inverse (hrs.mdifferentiableAt (by simp))
      (hls.mdifferentiableAt (by simp)) (Filter.Eventually.of_forall hlr)
      (Filter.Eventually.of_forall hrl), ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    show ((r q).2 : ℝ) = 1 / 2
    rw [hr2, show (q.2 : ℝ) = 1 / 6 from hq]
    norm_num
  · intro hp
    refine ⟨l p, ?_, hrl p⟩
    show ((l p).2 : ℝ) = 1 / 6
    rw [hl2, show (p.2 : ℝ) = 1 / 2 from hp]
    norm_num

omit [T2Space S] in
/-- **The core of a separating annulus has a type.** -/
theorem exists_isSeparatingCurveOfType_of_annulus (o : Manifold.Orientation I S)
    (hS : IsOfType S g 0 0) {e : Circle × Icc (0 : ℝ) 1 → S} (he : IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    (hsep : ¬ IsPreconnected (e '' {p | (p.2 : ℝ) = 1 / 2})ᶜ) :
    ∃ h k, IsSeparatingCurveOfType (e '' {p | (p.2 : ℝ) = 1 / 2}) h k := by
  obtain ⟨r, hre, hrs, hrb, hrc⟩ := exists_reparametrisation
  obtain ⟨M, _, _, _, oM, Φ, hM, hΦ⟩ := Skein.exists_halfSpace_model o hS
  have := hM.boundarylessManifold (𝓡∂ 2)
  have := hM.compactSpace
  have := hM.connectedSpace
  have := hM.t2Space
  obtain ⟨V, Θ, hΘ⟩ := FiniteTypeFoundations.BandTwist.exists_diffeomorph_lowerThird
    (e := Φ ∘ e ∘ r) (Φ.toHomeomorph.isEmbedding.comp (he.comp hre))
    (Φ.contMDiff.comp (hsm.comp hrs)) fun p => by
      rw [mfderiv_comp p (Φ.mdifferentiable (by simp) _)
          ((hsm.comp hrs).mdifferentiableAt (by simp)),
        mfderiv_comp p (hsm.mdifferentiableAt (by simp)) (hrs.mdifferentiableAt (by simp))]
      exact (AnnulusExtension.bijective_mfderiv_of_preserves hΦ _).comp ((hbij _).comp (hrb p))
  have hcore : FiniteOrderSimple.core Θ = Φ.toHomeomorph '' (e '' {p | (p.2 : ℝ) = 1 / 2}) := by
    have hlow : FiniteTypeFoundations.BandTwist.lowerThird '' {q | q.2 = 0} =
        {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 6} := by
      have h0 : ∀ z, ((FiniteTypeFoundations.BandTwist.lowerThird (z, 0)).2 : ℝ) = 1 / 6 := by
        simp [FiniteTypeFoundations.BandTwist.lowerThird_snd,
          FiniteTypeFoundations.BandTwist.lowerHeight]
      ext p
      constructor
      · rintro ⟨⟨z, t⟩, rfl, rfl⟩
        exact h0 z
      · exact fun hp => ⟨(p.1, 0), rfl, Prod.ext rfl (Subtype.ext ((h0 p.1).trans hp.symm))⟩
    rw [← hrc, ← hlow, ← image_comp, ← image_comp, ← image_comp]
    exact image_congr fun q _ => hΘ q
  obtain ⟨h, k, A, B, hA, hB, hcov, hAB, -, -, hAt, hBt, -⟩ :=
    FiniteOrderSimple.exists_sides Θ oM (by
      rwa [hcore, ← image_compl_eq Φ.toHomeomorph.bijective, Homeomorph.isPreconnected_image])
  refine ⟨h, k, isSimpleClosedCurve_core he, Φ.toHomeomorph ⁻¹' A, Φ.toHomeomorph ⁻¹' B,
    hA.preimage Φ.toHomeomorph.continuous, hB.preimage Φ.toHomeomorph.continuous,
    by rw [← preimage_union, hcov, preimage_univ],
    by rw [← preimage_inter, hAB, hcore, preimage_image_eq _ Φ.toHomeomorph.injective],
    hAt.of_homeomorph (Φ.toHomeomorph.subtype fun _ => Iff.rfl).symm,
    hBt.of_homeomorph (Φ.toHomeomorph.subtype fun _ => Iff.rfl).symm⟩

end Surface
