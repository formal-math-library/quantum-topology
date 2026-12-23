/-
Truncated quotients of hyperbolic space by groups over the Gaussian integers, in the proofs and
officially.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TruncatedQuotient
import Canon.Published2.Bianchi
import Canon.Published2.Cusp.InteriorHomeomorph

/-!
# Truncated quotients of hyperbolic space

Let `Δ` be a group of isometries of hyperbolic 3-space that come from matrices over the Gaussian
integers and complex conjugation. The proofs cut off the quotient by `Δ` at the height three in
each cusp. The points below a height in every cusp are the official truncated hyperbolic space, for
the Picard group and one horoball. The interior of the truncated quotient is homeomorphic to the
quotient by the official homeomorphism, for a complete hyperbolic structure with this group whose
ends are images of horoballs of the Picard group, and every such structure has such ends.

## Main results

* `Published2.Links.Cusp.toOther_mem_lowSet_iff`
* `Published2.Links.Cusp.interiorHomeomorph_eq`
* `Published2.Links.Cusp.exists_isHoroballSystem`
-/

noncomputable section

open Canon Canon.UpperHalfSpace3 Canon.UpperHalfSpace3.Gaussian
open Hyperbolic MulAction Published2.CuspPush Set
open scoped MatrixGroups

namespace Published2.Links.Cusp

/-- **The points below a height in every cusp** are the points of the official truncated hyperbolic
space, for the Picard group and the closed horoball above this height. -/
theorem toOther_mem_lowSet_iff {c : ℝ} {p : UpperHalfSpace} : p.toOther ∈ lowSet c ↔
    p ∈ Published2.Cusp.truncatedSpace (Bianchi.isometryGroup GaussianInt.toComplex ⊤)
      fun _ : Unit => {p | c ≤ p.t} := by
  constructor
  · rintro h _ ⟨g, -, rfl⟩ ⟨⟩ ⟨q, hq, rfl⟩
    have h1 := h g⁻¹
    have h2 : toSL g⁻¹ • UpperHalfSpace.toOther (toSL g • q) = UpperHalfSpace.toOther q := by
      rw [UpperHalfSpace.toOther_smul, map_inv, inv_smul_smul]
    exact not_le.2 (lt_of_eq_of_lt (congrArg height h2).symm h1) hq
  · refine fun h g => not_le.1 fun hc => h _ ⟨g⁻¹, trivial, rfl⟩ () ⟨toSL g • p, ?_, ?_⟩
    · exact hc.trans_eq (congrArg height (UpperHalfSpace.toOther_smul (toSL g) p)).symm
    · change toSL g⁻¹ • toSL g • p = p
      rw [map_inv, inv_smul_smul]

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The coordinates of the horoballs of the Picard group and of their translates under a group of
Gaussian isometries give the heights in the cusps. -/
private theorem exists_height_eq (hΓ : ∀ γ ∈ Γ, IsGaussianIsometry (isometryGroupEquiv γ))
    {T : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hT : T ∈ coordinates Γ toSL) :
    ∃ g, ∀ p, (T p).t = (toSL g • p.toOther).height := by
  obtain ⟨γ, hγ, i, rfl⟩ := hT
  obtain ⟨g, hg⟩ := (hΓ γ hγ).exists_height_eq i⁻¹
  refine ⟨g, fun p => ?_⟩
  rw [← hg, isometryGroupEquiv_apply, ← UpperHalfSpace.toOther_smul, map_inv]
  rfl

/-- The isometries of the matrices over the Gaussian integers are among these coordinates. -/
private theorem moebius_mem (g : SL(2, GaussianInt)) : moebius (toSL g) ∈ coordinates Γ toSL :=
  ⟨1, one_mem _, g⁻¹, by rw [map_inv, map_inv, inv_inv, mul_one]⟩

/-- Two cusps in which some point has height more than one give all points the same height. -/
private theorem height_eq_height {g h : SL(2, GaussianInt)} {p : UpperHalfSpace3}
    (hg : 1 < (toSL g • p).height) (hh : 1 < (toSL h • p).height) (q : UpperHalfSpace3) :
    (toSL h • q).height = (toSL g • q).height := by
  have hc : (h * g⁻¹) 1 0 = 0 := apply_one_zero_eq_zero hg (by
    rwa [← mul_smul, ← map_mul, inv_mul_cancel_right])
  have := smul_height_of_fix hc (toSL g • q)
  rwa [← mul_smul, ← map_mul, inv_mul_cancel_right] at this

/-- A group of Gaussian isometries permutes the horoballs of the Picard group. -/
theorem hasDisjointTranslates (hΓ : ∀ γ ∈ Γ, IsGaussianIsometry (isometryGroupEquiv γ)) :
    ∀ γ ∈ Γ, ∀ i j, γ '' horoball (toSL i) = horoball (toSL j) ∨
      Disjoint (γ '' horoball (toSL i)) (horoball (toSL j)) := by
  intro γ hγ i j
  obtain ⟨g, hg⟩ := exists_height_eq hΓ (T := (moebius (toSL i))⁻¹ * γ⁻¹) ⟨_, inv_mem hγ, i, rfl⟩
  obtain ⟨h, hh⟩ := exists_height_eq hΓ (T := (moebius (toSL j))⁻¹ * 1) ⟨_, one_mem _, j, rfl⟩
  have h1 : ∀ x, x ∈ γ '' horoball (toSL i) ↔ 1 < (toSL g • x.toOther).height := fun x => by
    rw [← hg, ← γ.coe_toEquiv, Equiv.image_eq_preimage_symm]
    exact mem_horoball_iff _ _
  have h2 : ∀ x, x ∈ horoball (toSL j) ↔ 1 < (toSL h • x.toOther).height := fun x => by
    rw [← hh]
    exact mem_horoball_iff _ _
  refine or_iff_not_imp_right.2 fun hd => ?_
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hd
  ext y
  rw [h1, h2, height_eq_height ((h1 x).1 hx) ((h2 x).1 hx')]

/-- Moving the points of the horoballs of the Picard group from the height `t` to the height `φ t`
is the change of the heights in all cusps. -/
theorem toOther_push (hΓ : ∀ γ ∈ Γ, IsGaussianIsometry (isometryGroupEquiv γ)) {φ f : ℝ → ℝ}
    (hφ : ∀ t, 1 < t → 1 < φ t) {p : UpperHalfSpace}
    (hf : ∀ g, 1 < (toSL g • p.toOther).height →
      φ (toSL g • p.toOther).height = f (toSL g • p.toOther).height) :
    (push (coordinates Γ toSL) φ p).toOther = cuspMap f p.toOther := by
  have hd := HasDisjointTranslates.isDisjoint (hasDisjointTranslates hΓ)
  by_cases h : ∀ g, (toSL g • p.toOther).height ≤ 1
  · rw [cuspMap_of_forall f h, push_of_forall fun T hT => ?_]
    obtain ⟨g, hg⟩ := exists_height_eq hΓ hT
    exact (hg p).trans_le (h g)
  · push Not at h
    obtain ⟨g, hg⟩ := h
    have h1 : 1 < (moebius (toSL g) p).t := hg
    have h2 := congrArg UpperHalfSpace.toOther (apply_push hd hφ (moebius_mem (Γ := Γ) g) h1)
    rw [cuspMap_eq f hg, eq_inv_smul_iff, ← hf g hg, ← UpperHalfSpace.toOther_smul]
    exact h2.trans (UpperHalfSpace3.ext rfl (max_comm _ _))

/-- The heights of the points of a compact set in all cusps are bounded. -/
private theorem exists_forall_height_le {K : Set UpperHalfSpace} (hK : IsCompact K) :
    ∃ C : ℝ, 1 < C ∧ ∀ p ∈ K, ∀ g, (toSL g • p.toOther).height ≤ C := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (UpperHalfSpace.toOther.symm default)
  refine ⟨max 2 (Real.exp r * 3), one_lt_two.trans_le (le_max_left _ _), fun p hp g => ?_⟩
  refine le_max_of_le_right ((height_le_exp_dist (toSL g • default) _).trans ?_)
  have h1 : dist (toSL g • (default : UpperHalfSpace3)) (toSL g • p.toOther) ≤ r := by
    have h2 := Metric.mem_closedBall'.1 (hr hp)
    rwa [← UpperHalfSpace.toOther.dist_eq, IsometryEquiv.apply_symm_apply,
      ← dist_smul (toSL g)] at h2
  exact mul_le_mul (Real.exp_le_exp.2 h1) (default_mem_truncatedSet g)
    (UpperHalfSpace3.height_pos _).le (Real.exp_pos r).le

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}
  {h : Fin k → SL(2, GaussianInt)}

/-- If the horoballs of a horoball system are horoballs of the Picard group, their translates are
all horoballs of the Picard group. -/
private theorem exists_forall_one_lt (hΓ : ∀ γ ∈ S.Γ, IsGaussianIsometry (isometryGroupEquiv γ))
    (hg : B.IsHoroballSystem fun i => toSL (h i) * Hyperbolic.dilationMatrix 3 three_pos)
    {T : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hT : T ∈ coordinates S.Γ toSL) :
    ∃ T' ∈ coordinates S.Γ fun i => toSL (h i), ∀ q, 1 < (T q).t → 1 < (T' q).t := by
  obtain ⟨K, hK, hcov⟩ := hg.2.2
  obtain ⟨C, hC, hK'⟩ := exists_forall_height_le hK
  let p := T.symm (UpperHalfSpace.mk 0 (C + 1) (by linarith))
  have hp : (T p).t = C + 1 := congrArg UpperHalfSpace.t (T.apply_symm_apply _)
  obtain ⟨γ, hγ, h1 | h1⟩ := hcov p
  · obtain ⟨g, hg⟩ := exists_height_eq hΓ ((mul_mem_coordinates_iff (inv_mem hγ) T).2 hT)
    have h2 : ((T * γ⁻¹) (γ p)).t = C + 1 :=
      (congrArg (fun q => (T q).t) (γ.symm_apply_apply p)).trans hp
    linarith [hK' _ h1 g, hg (γ p)]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    rw [horoball_mul_dilationMatrix] at hi
    obtain ⟨q, hq, hqp⟩ := hi
    have h2 : γ p ∈ horoball (toSL (h i)) := ⟨q, (by norm_num : (1 : ℝ) < 3).trans hq, hqp⟩
    have h3 : 1 < (((moebius (toSL (h i)))⁻¹ * γ) p).t := (mem_horoball_iff (toSL (h i)) (γ p)).1 h2
    have h4 : 1 < (T p).t := by rw [hp]; linarith
    have hd := HasDisjointTranslates.isDisjoint (hasDisjointTranslates hΓ)
    exact ⟨(moebius (toSL (h i)))⁻¹ * γ, ⟨γ, hγ, i, rfl⟩, fun q =>
      (hd T hT _ ⟨γ, hγ, h i, rfl⟩ p h4 h3 q).1⟩

/-- So the points are moved in the same way in these horoballs and in all horoballs of the Picard
group. -/
private theorem push_eq_push (hΓ : ∀ γ ∈ S.Γ, IsGaussianIsometry (isometryGroupEquiv γ))
    (hg : B.IsHoroballSystem fun i => toSL (h i) * Hyperbolic.dilationMatrix 3 three_pos)
    {φ : ℝ → ℝ} (hφ : ∀ t, 1 < t → 1 < φ t) (p : UpperHalfSpace) :
    push (coordinates S.Γ fun i => toSL (h i)) φ p = push (coordinates S.Γ toSL) φ p := by
  have hsub : (coordinates S.Γ fun i => toSL (h i)) ⊆ coordinates S.Γ toSL := by
    rintro _ ⟨γ, hγ, i, rfl⟩
    exact ⟨γ, hγ, h i, rfl⟩
  have hd := HasDisjointTranslates.isDisjoint (hasDisjointTranslates hΓ)
  by_cases h1 : ∃ T ∈ coordinates S.Γ fun i => toSL (h i), 1 < (T p).t
  · obtain ⟨T, hT, hp⟩ := h1
    exact T.injective ((apply_push (fun S hS T hT => hd S (hsub hS) T (hsub hT)) hφ hT hp).trans
      (apply_push hd hφ (hsub hT) hp).symm)
  · push Not at h1
    rw [push_of_forall h1, push_of_forall fun T hT => not_lt.1 fun hp => ?_]
    obtain ⟨T', hT', h2⟩ := exists_forall_one_lt hΓ hg hT
    exact (h1 T' hT').not_gt (h2 p hp)

/-- **The homeomorphisms agree.** Let `Γ` be the group of a complete hyperbolic structure, a group
of Gaussian isometries with torus cusps, as the proofs use it, and let the ends be the images of
horoballs of the Picard group. On the interior of the quotient by `Γ` cut off at the height three in
each cusp, the homeomorphism of the proofs with the whole quotient is the official one. -/
theorem interiorHomeomorph_eq [hΓ : IsTorusCuspGroup (otherGroup S.Γ)]
    (hg : B.IsHoroballSystem fun i => toSL (h i) * Hyperbolic.dilationMatrix 3 three_pos)
    (x : manifoldInterior 3 (TruncatedQuotient (otherGroup S.Γ))) :
    ∃ hx : S.homeomorph.symm ((otherQuotientHomeomorph S.Γ).symm x.1.1) ∈
        interior (S.truncation hg),
      interiorHomeomorph (otherGroup S.Γ) x = otherQuotientHomeomorph S.Γ (S.homeomorph
        (Published2.Cusp.interiorHomeomorph (by norm_num : (1 : ℝ) < 3) hg
          (fun γ hγ i j => hasDisjointTranslates (fun γ hγ => hΓ.isGaussianIsometry _ ⟨γ, hγ, rfl⟩)
            γ hγ (h i) (h j)) ⟨_, hx⟩)) := by
  have hΓ' : ∀ γ ∈ S.Γ, IsGaussianIsometry (isometryGroupEquiv γ) := fun γ hγ =>
    hΓ.isGaussianIsometry _ ⟨γ, hγ, rfl⟩
  have hd : HasDisjointTranslates S.Γ fun i => toSL (h i) := fun γ hγ i j =>
    hasDisjointTranslates hΓ' γ hγ (h i) (h j)
  obtain ⟨⟨x, hx'⟩, hx⟩ := x
  obtain ⟨q, hq, rfl⟩ := (mem_manifoldInterior_iff _).1 hx
  obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
  have h0 : (otherQuotientHomeomorph S.Γ).symm (proj _ p.toOther) = Quotient.mk _ p :=
    (otherQuotientHomeomorph S.Γ).symm_apply_apply (Quotient.mk _ p)
  refine ⟨?_, ?_⟩
  · rw [mem_interior_truncation_iff (by norm_num : (1 : ℝ) < 3) hg hd,
      S.homeomorph.apply_symm_apply]
    refine h0 ▸ mk_mem_image_iff.2 ?_
    rintro _ ⟨γ, hγ, i, rfl⟩
    obtain ⟨g, hg⟩ := exists_height_eq hΓ' ⟨γ, hγ, h i, rfl⟩
    exact (hg p).trans_lt (hq g)
  · change proj _ (cuspMap Gaussian.stretch p.toOther) = otherQuotientHomeomorph S.Γ (S.homeomorph
      (S.homeomorph.symm (quotientPush hd
        (CuspPush.one_lt_stretch (heights (by norm_num : (1 : ℝ) < 3)))
        (S.homeomorph (S.homeomorph.symm
          ((otherQuotientHomeomorph S.Γ).symm (proj _ p.toOther)))))))
    rw [S.homeomorph.apply_symm_apply, S.homeomorph.apply_symm_apply, h0]
    refine congrArg (proj _) (Eq.symm ?_)
    change (push _ _ p).toOther = _
    rw [push_eq_push hΓ' hg (CuspPush.one_lt_stretch _),
      toOther_push hΓ' (CuspPush.one_lt_stretch _) fun g hg => ?_]
    rw [stretch_of_mem _ ⟨hg.le, hq g⟩]
    change (3 - 1 : ℝ) / _ = 2 / _
    norm_num

/-- The isometries of hyperbolic space that the matrices in the group give. -/
private theorem moebius_mem_of_gaussianIsometry_mem {g : SL(2, GaussianInt)}
    (hg : gaussianIsometry g ∈ otherGroup S.Γ) : moebius (toSL g) ∈ S.Γ := by
  obtain ⟨γ, hγ, h⟩ := hg
  have h1 : isometryGroupEquiv γ = isometryGroupEquiv (moebius (toSL g)) :=
    h.trans (isometryGroupEquiv_moebius (toSL g)).symm
  exact isometryGroupEquiv.injective h1 ▸ hγ

/-- **All groups of the proofs are covered.** If the group of a complete hyperbolic structure is a
group of Gaussian isometries with torus cusps, the cusps have disjoint neighbourhoods that are images
of horoballs of the Picard group. -/
theorem exists_isHoroballSystem [hΓ : IsTorusCuspGroup (otherGroup S.Γ)] :
    ∃ (k : ℕ) (B : S.CuspBasis k) (h : Fin k → SL(2, GaussianInt)),
      B.IsHoroballSystem fun i => toSL (h i) * Hyperbolic.dilationMatrix 3 three_pos := by
  have hΓ' : ∀ γ ∈ S.Γ, IsGaussianIsometry (isometryGroupEquiv γ) := fun γ hγ =>
    hΓ.isGaussianIsometry _ ⟨γ, hγ, rfl⟩
  obtain ⟨N, hN, hNΓ⟩ := hΓ.exists_finiteIndex
  have hmul (n g) : moebius (toSL n) '' horoball (toSL g) = horoball (toSL (n * g)) := by
    rw [horoball, horoball, image_image, map_mul]
    exact image_congr fun p _ => (mul_smul (toSL n) (toSL g) p).symm
  -- the cusps of the group
  let r : Setoid SL(2, GaussianInt) :=
    { r := fun g g' => ∃ γ ∈ S.Γ, γ '' horoball (toSL g) = horoball (toSL g')
      iseqv := ⟨fun _ => ⟨1, one_mem _, image_id _⟩, fun ⟨γ, hγ, h⟩ => ⟨γ⁻¹, inv_mem hγ, by
        rw [← h, image_image]
        exact (image_congr fun p _ => γ.symm_apply_apply p).trans (image_id _)⟩,
        fun ⟨γ, hγ, h⟩ ⟨δ, hδ, h'⟩ => ⟨δ * γ, mul_mem hδ hγ, by
          rw [← h', ← h, image_image]
          rfl⟩⟩ }
  have : Finite (Quotient r) := by
    refine Finite.of_surjective (fun c : SL(2, GaussianInt) ⧸ N => Quotient.mk r c.out⁻¹) ?_
    intro q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    refine ⟨QuotientGroup.mk g⁻¹, Quotient.sound ?_⟩
    have h1 := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := N) g⁻¹)).symm
    refine ⟨_, moebius_mem_of_gaussianIsometry_mem (hNΓ _ h1), ?_⟩
    rw [hmul, mul_assoc, mul_inv_cancel, mul_one, inv_inv]
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient r)
  let h : Fin k → SL(2, GaussianInt) := fun i => (e.symm i).out
  have hrep : ∀ g, ∃ i, ∃ γ ∈ S.Γ, γ '' horoball (toSL g) = horoball (toSL (h i)) := fun g =>
    ⟨e (Quotient.mk r g), Quotient.exact (s := r) (by
      rw [Quotient.out_eq, e.symm_apply_apply])⟩
  have hinj : ∀ i j, ∀ γ ∈ S.Γ, γ '' horoball (toSL (h i)) = horoball (toSL (h j)) → i = j :=
    fun i j γ hγ hij => by
      have h1 : Quotient.mk r (h i) = Quotient.mk r (h j) := Quotient.sound ⟨γ, hγ, hij⟩
      rw [Quotient.out_eq, Quotient.out_eq] at h1
      exact e.symm.injective h1
  -- its meridians and longitudes
  let τ (i : Fin k) (m n : ℤ) : S.Γ := ⟨moebius (toSL (h i * translation₁₀ m n * (h i)⁻¹)),
    moebius_mem_of_gaussianIsometry_mem (by
      have := hΓ.translation_mem (h i)⁻¹ m n
      rwa [inv_inv] at this)⟩
  have hτ : ∀ i m n p, (τ i m n : UpperHalfSpace ≃ᵢ UpperHalfSpace) (toSL (h i) • p) =
      toSL (h i) • UpperHalfSpace.shift (10 * ((m : ℂ) + n * Complex.I)) p := fun i m n p => by
    have h1 : toSL (translation₁₀ m n) • p =
        UpperHalfSpace.shift (10 * ((m : ℂ) + n * Complex.I)) p :=
      UpperHalfSpace.toOther.injective (by
        rw [UpperHalfSpace.toOther_smul, UpperHalfSpace.toOther_shift, toSL_translation₁₀])
    change toSL (h i * translation₁₀ m n * (h i)⁻¹) • toSL (h i) • p = _
    rw [← mul_smul, ← map_mul, inv_mul_cancel_right, map_mul, mul_smul, h1]
  have hab : LinearIndependent ℝ ![(10 : ℂ), 10 * Complex.I] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hre := congrArg Complex.re hst
    have him := congrArg Complex.im hst
    simp at hre him
    exact ⟨hre, him⟩
  have hm : ∀ i p, (τ i 1 0 : UpperHalfSpace ≃ᵢ UpperHalfSpace) (toSL (h i) • p) =
      toSL (h i) • UpperHalfSpace.shift 10 p := fun i p => by
    rw [hτ]
    simp
  have hl : ∀ i p, (τ i 0 1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) (toSL (h i) • p) =
      toSL (h i) • UpperHalfSpace.shift (10 * Complex.I) p := fun i p => by
    rw [hτ]
    simp
  -- they generate the stabilisers of the horoballs
  have hsep : ∀ i j, ∀ γ ∈ S.Γ, (γ '' horoball (toSL (h i)) ∩ horoball (toSL (h j))).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure {(τ i 1 0 : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (τ i 0 1 : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
    intro i j γ hγ hne
    have h1 := (hasDisjointTranslates hΓ' γ hγ (h i) (h j)).resolve_right
      (not_disjoint_iff_nonempty_inter.2 hne)
    obtain rfl := hinj i j γ hγ h1
    refine ⟨rfl, ?_⟩
    obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hp'⟩ := hne
    have h2 : ∀ q : UpperHalfSpace, toSL (h i)⁻¹ • q.toOther = ((toSL (h i))⁻¹ • q).toOther :=
      fun q => by rw [map_inv, UpperHalfSpace.toOther_smul]
    obtain ⟨m, n, hmn⟩ := hΓ.exists_translation (h i)⁻¹ (isometryGroupEquiv γ) ⟨γ, hγ, rfl⟩
      (toSL (h i) • p).toOther (by rw [h2, inv_smul_smul]; exact hp) (by
        rw [isometryGroupEquiv_apply, h2]
        exact (mem_horoball_iff (toSL (h i)) _).1 hp')
    have h3 : γ (toSL (h i) • p) = ((τ i 1 0 : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ m *
        (τ i 0 1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ n) (toSL (h i) • p) := by
      rw [isometryGroupEquiv_apply, h2, h2, inv_smul_smul, toSL_translation₁₀,
        ← UpperHalfSpace.toOther_shift] at hmn
      rw [zpow_mul_zpow_apply_smul (hm i) (hl i), ← inv_smul_eq_iff,
        UpperHalfSpace.toOther.injective hmn]
      congr 1
      ring
    have h4 := S.free _ (mul_mem (inv_mem hγ) (mul_mem (zpow_mem (τ i 1 0).2 m)
      (zpow_mem (τ i 0 1).2 n))) (toSL (h i) • p) (γ.symm_apply_eq.2 h3.symm)
    rw [inv_mul_eq_one.1 h4]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (.inl rfl)) m)
      (zpow_mem (Subgroup.subset_closure (.inr rfl)) n)
  -- the rest of the orbit space is compact
  let K : Set UpperHalfSpace := ⋃ c : SL(2, GaussianInt) ⧸ N,
    moebius (toSL c.out⁻¹) '' {p | ‖p.z‖ ≤ 1 ∧ p.t ∈ Icc (1 / 2) 1}
  have hK : IsCompact K := isCompact_iUnion fun c =>
    (isCompact_setOf_norm_z_le_and_t_mem_Icc 1 one_half_pos 1).image (moebius _).continuous
  have hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (toSL (h i)) := fun p => by
    obtain ⟨g, hg1, hg2, hg3⟩ := exists_smul_mem_cuspBox p.toOther
    by_cases hp : (toSL g • p).t ≤ 1
    · have h1 := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := N) g))
      refine ⟨_, moebius_mem_of_gaussianIsometry_mem (hNΓ _ h1), .inl (mem_iUnion.2
        ⟨QuotientGroup.mk g, toSL g • p, ⟨?_, hg3, hp⟩, ?_⟩)⟩
      · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have h2 := abs_le.2 ⟨(by norm_num : -(1 / 2 : ℝ) = -1 / 2).le.trans hg1.1, hg1.2⟩
        have h3 := abs_le.2 ⟨(by norm_num : -(1 / 2 : ℝ) = -1 / 2).le.trans hg2.1, hg2.2⟩
        exact (add_le_add h2 h3).trans (by norm_num)
      · change toSL _ • toSL g • p = toSL _ • p
        rw [← mul_smul, ← map_mul]
    · obtain ⟨i, γ, hγ, h1⟩ := hrep g⁻¹
      refine ⟨γ, hγ, .inr (mem_iUnion.2 ⟨i, h1 ▸ mem_image_of_mem _ ?_⟩)⟩
      exact ⟨toSL g • p, not_le.1 hp, by rw [map_inv]; exact inv_smul_smul _ _⟩
  exact ⟨k, ⟨fun i => τ i 1 0, fun i => τ i 0 1, _, fun _ => 10, fun _ => 10 * Complex.I,
    fun _ => hab, hm, hl, hsep, K, hK, hcov⟩, h, S.closed_cusps_mul_dilationMatrix (fun _ => hab)
      hm hl hsep hK hcov (fun _ => 3) fun _ => by norm_num⟩

end Published2.Links.Cusp
