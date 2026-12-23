/-
The stratification of a simply connected compact form by the faces of the alcove.
-/
import Canon.Lemmas.Lie.CompactStrata.Centralizer
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The strata of a simply connected compact form

The point of the alcove of the class of an element depends continuously on the element.  Over the
open face of a point `x₀` the centraliser does not change, and the part of the group over it is
homeomorphic to the product of the space of cosets of that centraliser with the face.  The part
over a closed face is closed.

## Main definitions

* `LieStrata.IsCompactFrame.alcovePoint`: the point of the alcove of a class.
* `LieStrata.IsCompactFrame.openFace`, `LieStrata.IsCompactFrame.closedFace`: the faces.
* `LieStrata.IsCompactFrame.stratumHomeomorph`: the homeomorphism onto a stratum.

## Main results

* `LieStrata.IsCompactFrame.continuous_alcovePoint`
* `LieStrata.IsCompactFrame.isClosed_preimage_closedFace`
-/

open NormedSpace Module LieAlgebra Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)}
  {τ : L →ₛₗ[starRingEnd ℂ] L} [IsKilling ℂ L] [FiniteDimensional ℂ L]

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ)
include hF

/-- The point of the alcove of the conjugacy class of an element. -/
def alcovePoint (g : G) : ι → ℝ :=
  (hF.existsUnique_alcove_conj g.2).choose

/-- The point of a class lies in the alcove. -/
theorem alcovePoint_mem (g : G) : hF.alcovePoint g ∈ hF.alcoveSystem.alcove :=
  (hF.existsUnique_alcove_conj g.2).choose_spec.1.1

/-- An element is conjugate to the torus point of its class. -/
theorem exists_conj_alcovePoint (g : G) : ∃ k ∈ G,
    k * torusPoint b φ (hF.alcovePoint g) * k.adjugate = (g : Matrix n n ℂ) :=
  (hF.existsUnique_alcove_conj g.2).choose_spec.1.2

/-- The conjugation map from the group and the alcove onto the group. -/
def orbitMap (p : G × (ι → ℝ)) : G :=
  ⟨p.1 * torusPoint b φ p.2 * (p.1 : Matrix n n ℂ).adjugate,
    mul_mem (mul_mem p.1.2 (hF.torusPoint_mem _)) (hF.adjugate_mem p.1.2)⟩

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The conjugation map is continuous. -/
theorem continuous_orbitMap : Continuous hF.orbitMap :=
  (((continuous_subtype_val.comp continuous_fst).mul
    ((continuous_torusPoint (b := b) (φ := φ)).comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst).matrix_adjugate).subtype_mk _

/-- The class of a conjugate of a torus point of the alcove. -/
theorem alcovePoint_orbitMap {k : G} {x : ι → ℝ} (hx : x ∈ hF.alcoveSystem.alcove) :
    hF.alcovePoint (hF.orbitMap (k, x)) = x :=
  (hF.existsUnique_alcove_conj (hF.orbitMap (k, x)).2).unique
    ⟨hF.alcovePoint_mem _, hF.exists_conj_alcovePoint _⟩ ⟨hx, k, k.2, rfl⟩

/-- The image of the classes in a closed set of the alcove. -/
theorem preimage_alcovePoint (C : Set (ι → ℝ)) :
    hF.alcovePoint ⁻¹' C =
      hF.orbitMap '' (Set.univ ×ˢ (C ∩ hF.alcoveSystem.alcove)) := by
  ext g
  constructor
  · intro hg
    obtain ⟨k, hk, hkg⟩ := hF.exists_conj_alcovePoint g
    exact ⟨(⟨k, hk⟩, hF.alcovePoint g), ⟨trivial, hg, hF.alcovePoint_mem g⟩, Subtype.ext hkg⟩
  · rintro ⟨⟨k, x⟩, ⟨-, hxC, hx⟩, rfl⟩
    rwa [Set.mem_preimage, hF.alcovePoint_orbitMap hx]

/-- **The point of the alcove depends continuously on the element.** -/
theorem continuous_alcovePoint : Continuous hF.alcovePoint := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have : CompactSpace G := isCompact_iff_compactSpace.1 hF.isCompactForm.isCompact
  rw [hF.preimage_alcovePoint]
  exact ((isCompact_univ.prod (hF.alcoveSystem.isCompact_alcove.inter_left hC)).image
    hF.continuous_orbitMap).isClosed

/-- The open face of a point: the points of the alcove at which the same roots take the same
integral values. -/
def openFace (x₀ : ι → ℝ) : Set (ι → ℝ) :=
  {x | x ∈ hF.alcoveSystem.alcove ∧ ∀ α ∈ rootForms b, ∀ k : ℤ, α x = k ↔ α x₀ = k}

/-- The closed face of a point: the points of the alcove at which the roots with integral values
at the point keep these values. -/
def closedFace (x₀ : ι → ℝ) : Set (ι → ℝ) :=
  {x | x ∈ hF.alcoveSystem.alcove ∧ ∀ α ∈ rootForms b, ∀ k : ℤ, α x₀ = k → α x = k}

/-- An open face lies in its closed face. -/
theorem openFace_subset_closedFace (x₀ : ι → ℝ) : hF.openFace x₀ ⊆ hF.closedFace x₀ :=
  fun _ hx => ⟨hx.1, fun α hα k hk => (hx.2 α hα k).2 hk⟩

/-- The point lies in its face. -/
theorem mem_openFace_self {x₀ : ι → ℝ} (hx₀ : x₀ ∈ hF.alcoveSystem.alcove) :
    x₀ ∈ hF.openFace x₀ :=
  ⟨hx₀, fun _ _ _ => Iff.rfl⟩

/-- A closed face is compact. -/
theorem isCompact_closedFace (x₀ : ι → ℝ) : IsCompact (hF.closedFace x₀) := by
  have h : hF.closedFace x₀ = hF.alcoveSystem.alcove ∩
      ⋂ α ∈ rootForms b, ⋂ k : ℤ, {x : ι → ℝ | α x₀ = k → α x = k} := by
    ext x
    simp [closedFace]
  rw [h]
  refine hF.alcoveSystem.isCompact_alcove.inter_right
    (isClosed_biInter fun α _ => isClosed_iInter fun k => ?_)
  by_cases hk : α x₀ = k
  · simpa [hk] using isClosed_eq α.continuous_of_finiteDimensional continuous_const
  · simp [hk]

/-- A closed face is convex. -/
theorem convex_closedFace (x₀ : ι → ℝ) : Convex ℝ (hF.closedFace x₀) := by
  rintro x hx y hy a c ha hc hac
  refine ⟨hF.alcoveSystem.convex_alcove hx.1 hy.1 ha hc hac, fun α hα k hk => ?_⟩
  rw [map_add, map_smul, map_smul, hx.2 α hα k hk, hy.2 α hα k hk, smul_eq_mul, smul_eq_mul,
    ← add_mul, hac, one_mul]

/-- An open face is convex. -/
theorem convex_openFace (x₀ : ι → ℝ) : Convex ℝ (hF.openFace x₀) := by
  rintro x hx y hy a c ha hc hac
  refine ⟨hF.alcoveSystem.convex_alcove hx.1 hy.1 ha hc hac, fun α hα k => ⟨fun hk => ?_,
    ((hF.convex_closedFace x₀) (hF.openFace_subset_closedFace x₀ hx)
      (hF.openFace_subset_closedFace x₀ hy) ha hc hac).2 α hα k⟩⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hac
    exact (hy.2 α hα k).1 (by simpa [hac] using hk)
  rcases eq_or_lt_of_le hc with rfl | hc'
  · rw [add_zero] at hac
    exact (hx.2 α hα k).1 (by simpa [hac] using hk)
  -- the values of a root on the alcove lie in `[0, 1]` up to sign
  have hb : ∀ z ∈ hF.alcoveSystem.alcove, α z ≤ 1 ∧ -1 ≤ α z := fun z hz => by
    refine ⟨hz.2 α hα, ?_⟩
    have h1 := hz.2 _ (hF.neg_mem_rootForms hα)
    rw [LinearMap.neg_apply] at h1
    linarith
  have hsign : 0 ≤ α x ∧ 0 ≤ α y ∨ α x ≤ 0 ∧ α y ≤ 0 := by
    obtain ⟨w, hw, hαw⟩ := hF.alcoveSystem.exists_eq_sum α hα
    have hval : ∀ z, α z = ∑ i, w i * hF.alcoveSystem.simple i z := fun z => by
      conv_lhs => rw [hαw]
      simp
    rcases hw with h | h
    · left
      exact ⟨by rw [hval]; exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (hx.1.1 i),
        by rw [hval]; exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (hy.1.1 i)⟩
    · right
      exact ⟨by rw [hval]; exact Finset.sum_nonpos fun i _ =>
          mul_nonpos_of_nonpos_of_nonneg (h i) (hx.1.1 i),
        by rw [hval]; exact Finset.sum_nonpos fun i _ =>
          mul_nonpos_of_nonpos_of_nonneg (h i) (hy.1.1 i)⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hk
  obtain ⟨hx1, hx2⟩ := hb x hx.1
  obtain ⟨hy1, hy2⟩ := hb y hy.1
  have hk3 : k = 1 ∨ k = 0 ∨ k = -1 := by
    have h1 : (k : ℝ) ≤ 1 := by nlinarith
    have h2 : (-1 : ℝ) ≤ k := by nlinarith
    have : k ≤ 1 := by exact_mod_cast h1
    have : -1 ≤ k := by exact_mod_cast h2
    omega
  have hxk : α x = k := by
    rcases hk3 with rfl | rfl | rfl
    · push_cast at hk ⊢
      nlinarith
    · push_cast at hk ⊢
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
    · push_cast at hk ⊢
      nlinarith
  exact (hx.2 α hα k).1 hxk

/-- **The part of the group over a closed face is closed.** -/
theorem isClosed_preimage_closedFace (x₀ : ι → ℝ) :
    IsClosed (hF.alcovePoint ⁻¹' hF.closedFace x₀) :=
  (hF.isCompact_closedFace x₀).isClosed.preimage hF.continuous_alcovePoint

/-- The centraliser is constant on an open face. -/
theorem centralizerComponent_eq_of_mem_openFace {x₀ x : ι → ℝ} (hx : x ∈ hF.openFace x₀) :
    centralizerComponent φ τ (torusPoint b φ x) = centralizerComponent φ τ (torusPoint b φ x₀) :=
  le_antisymm
    (hF.centralizerComponent_mono fun α hα ⟨k, hk⟩ => ⟨k, (hx.2 α hα k).1 hk⟩)
    (hF.centralizerComponent_mono fun α hα ⟨k, hk⟩ => ⟨k, (hx.2 α hα k).2 hk⟩)

/-- The centraliser of a point of a closed face contains that of the face. -/
theorem centralizerComponent_le_of_mem_closedFace {x₀ x : ι → ℝ} (hx : x ∈ hF.closedFace x₀) :
    centralizerComponent φ τ (torusPoint b φ x₀) ≤ centralizerComponent φ τ (torusPoint b φ x) :=
  hF.centralizerComponent_mono fun α hα ⟨k, hk⟩ => ⟨k, hx.2 α hα k hk⟩

/-- Conjugates of two points of the alcove agree exactly when the points agree and the
conjugating elements are in one coset of the centraliser. -/
theorem orbitMap_eq_iff {k k' : G} {x x' : ι → ℝ} (hx : x ∈ hF.alcoveSystem.alcove)
    (hx' : x' ∈ hF.alcoveSystem.alcove) :
    hF.orbitMap (k, x) = hF.orbitMap (k', x') ↔
      x = x' ∧ (k : Matrix n n ℂ).adjugate * k' ∈
        centralizerComponent φ τ (torusPoint b φ x) := by
  constructor
  · intro h
    have hxx : x = x' := by
      rw [← hF.alcovePoint_orbitMap (k := k) hx, h, hF.alcovePoint_orbitMap hx']
    subst hxx
    refine ⟨rfl, (hF.mem_centralizerComponent_iff hx).2
      ⟨mul_mem (hF.adjugate_mem k.2) k'.2, ?_⟩⟩
    have h1 : (k : Matrix n n ℂ) * torusPoint b φ x * (k : Matrix n n ℂ).adjugate =
        k' * torusPoint b φ x * (k' : Matrix n n ℂ).adjugate := congrArg Subtype.val h
    have h2 := congrArg (fun M => (k : Matrix n n ℂ).adjugate * M * (k' : Matrix n n ℂ)) h1
    simp only [mul_assoc, hF.adjugate_mul k'.2, mul_one,
      ← mul_assoc (k : Matrix n n ℂ).adjugate (k : Matrix n n ℂ), hF.adjugate_mul k.2, one_mul]
      at h2
    show torusPoint b φ x * _ = _ * torusPoint b φ x
    rw [mul_assoc]
    exact h2
  · rintro ⟨rfl, hmem⟩
    refine Subtype.ext ?_
    show (k : Matrix n n ℂ) * torusPoint b φ x * (k : Matrix n n ℂ).adjugate =
      k' * torusPoint b φ x * (k' : Matrix n n ℂ).adjugate
    set c := (k : Matrix n n ℂ).adjugate * k' with hc
    have hcG := hF.centralizerComponent_le _ hmem
    have hk' : (k' : Matrix n n ℂ) = k * c := by
      rw [hc, ← mul_assoc, hF.mul_adjugate k.2, one_mul]
    conv_rhs => rw [hk', Matrix.adjugate_mul_distrib]
    rw [show (k : Matrix n n ℂ) * c * torusPoint b φ x * (c.adjugate * (k : Matrix n n ℂ).adjugate) =
      k * (c * torusPoint b φ x * c.adjugate) * (k : Matrix n n ℂ).adjugate by
        simp only [mul_assoc],
      hF.conj_eq_self_of_commute hcG (commute_of_mem_centralizerComponent hmem)]

/-- The equivalence of elements of the group in one coset of the centraliser of a point. -/
def cosetSetoid (x₀ : ι → ℝ) : Setoid G where
  r g g' := (g : Matrix n n ℂ).adjugate * g' ∈ centralizerComponent φ τ (torusPoint b φ x₀)
  iseqv :=
    { refl := fun g => by
        rw [hF.adjugate_mul g.2]
        exact one_mem _
      symm := fun {g g'} h => by
        have h1 := hF.adjugate_mem_centralizerComponent h
        rwa [Matrix.adjugate_mul_distrib,
          show (g : Matrix n n ℂ).adjugate.adjugate = g from
            left_inv_eq_right_inv (hF.adjugate_mul (hF.adjugate_mem g.2))
              (hF.adjugate_mul g.2)] at h1
      trans := fun {g g' g''} h h' => by
        have h1 := mul_mem h h'
        rwa [mul_assoc, ← mul_assoc (g' : Matrix n n ℂ), hF.mul_adjugate g'.2, one_mul] at h1 }

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The projection to the cosets is an open quotient map. -/
theorem isOpenQuotientMap_mk (x₀ : ι → ℝ) :
    IsOpenQuotientMap (Quotient.mk (hF.cosetSetoid x₀)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  rw [isOpen_coinduced]
  have h : Quotient.mk (hF.cosetSetoid x₀) ⁻¹' (Quotient.mk (hF.cosetSetoid x₀) '' U) =
      ⋃ c : centralizerComponent φ τ (torusPoint b φ x₀),
        (fun g : G => (⟨(g : Matrix n n ℂ) * c,
          mul_mem g.2 (hF.centralizerComponent_le _ c.2)⟩ : G)) ⁻¹' U := by
    ext g
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, hug⟩
      have hmem : (g : Matrix n n ℂ).adjugate * u ∈
          centralizerComponent φ τ (torusPoint b φ x₀) := Quotient.exact hug.symm
      refine ⟨⟨_, hmem⟩, ?_⟩
      have h1 : (⟨(g : Matrix n n ℂ) * ((g : Matrix n n ℂ).adjugate * u),
          mul_mem g.2 (hF.centralizerComponent_le _ hmem)⟩ : G) = u :=
        Subtype.ext ((mul_assoc _ _ _).symm.trans (by rw [hF.mul_adjugate g.2, one_mul]))
      show (⟨(g : Matrix n n ℂ) * ((g : Matrix n n ℂ).adjugate * u), _⟩ : G) ∈ U
      rw [h1]
      exact hu
    · rintro ⟨c, hc⟩
      refine ⟨_, hc, Quotient.sound ?_⟩
      show ((g : Matrix n n ℂ) * c).adjugate * g ∈ _
      rw [Matrix.adjugate_mul_distrib, mul_assoc, hF.adjugate_mul g.2, mul_one]
      exact hF.adjugate_mem_centralizerComponent c.2
  change IsOpen (Quotient.mk (hF.cosetSetoid x₀) ⁻¹' (Quotient.mk (hF.cosetSetoid x₀) '' U))
  rw [h]
  exact isOpen_iUnion fun c =>
    hU.preimage ((continuous_subtype_val.mul continuous_const).subtype_mk _)

/-- The map from cosets and a face to the stratum. -/
def stratumMap (x₀ : ι → ℝ) :
    Quotient (hF.cosetSetoid x₀) × hF.openFace x₀ → hF.alcovePoint ⁻¹' hF.openFace x₀ :=
  fun p => p.1.lift (fun k => ⟨hF.orbitMap (k, (p.2 : ι → ℝ)), by
      rw [Set.mem_preimage, hF.alcovePoint_orbitMap p.2.2.1]
      exact p.2.2⟩)
    fun k k' h => Subtype.ext ((hF.orbitMap_eq_iff p.2.2.1 p.2.2.1).2
      ⟨rfl, (hF.centralizerComponent_eq_of_mem_openFace p.2.2).symm ▸ h⟩)

/-- The map onto the stratum is a continuous closed bijection. -/
theorem isHomeomorph_stratumMap (x₀ : ι → ℝ) : IsHomeomorph (hF.stratumMap x₀) := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 hF.isCompactForm.isCompact
  have : CompactSpace hF.alcoveSystem.alcove :=
    isCompact_iff_compactSpace.1 hF.alcoveSystem.isCompact_alcove
  have hq := (hF.isOpenQuotientMap_mk x₀).prodMap
    (IsOpenQuotientMap.id (X := hF.openFace x₀))
  have hlift : ∀ p : G × hF.openFace x₀,
      ((hF.stratumMap x₀ (Prod.map (Quotient.mk (hF.cosetSetoid x₀)) id p)) : G) =
        hF.orbitMap (p.1, (p.2 : ι → ℝ)) := fun _ => rfl
  have hcont : Continuous (hF.stratumMap x₀) := by
    rw [hq.continuous_comp_iff.symm, Topology.IsInducing.subtypeVal.continuous_iff]
    exact hF.continuous_orbitMap.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hcont, fun C hC => ?_, ?_, ?_⟩
  · -- closed subsets go to closed subsets
    obtain ⟨D, hD, hDeq⟩ : ∃ D : Set (G × (ι → ℝ)), IsClosed D ∧
        (fun p : G × hF.openFace x₀ => (p.1, (p.2 : ι → ℝ))) ⁻¹' D =
          Prod.map (Quotient.mk (hF.cosetSetoid x₀)) id ⁻¹' C := by
      refine (Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal).isClosed_iff.1 ?_
      exact hC.preimage hq.continuous
    have himg : Subtype.val '' (hF.stratumMap x₀ '' C) =
        (hF.orbitMap '' (D ∩ Set.univ ×ˢ hF.alcoveSystem.alcove)) ∩
          hF.alcovePoint ⁻¹' hF.openFace x₀ := by
      ext g
      constructor
      · rintro ⟨s, ⟨⟨q, x⟩, hC', rfl⟩, rfl⟩
        obtain ⟨k, rfl⟩ := Quotient.mk_surjective q
        have hmem : (k, x) ∈ Prod.map (Quotient.mk (hF.cosetSetoid x₀)) id ⁻¹' C := hC'
        rw [← hDeq] at hmem
        exact ⟨⟨(k, (x : ι → ℝ)), ⟨hmem, trivial, x.2.1⟩, rfl⟩, Subtype.prop _⟩
      · rintro ⟨⟨⟨k, x⟩, ⟨hD', -, hx⟩, rfl⟩, hface⟩
        rw [Set.mem_preimage, hF.alcovePoint_orbitMap hx] at hface
        have hmem : ((k, ⟨x, hface⟩) : G × hF.openFace x₀) ∈
            Prod.map (Quotient.mk (hF.cosetSetoid x₀)) id ⁻¹' C := by
          rw [← hDeq]; exact hD'
        exact ⟨_, ⟨_, hmem, rfl⟩, rfl⟩
    have hc : IsClosed (hF.orbitMap '' (D ∩ Set.univ ×ˢ hF.alcoveSystem.alcove)) :=
      (((isCompact_univ.prod hF.alcoveSystem.isCompact_alcove).inter_left hD).image
        hF.continuous_orbitMap).isClosed
    refine (Topology.IsInducing.subtypeVal.isClosed_iff).2 ⟨_, hc, ?_⟩
    rw [← Set.preimage_image_eq (hF.stratumMap x₀ '' C) Subtype.val_injective, himg]
    ext s
    simp
  · rintro ⟨q, x⟩ ⟨q', x'⟩ h
    obtain ⟨k, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨k', rfl⟩ := Quotient.mk_surjective q'
    obtain ⟨hxx, hmem⟩ := (hF.orbitMap_eq_iff x.2.1 x'.2.1).1 (congrArg Subtype.val h)
    rw [hF.centralizerComponent_eq_of_mem_openFace x.2] at hmem
    exact Prod.ext (Quotient.sound hmem) (Subtype.ext hxx)
  · rintro ⟨g, hg⟩
    obtain ⟨k, hk, hkg⟩ := hF.exists_conj_alcovePoint g
    exact ⟨(Quotient.mk _ ⟨k, hk⟩, ⟨hF.alcovePoint g, hg⟩), Subtype.ext (Subtype.ext hkg)⟩

/-- **The homeomorphism onto a stratum.** -/
def stratumHomeomorph (x₀ : ι → ℝ) :
    Quotient (hF.cosetSetoid x₀) × hF.openFace x₀ ≃ₜ hF.alcovePoint ⁻¹' hF.openFace x₀ :=
  (hF.isHomeomorph_stratumMap x₀).homeomorph (hF.stratumMap x₀)

/-- The homeomorphism onto a stratum is conjugation. -/
theorem stratumHomeomorph_mk (x₀ : ι → ℝ) (k : G) (x : hF.openFace x₀) :
    ((hF.stratumHomeomorph x₀ (Quotient.mk _ k, x) : G) : Matrix n n ℂ) =
      k * torusPoint b φ x * (k : Matrix n n ℂ).adjugate := rfl

end IsCompactFrame

end LieStrata
