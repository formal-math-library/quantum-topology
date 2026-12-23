/-
The tori of a horoball truncation close its cusps.
-/
import Canon.Bridge.Proofs.Hyperbolic.DeformedEnds
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationPeripheral
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp

/-!
# The tori of a horoball truncation close its cusps

A horoball truncation of a complete hyperbolic manifold is compact, and its boundary tori lie at the
cusps: the high points of a cusp lie near its torus.  So the structures at these tori have the
surgery coefficients of the official structures at the ends.

## Main statements

* `Published2.Links.HyperbolicStructures.closesCusp_of_isHoroballTruncationBy`
* `Published2.Links.HyperbolicStructures.exists_isCuspFrame_of_isPeripheralPair`
* `Published2.Links.HyperbolicStructures.exists_hasSurgeryCoefficient_iff`
-/

open Set Topology Filter Canon
open scoped MatrixGroups

noncomputable section

namespace Published2.Links.HyperbolicStructures

section Truncation

open Canon.UpperHalfSpace3

variable {ι M : Type*} [TopologicalSpace M] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  (H : IsHoroballTruncationBy Γ g h a b j e)

include H

/-- The translates of the points near a given one have bounded heights in a cusp. -/
theorem exists_forall_height_le (i : ι) (q : UpperHalfSpace3) :
    ∃ T : ℝ, ∀ (γ : Γ) (p : UpperHalfSpace3), dist p q < 1 → ((g i)⁻¹ • γ • p).height ≤ T := by
  have hle : ∀ (γ : Γ) (p : UpperHalfSpace3), dist p q < 1 →
      ((g i)⁻¹ • γ • p).height ≤ Real.exp 1 * ((g i)⁻¹ • γ • q).height := fun γ p hp => by
    refine (height_le_exp_dist ((g i)⁻¹ • γ • q) _).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (height_pos _).le
    rw [dist_smul, dist_comm]
    exact ((γ.1.dist_eq p q).trans_lt hp).le
  by_cases hex : ∃ γ₀ : Γ, h i ≤ ((g i)⁻¹ • γ₀ • q).height
  · obtain ⟨γ₀, hγ₀⟩ := hex
    refine ⟨Real.exp 1 * ((g i)⁻¹ • γ₀ • q).height, fun γ p hp => (hle γ p hp).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le)⟩
    rcases le_total ((g i)⁻¹ • γ • q).height (h i) with hlow | hhigh
    · exact hlow.trans hγ₀
    · obtain ⟨-, m, n, hmn⟩ := H.eq_of_mem_closed (γ := γ * γ₀⁻¹) (p := γ₀ • q) hγ₀ (by
        rwa [mul_smul, inv_smul_smul])
      have h1 := H.height_translation_smul i m n (γ₀ • q)
      rw [← hmn, mul_smul, inv_smul_smul] at h1
      exact h1.le
  · push Not at hex
    exact ⟨Real.exp 1 * h i, fun γ p hp => (hle γ p hp).trans
      (mul_le_mul_of_nonneg_left (hex γ).le (Real.exp_pos 1).le)⟩

variable [Finite ι] (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
  (hφ : (φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
    ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩)

include hφ

/-- The high points of a cusp lie near its torus. -/
theorem exists_forall_mem_of_mem_nhdsSet {i : ι} {W : Set M} (hW : W ∈ 𝓝ˢ (range (e i))) :
    ∃ T : ℝ, ∀ p : UpperHalfSpace3, T < p.height →
      (φ.symm (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (g i • p)) : M) ∈ W := by
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have := H.isEmbedding.t2Space
  have := H.compactSpace
  have hopen : IsOpen (manifoldInterior 3 M) := by
    have e1 : manifoldInterior 3 M = (⋃ i, range (e i))ᶜ := ext fun x => by
      rw [H.mem_manifoldInterior_iff]
      simp
    rw [e1]
    exact (isClosed_iUnion_of_finite fun i => (isCompact_range (H.isEmbedding_torus.continuous.comp
      (continuous_sigmaMk (i := i)))).isClosed).isOpen_compl
  obtain ⟨W', hW'o, hW'e, hW'W⟩ := mem_nhdsSet_iff_exists.1 hW
  set f : UpperHalfSpace3 → M := fun p =>
    φ.symm (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (g i • p)) with hf
  have hmap : ∀ {A : Set M}, A ∈ map f (comap (fun p : UpperHalfSpace3 => p.height) atTop) ↔
      ∃ T : ℝ, ∀ p : UpperHalfSpace3, T < p.height → f p ∈ A := fun {A} => by
    rw [mem_map, ((atTop_basis_Ioi).comap _).mem_iff]
    simp [subset_def]
  have hmain : W'ᶜᶜ ∈ map f (comap (fun p : UpperHalfSpace3 => p.height) atTop) := by
    refine hW'o.isClosed_compl.isCompact.compl_mem_sets_of_nhdsWithin fun x hx => ?_
    -- a point of the interior that lies over the orbit of `q'`
    have horbit : ∀ {y : manifoldInterior 3 M} {q' p : UpperHalfSpace3}, Quotient.mk _ q' = φ y →
        (y : M) = f p → ∃ γ : Γ, γ • q' = g i • p := fun {y q' p} hy hyp => by
      have h1 : y = φ.symm (Quotient.mk _ (g i • p)) := Subtype.ext hyp
      rw [h1, φ.apply_symm_apply] at hy
      exact MulAction.orbitRel_apply.1 (Quotient.exact' hy.symm)
    by_cases hxi : x ∈ manifoldInterior 3 M
    · obtain ⟨q, hq⟩ := Quotient.mk_surjective (φ ⟨x, hxi⟩)
      obtain ⟨T, hT⟩ := exists_forall_height_le H i q
      refine ⟨Subtype.val '' (φ ⁻¹' (Quotient.mk _ '' Metric.ball q 1)),
        mem_nhdsWithin_of_mem_nhds ?_, hmap.2 ⟨T, fun p hp => ?_⟩⟩
      · exact (hopen.isOpenMap_subtype_val _ ((isOpenMap_quotient_mk'_mul _
          Metric.isOpen_ball).preimage φ.continuous)).mem_nhds
            ⟨⟨x, hxi⟩, ⟨q, Metric.mem_ball_self one_pos, hq⟩, rfl⟩
      · rintro ⟨y, ⟨q', hq', hy⟩, hyp⟩
        obtain ⟨γ, hγ⟩ := horbit hy hyp
        have h1 := hT γ q' hq'
        rw [hγ, inv_smul_smul] at h1
        exact hp.not_ge h1
    · rw [H.mem_manifoldInterior_iff] at hxi
      push Not at hxi
      obtain ⟨k, z, rfl⟩ := hxi
      refine ⟨cuspRegion e φ (horoball g h) k, mem_nhdsWithin_of_mem_nhds (mem_nhdsSet_iff_forall.1
        (H.cuspRegion_mem_nhdsSet φ hφ (fun _ => le_rfl) k) _ (mem_range_self z)),
        hmap.2 ⟨h i, fun p hp => ?_⟩⟩
      rintro (⟨z', hz'⟩ | ⟨y, ⟨q', hq', hy⟩, hyp⟩)
      · exact (H.mem_manifoldInterior_iff _).1 (φ.symm _).2 k z' hz'
      · obtain ⟨γ, hγ⟩ := horbit hy hyp
        obtain ⟨rfl, -⟩ := H.eq_of_mem_closed (γ := γ) (mem_horoball.1 hq').le (k := i) (by
          show h i ≤ _
          rw [hγ, inv_smul_smul]
          exact hp.le)
        exact hx (hW'e (mem_range_self z))
  rw [compl_compl, hmap] at hmain
  obtain ⟨T, hT⟩ := hmain
  exact ⟨T, fun p hp => hW'W (hT p hp)⟩

end Truncation

open Hyperbolic

variable {ι M : Type*} [TopologicalSpace M] {X : Type*} [TopologicalSpace X]
  {S : CompleteStructure X} {e : ι → Torus → M} {i : ι} {m l : S.Γ} {g k : SL(2, ℂ)} {a b : ℂ}

/-- **The tori of a truncation close its cusps.** -/
theorem closesCusp_of_isHoroballTruncationBy [Finite ι] {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
    {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3}
    (H : IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M,
      MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3)).Homotopic
        ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩) (i : ι) :
    ClosesCusp S e φ i (g i) := by
  refine fun V => ⟨fun hV => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := exists_forall_mem_of_mem_nhdsSet H φ hφ hV
    refine ⟨T, fun p hp => ?_⟩
    rcases hT (UpperHalfSpace.toOther p) hp with ⟨z, hz⟩ | ⟨y, ⟨v, hv, hvy⟩, hy⟩
    · exact ((H.mem_manifoldInterior_iff _).1 (φ.symm _).2 i z hz).elim
    · rw [Subtype.ext hy, φ.apply_symm_apply] at hvy
      obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' hvy)
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      refine ⟨γ, ?_⟩
      rw [← otherGroupEquiv_smul, UpperHalfSpace.toOther_smul]
      exact (show otherGroupEquiv S.Γ γ • g i • UpperHalfSpace.toOther p = v from hδ) ▸ hv
  · rintro ⟨T, hT⟩
    refine mem_of_superset (H.cuspRegion_mem_nhdsSet φ hφ (d := fun k => max (h k) T)
      (fun _ => le_max_left _ _) i) (union_subset_union_right _ (image_mono (preimage_mono ?_)))
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    obtain ⟨γ, hγ⟩ := hT p ((le_max_right _ _).trans_lt hq)
    refine ⟨_, hγ, Quotient.sound' (MulAction.orbitRel_apply.2 ⟨otherGroupEquiv S.Γ γ, ?_⟩)⟩
    exact (congrArg (otherGroupEquiv S.Γ γ • ·) (UpperHalfSpace.toOther_smul (g i) p).symm).trans
      (otherGroupEquiv_smul γ _)

/-- A torus closes a cusp in all coordinates of this cusp and of its translates. -/
theorem ClosesCusp.of_forall_apply {U : Set M}
    {φ : U ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3}
    (h : ClosesCusp S e φ i g) (γ : S.Γ) {r : ℝ} (hr : 0 < r)
    (hγ : ∀ p, (k⁻¹ • (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p)).t = r * p.t) :
    ClosesCusp S e φ i k := by
  refine fun V => (h V).trans ⟨?_, ?_⟩
  · rintro ⟨T, hT⟩
    refine ⟨r * T, fun p hp => ?_⟩
    obtain ⟨q, hq⟩ : ∃ q, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • q) = k • p :=
      ⟨g⁻¹ • (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm (k • p), by
        rw [smul_inv_smul, IsometryEquiv.apply_symm_apply]⟩
    have h1 := hγ q
    rw [hq, inv_smul_smul] at h1
    obtain ⟨δ, hδ⟩ := hT q (lt_of_mul_lt_mul_left (hp.trans_eq h1) hr.le)
    refine ⟨δ * γ⁻¹, ?_⟩
    rw [← hq]
    show UpperHalfSpace.toOther ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ _)) ∈ V
    rwa [IsometryEquiv.inv_apply_self]
  · rintro ⟨T, hT⟩
    refine ⟨T / r, fun p hp => ?_⟩
    obtain ⟨δ, hδ⟩ := hT (k⁻¹ • (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p)) (by
      rw [hγ]
      exact (div_lt_iff₀' hr).1 hp)
    rw [smul_inv_smul] at hδ
    exact ⟨δ * γ, hδ⟩

/-- Conjugates of the generators of a cusp generate the group of a translate of the cusp. -/
theorem isCuspGenerators_conj (h : S.IsCuspGenerators m l) (γ : S.Γ) :
    S.IsCuspGenerators (γ * m * γ⁻¹) (γ * l * γ⁻¹) := by
  obtain ⟨g, a, b, hab, hm, hl, hmem⟩ := h
  obtain ⟨A, σ, hA⟩ : ∃ (A : SL(2, ℂ)) (σ : ℂ ≃ₗᵢ[ℝ] ℂ), ∀ p : UpperHalfSpace,
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) =
        A • UpperHalfSpace.mk (σ p.z) p.t p.t_pos := by
    obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection
      ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * moebius g)
    · exact ⟨A, LinearIsometryEquiv.refl ℝ ℂ, fun p => congrArg (· p) hA⟩
    · exact ⟨A, Complex.conjLIE, fun p => congrArg (· p) hA⟩
  have hA' : ∀ p : UpperHalfSpace, A • p = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      (g • UpperHalfSpace.mk (σ.symm p.z) p.t p.t_pos) := fun p => by
    rw [hA]
    exact congrArg (A • ·) (UpperHalfSpace.ext (σ.apply_symm_apply _).symm rfl)
  have happly : ∀ (δ : S.Γ) (p : UpperHalfSpace), ((γ * δ * γ⁻¹ : S.Γ) :
      UpperHalfSpace ≃ᵢ UpperHalfSpace) ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
        (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) :=
    fun δ p => congrArg (fun q => (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q)) (IsometryEquiv.inv_apply_self _ p)
  have hconj : ∀ {δ : S.Γ} {c : ℂ},
      (∀ p, (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift c p) →
      ∀ p, ((γ * δ * γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (A • p) =
        A • UpperHalfSpace.shift (σ c) p := fun {δ c} hδ p => by
    rw [hA', happly, hδ, hA]
    refine congrArg (A • ·) (UpperHalfSpace.ext ?_ rfl)
    show σ (σ.symm p.z + c) = p.z + σ c
    rw [map_add, σ.apply_symm_apply]
  refine ⟨A, σ a, σ b, LinearIndependent.pair_iff.2 fun x y hxy => ?_, hconj hm, hconj hl,
    fun δ hδ hne => ?_⟩
  · refine LinearIndependent.pair_iff.1 hab x y (σ.injective ?_)
    rw [map_add, map_smul, map_smul, hxy, map_zero]
  · obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, hqp⟩ := hne
    simp only [hA'] at hqp
    obtain ⟨x, y, hxy⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow hm hl).1
      (hmem (γ⁻¹ * ⟨δ, hδ⟩ * γ : S.Γ) (Subtype.prop _)
        ⟨_, ⟨_, ⟨UpperHalfSpace.mk (σ.symm p.z) p.t p.t_pos, hp, rfl⟩, rfl⟩,
          UpperHalfSpace.mk (σ.symm q.z) q.t q.t_pos, hq,
          (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).injective
            (hqp.trans (IsometryEquiv.apply_inv_self _ _).symm)⟩)
    have h1 : m ^ x * l ^ y = γ⁻¹ * ⟨δ, hδ⟩ * γ := Subtype.ext hxy
    have h2 : (γ * m * γ⁻¹) ^ x * (γ * l * γ⁻¹) ^ y = ⟨δ, hδ⟩ := by
      rw [conj_zpow, conj_zpow]
      calc _ = γ * (m ^ x * l ^ y) * γ⁻¹ := by group
        _ = _ := by rw [h1]; group
    exact (mem_closure_pair_iff_exists_zpow_mul_zpow (hconj hm) (hconj hl)).2
      ⟨x, y, congrArg Subtype.val h2⟩

/-- **Peripheral pairs generate the group of the cusp that their torus closes.** -/
theorem exists_isCuspFrame_of_isPeripheralPair [Finite ι] {g : ι → SL(2, ℂ)} {h : ι → ℝ}
    {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3}
    (H : IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M,
      MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3)).Homotopic
        ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩)
    (hp : IsPeripheralPair e φ i (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l)) :
    ∃ (k : SL(2, ℂ)) (c d : ℂ), IsCuspFrame m l k c d ∧ ClosesCusp S e φ i k := by
  obtain ⟨m₁, hm₁⟩ := (otherGroupEquiv S.Γ).surjective (H.translation i 0 1)
  obtain ⟨l₁, hl₁⟩ := (otherGroupEquiv S.Γ).surjective (H.translation i 1 0)
  have hgen : S.IsCuspGenerators m₁ l₁ := isCuspGenerators_of_isCuspData
    (H.isCuspData (h' := fun i => h i / ‖b i‖) fun i =>
      (mul_div_cancel₀ _ (norm_ne_zero_iff.2 (H.meridian_ne_zero i))).ge) hm₁ hl₁
  obtain ⟨δ, hδm, hδl⟩ := H.exists_conj_of_isPeripheralPair φ hφ (H.isPeripheralPair φ hφ i) hp
  obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
  rw [← hm₁, ← map_mul, ← map_inv, ← map_mul, (otherGroupEquiv S.Γ).apply_eq_iff_eq] at hδm
  rw [← hl₁, ← map_mul, ← map_inv, ← map_mul, (otherGroupEquiv S.Γ).apply_eq_iff_eq] at hδl
  subst hδm hδl
  obtain ⟨k, c, d, hk⟩ := isCuspGenerators_iff.1 (isCuspGenerators_conj hgen γ)
  have hshift : FurtherProofs.HaydenSundberg.IsShift (g i) (b i)
      (m₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) := fun p => UpperHalfSpace.toOther.injective (by
    rw [← otherGroupEquiv_smul, hm₁, H.translation_smul, UpperHalfSpace.toOther_smul,
      UpperHalfSpace.toOther_smul, UpperHalfSpace.toOther_shift, inv_smul_smul]
    simp)
  obtain ⟨w, _, _, hw, -, hsim⟩ := hshift.exists_similarity (H.meridian_ne_zero i) hk.apply_fst
  exact ⟨k, c, d, hk, (closesCusp_of_isHoroballTruncationBy H φ hφ i).of_forall_apply γ
    (norm_pos_iff.2 hw) fun p => (hsim p).2⟩

/-- **Dehn surgery coefficients agree on truncations.** Let `m` and `l` be the meridian and the
longitude of a torus of a horoball truncation. A structure has at this torus the surgery coefficient
`d` in the sense of the proofs, for some complex lengths, exactly if the official structure with the
same developing map has the generalised Dehn surgery coefficient `d` at the end with group generated
by `m` and `l`, and this end is a cusp in case `d = ∞`. -/
theorem exists_hasSurgeryCoefficient_iff [Finite ι] {g : ι → SL(2, ℂ)} {h : ι → ℝ}
    {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3}
    (H : IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M,
      MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3)).Homotopic
        ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩)
    (hp : IsPeripheralPair e φ i (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l))
    (D : HyperbolicDevelopingPair (otherGroup S.Γ)) (d : OnePoint (ℝ × ℝ)) :
    (∃ u v, HasSurgeryCoefficient e φ D i (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l) u v d) ↔
      (DevelopingPair.ofOther S D).HasDehnSurgeryCoefficient m l d ∧
        (d = OnePoint.infty → (DevelopingPair.ofOther S D).IsCuspEnd m l) := by
  obtain ⟨k, c, c', hk, hclose⟩ := exists_isCuspFrame_of_isPeripheralPair H φ hφ hp
  exact hclose.exists_hasSurgeryCoefficient_iff hk d

end Published2.Links.HyperbolicStructures

end
