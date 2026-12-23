/-
Normalised cusp data of a group of isometries and official systems of horoballs.
-/
import Canon.Lemmas.Links2.Proofs.Hyperbolic.CuspCovers
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspData

/-!
# Normalised cusp data and systems of horoballs

The proofs of the deformation theory describe the cusps of a group of isometries by
`Canon.IsCuspData`: frames and heights of disjoint closed horoballs, in which the meridians are the
translations by `1` and the longitudes those by `τ i`. This is an official system of horoballs
`Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem` in normalised coordinates.

## Main results

* `Published2.Links.HoroballSystem.isCuspData_iff`: cusp data of the group of a complete structure
  are official horoball systems in which the meridians are translations by `1`.
* `Published2.Links.HoroballSystem.exists_otherGroup_eq_of_isCuspData`: every group with cusp data
  is the group of a complete structure.
-/

noncomputable section

open Hyperbolic Set
open scoped MatrixGroups

namespace Published2.Links.HoroballSystem

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- The closed horoball of height `c` in a coordinate, read in the model of the proofs. -/
theorem mem_closedHoroball_mul_dilationMatrix_iff (g : SL(2, ℂ)) {c : ℝ} (hc : 0 < c)
    (p : UpperHalfSpace) :
    p ∈ closedHoroball (g * dilationMatrix c hc) ↔
      c ≤ (g⁻¹ • UpperHalfSpace.toOther p).height := by
  rw [closedHoroball_mul_dilationMatrix, ← UpperHalfSpace.toOther_smul,
    UpperHalfSpace.toOther_height]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [inv_smul_smul]
    exact hq
  · exact fun h => ⟨g⁻¹ • p, h, smul_inv_smul g p⟩

/-- An element of the group is a translation in the model of the proofs when it is one. -/
private theorem forall_smul_eq_iff (γ : S.Γ) (g : SL(2, ℂ)) (w : ℂ) :
    (∀ p : Canon.UpperHalfSpace3, otherGroupEquiv S.Γ γ • g • p =
        g • Canon.UpperHalfSpace3.translationMatrix w • p) ↔
      ∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift w p := by
  rw [UpperHalfSpace.toOther.surjective.forall]
  refine forall_congr' fun p => ?_
  rw [← UpperHalfSpace.toOther_smul, otherGroupEquiv_smul, ← UpperHalfSpace.toOther_shift,
    ← UpperHalfSpace.toOther_smul, UpperHalfSpace.toOther.injective.eq_iff]

private theorem linearIndependent_one_iff (τ : ℂ) :
    LinearIndependent ℝ ![(1 : ℂ), τ] ↔ τ.im ≠ 0 := by
  rw [LinearIndependent.pair_iff' one_ne_zero]
  refine ⟨fun h h0 => h τ.re (Complex.ext (by simp) (by simp [h0])), fun h a ha => h ?_⟩
  rw [← ha]
  simp

/-- **Cusp data are official horoball systems.** Let `g i` and `h i` be frames and heights and
`m i`, `l i` elements of the group of the complete structure `S`, for `k` indices `i`. They are cusp
data in the sense of the proofs, with the numbers `τ i`, exactly when the elements are a basis of
the cusps of `S`, they are the translations by `1` and `τ i` in the frames, and the closed horoballs
of heights `h i` are an official horoball system. -/
theorem isCuspData_iff {ι : Type*} (e : Fin k ≃ ι) {g : ι → SL(2, ℂ)} {h : ι → ℝ}
    {m l : ι → S.Γ} {τ : ι → ℂ} :
    Canon.IsCuspData (otherGroup S.Γ) g h (fun i => otherGroupEquiv S.Γ (m i))
        (fun i => otherGroupEquiv S.Γ (l i)) τ ↔
      ∃ (hh : ∀ i, 0 < h i) (B : S.CuspBasis k),
        B.meridian = m ∘ e ∧ B.longitude = l ∘ e ∧
        (∀ i p, (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift 1 p) ∧
        (∀ i p, (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
          g i • UpperHalfSpace.shift (τ i) p) ∧
        B.IsHoroballSystem fun i => g (e i) * dilationMatrix (h (e i)) (hh (e i)) := by
  constructor
  · intro hd
    have hh := hd.height_pos
    have hm := fun i => (forall_smul_eq_iff _ _ _).1 (hd.meridian_smul i)
    have hl := fun i => (forall_smul_eq_iff _ _ _).1 (hd.longitude_smul i)
    have hab : ∀ i : Fin k, LinearIndependent ℝ ![(1 : ℂ) / h (e i), τ (e i) / h (e i)] := fun i =>
      linearIndependent_pair_div ((linearIndependent_one_iff _).2 (hd.tau_im_ne_zero _)) (hh _).ne'
    have hsep : ∀ i j : Fin k, ∀ γ ∈ S.Γ,
        (γ '' closedHoroball (g (e i) * dilationMatrix (h (e i)) (hh (e i))) ∩
          closedHoroball (g (e j) * dilationMatrix (h (e j)) (hh (e j)))).Nonempty →
        i = j ∧ γ ∈ Subgroup.closure {(m (e i) : UpperHalfSpace ≃ᵢ UpperHalfSpace),
          (l (e i) : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
      rintro i j γ hγ ⟨_, ⟨p, hp, rfl⟩, hq⟩
      rw [mem_closedHoroball_mul_dilationMatrix_iff] at hp hq
      rw [← otherGroupEquiv_smul (Γ := S.Γ) ⟨γ, hγ⟩] at hq
      obtain ⟨hij, x, y, hxy⟩ := hd.eq_of_height_le _ _ _ _ hp hq
      rw [← map_zpow, ← map_zpow, ← map_mul, (otherGroupEquiv S.Γ).injective.eq_iff] at hxy
      refine ⟨e.injective hij, ?_⟩
      rw [show γ = _ from congrArg Subtype.val hxy]
      exact (mem_closure_pair_iff_exists_zpow_mul_zpow (hm _) (hl _)).2 ⟨x, y, rfl⟩
    have hcov : ∃ K : Set UpperHalfSpace, IsCompact K ∧ ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪
        ⋃ i, horoball (g (e i) * dilationMatrix (h (e i)) (hh (e i))) := by
      obtain ⟨K, hK, hcov⟩ := hd.exists_isCompact
      refine ⟨UpperHalfSpace.toOther ⁻¹' K,
        UpperHalfSpace.toOther.toHomeomorph.isCompact_preimage.2 hK, fun p => ?_⟩
      obtain ⟨δ, hδ⟩ := hcov (UpperHalfSpace.toOther p)
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      rw [otherGroupEquiv_smul] at hδ
      refine ⟨γ.1, γ.2, hδ.imp id ?_⟩
      rintro ⟨i, hi⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      exact mem_iUnion.2 ⟨i, (mem_horoball_mul_dilationMatrix_iff _ _ _).2 hi⟩
    have hm' := fun i => apply_mul_dilationMatrix_smul (hm (e i)) (h (e i)) (hh (e i))
    have hl' := fun i => apply_mul_dilationMatrix_smul (hl (e i)) (h (e i)) (hh (e i))
    exact ⟨hh, ⟨m ∘ e, l ∘ e, _, _, _, hab, hm', hl', fun i j γ hγ hne => hsep i j γ hγ
      (hne.mono (inter_subset_inter (image_mono (image_mono fun p (h : 1 < p.t) => h.le))
        (image_mono fun p (h : 1 < p.t) => h.le))), hcov⟩, rfl, rfl, hm, hl,
      fun i => ⟨_, _, hab i, hm' i, hl' i⟩, hsep, hcov⟩
  · rintro ⟨hh, B, hBm, hBl, hm, hl, hab, hsep, K, hK, hcov⟩
    refine ⟨S.isUniformizingGroup.properlyDiscontinuous, S.isUniformizingGroup.eq_one_of_smul_eq,
      hh, fun i => ?_, fun i => (forall_smul_eq_iff _ _ _).2 (hm i),
      fun i => (forall_smul_eq_iff _ _ _).2 (hl i), fun i j γ p hp hq => ?_,
      UpperHalfSpace.toOther '' K, hK.image UpperHalfSpace.toOther.continuous, fun p => ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨a, b, hab, ha, hb⟩ := hab i
      rw [congrFun hBm i] at ha
      rw [congrFun hBl i] at hb
      rw [eq_of_apply_smul_eq ha (apply_mul_dilationMatrix_smul (hm (e i)) _ _),
        eq_of_apply_smul_eq hb (apply_mul_dilationMatrix_smul (hl (e i)) _ _)] at hab
      have h0 : ((h (e i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hh (e i)).ne'
      have h1 := linearIndependent_pair_div hab (inv_ne_zero (hh (e i)).ne')
      simp only [Complex.ofReal_inv, div_inv_eq_mul, div_mul_cancel₀ _ h0] at h1
      exact (linearIndependent_one_iff _).1 h1
    · obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective p
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective γ
      rw [otherGroupEquiv_smul] at hq
      obtain ⟨rfl, hγ⟩ := hsep i j γ.1 γ.2
        ⟨_, ⟨p, (mem_closedHoroball_mul_dilationMatrix_iff _ _ _).2 hp, rfl⟩,
          (mem_closedHoroball_mul_dilationMatrix_iff _ _ _).2 hq⟩
      rw [congrFun hBm i, congrFun hBl i] at hγ
      obtain ⟨x, y, hxy⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow (hm _) (hl _)).1 hγ
      refine ⟨rfl, x, y, ?_⟩
      rw [← map_zpow, ← map_zpow, ← map_mul]
      exact congrArg _ (Subtype.ext hxy.symm)
    · obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective p
      obtain ⟨γ, hγ, hp⟩ := hcov p
      refine ⟨otherGroupEquiv S.Γ ⟨γ, hγ⟩, ?_⟩
      rw [otherGroupEquiv_smul]
      refine hp.imp (mem_image_of_mem _) fun h => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact ⟨e i, (mem_horoball_mul_dilationMatrix_iff _ _ _).1 hi⟩

/-- Every group with cusp data is the group of a complete structure on its orbit space, so
`isCuspData_iff` describes all cusp data for finitely many cusps. -/
theorem exists_otherGroup_eq_of_isCuspData {ι : Type*}
    {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
    {m l : ι → Γ} {τ : ι → ℂ} (hd : Canon.IsCuspData Γ g h m l τ) :
    ∃ S : CompleteStructure (MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3),
      otherGroup S.Γ = Γ :=
  CompleteStructure.exists_otherGroup_eq
    ⟨hd.properlyDiscontinuous, hd.eq_one_of_smul_eq, ⟨Homeomorph.refl _⟩⟩

end Published2.Links.HoroballSystem

end
