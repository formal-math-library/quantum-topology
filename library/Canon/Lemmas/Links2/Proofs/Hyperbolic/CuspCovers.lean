/-
Cusp covers of a group of isometries and official systems of horoballs.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Lemmas.Links2.Proofs.Hyperbolic.HoroballSystems

/-!
# Cusp covers and systems of horoballs

The proofs about manifolds of finite volume describe the cusps of a group of isometries by a cusp
cover `Canon.CuspCover`: frames, heights and lattices of translations such that the open horoballs
above the heights are embedded and disjoint in the quotient and leave a compact set. The official
notion is the system of closed horoballs `Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem`
for a basis of the cusps.

## Main results

* `Published2.Links.HoroballSystem.exists_cuspCover_iff`: the data of a cusp cover of the group of a
  complete structure are those for which the closed horoballs of all greater heights are an official
  system.
* `Published2.Links.HoroballSystem.finite_of_cuspCover`: cusp covers have finitely many cusps.
-/

noncomputable section

open Hyperbolic Set
open Canon.UpperHalfSpace3 (frameTranslation translationMatrix toIsometryEquiv)
open scoped MatrixGroups

namespace Published2.Links.HoroballSystem

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- An isometry is the translation by `w` in the frame `g` of the proofs exactly when it is the
translation by `w` in the coordinate `g`. -/
theorem isometryGroupEquiv_eq_frameTranslation_iff {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SL(2, ℂ)} {w : ℂ} : isometryGroupEquiv γ = frameTranslation g w ↔
      ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p := by
  refine ⟨apply_smul_of_frameTranslation, fun h => IsometryEquiv.ext fun q => ?_⟩
  obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
  rw [isometryGroupEquiv_apply, ← smul_inv_smul g p, h, frameTranslation,
    Canon.UpperHalfSpace3.toIsometryEquiv_apply, UpperHalfSpace.toOther_smul,
    UpperHalfSpace.toOther_smul, UpperHalfSpace.toOther_shift, mul_smul, mul_smul, inv_smul_smul]

/-- Cusp covers of the group of a complete structure, in terms of coordinates of its cusps. -/
theorem exists_cuspCover_iff_isCuspCoordinates {ι : Type*} (e : Fin k ≃ ι) {g : ι → SL(2, ℂ)}
    {h' : ι → ℝ} {a b : ι → ℂ} :
    (∃ C : Canon.CuspCover (otherGroup S.Γ) ι,
        C.frame = g ∧ C.height = h' ∧ C.first = a ∧ C.second = b) ↔
      ∃ (hh : ∀ i, 0 < h' i) (m l : Fin k → S.Γ),
        S.IsCuspCoordinates m l (fun i => g (e i) * dilationMatrix (h' (e i)) (hh (e i)))
          (fun i => a (e i) / h' (e i)) fun i => b (e i) / h' (e i) := by
  constructor
  · rintro ⟨C, rfl, rfl, rfl, rfl⟩
    let m : Fin k → S.Γ := fun i => (otherGroupEquiv S.Γ).symm (C.translation (e i) 1 0)
    let l : Fin k → S.Γ := fun i => (otherGroupEquiv S.Γ).symm (C.translation (e i) 0 1)
    have hE : ∀ δ, isometryGroupEquiv ((otherGroupEquiv S.Γ).symm δ).1 = δ.1 := fun δ =>
      congrArg Subtype.val ((otherGroupEquiv S.Γ).apply_symm_apply δ)
    have hm : ∀ i p, (m i).1 (C.frame (e i) • p) =
        C.frame (e i) • UpperHalfSpace.shift (C.first (e i)) p := fun i =>
      apply_smul_of_frameTranslation ((hE _).trans (by simp [Canon.CuspCover.translation]))
    have hl : ∀ i p, (l i).1 (C.frame (e i) • p) =
        C.frame (e i) • UpperHalfSpace.shift (C.second (e i)) p := fun i =>
      apply_smul_of_frameTranslation ((hE _).trans (by simp [Canon.CuspCover.translation]))
    refine ⟨C.height_pos, m, l,
      fun i => linearIndependent_pair_div (C.linearIndependent _) (C.height_pos _).ne',
      fun i => apply_mul_dilationMatrix_smul (hm i) _ _,
      fun i => apply_mul_dilationMatrix_smul (hl i) _ _, ?_,
      UpperHalfSpace.toOther ⁻¹' C.core,
      UpperHalfSpace.toOther.toHomeomorph.isCompact_preimage.2 C.isCompact_core, fun p => ?_⟩
    · rintro i j γ hγ ⟨_, ⟨p, hp, rfl⟩, hq⟩
      rw [mem_horoball_mul_dilationMatrix_iff] at hp hq
      rw [← otherGroupEquiv_smul (Γ := S.Γ) ⟨γ, hγ⟩] at hq
      obtain ⟨hij, x, y, hxy⟩ := C.eq_of_mem _ _ _ _ hp hq
      refine ⟨e.injective hij, (mem_closure_pair_iff_exists_zpow_mul_zpow (hm i) (hl i)).2
        ⟨x, y, isometryGroupEquiv.injective ?_⟩⟩
      rw [isometryGroupEquiv_eq_frameTranslation_iff.2 (zpow_mul_zpow_apply_smul (hm i) (hl i) x y)]
      exact hxy.symm
    · obtain ⟨δ, hδ⟩ := C.exists_smul_mem (UpperHalfSpace.toOther p)
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      rw [otherGroupEquiv_smul] at hδ
      refine ⟨γ.1, γ.2, hδ.imp id ?_⟩
      rintro ⟨i, hi⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      exact mem_iUnion.2 ⟨i, (mem_horoball_mul_dilationMatrix_iff _ _ _).2 hi⟩
  · rintro ⟨hh, m, l, h⟩
    have hm : ∀ i p, (m i).1 (g (e i) • p) = g (e i) • UpperHalfSpace.shift (a (e i)) p := fun i =>
      apply_smul_of_apply_mul_dilationMatrix_smul (h.shift_meridian i)
    have hl : ∀ i p, (l i).1 (g (e i) • p) = g (e i) • UpperHalfSpace.shift (b (e i)) p := fun i =>
      apply_smul_of_apply_mul_dilationMatrix_smul (h.shift_longitude i)
    have hml : ∀ i (x y : ℤ), isometryGroupEquiv ((m i).1 ^ x * (l i).1 ^ y) =
        frameTranslation (g (e i)) (x * a (e i) + y * b (e i)) := fun i x y =>
      isometryGroupEquiv_eq_frameTranslation_iff.2 (zpow_mul_zpow_apply_smul (hm i) (hl i) x y)
    obtain ⟨K, hK, hcov⟩ := h.exists_cover
    refine ⟨{
      frame := g
      height := _
      first := a
      second := b
      core := UpperHalfSpace.toOther '' K
      height_pos := hh
      linearIndependent := ?_
      translation_mem := ?_
      eq_of_mem := ?_
      isCompact_core := hK.image UpperHalfSpace.toOther.continuous
      exists_smul_mem := ?_ }, rfl, rfl, rfl, rfl⟩
    · intro i
      obtain ⟨i, rfl⟩ := e.surjective i
      have hc' : ((h' (e i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hh (e i)).ne'
      simpa [hc'] using linearIndependent_pair_div (h.linearIndependent i)
        (inv_ne_zero (hh (e i)).ne')
    · intro i x y
      obtain ⟨i, rfl⟩ := e.surjective i
      exact ⟨_, S.Γ.mul_mem (S.Γ.zpow_mem (m i).2 x) (S.Γ.zpow_mem (l i).2 y), hml i x y⟩
    · intro i j γ p hp hq
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective p
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective γ
      rw [otherGroupEquiv_smul] at hq
      obtain ⟨rfl, hγ⟩ := h.eq_of_nonempty i j γ.1 γ.2
        ⟨_, ⟨p, (mem_horoball_mul_dilationMatrix_iff _ _ _).2 hp, rfl⟩,
          (mem_horoball_mul_dilationMatrix_iff _ _ _).2 hq⟩
      obtain ⟨x, y, hxy⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow (hm i) (hl i)).1 hγ
      exact ⟨rfl, x, y, (congrArg isometryGroupEquiv hxy.symm).trans (hml i x y)⟩
    · intro p
      obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective p
      obtain ⟨γ, hγ, hp⟩ := hcov p
      refine ⟨otherGroupEquiv S.Γ ⟨γ, hγ⟩, ?_⟩
      rw [otherGroupEquiv_smul]
      refine hp.imp (mem_image_of_mem _) fun h => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact ⟨e i, (mem_horoball_mul_dilationMatrix_iff _ _ _).1 hi⟩

/-- **Cusp covers are limits of official horoball systems.** Let `g i`, `h i`, `a i`, `b i` be
frames, heights and pairs of vectors, for `k` indices `i`. They are those of a cusp cover of the
group of the complete structure `S` in the sense of the proofs exactly when the heights are positive
and the translations by `a i` and `b i` in the frames are a basis of the cusps of `S` for which the
horoballs of all heights greater than `h i` are an official horoball system. -/
theorem exists_cuspCover_iff {ι : Type*} (e : Fin k ≃ ι) {g : ι → SL(2, ℂ)} {h : ι → ℝ}
    {a b : ι → ℂ} :
    (∃ C : Canon.CuspCover (otherGroup S.Γ) ι,
        C.frame = g ∧ C.height = h ∧ C.first = a ∧ C.second = b) ↔
      ∃ (hh : ∀ i, 0 < h i) (B : S.CuspBasis k),
        (∀ i, isometryGroupEquiv (B.meridian i) = frameTranslation (g (e i)) (a (e i))) ∧
        (∀ i, isometryGroupEquiv (B.longitude i) = frameTranslation (g (e i)) (b (e i))) ∧
        ∀ (c : Fin k → ℝ) (hc : ∀ i, h (e i) < c i),
          B.IsHoroballSystem fun i =>
            g (e i) * dilationMatrix (c i) ((hh (e i)).trans (hc i)) := by
  rw [exists_cuspCover_iff_isCuspCoordinates e]
  refine exists_congr fun hh => ?_
  simp only [isometryGroupEquiv_eq_frameTranslation_iff]
  exact exists_isCuspCoordinates_iff fun i => hh (e i)

/-- A cusp cover of any group of isometries has only finitely many cusps, so `exists_cuspCover_iff`
describes all cusp covers of the group of a complete structure. -/
theorem finite_of_cuspCover {ι : Type*} {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (C : Canon.CuspCover (otherGroup Γ) ι) : Finite ι := by
  refine finite_of_horoballs (Γ := Γ)
    (g := fun i => C.frame i * dilationMatrix (C.height i) (C.height_pos i)) ?_
    (UpperHalfSpace.toOther.toHomeomorph.isCompact_preimage.2 C.isCompact_core) fun p => ?_
  · rintro i j γ hγ ⟨_, ⟨p, hp, rfl⟩, hq⟩
    rw [mem_horoball_mul_dilationMatrix_iff] at hp hq
    rw [← otherGroupEquiv_smul (Γ := Γ) ⟨γ, hγ⟩] at hq
    obtain ⟨hij, x, y, hxy⟩ := C.eq_of_mem _ _ _ _ hp hq
    exact ⟨hij, image_horoball_subset (apply_mul_dilationMatrix_smul
      (isometryGroupEquiv_eq_frameTranslation_iff.1 hxy) _ _)⟩
  · obtain ⟨δ, hδ⟩ := C.exists_smul_mem (UpperHalfSpace.toOther p)
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv Γ).surjective δ
    rw [otherGroupEquiv_smul] at hδ
    refine ⟨γ.1, γ.2, hδ.imp id ?_⟩
    rintro ⟨i, hi⟩
    exact mem_iUnion.2 ⟨i, (mem_horoball_mul_dilationMatrix_iff _ _ _).2 hi⟩

end Published2.Links.HoroballSystem

end
