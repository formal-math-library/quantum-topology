import Canon.Published3.Convex.Flag
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Vertices, edges and flags of a convex polyhedron

The faces of dimension zero are the exposed points, and a face that is the segment of two points has
dimension one when these points are distinct.  The flags of a polyhedron are the simplices of the
largest dimension in the barycentric subdivision of its boundary.
-/

open Set

namespace Published3

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The segment between two distinct points has dimension one. -/
theorem rank_vectorSpan_segment {v w : E} :
    Module.rank ℝ (vectorSpan ℝ (segment ℝ v w)) = 1 ↔ v ≠ w := by
  rw [vectorSpan_segment, Module.rank_eq_one_iff_finrank_eq_one]
  constructor
  · rintro h rfl
    rw [vsub_self, Submodule.span_zero_singleton, finrank_bot] at h
    exact zero_ne_one h
  · exact fun h => finrank_span_singleton (vsub_ne_zero.2 h.symm)

variable [TopologicalSpace E]

/-- The faces of dimension `0` are the exposed points. -/
theorem isFace_zero_iff {P F : Set E} : IsFace P 0 F ↔ ∃ v ∈ P.exposedPoints ℝ, F = {v} := by
  rw [IsFace, Nat.cast_zero, Submodule.rank_eq_zero, vectorSpan_eq_bot_iff_subsingleton]
  constructor
  · rintro ⟨⟨v, hv⟩, hF, hs⟩
    have h := hs.eq_singleton_of_mem hv
    exact ⟨v, mem_exposedPoints_iff_exposed_singleton.2 (h ▸ hF), h⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Set.singleton_nonempty v, mem_exposedPoints_iff_exposed_singleton.1 hv,
      Set.subsingleton_singleton⟩

/-- A segment is an edge when it is an exposed set and its ends are distinct. -/
theorem isFace_segment_iff {P : Set E} {v w : E} :
    IsFace P 1 (segment ℝ v w) ↔ v ≠ w ∧ IsExposed ℝ P (segment ℝ v w) := by
  rw [IsFace, Nat.cast_one, rank_vectorSpan_segment, and_comm (a := IsExposed _ _ _),
    and_iff_right ⟨v, left_mem_segment ℝ v w⟩]

/-- A face that is contained in another one has a smaller dimension. -/
theorem IsFace.lt_of_ssubset {P F G : Set E} {k l : ℕ} (hF : IsFace P k F) (hG : IsFace P l G)
    (h : F ⊂ G) : k < l := by
  by_contra! hlk
  obtain ⟨⟨x, hx⟩, hF, hk⟩ := hF
  obtain ⟨-, hG, hl⟩ := hG
  obtain ⟨φ, hφ⟩ := hF ⟨x, hx⟩
  have : FiniteDimensional ℝ (vectorSpan ℝ G) :=
    Module.rank_lt_aleph0_iff.1 (hl ▸ Cardinal.natCast_lt_aleph0)
  have hspan : vectorSpan ℝ F = vectorSpan ℝ G :=
    Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ h.subset)
      (by rwa [Module.finrank_eq_of_rank_eq hk, Module.finrank_eq_of_rank_eq hl])
  have hφ0 : vectorSpan ℝ F ≤ LinearMap.ker (φ : E →ₗ[ℝ] ℝ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, z, hz, rfl⟩
    have hy' := hφ ▸ hy
    have hz' := hφ ▸ hz
    simpa [sub_eq_zero] using le_antisymm (hz'.2 y hy'.1) (hy'.2 z hz'.1)
  refine h.not_subset fun y hy => ?_
  have hyx : φ y = φ x := by
    have := hφ0 (hspan ▸ vsub_mem_vectorSpan ℝ hy (h.subset hx))
    simpa [sub_eq_zero] using this
  rw [hφ] at hx ⊢
  exact ⟨hG.subset hy, fun z hz => (hx.2 z hz).trans hyx.ge⟩

/-- A proper face of a polyhedron of dimension `n` has a smaller dimension. -/
theorem IsFace.lt_of_ne {P F : Set E} {k n : ℕ} (hP : IsFace P n P) (hF : IsFace P k F)
    (h : F ≠ P) : k < n :=
  hF.lt_of_ssubset hP (hF.2.1.subset.ssubset_of_ne h)

/-- The dimension of a face. -/
theorem IsFace.unique {P F : Set E} {k l : ℕ} (hk : IsFace P k F) (hl : IsFace P l F) : k = l :=
  Nat.cast_injective (R := Cardinal) (hk.2.2.symm.trans hl.2.2)

/-- In the barycentric subdivision of the boundary of a polyhedron of dimension `n` the simplices
with `n` vertices are the flags. -/
theorem mem_boundarySubdivision_and_card_iff {P : Set E} {n : ℕ} (hn : n ≠ 0) (hP : IsFace P n P)
    {s : Finset {F : Set E // F ≠ P ∧ ∃ k : ℕ, IsFace P k F}} :
    s ∈ boundarySubdivision P ∧ s.card = n ↔
      ∃ F : Fin n → {F : Set E // F ≠ P ∧ ∃ k : ℕ, IsFace P k F},
        IsFlag P (fun i => (F i : Set E)) ∧ range F = s := by
  constructor
  · rintro ⟨⟨-, hs⟩, hcard⟩
    choose d hd using fun F : {F : Set E // F ≠ P ∧ ∃ k : ℕ, IsFace P k F} => F.2.2
    have hmono : ∀ F ∈ s, ∀ G ∈ s, d F ≤ d G → F ≤ G := fun F hF G hG h =>
      (hs.total hF hG).elim id fun hGF => hGF.eq_or_lt.elim (fun e => e.ge) fun hlt =>
        absurd ((hd G).lt_of_ssubset (hd F) hlt) h.not_gt
    have hinj : InjOn (fun F => (⟨d F, hP.lt_of_ne (hd F) F.2.1⟩ : Fin n)) s := fun F hF G hG h =>
      have h : d F = d G := congrArg Fin.val h
      (hmono F hF G hG h.le).antisymm (hmono G hG F hF h.ge)
    have hsurj : ∀ i : Fin n, ∃ F ∈ s, d F = i := fun i => by
      have h := Finset.surjOn_of_injOn_of_card_le _ (t := Finset.univ) (fun _ _ => by simp) hinj
        (by simp [hcard])
      obtain ⟨F, hF, h⟩ := h (Finset.mem_coe.2 (Finset.mem_univ i))
      exact ⟨F, hF, congrArg Fin.val h⟩
    choose F hF hFd using hsurj
    refine ⟨F, ⟨hP, fun i => hFd i ▸ hd (F i), fun i j h =>
      hmono _ (hF i) _ (hF j) (by rw [hFd, hFd]; exact h)⟩, Subset.antisymm ?_ fun G hG => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hF i
    · exact ⟨⟨d G, hP.lt_of_ne (hd G) G.2.1⟩, hinj (hF _) hG (Fin.ext (hFd _))⟩
  · rintro ⟨F, ⟨-, hF, hmono⟩, hs⟩
    have hinj : Function.Injective F := fun i j h =>
      Fin.ext ((hF i).unique (l := j) (by simp only [h, hF j]))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Finset.coe_nonempty.1 (hs ▸ ⟨F ⟨0, Nat.pos_of_ne_zero hn⟩, mem_range_self _⟩)
    · rw [← hs]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
      exact (le_total i j).imp (hmono ·) (hmono ·)
    · rw [← Set.ncard_coe_finset, ← hs, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ,
        Nat.card_fin]

end Published3
