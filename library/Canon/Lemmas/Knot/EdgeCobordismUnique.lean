/-
The edge cobordisms of a cube of resolutions are unique up to isotopies of the balls.
-/
import Canon.Lemmas.Knot.EdgeCobordismComponents
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Tetrahedron
import Canon.Lemmas.Manifold.CircleTubeStructure
import Canon.Lemmas.Skein.Fibred.Implant

/-!
# Uniqueness of edge cobordisms

The edge cobordism `S_vu` of a cube of resolutions is drawn in each ball with a saddle that is moved
by a homeomorphism of the ball at each height. Two surfaces drawn in this way differ by a
homeomorphism of `M × ℝ` that keeps the heights and moves points inside the balls only.

## Main results

* `Knot.exists_homeomorph_ball`: a homeomorphism of the ball at each height acts on `M × ℝ`.
* `Knot.IsEdgeCobordism.exists_homeomorph`: the uniqueness of the edge cobordism.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}

/-- A homeomorphism of the unit ball of `ℝ³` at each height that fixes the rest of `ℝ³` acts on
`M × ℝ` through a coordinate ball of `M`. -/
theorem exists_homeomorph_ball {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Skein.IsOrientedBall o φ)
    (g : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hg : ∀ q, (g q).2 = q.2) (hg' : ∀ q, 1 ≤ ‖q.1‖ → g q = q) :
    ∃ F : (M × ℝ) ≃ₜ (M × ℝ), (∀ p, (F p).2 = p.2) ∧
      (∀ q, ‖q.1‖ ≤ 1 → F (Prod.map φ id q) = Prod.map φ id (g q)) ∧
      ∀ p : M × ℝ, p.1 ∉ φ '' closedBall 0 1 → F p = p := by
  obtain ⟨ψ, hψ, hinj, he⟩ := hφ.exists_injective
  have hloc := Skein.isLocalDiffeomorph_of_preserves hψ.1 hψ.2.1
  have hemb : IsOpenEmbedding (Prod.map ψ (id : ℝ → ℝ)) :=
    (hloc.isLocalHomeomorph.isOpenEmbedding_of_injective hinj).prodMap .id
  have hq {q : EuclideanSpace ℝ (Fin 3) × ℝ} (h : ‖q.1‖ ≤ 1) :
      Prod.map ψ id q = Prod.map φ id q :=
    Prod.ext (he _ (closedBall_subset_standardBall (by simpa using h))) rfl
  have hgn {q : EuclideanSpace ℝ (Fin 3) × ℝ} (h : ‖q.1‖ ≤ 1) : ‖(g q).1‖ ≤ 1 := by
    by_contra h'
    rw [← g.injective (hg' _ (not_le.1 h').le)] at h
    exact h' h
  have hc : IsClosed (Prod.fst ⁻¹' (ψ '' closedBall 0 1) : Set (M × ℝ)) :=
    ((isCompact_closedBall _ _).image hψ.1.continuous).isClosed.preimage continuous_fst
  obtain ⟨F, hF, hF'⟩ := hemb.exists_homeomorph_extend g fun a ha => by
    have hac : a ∉ Prod.fst ⁻¹' (ψ '' closedBall 0 1) := fun ⟨y, _, hy⟩ =>
      ha ⟨(y, a.2), Prod.ext hy rfl⟩
    filter_upwards [hc.isOpen_compl.mem_nhds hac] with x hx w hw
    exact hg' w (le_of_not_gt fun h => hx ⟨w.1, by simpa using h.le, congrArg Prod.fst hw⟩)
  refine ⟨F, fun p => ?_, fun q h => ?_, fun p hp => ?_⟩
  · by_cases h : p ∈ range (Prod.map ψ id)
    · obtain ⟨w, rfl⟩ := h
      rw [hF]
      exact hg w
    · rw [hF' p h]
  · rw [← hq h, hF, hq (hgn h)]
  · by_cases h : p ∈ range (Prod.map ψ id)
    · obtain ⟨w, rfl⟩ := h
      rw [hF, hg' w (le_of_not_gt fun h => hp ?_)]
      exact ⟨w.1, by simpa using h.le,
        (he _ (closedBall_subset_standardBall (by simpa using h.le))).symm⟩
    · exact hF' p h

/-- Homeomorphisms of the unit ball of `ℝ³` at each height, one for each of finitely many disjoint
coordinate balls of `M`, act on `M × ℝ` together. -/
theorem exists_homeomorph_balls {ι : Type*} {φ : ι → EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ∀ i, Skein.IsOrientedBall o (φ i))
    (hd : Pairwise fun i j => Disjoint (φ i '' closedBall 0 1) (φ j '' closedBall 0 1))
    (g : ι → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ)) (s : Finset ι)
    (hg : ∀ i ∈ s, ∀ q, (g i q).2 = q.2) (hg' : ∀ i ∈ s, ∀ q, 1 ≤ ‖q.1‖ → g i q = q) :
    ∃ F : (M × ℝ) ≃ₜ (M × ℝ), (∀ p, (F p).2 = p.2) ∧
      (∀ i ∈ s, ∀ q, ‖q.1‖ ≤ 1 → F (Prod.map (φ i) id q) = Prod.map (φ i) id (g i q)) ∧
      ∀ p : M × ℝ, (∀ i ∈ s, p.1 ∉ φ i '' closedBall 0 1) → F p = p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.refl _, fun _ => rfl, by simp, fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨F, h₁, h₂, h₃⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      fun j hj => hg' j (Finset.mem_insert_of_mem hj)
    obtain ⟨G, k₁, k₂, k₃⟩ := exists_homeomorph_ball (hφ i) (g i)
      (hg i (Finset.mem_insert_self _ _)) (hg' i (Finset.mem_insert_self _ _))
    have hn {j : ι} {q : EuclideanSpace ℝ (Fin 3) × ℝ} (h : ‖q.1‖ ≤ 1) :
        (Prod.map (φ j) id q : M × ℝ).1 ∈ φ j '' closedBall 0 1 := ⟨q.1, by simpa using h, rfl⟩
    have hgn {j : ι} (hj : j ∈ s) {q : EuclideanSpace ℝ (Fin 3) × ℝ} (h : ‖q.1‖ ≤ 1) :
        ‖(g j q).1‖ ≤ 1 := by
      by_contra h'
      rw [← (g j).injective (hg' j (Finset.mem_insert_of_mem hj) _ (not_le.1 h').le)] at h
      exact h' h
    refine ⟨F.trans G, fun p => (k₁ _).trans (h₁ p), fun j hj q hq => ?_, fun p hp => ?_⟩
    · obtain rfl | hjs := Finset.mem_insert.1 hj
      · show G (F _) = _
        rw [h₃ _ fun k hk hq' => disjoint_left.1 (hd (ne_of_mem_of_not_mem hk hi)) hq' (hn hq),
          k₂ q hq]
      · show G (F _) = _
        rw [h₂ j hjs q hq, k₃ _ fun hq' => disjoint_left.1 (hd (ne_of_mem_of_not_mem hjs hi))
          (hn (hgn hjs hq)) hq']
    · show G (F p) = p
      rw [h₃ p fun j hj => hp j (Finset.mem_insert_of_mem hj),
        k₃ p (hp i (Finset.mem_insert_self _ _))]

/-- **The edge cobordism is unique up to isotopies of the balls.** Two surfaces `S_vu` for the same
cube of resolutions and the same balls differ by a homeomorphism of `M × ℝ` that keeps the heights
and fixes every point over the complement of the balls with a saddle. -/
theorem IsEdgeCobordism.exists_homeomorph {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
    {K : ∀ v, Link I M (n v)} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → M} {v u : Fin N → ZMod 3}
    {S S' : Set (M × ℝ)} (hS : IsEdgeCobordism o K φ v u S) (hS' : IsEdgeCobordism o K φ v u S') :
    ∃ F : (M × ℝ) ≃ₜ (M × ℝ), (∀ p, (F p).2 = p.2) ∧
      (∀ p : M × ℝ, (∀ i, v i = u i + 1 → p.1 ∉ φ i '' closedBall 0 1) → F p = p) ∧
      F '' S = S' := by
  classical
  obtain ⟨⟨hφ, hd, -⟩, -, -, -, hout, hin, -⟩ := hS
  obtain ⟨-, -, -, -, hout', hin', -⟩ := hS'
  let s : Finset (Fin N) := {i | v i = u i + 1}
  have hs {i : Fin N} : i ∈ s ↔ v i = u i + 1 := by simp [s]
  choose! A hA₁ hA₂ hA using hin
  choose! B hB₁ hB₂ hB using hin'
  have hA' {i : Fin N} (hi : i ∈ s) {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : 1 ≤ ‖q.1‖) :
      (A i).symm q = q := (A i).symm_apply_eq.2 (hA₂ i (hs.1 hi) q hq).symm
  have hA'' {i : Fin N} (hi : i ∈ s) (q : EuclideanSpace ℝ (Fin 3) × ℝ) :
      ((A i).symm q).2 = q.2 := by
    rw [← hA₁ i (hs.1 hi), Homeomorph.apply_symm_apply]
  obtain ⟨F, h₁, h₂, h₃⟩ := exists_homeomorph_balls hφ hd (fun i => (A i).symm.trans (B i)) s
    (fun i hi q => (hB₁ i (hs.1 hi) _).trans (hA'' hi q))
    fun i hi q hq => (congrArg (B i) (hA' hi hq)).trans (hB₂ i (hs.1 hi) q hq)
  have hn {i : Fin N} (hi : i ∈ s) {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : ‖q.1‖ ≤ 1) :
      ‖(A i q).1‖ ≤ 1 := by
    by_contra h
    rw [← (A i).injective (hA₂ i (hs.1 hi) _ (not_le.1 h).le)] at hq
    exact h hq
  refine ⟨F, h₁, fun p hp => h₃ p fun i hi => hp i (hs.1 hi), ?_⟩
  have hball {i : Fin N} (hi : i ∈ s) : F '' (S ∩ (φ i '' closedBall 0 1) ×ˢ univ) =
      S' ∩ (φ i '' closedBall 0 1) ×ˢ univ := by
    rw [hA i (hs.1 hi), hB i (hs.1 hi), image_image, image_image, image_image]
    refine image_congr fun q hq => ?_
    rw [h₂ i hi _ (hn hi (norm_le_one_of_mem_saddlePicture _ hq)), Homeomorph.trans_apply,
      Homeomorph.symm_apply_apply]
  have hmem (p : M × ℝ) : (∃ i ∈ s, p.1 ∈ φ i '' closedBall 0 1) ∨
      (p ∈ S ↔ p ∈ S') ∧ F p = p := by
    by_cases hp : ∃ i ∈ s, p.1 ∈ φ i '' closedBall 0 1
    · exact .inl hp
    · refine .inr ⟨?_, h₃ p fun i hi h => hp ⟨i, hi, h⟩⟩
      have h : p ∉ (⋃ i ∈ {i | v i = u i + 1}, φ i '' closedBall 0 1) ×ˢ (univ : Set ℝ) :=
        fun ⟨h, _⟩ => have ⟨i, hi, h⟩ := mem_iUnion₂.1 h; hp ⟨i, hs.2 hi, h⟩
      exact ⟨fun h' => ((hout.trans hout'.symm).subset ⟨h', h⟩).1,
        fun h' => ((hout.trans hout'.symm).superset ⟨h', h⟩).1⟩
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, hi, h⟩ | ⟨h, h'⟩ := hmem p
    · exact ((hball hi).subset ⟨p, ⟨hp, h, trivial⟩, rfl⟩).1
    · exact h'.symm ▸ h.1 hp
  · obtain ⟨i, hi, h⟩ | ⟨h, h'⟩ := hmem p
    · obtain ⟨q, hq, rfl⟩ := (hball hi).superset ⟨hp, h, trivial⟩
      exact ⟨q, hq.1, rfl⟩
    · exact ⟨p, h.2 hp, h'⟩

end Knot
