/-
The spaces of decorated spheres.
-/
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres
import Canon.Lemmas.Topology.SimplexToClosedBallBijective
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Decorated spheres are spheres

The realisation of a decorated sphere of dimension `m` is homeomorphic to the unit sphere of
`ℝ ^ (m + 1)`.

## Main results

* `FurtherNotions.DefectData.nonempty_homeomorph_sphere`: the homeomorphism.
-/

open Finset Metric DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherNotions.DefectData

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The underlying complex has the same points. -/
theorem points_underlying (P : StratifiedComplex L c) : P.underlying.points = P.points := by
  have hf : P.underlying.faces = P.faces := by
    ext s
    simp [mem_faces, underlying]
  have hv : P.underlying.vertexFinset = P.vertexFinset := by
    ext v
    simp [vertexFinset, vertices, hf]
  ext w
  simp [points, support, hf, hv]

/-- The unit sphere of the supremum norm is that of the Euclidean norm. -/
theorem nonempty_homeomorph_unitSphere (m : ℕ) :
    Nonempty (sphere (0 : Fin m → ℝ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  have hc : Convex ℝ (e ⁻¹' closedBall 0 1) :=
    (convex_closedBall (0 : Fin m → ℝ) 1).is_linear_preimage e.toLinearMap.isLinear
  have hi : (interior (e ⁻¹' closedBall 0 1)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.2 (e.continuous.continuousAt.preimage_mem_nhds ?_)⟩
    rw [map_zero]
    exact closedBall_mem_nhds _ one_pos
  have hb : Bornology.IsBounded (e ⁻¹' closedBall 0 1) :=
    (e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)).isBounded
  obtain ⟨h, -, -, hs⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb
  have hf : frontier (e ⁻¹' closedBall 0 1) = e ⁻¹' sphere 0 1 := by
    rw [← frontier_closedBall (0 : Fin m → ℝ) one_ne_zero]
    exact (e.toHomeomorph.preimage_frontier _).symm
  refine ⟨((e.toHomeomorph.symm.trans h).image _).trans (Homeomorph.setCongr ?_)⟩
  rw [← hs, hf]
  exact (Set.image_comp h e.symm _).trans (congrArg _ (e.symm.image_eq_preimage_symm _))

variable {o : ℤˣ} {y : L (Fin.last n)}

/-- The simplices of the plain sphere are the proper faces of a simplex. -/
theorem mem_faces_joinSphere (hc : c ≤ n + 1) {s : Finset ℕ} :
    s ∈ (joinSphere c ⟨Fin.last n, y⟩ o (StratifiedComplex.empty L (n + 1))).faces ↔
      ∃ t, t.Nonempty ∧ t ⊂ range (n + 1 - c + 1) ∧ s = t.image (2 * ·) := by
  have key : s ∈ (joinSphere c ⟨Fin.last n, y⟩ o (StratifiedComplex.empty L (n + 1))).faces ↔
      s ≠ ∅ ∧ evenPart s ⊂ range (n + 1 - c + 1) ∧ oddPart s = ∅ := by
    change (joinLabel c ⟨Fin.last n, y⟩ (StratifiedComplex.empty L (n + 1)) s).isSome ↔ _
    unfold joinLabel
    split_ifs with h h'
    · refine iff_of_false (by simp) fun h' => ?_
      rcases h with h | h | h
      exacts [h'.1 h, h h'.2.1, absurd h (by simpa using hc)]
    · simp only [not_or, not_not] at h
      exact iff_of_true rfl ⟨h.1, h.2.1, h'⟩
    · exact iff_of_false (by simp [StratifiedComplex.empty]) fun h => h' h.2.2
  rw [key]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hs := eq_union_parts s
    rw [h₃, image_empty, union_empty] at hs
    exact ⟨evenPart s, image_nonempty.1 (hs ▸ nonempty_iff_ne_empty.2 h₁), h₂, hs⟩
  · rintro ⟨t, h₁, h₂, rfl⟩
    have he : evenPart (t.image (2 * ·)) = t := by
      ext a
      simp [evenPart]
    have ho : oddPart (t.image (2 * ·)) = ∅ := by
      ext a
      simp [oddPart]
    exact ⟨(h₁.image _).ne_empty, he.symm ▸ h₂, ho⟩

/-- The points of the plain sphere are those of a simplex with a vanishing coordinate. -/
theorem exists_homeomorph_boundary (hc : c ≤ n + 1) :
    ∃ e : (joinSphere c ⟨Fin.last n, y⟩ o (StratifiedComplex.empty L (n + 1))).Space ≃ₜ
        {x : stdSimplex ℝ (Fin (n + 1 - c + 1)) // ∃ i, x.1 i = 0},
      ∀ w, w.1 = Function.extend (fun j : Fin (n + 1 - c + 1) => 2 * (j : ℕ)) (e w).1.1 0 := by
  set T := joinSphere c ⟨Fin.last n, y⟩ o (StratifiedComplex.empty L (n + 1))
  have key (w : T.Space) : (∀ v, (∀ j : Fin (n + 1 - c + 1), 2 * (j : ℕ) ≠ v) → w.1 v = 0) ∧
      ∑ j : Fin (n + 1 - c + 1), w.1 (2 * j) = 1 ∧ ∃ j : Fin (n + 1 - c + 1), w.1 (2 * j) = 0 := by
    obtain ⟨t, -, ht, hs⟩ := (mem_faces_joinSphere hc).1 w.2.2.2.1
    have h₀ {j : ℕ} (hj : j ∉ t) : w.1 (2 * j) = 0 :=
      eq_zero_of_support_subset w hs.subset (by simpa using hj)
    refine ⟨fun v hv => eq_zero_of_support_subset w hs.subset fun h => ?_, ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
      exact hv ⟨j, mem_range.1 (ht.1 hj)⟩ rfl
    · rw [Fin.sum_univ_eq_sum_range fun j => w.1 (2 * j), ← sum_subset ht.1 fun j _ => h₀]
      refine Eq.trans ?_ (sum_eq_one _ w (subset_vertexFinset w.2.2.2.1) subset_rfl)
      rw [hs, sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left two_pos h]
    · obtain ⟨j, hj, hjt⟩ := exists_of_ssubset ht
      exact ⟨⟨j, mem_range.1 hj⟩, h₀ hjt⟩
  let f (w : T.Space) : {x : stdSimplex ℝ (Fin (n + 1 - c + 1)) // ∃ i, x.1 i = 0} :=
    ⟨⟨fun j => w.1 (2 * j), fun j => w.2.1 _, (key w).2.1⟩, (key w).2.2⟩
  have hf : Continuous f := continuous_induced_rng.2 (continuous_induced_rng.2
    (continuous_pi fun j => (continuous_apply (2 * (j : ℕ))).comp continuous_subtype_val))
  have he : Function.Injective fun j : Fin (n + 1 - c + 1) => 2 * (j : ℕ) := fun a b h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_left two_pos h)
  have hb : Function.Bijective f := by
    refine ⟨fun w w' h => Subtype.ext (funext fun v => ?_), fun x => ?_⟩
    · by_cases hv : ∃ j : Fin (n + 1 - c + 1), 2 * (j : ℕ) = v
      · obtain ⟨j, rfl⟩ := hv
        exact congrFun (congrArg (fun x => x.1.1) h) j
      · rw [not_exists] at hv
        rw [(key w).1 v hv, (key w').1 v hv]
    · obtain ⟨⟨x, h₀, h₁⟩, i, hi⟩ := x
      let w : ℕ → ℝ := Function.extend (fun j : Fin (n + 1 - c + 1) => 2 * (j : ℕ)) x 0
      have hw (j : Fin (n + 1 - c + 1)) : w (2 * j) = x j := he.extend_apply _ _ j
      have hw₀ {v : ℕ} (hv : ¬ ∃ j : Fin (n + 1 - c + 1), 2 * (j : ℕ) = v) : w v = 0 :=
        Function.extend_apply' _ _ _ hv
      have hs : ∑ j ∈ (range (n + 1 - c + 1)).erase i, w (2 * j) = 1 := by
        rw [sum_erase (f := fun j => w (2 * j)) _ ((hw i).trans hi),
          ← Fin.sum_univ_eq_sum_range fun j => w (2 * j)]
        exact (sum_congr rfl fun j _ => hw j).trans h₁
      have ht : ((range (n + 1 - c + 1)).erase i).Nonempty := nonempty_iff_ne_empty.2 fun h => by
        simp [h] at hs
      refine ⟨⟨w, mem_points_of_mem_faces ((mem_faces_joinSphere hc).2
        ⟨_, ht, erase_ssubset (mem_range.2 i.2), rfl⟩) (fun v => ?_) (fun v hv => ?_) ?_⟩,
        Subtype.ext (Subtype.ext (funext hw))⟩
      · by_cases hv : ∃ j : Fin (n + 1 - c + 1), 2 * (j : ℕ) = v
        · obtain ⟨j, rfl⟩ := hv
          exact (h₀ j).trans_eq (hw j).symm
        · exact (hw₀ hv).ge
      · by_cases hv' : ∃ j : Fin (n + 1 - c + 1), 2 * (j : ℕ) = v
        · obtain ⟨j, rfl⟩ := hv'
          obtain rfl : j = i := by
            by_contra hji
            exact hv (mem_image_of_mem _ (mem_erase.2
              ⟨fun h => hji (Fin.ext h), mem_range.2 j.2⟩))
          exact (hw j).trans hi
        · exact hw₀ hv'
      · rwa [sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left two_pos h]
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb), fun w => funext fun v => ?_⟩
  by_cases hv : ∃ j : Fin (n + 1 - c + 1), 2 * (j : ℕ) = v
  · obtain ⟨j, rfl⟩ := hv
    exact (he.extend_apply (fun j => w.1 (2 * j)) 0 j).symm
  · exact ((key w).1 v (not_exists.1 hv)).trans (Function.extend_apply' _ (0 : ℕ → ℝ) v hv).symm

/-- The realisation of the plain sphere is a sphere. -/
theorem nonempty_homeomorph_joinSphere (hc : c ≤ n + 1) :
    Nonempty ((joinSphere c ⟨Fin.last n, y⟩ o (StratifiedComplex.empty L (n + 1))).Space ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1 - c))) 1) := by
  obtain ⟨e, -⟩ := exists_homeomorph_boundary (o := o) (y := y) hc
  obtain ⟨f⟩ := nonempty_homeomorph_unitSphere (n + 1 - c)
  let g : {z : closedBall (0 : Fin (n + 1 - c) → ℝ) 1 // ‖(z : Fin (n + 1 - c) → ℝ)‖ = 1} ≃ₜ
      sphere (0 : Fin (n + 1 - c) → ℝ) 1 :=
    { toFun z := ⟨z.1.1, mem_sphere_zero_iff_norm.2 z.2⟩
      invFun z := ⟨⟨z.1, sphere_subset_closedBall z.2⟩, mem_sphere_zero_iff_norm.1 z.2⟩ }
  exact ⟨e.trans (((stdSimplex.toClosedBallHomeomorph _).subtype fun x =>
    (stdSimplex.norm_toClosedBall_eq_one_iff _ x).symm).trans (g.trans f))⟩

/-- The realisation of a decorated sphere is a sphere. -/
theorem nonempty_homeomorph_sphere {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    {i : Fin n} {S : StratifiedComplex L (i + 1)} (h : IsDefectSphere adj S) :
    Nonempty (S.Space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n - i))) 1) := by
  obtain ⟨-, o, ⟨e⟩⟩ := h
  obtain ⟨f⟩ := nonempty_homeomorph_joinSphere (L := bulkLabels n) (o := o) (y := ⟨⟨⟩, rfl⟩)
    (Nat.succ_le_succ i.isLt.le)
  rw [Nat.add_sub_add_right] at f
  exact ⟨(Homeomorph.setCongr (points_underlying S).symm).trans (e.toHomeomorph.trans f)⟩

end FurtherNotions.DefectData

end
