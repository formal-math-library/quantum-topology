/-
The first Betti numbers of the manifolds of a surgery triangle.
-/
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.FillingBetti
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Connected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Traces

/-!
# Betti numbers of surgery triangles

The three manifolds of a surgery triangle are fillings of one exterior.  The sum of the meridians is
zero in the first homology of the exterior.  A filling lowers the rank by one if its meridian has
infinite order, and by zero otherwise.

## Main results

* `FurtherProofs.InstantonKnot.finrank_integralH1_eq_of_isFilling`: the three fillings of a tube.
* `FurtherProofs.InstantonKnot.IsTriangle.betti_eq`: the first Betti numbers of a triangle.
-/

open scoped Manifold ContDiff
open Set Manifold Module SingularHomology Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- If one of three elements with sum zero has infinite order, then at most one has finite order. -/
private theorem not_isOfFinAddOrder_of_sum_eq_zero {G : Type*} [AddCommGroup G] {m : Fin 3 → G}
    (hm : ∑ a, m a = 0) {i j k : Fin 3} (hik : k ≠ i) (hi : IsOfFinAddOrder (m i))
    (hj : ¬IsOfFinAddOrder (m j)) : ¬IsOfFinAddOrder (m k) := fun hk => by
  have hij : j ≠ i := fun h => hj (h ▸ hi)
  have hjk : j ≠ k := fun h => hj (h ▸ hk)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hm
  refine hj (eq_neg_of_add_eq_zero_left hm ▸ .neg ?_)
  refine (AddCommMonoid.addTorsion G).sum_mem fun a ha => ?_
  have := Finset.ne_of_mem_erase ha
  obtain rfl | rfl : a = i ∨ a = k := by omega
  exacts [hi, hk]

section Filling

variable {Y : Type} {Z : Fin 3 → Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [∀ k, TopologicalSpace (Z k)] [∀ k, T2Space (Z k)]
  [∀ k, CompactSpace (Z k)] [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Z k)]
  [∀ k, IsManifold (𝓡 3) ∞ (Z k)] {τ : Circle × ℂ → Y}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) Y (Z k) ∞} {τ' : ∀ k, Circle × ℂ → Z k}

/-- **The first Betti numbers** of the three fillings of a tube: at most one of them is larger than
the others. -/
theorem finrank_integralH1_eq_of_isFilling (hτ : IsTube τ)
    (h : ∀ k : Fin 3, IsFilling k τ (ψ k) (τ' k)) {i j k : Fin 3} (hik : k ≠ i)
    (hb : finrank ℤ (integralH1 (Z i)) = finrank ℤ (integralH1 (Z j)) + 1) :
    finrank ℤ (integralH1 (Z k)) = finrank ℤ (integralH1 (Z j)) := by
  have h0 := hτ.isLocalDiffeomorph.contMDiff.continuous
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace hτ.exterior := isPathConnected_iff_pathConnectedSpace.1
    (hτ.exterior.isOpen.isConnected_iff_isPathConnected.1 hτ.isConnected_exterior)
  have hfin (k) := finite_homology_one_of_compact (𝓡 3) (M := Z k)
  let P : C(Circle × Circle, hτ.exterior) := ⟨fun q => ⟨τ (q.1, q.2),
    hτ.tube_mem_exterior_iff.2 (Circle.coe_ne_zero _)⟩, by fun_prop⟩
  let g : Fin 3 → C(Circle, Circle × Circle) :=
    ![⟨fun z => (1, z), by fun_prop⟩, ⟨fun z => (z, 1), by fun_prop⟩,
      ⟨fun z => (z⁻¹, z⁻¹), by fun_prop⟩]
  have ht (a b : Circle) : turn (a, (b : ℂ)) = (b⁻¹, ((a * b⁻¹ : Circle) : ℂ)) := by
    simpa using turn_real_mul one_pos a b
  have hg (k : Fin 3) (z : Circle) : turn^[k] ((g k z).1, ((g k z).2 : ℂ)) = (1, (z : ℂ)) := by
    fin_cases k
    · rfl
    · exact (ht z 1).trans (by simp)
    · exact ((congrArg turn (ht z⁻¹ z⁻¹)).trans (ht _ _)).trans (by simp)
  let m (k : Fin 3) : integralH1 hτ.exterior :=
    integralH1.map (P.comp (g k)) integralH1.circleGenerator
  have hm : m 2 = -(m 1 + m 0) := by
    have h1 : P.comp (g 2) = (P.comp ⟨fun z => (z, z ^ (1 : ℤ)), by fun_prop⟩).comp
        (Circle.zpowMap (-1)) :=
      ContinuousMap.ext fun z => congrArg P (by simp [g, Circle.zpowMap])
    refine (congrArg (fun c => integralH1.map c integralH1.circleGenerator) h1).trans ?_
    rw [integralH1.map_comp_apply, integralH1.map_zpowMap_circleGenerator, neg_one_zsmul, map_neg,
      integralH1.map_comp_apply, map_slope, one_zsmul, map_add, ← integralH1.map_comp_apply,
      ← integralH1.map_comp_apply]
    rfl
  have hs (k) : (ψ k).source = hτ.exterior := (h k).source_eq
  have he (k) : IsOpenEmbedding ((hτ.exterior : Set Y).domRestrict (ψ k)) :=
    hs k ▸ (ψ k).toOpenPartialHomeomorph.isOpenEmbedding_restrict
  have h3 (k) : (IsOfFinAddOrder (m k) →
        finrank ℤ (integralH1 (Z k)) = finrank ℤ (integralH1 hτ.exterior)) ∧
      (¬IsOfFinAddOrder (m k) →
        finrank ℤ (integralH1 (Z k)) + 1 = finrank ℤ (integralH1 hτ.exterior)) :=
    finrank_integralH1_of_tube
      (t := ⟨τ' k, (h k).right.isLocalDiffeomorph.contMDiff.continuous⟩)
      (i := ⟨_, (he k).continuous⟩) (m := P.comp (g k))
      ((h k).right.isLocalDiffeomorph.isLocalHomeomorph
        |>.isOpenEmbedding_of_injective (h k).right.injective) (he k)
      ((range_domRestrict _ _).trans <|
        (hs k ▸ (ψ k).toPartialEquiv.image_source_eq_target).trans (h k).target_eq)
      fun z => ((h k).apply_tube _ (Circle.coe_ne_zero _)).trans (congrArg (τ' k) (hg k z))
  have hi : IsOfFinAddOrder (m i) := by_contra fun hi => by
    have := (h3 i).2 hi
    rcases em (IsOfFinAddOrder (m j)) with hj | hj
    · have := (h3 j).1 hj
      omega
    · have := (h3 j).2 hj
      omega
  have hj : ¬IsOfFinAddOrder (m j) := fun hj => by
    have := (h3 i).1 hi
    have := (h3 j).1 hj
    omega
  have hsum : ∑ a, m a = 0 := by
    rw [Fin.sum_univ_three, hm]
    abel
  have := (h3 j).2 hj
  have := (h3 k).2 (not_isOfFinAddOrder_of_sum_eq_zero hsum hik hi hj)
  omega

end Filling

namespace IsTriangle

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space}

/-- **The first Betti numbers** of the three manifolds of a surgery triangle: at most one of them is
larger than the others. -/
theorem betti_eq (h : IsTriangle N κ f ν f' ν' hτ ψ τ') {i j k : Fin 3} (hik : k ≠ i)
    (hb : (N i).marked.betti = (N j).marked.betti + 1) :
    (N k).marked.betti = (N j).marked.betti :=
  finrank_integralH1_eq_of_isFilling hτ h.isFilling hik hb

end IsTriangle

end FurtherProofs.InstantonKnot
