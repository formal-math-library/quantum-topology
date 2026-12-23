/-
The rays without planar neighbourhoods in the models of a simple polyhedron.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.PlanarPoint
import Canon.Lemmas.Topology.PiecewiseLinear.NonplanarArcs
import Canon.Lemmas.Topology.PiecewiseLinear.SkeletonModel

/-!
# The rays of the models

The three models of the points of a simple polyhedron are a disc, three half discs with a common
diameter and the cone over the edges of a tetrahedron.  Their points without a neighbourhood in the
plane form `0`, `2` and `4` rays from the centre.

## Main results

* `FurtherTheory.SimpleComplex.exists_rays`: the rays of the three models.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex SpineWitness SpineModel SimplePolyhedronSanity

namespace FurtherTheory.SimpleComplex

/-- The vertices of the triangulated cone over the edges of a tetrahedron. -/
abbrev coneVertex (o : Option (Fin 4)) : Fin 3 → ℝ :=
  o.elim 0 tetrahedronCorner

/-- The faces of the triangulated cone. -/
theorem mem_faces_coneComplex {t : Finset (Fin 3 → ℝ)} :
    t ∈ coneComplex.faces ↔ ∃ s ∈ coneEdges.faces, s.image coneVertex = t := by
  classical
  have h (s : Finset (Option (Fin 4))) :
      (s.image fun o => Finsupp.single o (1 : ℝ)).image weightMap = s.image coneVertex := by
    rw [Finset.image_image]
    exact Finset.image_congr fun o _ => by simp [weightMap]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, (h s).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, h s⟩

/-- The five vertices of the triangulated cone are different. -/
theorem coneVertex_injective : Function.Injective coneVertex := fun o o' h => by
  have hmem : ∀ o, Finsupp.single o (1 : ℝ) ∈ (onFinsupp (𝕜 := ℝ) coneEdges).space := fun o =>
    (onFinsupp (𝕜 := ℝ) coneEdges).subset_space ((image_single_mem_faces_onFinsupp coneEdges {o}).2
      ⟨by simp, (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp)⟩) (by simp)
  refine single_one_injective (injOn_weightMap (hmem o) (hmem o') ?_)
  simpa [weightMap] using h

/-- In the cone over the edges of a tetrahedron the points without a neighbourhood in the plane
are those on its four rays. -/
theorem exists_ray_of_not_isPlanarAt_cone {x : coneComplex.space} (h : ¬IsPlanarAt x) :
    (x : Fin 3 → ℝ) = 0 ∨ ∃ i, ∃ r : ℝ, 0 < r ∧ (x : Fin 3 → ℝ) = r • tetrahedronCorner i := by
  classical
  obtain ⟨h0, h1, hf, hx⟩ := weights_spec x.2
  obtain ⟨s, hs, hsx⟩ := mem_faces_coneComplex.1 hf
  obtain ⟨i, hi⟩ | ⟨i, j, hij, hi, hj⟩ : (∃ i, s ⊆ {none, some i}) ∨
      ∃ i j : Fin 4, i ≠ j ∧ some i ∈ s ∧ some j ∈ s :=
    (by decide : ∀ s : Finset (Option (Fin 4)), (∃ i, s ⊆ {none, some i}) ∨
      ∃ i j : Fin 4, i ≠ j ∧ some i ∈ s ∧ some j ∈ s) s
  · have hz : ∀ v, v ∉ ({0, tetrahedronCorner i} : Finset (Fin 3 → ℝ)) →
        weights coneComplex x v = 0 := fun v hv => Finsupp.notMem_support_iff.1 fun h' => hv ?_
    · have hne : (0 : Fin 3 → ℝ) ≠ tetrahedronCorner i :=
        coneVertex_injective.ne (a₁ := none) (a₂ := some i) (by simp)
      rw [weightedSum_eq_sum hz, Finset.sum_pair hne, smul_zero, zero_add] at hx
      rcases (h0 (tetrahedronCorner i)).eq_or_lt with h' | h'
      · exact .inl (by rw [← hx, ← h', zero_smul])
      · exact .inr ⟨i, _, h', hx.symm⟩
    · rw [← hsx] at h'
      simpa using Finset.image_subset_image hi h'
  · refine absurd ?_ h
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j :=
      (by decide : ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j) i j
    have hne : ∀ {o o'}, o ≠ o' → coneVertex o ≠ coneVertex o' := coneVertex_injective.ne
    have hfin : coneComplex.faces.Finite :=
      finite_faces_imageOfInjOn _ _ _ (finite_faces_onFinsupp _)
    refine isPlanarAt_of_star hfin
      (hne (o := some i) (o' := some j) (by simpa)) (hne (o := none) (o' := some k) (by simp))
      ⟨hne (by simp), hne (by simp)⟩ ⟨hne (by simpa), hne (by simpa)⟩ fun t ht hxt => .inl ?_
    obtain ⟨u, hu, rfl⟩ := mem_faces_coneComplex.1 ht
    rw [← hsx, Finset.image_subset_image_iff coneVertex_injective] at hxt
    have := (by decide : ∀ (u : Finset (Option (Fin 4))) (i j : Fin 4), i ≠ j → some i ∈ u →
      some j ∈ u → (u.erase none).card ≤ 2 → u ⊆ {some i, some j, none}) u i j hij (hxt hi) (hxt hj)
      hu.2
    simpa using Finset.image_subset_image (f := coneVertex) this

/-- In the cone over the edges of a tetrahedron the points on the four rays have no neighbourhood in
the plane. -/
theorem not_isPlanarAt_cone (i : Fin 4) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ h : r • tetrahedronCorner i ∈ coneComplex.space,
      ¬IsPlanarAt (⟨_, h⟩ : coneComplex.space) := by
  classical
  have hne : ∀ {o o'}, o ≠ o' → coneVertex o ≠ coneVertex o' := coneVertex_injective.ne
  have hi : (0 : Fin 3 → ℝ) ≠ tetrahedronCorner i := hne (o := none) (o' := some i) (by simp)
  have hf : ∀ j : Fin 4, ({coneVertex (some j), 0, tetrahedronCorner i} : Finset _) ∈
      coneComplex.faces := fun j => mem_faces_coneComplex.2 ⟨{some j, none, some i}, ⟨by simp,
        (by decide : ∀ i j : Fin 4, (({some j, none, some i} : Finset _).erase none).card ≤ 2) i j⟩,
          by simp⟩
  let y : (Fin 3 → ℝ) →₀ ℝ := Finsupp.single 0 (1 - r) + Finsupp.single (tetrahedronCorner i) r
  have hy : y.support = {0, tetrahedronCorner i} := by
    ext v
    simp only [y, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  have hw := weightedSum_mem (y := y) (hf i) (fun v => by
    simp only [y, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    grind) (by simp [y]) (by rw [hy]; exact Finset.subset_insert _ _)
  have hx : weightedSum (Fin 3 → ℝ) y = r • tetrahedronCorner i := by simp [y]
  rw [hx] at hw
  obtain ⟨j, k, l, hj, hk, hl, hjk, hjl, hkl⟩ : ∃ j k l : Fin 4, j ≠ i ∧ k ≠ i ∧ l ≠ i ∧ j ≠ k ∧
      j ≠ l ∧ k ≠ l :=
    (by decide : ∀ i : Fin 4, ∃ j k l : Fin 4, j ≠ i ∧ k ≠ i ∧ l ≠ i ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) i
  refine ⟨hw.1, not_isPlanarAt_of_moves (a := coneVertex none) (b := coneVertex (some i))
    (c := coneVertex (some j)) (d := coneVertex (some k)) (p := coneVertex (some l))
    (q := coneVertex none) ?_ ?_ ?_ (hne (by simp)) (hne (by simpa)) ⟨hne (by simp), hne (by simpa)⟩
    ⟨hne (by simp), hne (by simpa)⟩ ?_ ?_ ?_ (.inl ⟨rfl, hne (by simp), hne (by simpa),
      hne (by simpa using hjl.symm), hne (by simpa using hkl.symm)⟩)⟩
  all_goals simp only [hw.2, hy]
  all_goals first | exact hf _ | simp

/-- In each of the three models of the points of a simple polyhedron the points without a
neighbourhood in the plane are those on `0`, `2` or `4` rays, and perhaps `0`. -/
theorem exists_rays {m : Set (Fin 3 → ℝ)} (hm : m = disc ∨ m = tripleLine ∨ m = vertexCone) :
    ∃ (k : ℕ) (r : Fin k → Fin 3 → ℝ) (q : Fin 3 → ℝ), (k = 0 ∨ k = 2 ∨ k = 4) ∧
      (∀ i, r i ≠ 0) ∧ (∀ i j, ∀ t : ℝ, 0 < t → r i = t • r j → i = j) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ h : t • r i ∈ m, ¬IsPlanarAt (⟨_, h⟩ : m)) ∧
      (∀ p : m, ¬IsPlanarAt p → (p : Fin 3 → ℝ) = 0 ∨
        ∃ i, ∃ t : ℝ, 0 < t ∧ (p : Fin 3 → ℝ) = t • r i) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ h : t • q ∈ m, IsPlanarAt (⟨_, h⟩ : m) := by
  rcases hm with rfl | rfl | rfl
  · exact ⟨0, nofun, 0, .inl rfl, nofun, nofun, nofun, fun p hp => absurd (isPlanarAt_disc p) hp,
      fun t _ => ⟨by simp [disc], isPlanarAt_disc _⟩⟩
  · refine ⟨2, ![![1, 0, 0], ![-1, 0, 0]], ![0, 1, 0], .inr (.inl rfl), ?_, ?_, ?_, ?_, ?_⟩
    · intro i h
      have := congrFun h 0
      fin_cases i <;> simp at this
    · intro i j t ht h
      have := congrFun h 0
      fin_cases i <;> fin_cases j <;> simp at this ⊢ <;> linarith
    · intro i t ht
      have h : t • (![![1, 0, 0], ![-1, 0, 0]] : Fin 2 → Fin 3 → ℝ) i ∈ tripleLine := by
        refine mem_tripleLine_iff.2 ?_
        fin_cases i <;> simp [abs_of_pos ht.1, ht.2.le]
      refine ⟨h, not_isPlanarAt_wings (fun _ hx => mem_tripleLine_iff.2 hx) ?_ ?_ ?_⟩ <;>
        fin_cases i <;> simp [abs_of_pos ht.1, ht.2]
    · intro p hp
      obtain ⟨h1, h2⟩ := eq_zero_of_not_isPlanarAt hp
      rcases lt_trichotomy ((p : Fin 3 → ℝ) 0) 0 with h | h | h
      · exact .inr ⟨1, -(p : Fin 3 → ℝ) 0, by linarith, by ext i; fin_cases i <;> simp [h1, h2]⟩
      · exact .inl (by ext i; fin_cases i <;> simp [h, h1, h2])
      · exact .inr ⟨0, (p : Fin 3 → ℝ) 0, h, by ext i; fin_cases i <;> simp [h1, h2]⟩
    · intro t ht
      refine ⟨mem_tripleLine_iff.2 (by simp [ht.1.le, ht.2.le]), ?_⟩
      by_contra hn
      have := (eq_zero_of_not_isPlanarAt hn).1
      simp [ht.1.ne'] at this
  · rw [← space_coneComplex]
    have key := fun x => @exists_ray_of_not_isPlanarAt_cone x
    refine ⟨4, tetrahedronCorner, ![1, 0, 0], .inr (.inr rfl), ?_, ?_, fun i t ht =>
      not_isPlanarAt_cone i ht.1 ht.2, key, ?_⟩
    · exact fun i => coneVertex_injective.ne (a₁ := some i) (a₂ := none) (by simp)
    · intro i j t ht h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      fin_cases i <;> fin_cases j <;> simp [tetrahedronCorner] at e0 e1 e2 ⊢ <;> linarith
    · intro t ht
      have hmem : t • (![1, 0, 0] : Fin 3 → ℝ) ∈ coneComplex.space := by
        have hc := convex_convexHull ℝ {0, tetrahedronCorner 0, tetrahedronCorner 1}
        have hp : (![1, 0, 0] : Fin 3 → ℝ) ∈
            convexHull ℝ {0, tetrahedronCorner 0, tetrahedronCorner 1} := by
          convert hc (subset_convexHull ℝ _ (.inr (.inl rfl)))
            (subset_convexHull ℝ _ (.inr (.inr rfl))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) using 1
          ext i
          fin_cases i <;> norm_num [tetrahedronCorner]
        rw [space_coneComplex]
        exact mem_iUnion₂.2 ⟨0, 1, mem_iUnion.2 ⟨by decide,
          hc.smul_mem_of_zero_mem (subset_convexHull ℝ _ (.inl rfl)) hp ⟨ht.1.le, ht.2.le⟩⟩⟩
      refine ⟨hmem, ?_⟩
      by_contra hn
      rcases key _ hn with h | ⟨i, r, hr, h⟩
      · have := congrFun h 0
        simp [ht.1.ne'] at this
      · have := congrFun h 1
        fin_cases i <;> (simp [tetrahedronCorner, hr.ne'] at this; try linarith)

end FurtherTheory.SimpleComplex
