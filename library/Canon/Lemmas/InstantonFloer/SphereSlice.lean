/-
Great circles of the three-sphere as smooth submanifolds.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Coordinate great circles as smooth submanifolds

* `InstantonFloer.SphereSlice.isSmoothSubmanifold_circle`: the points of the unit sphere of `ℝ⁴`
  with two given coordinates zero are a smooth submanifold of codimension two.  In the
  stereographic chart centred at such a point these two coordinates are positive multiples of
  linear functions of the chart.
* `InstantonFloer.SphereSlice.isSmoothSubmanifold_union`: the union of two disjoint smooth
  submanifolds is a smooth submanifold.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.SphereSlice

/-- Two disjoint smooth submanifolds of the same codimension have a smooth submanifold as their
union: near a point of one of them the other is avoided by restricting the chart. -/
theorem isSmoothSubmanifold_union {n : ℕ} {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {K L : Set X} {k : ℕ}
    (hK : IsSmoothSubmanifold I K k) (hL : IsSmoothSubmanifold I L k) (hd : Disjoint K L) :
    IsSmoothSubmanifold I (K ∪ L) k := by
  have key : ∀ {A B : Set X}, IsSmoothSubmanifold I A k → IsClosed B → Disjoint A B → ∀ x ∈ A,
      ∃ φ ∈ IsManifold.maximalAtlas I ∞ X, x ∈ φ.source ∧
        ∀ y ∈ φ.source, y ∈ A ∪ B ↔ ∀ i : Fin n, n ≤ i.val + k → I (φ y) i = 0 := by
    intro A B hA hB hAB x hx
    obtain ⟨φ, hφ, hxφ, hφA⟩ := hA.2 x hx
    refine ⟨φ.restr Bᶜ, restr_mem_maximalAtlas _ hφ hB.isOpen_compl, ?_, fun y hy => ?_⟩
    · rw [OpenPartialHomeomorph.restr_source, hB.isOpen_compl.interior_eq]
      exact ⟨hxφ, disjoint_left.1 hAB hx⟩
    · rw [OpenPartialHomeomorph.restr_source, hB.isOpen_compl.interior_eq] at hy
      exact (or_iff_left hy.2).trans (hφA y hy.1)
  refine ⟨hK.1.union hL.1, fun x hx => hx.elim (key hK hL.1 hd x) fun hx => ?_⟩
  obtain ⟨φ, hφ, hxφ, h⟩ := key hL hK.1 hd.symm x hx
  exact ⟨φ, hφ, hxφ, fun y hy => Or.comm.trans (h y hy)⟩

/-- The points of the three-sphere with two given coordinates zero are a smooth submanifold of
codimension two. -/
theorem isSmoothSubmanifold_circle {a b : Fin 4} (hab : a ≠ b) :
    IsSmoothSubmanifold (𝓡 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 a = 0 ∧ x.1 b = 0} := by
  -- two independent linear functions are the last two coordinates of a linear isomorphism
  have hlin : ∀ (f g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (v w : EuclideanSpace ℝ (Fin 3)),
      f v = 1 → g v = 0 → f w = 0 → g w = 1 →
      ∃ B : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
        ∀ z, B z 1 = f z ∧ B z 2 = g z := by
    intro f g v w hfv hgv hfw hgw
    obtain ⟨u, hu, hfu, hgu⟩ : ∃ u, u ≠ 0 ∧ f u = 0 ∧ g u = 0 := by
      by_contra h
      have hinj : Function.Injective (f.toLinearMap.prod g.toLinearMap) :=
        (injective_iff_map_eq_zero _).2 fun u hu => by
          by_contra hne
          exact h ⟨u, hne, congrArg Prod.fst hu, congrArg Prod.snd hu⟩
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      norm_num [finrank_euclideanSpace_fin, Module.finrank_prod] at hle
    let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun t => t 0 • u + t 1 • v + t 2 • w
        map_add' := fun s t => by
          simp only [PiLp.add_apply, add_smul]
          abel
        map_smul' := fun c t => by simp [smul_add, mul_smul] }
    have hT : ∀ t, T t = t 0 • u + t 1 • v + t 2 • w := fun _ => rfl
    have hfT : ∀ t, f (T t) = t 1 := fun t => by
      rw [hT]
      simp [hfu, hfv, hfw]
    have hgT : ∀ t, g (T t) = t 2 := fun t => by
      rw [hT]
      simp [hgu, hgv, hgw]
    have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun t ht => by
      have h1 : t 1 = 0 := (hfT t).symm.trans (by rw [ht, map_zero])
      have h2 : t 2 = 0 := (hgT t).symm.trans (by rw [ht, map_zero])
      have h0 : t 0 = 0 := by
        have h := hT t
        rw [ht, h1, h2] at h
        simpa [hu] using h.symm
      have h : ∀ i, t i = 0 := by
        intro i
        fin_cases i
        exacts [h0, h1, h2]
      ext i
      simpa using h i
    let e := LinearEquiv.ofBijective T ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    refine ⟨e.symm.toContinuousLinearEquiv, fun z => ?_⟩
    obtain ⟨t, rfl⟩ := e.surjective z
    have ht : e.symm.toContinuousLinearEquiv (e t) = t := e.symm_apply_apply t
    rw [ht]
    exact ⟨(hfT t).symm, (hgT t).symm⟩
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const), fun x hx => ?_⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := -x
  let U : (ℝ ∙ (v : EuclideanSpace ℝ (Fin 4)))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 4)) 3
      (ne_zero_of_mem_unit_sphere v)).repr
  let D : Fin 4 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun j =>
    (EuclideanSpace.proj j).comp (((ℝ ∙ (v : EuclideanSpace ℝ (Fin 4)))ᗮ).subtypeL.comp
      (U.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] _))
  have hv : ∀ {j : Fin 4}, x.1 j = 0 → v.1 j = 0 := fun {j} hj => by simp [v, hj]
  have hmem : ∀ {j : Fin 4}, x.1 j = 0 →
      (EuclideanSpace.single j (1 : ℝ)) ∈ (ℝ ∙ (v : EuclideanSpace ℝ (Fin 4)))ᗮ := fun {j} hj => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_right]
    simp [hv hj]
  have hD : ∀ {i : Fin 4} (hi : x.1 i = 0) (j : Fin 4),
      D j (U ⟨_, hmem hi⟩) = EuclideanSpace.single i (1 : ℝ) j := fun hi j => by simp [D]
  obtain ⟨B, hB⟩ := hlin (D a) (D b) (U ⟨_, hmem hx.1⟩) (U ⟨_, hmem hx.2⟩)
    (by rw [hD hx.1]; simp) (by rw [hD hx.1]; simp [hab, hab.symm])
    (by rw [hD hx.2]; simp [hab, hab.symm]) (by rw [hD hx.2]; simp)
  let c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hc : c = stereographic' 3 v := rfl
  have hBG : B.toHomeomorph.toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (𝓡 3) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨B.contDiff.contDiffOn, B.symm.contDiff.contDiffOn⟩
  obtain ⟨φ, hφ, hφs, hφc⟩ : ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      φ.source = c.source ∧ ∀ y, φ y = B (c y) := by
    refine ⟨c.trans B.toHomeomorph.toOpenPartialHomeomorph, fun e he => ⟨?_, ?_⟩, by simp,
      fun _ => rfl⟩
    · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
      exact (contDiffGroupoid ∞ (𝓡 3)).trans ((contDiffGroupoid ∞ (𝓡 3)).symm hBG)
        ((contDiffGroupoid ∞ (𝓡 3)).compatible
          (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x) he)
    · rw [← OpenPartialHomeomorph.trans_assoc]
      exact (contDiffGroupoid ∞ (𝓡 3)).trans ((contDiffGroupoid ∞ (𝓡 3)).compatible he
        (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x)) hBG
  refine ⟨φ, hφ, by rw [hφs]; exact mem_chart_source _ x, fun y hy => ?_⟩
  have hyc : y ∈ c.source := by rwa [hφs] at hy
  have hcoord : ∀ {j : Fin 4}, x.1 j = 0 → (y.1 j = 0 ↔ D j (c y) = 0) := fun {j} hj => by
    have h1 : ((stereographic' 3 v).symm (c y) : EuclideanSpace ℝ (Fin 4)) = y.1 := by
      rw [← hc]; exact congrArg Subtype.val (c.left_inv hyc)
    rw [stereographic'_symm_apply] at h1
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z j) h1
    simp only [PiLp.add_apply, PiLp.smul_apply, hv hj, smul_eq_mul, mul_zero, add_zero] at h2
    rw [← h2]
    have hpos : (‖(U.symm (c y) : EuclideanSpace ℝ (Fin 4))‖ ^ 2 + 4)⁻¹ ≠ 0 :=
      inv_ne_zero (by positivity)
    simp [D, hpos, U]
  change (y.1 a = 0 ∧ y.1 b = 0) ↔ ∀ i : Fin 3, 3 ≤ i.val + 2 → (φ y) i = 0
  rw [hcoord hx.1, hcoord hx.2, hφc, ← (hB (c y)).1, ← (hB (c y)).2]
  refine ⟨fun h i hi => ?_, fun h => ⟨h 1 (by decide), h 2 (by decide)⟩⟩
  fin_cases i
  exacts [absurd hi (by decide), h.1, h.2]

end InstantonFloer.SphereSlice
