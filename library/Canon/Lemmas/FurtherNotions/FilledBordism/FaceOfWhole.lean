import Canon.Lemmas.Bordism.InducedOrientation
import Canon.Lemmas.FurtherNotions.FilledBordism.Determined
import Canon.Lemmas.FurtherNotions.FilledBordism.PositiveBasis

/-!
# The faces of the 4-manifold of a cell

A cell of the bordisms with coloured boundary gives an oriented 4-manifold with corners and, on its
boundary, faces of it.

## Main results

* `FurtherNotions.IsFace.exists_map_of_isWhole`: a face is mapped to the 4-manifold.
* `FurtherNotions.IsFace.range_map_eq`, `FurtherNotions.IsFace.injective_mfderiv_map`,
  `FurtherNotions.IsFace.exists_inducesAt`: the image, the differential and the orientation of this map.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}
  {K : Fin 1 → SimplexCategory} {c : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {s t : ℝ}
  {W : Bordism.CornerPiece} {r : ℕ} {j : W.carrier → (Fin r → ℝ) × (Fin 4 → ℝ)}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {o : Manifold.Orientation (𝓡∂ 3) N} {r' : ℕ}
  {i : N → (Fin r' → ℝ) × (Fin 4 → ℝ)} {A : Set Ambient} {g : Ambient → ℝ}

/-- A face of a cell is mapped to the 4-manifold of the cell. -/
theorem IsFace.exists_map_of_isWhole (h : IsFace (positiveFrames hφ c s t) A g o i)
    (hW : IsWhole (positiveFrames hφ c s t) W j) :
    ∃ k : N → W.carrier, ContMDiff (𝓡∂ 3) W.modelWithCorners ∞ k ∧
      ∀ x, extend (j (k x)) = extend (i x) := by
  have := hW.1
  have h1 : ∀ x, ∃ w, extend (j w) = extend (i x) := fun x =>
    hW.2.2.2.1.ge (h.2.2.1.le ⟨x, rfl⟩).2
  choose k hk using h1
  exact ⟨k, Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hW.2.1 hW.2.2.1 hW.injective_mfderiv
    ((padProd r' r 4).contMDiff.comp h.1) fun x => eq_padProd_of_toInf_eq (s := ExtSimplex.vertex 0)
      (congrArg (fun y : Ambient => (y.1, y.2, ExtSimplex.vertex 0)) (hk x)), hk⟩

variable {k : N → W.carrier}

/-- The image of a face consists of the points of the set that defines it. -/
theorem IsFace.range_map_eq (h : IsFace (positiveFrames hφ c s t) A g o i)
    (hW : IsWhole (positiveFrames hφ c s t) W j) (hk : ∀ x, extend (j (k x)) = extend (i x)) :
    range k = {w | extend (j w) ∈ A} := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨x, rfl⟩
    exact (congrArg (· ∈ A) (hk x)).mpr (h.2.2.1.le ⟨x, rfl⟩).1
  · obtain ⟨x, hx⟩ := h.2.2.1.ge ⟨hw, hW.2.2.2.1.le ⟨w, rfl⟩⟩
    exact ⟨x, hW.2.2.1 (extend_injective ((hk x).trans hx))⟩

/-- A face is immersed in the 4-manifold. -/
theorem IsFace.injective_mfderiv_map (h : IsFace (positiveFrames hφ c s t) A g o i)
    (hW : IsWhole (positiveFrames hφ c s t) W j) (hks : ContMDiff (𝓡∂ 3) W.modelWithCorners ∞ k)
    (hk : ∀ x, extend (j (k x)) = extend (i x)) (x : N) :
    Injective (mfderiv (𝓡∂ 3) W.modelWithCorners k x) := fun v v' hv => by
  have h1 := extend_mfderiv_comp (h.1.mdifferentiableAt (x := x) (by simp))
    (hW.2.1.mdifferentiableAt (by simp)) (hks.mdifferentiableAt (by simp)) hk
  refine h.injective_mfderiv x (extend_injective ?_)
  rw [← h1, ← h1, hv]

/-- On a face where a coordinate `f` has its least value the induced orientation is that of the face
if `f` decreases along the vector in front of its frame, and the opposite one if `f` increases. -/
theorem IsFace.exists_inducesAt (h : IsFace (positiveFrames hφ c s t) A g o i)
    (hW : IsWhole (positiveFrames hφ c s t) W j) (hks : ContMDiff (𝓡∂ 3) W.modelWithCorners ∞ k)
    (hk : ∀ x, extend (j (k x)) = extend (i x)) {f : Ambient →ₗ[ℝ] ℝ} {a : ℝ}
    (hA : ∀ y ∈ A ∩ Prod.fst '' positiveFrames hφ c s t, f y = a)
    (hmin : ∀ y ∈ Prod.fst '' positiveFrames hφ c s t, a ≤ f y) (x : N) :
    ∃ ν, g ν < 0 ∧ (f ν < 0 → Bordism.InducesAt o k W.orientation x) ∧
      (0 < f ν → Bordism.InducesAt (-o) k W.orientation x) := by
  obtain ⟨b, ν, hb, hν, hF⟩ := h.2.2.2 x
  obtain ⟨c₀, hd, hc₀, hF'⟩ := hW.2.2.2.2 (k x)
  rw [hk x] at hF'
  obtain ⟨-, m, hm, hmv⟩ := exists_rotation_of_mem_positiveFrames hF' hF
  obtain ⟨c₁, hc₁, hc₁v⟩ := exists_basis_sum_smul (c₀.reindex (finCongr hd)) (hm ▸ one_pos)
  have hj : MDifferentiableAt W.modelWithCorners 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j (k x) :=
    hW.2.1.mdifferentiableAt (by simp)
  let Λ : TangentSpace W.modelWithCorners (k x) →ₗ[ℝ] Ambient := (extendZeroProd r 4).comp
    (mfderiv W.modelWithCorners 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j (k x)).toLinearMap
  have hΛ : Injective Λ := (extendZeroProd_injective r 4).comp (hW.injective_mfderiv (k x))
  have hΛk : ∀ v, Λ (mfderiv (𝓡∂ 3) W.modelWithCorners k x v) =
      extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) i x v) :=
    extend_mfderiv_comp (h.1.mdifferentiableAt (by simp)) hj (hks.mdifferentiableAt (by simp)) hk
  have hΛc : ∀ l, Λ (c₁ l) = (Fin.cons ν fun i' => extend
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 4 → ℝ)) i x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i'))) : Fin 4 → Ambient) l := fun l => by
    rw [hc₁v, map_sum, hmv]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [map_smul, Basis.reindex_apply]
    rfl
  have hfj : MDifferentiableAt W.modelWithCorners 𝓘(ℝ, ℝ) (fun w => f (extend (j w))) (k x) :=
    (LinearMap.toContinuousLinearMap
      (f.comp (extendZeroProd r 4))).differentiableAt.mdifferentiableAt.comp (k x) hj
  have hdf : ∀ v, mfderiv W.modelWithCorners 𝓘(ℝ, ℝ) (fun w => f (extend (j w))) (k x) v =
      f (Λ v) := fun v => (apply_extend_mfderiv f hj v).symm
  have h0 : ∀ y, f (extend (i y)) = a := fun y => hA _ (h.2.2.1.le ⟨y, rfl⟩)
  have key := Bordism.inducesAt_of_basis (f := fun w => f (extend (j w))) (k := k)
    (by rw [hd, finrank_euclideanSpace_fin]) hfj
    (fun w => ((congrArg f (hk x)).trans (h0 x)).trans_le (hmin _ (hW.2.2.2.1.le ⟨w, rfl⟩)))
    (fun v => (hdf _).trans ((congrArg f (hΛk v)).trans (h.apply_mfderiv_eq_zero hA x v))) hb
    (c := c₁.reindex (finCongr hd.symm))
    ((orientation_reindex_finCongr_eq hd.symm hc₁.symm).trans hc₀) (fun l => hΛ ?_)
  · rw [Basis.reindex_apply, hdf] at key
    exact ⟨ν, hν, fun h1 => key.1 ((congrArg f (hΛc 0)).trans_lt h1),
      fun h1 => key.2 (h1.trans_eq (congrArg f (hΛc 0)).symm)⟩
  · rw [Basis.reindex_apply, hΛk]
    exact hΛc _

end FurtherNotions
