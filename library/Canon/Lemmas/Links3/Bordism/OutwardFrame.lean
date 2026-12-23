/-
Positive frames at the outgoing end of a bordism, outward vector first.
-/
import Canon.Bordism.Ends
import Canon.Manifold.Orientation.Prod

/-!
# Frames at the outgoing end of a bordism

The collar of the outgoing end of a bordism reverses orientation.  So, at every height of the
collar, the vector along the collar which points out of the bordism, followed by a positive frame of
the end, is a positive frame of the bordism.

## Main result

* `Published3.Links.exists_basis_outward`
-/

open scoped Manifold ContDiff
open BordismB Manifold Module

namespace Published3.Links

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The slice of the collar at a height `t`, differentiated. -/
theorem mfderiv_outCollar_slice (W : BordismB M N) (t : EuclideanHalfSpace 1) (y : N.carrier)
    (v : EuclideanSpace ℝ (Fin m)) :
    mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun y => W.outCollar (t, y)) y v =
      mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (t, y) (0, v) := by
  have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (t, y) :=
    (W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)
  have h := mfderiv_comp (I := 𝓡 m) (I' := (𝓡∂ 1).prod (𝓡 m)) (I'' := 𝓡∂ (m + 1)) y hd
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
      MDifferentiableAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun y : N.carrier => (t, y)) y)
  rw [mfderiv_prod_right] at h
  exact congrArg (fun L => L v) h

/-- The vector along the collar which points out of the bordism, followed by a positive frame of the
outgoing end, is a positive frame of the bordism. -/
theorem exists_basis_outward (W : BordismB M N) (t : EuclideanHalfSpace 1) (y : N.carrier)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡 m) y))
    (hb : b.orientation = N.orientation.toFun y) :
    ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) ℝ
        (TangentSpace (𝓡∂ (m + 1)) (W.outCollar (t, y))),
      c.orientation = W.orientation.toFun (W.outCollar (t, y)) ∧
      c (Fin.cast h 0) = mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (t, y)
        (-EuclideanSpace.single 0 1, 0) ∧
      ∀ i, c (Fin.cast h i.succ) =
        mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun y => W.outCollar (t, y)) y (b i) := by
  obtain ⟨A₀, hA₀, hAo⟩ := W.reverses_outCollar (t, y)
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (t, y)
  let A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ]
    EuclideanSpace ℝ (Fin (m + 1)) := A₀
  have hA : ∀ v, A v = D v := hA₀
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)) := b
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  let B := (e.prod b').reindex
    (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m)))
  have hB : B.orientation = _root_.Orientation.prod e.orientation b'.orientation :=
    (_root_.Orientation.prod_basis_orientation e b').symm
  let c₁ := (B.map A).reindex (finCongr A.finrank_eq)
  let u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (m + 1)))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) := W.orientation.toFun (W.outCollar (t, y))
  have hc₁ : c₁.orientation = -u := by
    rw [Basis.orientation_reindex, Basis.orientation_map, hB, show b'.orientation = _ from hb]
    exact hAo
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have h0 : c₁ (Fin.cast h 0) = D (EuclideanSpace.single 0 1, 0) := by
    have hi : (finCongr A.finrank_eq).symm (Fin.cast h 0) =
        _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin m)) (Sum.inl ⟨0, by omega⟩) := by
      apply Fin.ext
      simp [_root_.Orientation.finSumFinrankEquiv]
    simp only [c₁, B, Basis.reindex_apply, Basis.map_apply, hi, Equiv.symm_apply_apply]
    rw [hA, Basis.prod_apply]
    show D _ = D _
    congr 1
    simp [e]
  have hsucc : ∀ i, c₁ (Fin.cast h i.succ) = D (0, b' i) := by
    intro i
    have hi : (finCongr A.finrank_eq).symm (Fin.cast h i.succ) =
        _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin m)) (Sum.inr i) := by
      apply Fin.ext
      simp [_root_.Orientation.finSumFinrankEquiv, hdim, Nat.add_comm]
    simp only [c₁, B, Basis.reindex_apply, Basis.map_apply, hi, Equiv.symm_apply_apply]
    rw [hA, Basis.prod_apply]
    show D _ = D _
    congr 1
  let c₂ := c₁.unitsSMul (Function.update 1 (Fin.cast h 0) (-1))
  have hc₂ : c₂.orientation = u := by
    rw [Basis.orientation_neg_single, hc₁]
    exact _root_.neg_neg u
  have h0' : c₂ (Fin.cast h 0) = D (-EuclideanSpace.single 0 1, 0) := by
    rw [Basis.unitsSMul_apply, Function.update_self, h0, Units.smul_def, ← map_smul]
    simp
  have hsucc' : ∀ i, c₂ (Fin.cast h i.succ) = D (0, b' i) := fun i => by
    rw [Basis.unitsSMul_apply, Function.update_of_ne, Pi.one_apply, one_smul, hsucc]
    exact fun h' => Fin.succ_ne_zero i (Fin.cast_injective _ h')
  exact ⟨c₂, hc₂, h0', fun i => (hsucc' i).trans (mfderiv_outCollar_slice W t y (b i)).symm⟩

end Published3.Links
