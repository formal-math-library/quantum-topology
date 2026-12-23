/-
Turns which bound and immersions in the product with the line.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FrameCurves
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Cylinder
import Canon.Lemmas.Manifold.CompletedFrames
import Canon.Lemmas.Matrix.DetPosFundamentalGroup
import Canon.Lemmas.FurtherNotions.SpinReduction.SpinGroup

/-!
# Bounding turns and immersions of codimension one

A turn of a plane bounds in a closed oriented four-manifold if it contracts among the oriented
frames of the manifold.  If `Z` is immersed in the product of `M` with the line and a turn bounds in
`Z`, then a turn bounds in `M`: along the contraction, the frames of `Z` completed by normal vectors
are matrices with respect to frames of `M`, and the turn is not contractible among the matrices.

## Main results

* `Matrix.not_nullhomotopic_rotationLoop`: the turn of a plane is not contractible among the
  matrices of positive determinant.
* `HandleCalculus.Wall.exists_turnBounds_of_isPlaneTurn`: contractible turns bound.
* `HandleCalculus.Wall.exists_turnBounds_of_immersion`: turns and immersions.
-/

open Set Function Module Canon Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Matrix

variable {n : ℕ} {i j : Fin n}

/-- The turns of a plane have determinant one. -/
theorem det_planeRotation_eq_one (h : i ≠ j) (z : Circle) :
    (planeRotation i j (z : ℂ)).det = 1 := by
  have ht : (planeRotation i j (z : ℂ))ᵀ = planeRotation i j (starRingEnd ℂ z) := by
    ext a b
    simp only [transpose_apply, planeRotation_apply, Complex.conj_re, Complex.conj_im]
    rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b a with rfl | hb
    · simp [h.symm]
    · rcases eq_or_ne b j with rfl | hbj <;> simp [*, h.symm, hb.symm, Ne.symm]
    · rcases eq_or_ne b j with rfl | hbj <;> simp [*, ha.symm, Ne.symm]
    · rcases eq_or_ne b i with rfl | hbi <;> rcases eq_or_ne a j with rfl | haj <;>
        simp [*, ha.symm, hb.symm, Ne.symm]
  have h1 : (planeRotation i j (z : ℂ)).det * (planeRotation i j (z : ℂ)).det = 1 := by
    nth_rw 2 [← det_transpose]
    rw [ht, ← det_mul, planeRotation_mul h, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one,
      planeRotation_one, det_one]
  nlinarith [det_planeRotation_pos h z]

/-- The turn of a plane is not contractible among the matrices of positive determinant. -/
theorem not_nullhomotopic_rotationLoop (h : i ≠ j) : ¬(rotationLoop i j h).Nullhomotopic := by
  intro hn
  have h1 : FurtherNotions.SpinReduction.orthogonalize n 1 = 1 :=
    FurtherNotions.SpinReduction.orthogonalize_toDetPos 1
  obtain ⟨δ, hδ⟩ := FurtherNotions.SpinReduction.exists_path_planeRotation i j h
  let ℓ := (FundamentalGroup.circleLoop (rotationLoop i j h)).cast
    (rotationLoop_one i j h).symm (rotationLoop_one i j h).symm
  have h2 : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)).RepresentsLoop
      (rotationLoop i j h) := FundamentalGroup.representsLoop_cast_circleLoop _ _
  have h3 : FurtherNotions.SpinReduction.coverCharacter n (FundamentalGroup.mapOfEq
      (FurtherNotions.SpinReduction.orthogonalize n) h1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))) = -1 := by
    rw [FundamentalGroup.mapOfEq_apply]
    refine FurtherNotions.SpinReduction.coverCharacter_eq (-1) δ
      ((ℓ.map (map_continuous (FurtherNotions.SpinReduction.orthogonalize n))).cast h1.symm h1.symm)
        fun t => ?_
    exact (congrArg (FurtherNotions.SpinReduction.orthogonalize n)
      (Subtype.ext (hδ t).symm : _ = FurtherNotions.SpinReduction.toDetPos n
        (FurtherNotions.SpinReduction.rotation n (δ t)))).trans
          (FurtherNotions.SpinReduction.orthogonalize_toDetPos _)
  rw [h2.eq_one_iff_nullhomotopic.2 hn, map_one, map_one] at h3
  exact absurd h3 (by decide)

end Matrix

namespace HandleCalculus.Wall

open scoped unitInterval

variable {Z M : ClosedFour}

private theorem hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin

/-- A turn which is contractible among all frames bounds. -/
theorem exists_turnBounds_of_isPlaneTurn
    {γ : C(Circle, Canon.PositiveFrames M.orientation.toOther 4)} (hγ : IsPlaneTurn γ)
    (h : γ.Nullhomotopic) : ∃ x, TurnBounds (univ : Set M.carrier) x := by
  obtain ⟨e, he⟩ := (Manifold.SpinStructureB.isPlaneTurn_iff hE (by norm_num) γ).1 hγ
  let em := Manifold.OrientedFrameBundle.otherHomeomorph (o := M.orientation) hE
  let c := Manifold.OrientedFrameBundle.rotationLoop e ⟨0, by simp⟩ ⟨1, by simp⟩
    (by simp [Fin.ext_iff])
  obtain ⟨y, hy⟩ : c.Nullhomotopic := by
    convert h.comp_right (⟨em.symm, em.symm.continuous⟩ : C(_, _)) using 1
    rw [he]
    exact ContinuousMap.ext fun z => (em.symm_apply_apply _).symm
  have hj : Joined y e := by
    obtain ⟨K⟩ := hy
    exact ⟨((K.evalAt 1).symm).cast rfl
      (Manifold.OrientedFrameBundle.rotationLoop_one e _ _ _).symm⟩
  obtain ⟨K⟩ := hy.trans (ContinuousMap.homotopic_const_iff.2 hj)
  exact ⟨_, e, rfl, K, fun _ => trivial⟩

/-- **Bounding turns and immersions**: if a closed four-manifold is immersed in the product of
another one with the line and a turn bounds in it, a turn bounds in the other one. -/
theorem exists_turnBounds_of_immersion {p : Z.carrier → M.carrier} {s : Z.carrier → ℝ}
    (hp : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 p) (hs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) 1 s)
    (hi : ∀ z (v : TangentSpace (𝓡∂ 4) z), mfderiv (𝓡∂ 4) (𝓡∂ 4) p z v = 0 →
      mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) s z v = 0 → v = 0) {z : Z.carrier} (h : TurnBounds univ z) :
    ∃ x, TurnBounds (univ : Set M.carrier) x := by
  obtain ⟨e, -, K, -⟩ := h
  let a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨0, by simp⟩
  let b : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨1, by simp⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  let x₀ := p (Manifold.OrientedFrameBundle.proj e)
  obtain ⟨l₀, hl₀⟩ := Manifold.OrientedFrameBundle.exists_proj_eq M.orientation
    (by rw [hE]; norm_num) x₀
  obtain ⟨L, hL0, hL⟩ := exists_lift_homotopy_of_compactSpace
    (Manifold.OrientedFrameBundle.exists_isOpen_transport M.orientation)
    (⟨fun y => p (Manifold.OrientedFrameBundle.proj (K (σ y.2, y.1))),
      hp.continuous.comp (Manifold.OrientedFrameBundle.proj.continuous.comp
        (K.continuous.comp (by fun_prop)))⟩ : C(Circle × I, M.carrier))
    (ContinuousMap.const Circle l₀) fun θ => by
      refine hl₀.trans ?_
      show x₀ = p (Manifold.OrientedFrameBundle.proj (K (σ 0, θ)))
      rw [unitInterval.symm_zero, K.apply_one]
      rfl
  have hL1 : ∀ θ, Manifold.OrientedFrameBundle.proj (L (θ, 1)) = x₀ := fun θ => by
    refine (hL (θ, 1)).trans ?_
    show p (Manifold.OrientedFrameBundle.proj (K (σ 1, θ))) = x₀
    rw [unitInterval.symm_one, K.apply_zero]
    rfl
  let em := Manifold.OrientedFrameBundle.otherHomeomorph (o := M.orientation) hE
  have hγ : ∀ θ, em (L (θ, 1)) ∈ framesOn M.orientation {x₀} := fun θ => by
    show Canon.PositiveFrames.foot M.orientation.toOther 4 _ ∈ ({x₀} : Set M.carrier)
    rw [← proj_otherHomeomorph_symm hE, Homeomorph.symm_apply_apply]
    exact hL1 θ
  let γ : C(Circle, ↥(framesOn M.orientation {x₀})) := ⟨fun θ => ⟨em (L (θ, 1)), hγ θ⟩,
    (em.continuous.comp (L.continuous.comp (by fun_prop))).subtype_mk hγ⟩
  rcases nullhomotopic_or_isPlaneTurn hE (γ := γ)
    ⟨⟨x₀, rfl⟩, by
      convert ContinuousMap.Homotopic.refl _
      exact ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩ with ⟨y, ⟨H⟩⟩ | ⟨δ, hδ, hγδ⟩
  swap
  · refine exists_turnBounds_of_isPlaneTurn hδ ⟨em l₀, ?_⟩
    refine ((ContinuousMap.Homotopic.refl (frameIncl M.orientation {x₀})).comp hγδ.symm).trans ?_
    exact ⟨⟨⟨fun y => em (L (y.2, σ y.1)), em.continuous.comp (L.continuous.comp (by fun_prop))⟩,
      fun θ => by simp [γ, frameIncl], fun θ => by simp [hL0]⟩⟩
  exfalso
  obtain ⟨Φ, hΦ⟩ := Manifold.OrientedFrameBundle.exists_completedFrames
    (o := M.orientation) (q := Z.orientation) hp hs hi
  let r := e.rotationLoop a b hab
  -- the completed frames over the closed curve
  let Λ : C(Circle, ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)) + 1)))) :=
    Φ.comp ⟨fun θ => ⟨(L (θ, 1), r θ), hL1 θ⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have h1 : Λ.Nullhomotopic := by
    have hm : ∀ y : I × Circle, Manifold.OrientedFrameBundle.proj (L (y.2, σ y.1)) =
        p (Manifold.OrientedFrameBundle.proj (K y)) := fun y => by
      refine (hL (y.2, σ y.1)).trans ?_
      show p (Manifold.OrientedFrameBundle.proj (K (σ (σ y.1), y.2))) = _
      rw [unitInterval.symm_symm]
    refine ⟨Φ ⟨(l₀, e), hl₀⟩, ⟨⟨Φ.comp ⟨fun y => ⟨(L (y.2, σ y.1), K y), hm y⟩,
      Continuous.subtype_mk (by fun_prop) _⟩, fun θ => congrArg Φ (Subtype.ext (Prod.ext ?_ ?_)),
      fun θ => congrArg Φ (Subtype.ext (Prod.ext ?_ ?_))⟩⟩⟩
    · show L (θ, σ 0) = L (θ, 1)
      rw [unitInterval.symm_zero]
    · exact K.apply_zero θ
    · show L (θ, σ 1) = l₀
      rw [unitInterval.symm_one]
      exact hL0 θ
    · exact K.apply_one θ
  have hH : ∀ y : I × Circle, Manifold.OrientedFrameBundle.proj (em.symm (H y).1) = x₀ := fun y =>
    (proj_otherHomeomorph_symm hE _).trans (H y).2
  have hy : Manifold.OrientedFrameBundle.proj (em.symm y.1) =
      p (Manifold.OrientedFrameBundle.proj e) := y.2
  have h2 : Λ.Homotopic (Φ.comp ⟨fun θ => ⟨(em.symm y.1, r θ), hy⟩,
      Continuous.subtype_mk (by fun_prop) _⟩) := by
    refine ⟨⟨Φ.comp ⟨fun y => ⟨(em.symm (H y).1, r y.2), hH y⟩,
        Continuous.subtype_mk (by fun_prop) _⟩,
      fun θ => congrArg Φ (Subtype.ext (Prod.ext ?_ rfl)),
      fun θ => congrArg Φ (Subtype.ext (Prod.ext ?_ rfl))⟩⟩
    · show em.symm (H (0, θ)).1 = L (θ, 1)
      rw [H.apply_zero]
      exact em.symm_apply_apply _
    · show em.symm (H (1, θ)).1 = em.symm y.1
      rw [H.apply_one]
      rfl
  have : PathConnectedSpace ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)) + 1))) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  obtain ⟨η⟩ := PathConnectedSpace.joined (Φ ⟨(em.symm y.1, e), hy⟩) 1
  have h3 : (Φ.comp ⟨fun θ => ⟨(em.symm y.1, r θ), hy⟩,
      Continuous.subtype_mk (by fun_prop) _⟩ : C(Circle, _)).Homotopic
        (Matrix.rotationLoop a.succ b.succ ((Fin.succ_injective _).ne hab)) := by
    have hs : ∀ θ, Matrix.DetPos.succBlock (Matrix.rotationLoop a b hab θ) =
        Matrix.rotationLoop a.succ b.succ ((Fin.succ_injective _).ne hab) θ := fun θ =>
      Subtype.ext (Matrix.DetPos.succBlock_planeRotation a b θ)
    refine ⟨⟨⟨fun x => η x.1 *
        Matrix.rotationLoop a.succ b.succ ((Fin.succ_injective _).ne hab) x.2,
      by fun_prop⟩, fun θ => ?_, fun θ => ?_⟩⟩
    · refine (congrArg₂ (· * ·) η.source (hs θ).symm).trans ((hΦ (em.symm y.1) e hy
        (Matrix.rotationLoop a b hab θ) (Matrix.det_planeRotation_eq_one hab θ)).symm.trans ?_)
      exact congrArg Φ (Subtype.ext (Prod.ext rfl
        (Manifold.OrientedFrameBundle.frameOfMatrix_rotationLoop e a b hab θ)))
    · show η 1 * _ = _
      rw [η.target, one_mul]
  obtain ⟨g, hg⟩ := h1
  exact Matrix.not_nullhomotopic_rotationLoop _ ⟨g, (h2.trans h3).symm.trans hg⟩

end HandleCalculus.Wall
