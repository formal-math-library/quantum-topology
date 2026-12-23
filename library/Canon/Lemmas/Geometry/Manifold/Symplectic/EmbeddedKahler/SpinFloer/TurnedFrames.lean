/-
Frames of submanifolds with spin structures, changed by matrices and turned once around.
-/
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Edges
import Canon.Lemmas.Manifold.FrameRotation
import Canon.Lemmas.FurtherNotions.SpinReduction.FrameAction

/-!
# Turned frames

The frames of a submanifold are changed by matrices of positive determinant, continuously.  Turning
a plane of the frames of a path once around changes the sign of the transport of a spin structure.

## Main results

* `Manifold.RigidSpinStructure.toFun_turned`
* `SpinFloer.SpinSubmanifold.exists_turn`
* `SpinFloer.SpinSubmanifold.exists_path`
-/

open Module Matrix
open unitInterval FundamentalGroup
open Manifold (OrientedFrameBundle)
open SeidelSmith (realMap realMap_mul realMap_one)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.RigidSpinStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I₀ : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I₀ 1 M]
  {o : Orientation I₀ M} (q : RigidSpinStructure o) {f g : OrientedFrameBundle o}

/-- **Turning a plane of the frames of a path once around** changes the sign of the transport. -/
theorem toFun_turned {γ δ : Path f g} {i j : Fin (finrank ℝ E)} (h : i ≠ j) (φ : Path (0 : I) 1)
    (hδ : ∀ s, δ s = OrientedFrameBundle.rotationLoop (γ s) i j h
      (Circle.exp (2 * Real.pi * φ s))) : q.toFun δ = -q.toFun γ := by
  let w : Path (1 : Circle) 1 := circleLoop (.id Circle)
  let R := OrientedFrameBundle.rotateMap (o := o) i j h
  have h1 : (γ.prod (w.reparam φ φ.continuous φ.source φ.target)).Homotopic
      ((γ.prod (.refl 1)).trans ((Path.refl g).prod w)) := by
    rw [Path.trans_prod_eq_prod_trans]
    exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl γ).symm
      ((Path.Homotopy.reparam w φ φ.continuous φ.source φ.target).symm.trans
        (Path.Homotopy.reflTrans w).symm)⟩
  have h2 := q.map_homotopic (h1.map R)
  rw [Path.map_trans, q.map_trans] at h2
  rw [q.toFun_congr (γ' := (γ.prod (w.reparam φ φ.continuous φ.source φ.target)).map R.continuous)
    hδ, h2, q.toFun_congr (γ' := γ) fun s => OrientedFrameBundle.rotationLoop_one _ i j h,
    q.toFun_congr (γ := ((Path.refl g).prod w).map R.continuous)
      (γ' := circleLoop (OrientedFrameBundle.rotationLoop g i j h)) fun s => rfl,
    q.map_rotationLoop, mul_neg_one]

end Manifold.RigidSpinStructure

namespace SpinFloer.SpinSubmanifold

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {T : Set M}
  (A : SpinSubmanifold d T)

variable (d) in
/-- The indices of the vectors of a frame. -/
abbrev frameIndex : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) ≃ Fin d := finCongr (by simp)

/-- A matrix of positive determinant changes the complex linear extension of a frame. -/
theorem complexFrame_frameOfMatrix (f : A.Frame) (B : ↥(DetPos (Fin _))) (v : Fin d → ℂ) :
    A.complexFrame (OrientedFrameBundle.frameOfMatrix f B) v =
      A.complexFrame f (realMap (B.1.submatrix (frameIndex d).symm (frameIndex d).symm) v) := by
  have h (k) : A.basis (OrientedFrameBundle.frameOfMatrix f B) k =
      ∑ j, B.1.submatrix (frameIndex d).symm (frameIndex d).symm j k • A.basis f j := by
    rw [← (frameIndex d).apply_symm_apply k, ← A.vec_eq_basis, ← (frameIndex d).sum_comp]
    refine (OrientedFrameBundle.vec_frameOfMatrix f _ _).trans
      (Finset.sum_congr rfl fun j _ => congrArg₂ _ ?_ (A.vec_eq_basis f j))
    simp
  refine (A.complexFrame_eq (f := f) (f' := OrientedFrameBundle.frameOfMatrix f B) rfl v).trans
    (congrArg (fun P => A.complexFrame f (realMap P v)) ?_)
  ext j k
  rw [Basis.toMatrix_apply, h, (A.basis f).repr_sum_self]

/-- **Changing frames** by matrices of positive determinant is continuous. -/
theorem exists_turn : ∃ Φ : C(A.Frame × ↥(DetPos (Fin d)), A.Frame), ∀ f P,
    (Φ (f, P)).1.1 = f.1.1 ∧
      ∀ v, A.complexFrame (Φ (f, P)) v = A.complexFrame f (realMap P.1 v) := by
  have hP (P : ↥(DetPos (Fin d))) : P.1.submatrix (frameIndex d) (frameIndex d) ∈ DetPos _ :=
    (show 0 < P.1.det from P.2).trans_eq (Matrix.det_submatrix_equiv_self (frameIndex d) P.1).symm
  refine ⟨⟨fun z => OrientedFrameBundle.frameOfMatrix z.1 ⟨_, hP z.2⟩,
    FurtherNotions.SpinReduction.continuous_frameOfMatrix.comp (continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_snd).matrix_submatrix _ _).subtype_mk _))⟩,
    fun f P => ⟨rfl, fun v => (A.complexFrame_frameOfMatrix f _ v).trans
      (congrArg (fun P => A.complexFrame f (realMap P v)) ?_)⟩⟩
  ext
  simp only [submatrix_apply, Equiv.apply_symm_apply]

/-- Turning a plane of a frame in its complex linear extension. -/
theorem complexFrame_rotationLoop (f : A.Frame) (i j) (h : i ≠ j) (z : Circle) (v : Fin d → ℂ) :
    A.complexFrame (OrientedFrameBundle.rotationLoop f i j h z) v =
      A.complexFrame f (realMap (planeRotation (frameIndex d i) (frameIndex d j) z) v) := by
  rw [← OrientedFrameBundle.frameOfMatrix_rotationLoop, complexFrame_frameOfMatrix]
  refine congrArg (fun P => A.complexFrame f (realMap P v)) ?_
  ext a b
  simp only [Matrix.rotationLoop, ContinuousMap.coe_mk, submatrix_apply, planeRotation_apply,
    Equiv.symm_apply_eq, Equiv.eq_symm_apply, Equiv.apply_symm_apply]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- **Frames along a path can be changed** by given matrices, with one full turn more if need be, so
that the spin structure carries them. -/
theorem exists_path (hd : 2 ≤ d) {f g : A.Frame} {l : C(I, A.Frame)} {Q : C(I, ↥(DetPos (Fin d)))}
    (h0 : l 0 = f) (h1 : (l 1).1.1 = g.1.1) (hQ0 : (Q 0).1 = 1)
    (hQ1 : ∀ v, A.complexFrame g v = A.complexFrame (l 1) (realMap (Q 1).1 v))
    (φ : Path (0 : I) 1) :
    ∃ (i j : Fin d) (n : ℕ) (γ : Path f g), i ≠ j ∧ A.spin.toFun γ = 1 ∧
      ∀ s, (γ s).1.1 = (l s).1.1 ∧ ∀ v, A.complexFrame (γ s) v = A.complexFrame (l s)
        (realMap ((Q s).1 * planeRotation i j (Circle.exp (n * (2 * Real.pi * φ s)))) v) := by
  obtain ⟨Φ, hΦ⟩ := A.exists_turn
  let i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨0, by simp; omega⟩
  let j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨1, by simp; omega⟩
  have hij : i ≠ j := fun e => absurd (congrArg Fin.val e) zero_ne_one
  have hij' : frameIndex d i ≠ frameIndex d j := (frameIndex d).injective.ne hij
  let P (n : ℕ) : C(I, ↥(DetPos (Fin d))) :=
    ⟨fun s => rotationLoop _ _ hij' (Circle.exp (n * (2 * Real.pi * φ s))), by fun_prop⟩
  have key (n : ℕ) : ∃ γ : Path f g, ∀ s, (γ s).1.1 = (l s).1.1 ∧
      ∀ v, A.complexFrame (γ s) v = A.complexFrame (l s) (realMap ((Q s).1 * (P n s).1) v) := by
    have hP (s : I) (hs : Circle.exp (n * (2 * Real.pi * φ s)) = 1) : (P n s).1 = 1 := by
      show planeRotation _ _ ((Circle.exp (n * (2 * Real.pi * φ s)) : Circle) : ℂ) = 1
      rw [hs, Circle.coe_one, planeRotation_one]
    refine ⟨⟨Φ.comp (l.prodMk (Q * P n)), A.frame_ext (congrArg A.incl ((hΦ _ _).1.trans
      (congrArg (fun f : A.Frame => f.1.1) h0))) fun v => ?_, A.frame_ext (congrArg A.incl
      ((hΦ _ _).1.trans h1)) fun v => ?_⟩, fun s => hΦ (l s) (Q s * P n s)⟩
    · refine ((hΦ _ _).2 v).trans ?_
      show A.complexFrame (l 0) (realMap ((Q 0).1 * (P n 0).1) v) = _
      rw [hQ0, hP 0 (by simp), mul_one, realMap_one, h0]
    · refine ((hΦ _ _).2 v).trans ?_
      show A.complexFrame (l 1) (realMap ((Q 1).1 * (P n 1).1) v) = _
      rw [hP 1 (by simp), mul_one, hQ1]
  obtain ⟨γ, hγ⟩ := key 0
  obtain ⟨δ, hδ⟩ := key 1
  have hs : A.spin.toFun δ = -A.spin.toFun γ := by
    refine A.spin.toFun_turned hij φ fun s => ?_
    refine A.frame_ext ?_ fun v => ?_
    · exact congrArg A.incl ((hδ s).1.trans (hγ s).1.symm)
    · rw [A.complexFrame_rotationLoop, (hδ s).2, (hγ s).2, ← realMap_mul]
      refine congrArg (fun B => A.complexFrame (l s) (realMap B v)) ?_
      show (Q s).1 * planeRotation _ _ _ = (Q s).1 * planeRotation _ _ _ * planeRotation _ _ _
      simp [planeRotation_one]
  rcases Int.units_eq_one_or (A.spin.toFun γ) with h | h
  · exact ⟨_, _, 0, γ, hij', h, hγ⟩
  · exact ⟨_, _, 1, δ, hij', by rw [hs, h, neg_neg], hδ⟩

end SpinFloer.SpinSubmanifold
