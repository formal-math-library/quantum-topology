/-
The p₁-structure that a collar carries over from its surface.
-/
import Canon.AlgebraicTopology.TQFT.Invertible.CentralExtension
import Canon.Lemmas.Bordism.P1Cylinder
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.FurtherNotions.P1Number.Extension

/-!
# The p₁-structure of a collar

A p₁-structure on a surface gives one on the collar of an end of a bordism, with the tangent line of
the half line in place of the stabilising line.

## Main results

* `FurtherNotions.P1.exists_collarForms`: the p₁-structure of the collar.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Manifold BordismB BordismB.P1Cylinder

noncomputable section

namespace FurtherNotions.P1

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] {P : ClosedOrientedManifold 2}
  {c : EuclideanHalfSpace 1 × P.carrier → X}

/-- The p₁-structure of the half cylinder on the tangent bundle, before the test for orientation. -/
def halfCylinderForm (α : P1Lift P.orientation 1) (s : ℝ)
    (u : TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (EuclideanHalfSpace 1 × P.carrier)) : Fin 3 → ℂ :=
  α.toFun u.proj.2 (fun _ => s * u.2.1 0, u.2.2)

theorem continuous_halfCylinderForm (α : P1Lift P.orientation 1) (s : ℝ) :
    Continuous (halfCylinderForm α s) := by
  have h1 : Continuous fun
      u : TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (EuclideanHalfSpace 1 × P.carrier) =>
        mvfderiv ((𝓡∂ 1).prod (𝓡 2))
          (fun p : EuclideanHalfSpace 1 × P.carrier => halfLineCoord p.1) u.proj u.2 :=
    continuous_mvfderiv_bundle (contMDiff_halfLineCoord.comp contMDiff_fst)
  have h2 : Continuous (tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2)
      (Prod.snd : EuclideanHalfSpace 1 × P.carrier → P.carrier)) :=
    contMDiff_snd.continuous_tangentMap (n := 1) le_rfl
  have h3 := α.continuous_toFun.comp
    ((continuous_pi fun _ : Fin 1 => (continuous_const (y := s)).mul h1).prodMk h2)
  refine h3.congr fun u => ?_
  have e1 : mvfderiv ((𝓡∂ 1).prod (𝓡 2))
      (fun p : EuclideanHalfSpace 1 × P.carrier => halfLineCoord p.1) u.proj u.2 = u.2.1 0 := by
    have := (HasMFDerivAt.comp u.proj (hasMFDerivAt_halfLineCoord u.proj.1)
      (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 2) u.proj)).mfderiv
    exact DFunLike.congr_fun this u.2
  have e2 : tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2)
      (Prod.snd : EuclideanHalfSpace 1 × P.carrier → P.carrier) u = ⟨u.proj.2, u.2.2⟩ :=
    tangentMap_prodSnd
  exact congrArg₂ (fun (a : ℝ) (r : TangentBundle (𝓡 2) P.carrier) =>
    α.toFun r.proj (fun _ => s * a, r.2)) e1 e2

/-- **The p₁-structure of a collar.** -/
theorem exists_collarForms (o : Orientation (𝓡∂ 3) X)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hi : Injective c)
    (α : P1Lift P.orientation 1) {s : ℝ} {z : Icc (0 : ℝ) 1}
    (hz : ∀ v : EuclideanSpace ℝ (Fin 1),
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z v = s * v 0)
    (ho : ∀ p, ∃ A : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) (c p),
      (∀ v, A v = mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p v) ∧
      _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 3) (c p)) (finCongr A.finrank_eq)
        (_root_.Orientation.map _ A (_root_.Orientation.prod (upBasis z).orientation
          (P.orientation.toFun p.2))) = o.toFun (c p)) :
    ∃ φ : ∀ w : X, TangentSpace (𝓡∂ 3) w →ₗ[ℝ] Fin 3 → ℂ,
      ContinuousOn (fun q : TangentBundle (𝓡∂ 3) X => φ q.proj q.2)
        (Bundle.TotalSpace.proj ⁻¹' range c) ∧
      (∀ p u, φ (c p) (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p u) = halfCylinderForm α s ⟨p, u⟩) ∧
      ∀ w ∈ range c, ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡∂ 3) w), b.orientation = o.toFun w → ∃ r : ℝ, 0 < r ∧
          (Matrix.of fun i j =>
            φ w (stabilizedFrame (k := 0) (by simp) b j).2 i).det = (r : ℂ) := by
  rcases isEmpty_or_nonempty (EuclideanHalfSpace 1 × P.carrier) with hP | hP
  · refine ⟨fun _ => 0, continuousOn_const, fun p => isEmptyElim p, ?_⟩
    rintro _ ⟨p, -⟩
    exact isEmptyElim p
  let q : X → EuclideanHalfSpace 1 × P.carrier := invFun c
  have hq : ∀ p, q (c p) = p := leftInverse_invFun hi
  have hopen : IsOpen (range c) := hc.isOpen_range
  have hqs : ContMDiffOn (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ q (range c) := by
    rintro _ ⟨p, rfl⟩
    refine ((hc p).localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hc p).localInverse_open_source.mem_nhds (hc p).localInverse_mem_source]
      with w hw
    exact (congrArg q ((hc p).localInverse_right_inv hw)).symm.trans (hq _)
  have hqm : ∀ p, MDifferentiableAt (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) q (c p) := fun p =>
    (hqs.contMDiffAt (hopen.mem_nhds ⟨p, rfl⟩)).mdifferentiableAt (by simp)
  have hqd : ∀ p u, mfderiv (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) q (c p)
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p u) = u := by
    intro p u
    have h := mfderiv_comp p (hqm p) ((hc p).mdifferentiableAt (by simp))
    rw [show q ∘ c = id from funext hq, mfderiv_id] at h
    exact (DFunLike.congr_fun h u).symm
  let φ : ∀ w : X, TangentSpace (𝓡∂ 3) w →ₗ[ℝ] Fin 3 → ℂ := fun w =>
    α.toFun (q w).2 ∘ₗ LinearMap.prod
      (LinearMap.pi fun _ => s • (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap ∘ₗ LinearMap.fst ℝ _ _)
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))) ∘ₗ
        (mfderiv (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) q w).toLinearMap
  have hφ : ∀ (w : X) (v : TangentSpace (𝓡∂ 3) w), φ w v =
      halfCylinderForm α s (tangentMap (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) q ⟨w, v⟩) := fun w v => rfl
  have hφc : ∀ p u, φ (c p) (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p u) =
      halfCylinderForm α s ⟨p, u⟩ := by
    intro p u
    rw [hφ, tangentMap, hqd]
    exact congrArg (fun r => halfCylinderForm α s ⟨r, u⟩) (hq p)
  refine ⟨φ, ?_, hφc, ?_⟩
  · have h := (continuous_halfCylinderForm α s).comp_continuousOn
      (hqs.continuousOn_tangentMapWithin (by simp) hopen.uniqueMDiffOn)
    refine h.congr ?_
    rintro ⟨w, v⟩ ⟨p, rfl⟩
    exact (hφ _ v).trans (congrArg (halfCylinderForm α s)
      (tangentMapWithin_eq_tangentMap (hopen.uniqueMDiffOn _ ⟨p, rfl⟩) (hqm p)).symm)
  · rintro _ ⟨p, rfl⟩ b hb
    obtain ⟨A, hA, hAo⟩ := ho p
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨⟨0, by simp⟩⟩
    let oP : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := P.orientation.toFun p.2
    let e := (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).adjustToOrientation oP
    have he : e.orientation = oP := Basis.orientation_adjustToOrientation _ _
    obtain ⟨r, hr, hiff, hdet⟩ := α.det_sign p.2 e
    let b₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p) := prodFrame z e
    let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) (c p)) :=
      (b₁.map A).reindex (finCongr A.finrank_eq)
    have hb₁ : b₁.orientation = _root_.Orientation.prod (upBasis z).orientation oP :=
      (orientation_prodFrame_iff z e _).2 he
    have hb₀ : b₀.orientation = o.toFun (c p) := by
      refine Eq.trans ?_ hAo
      rw [Basis.orientation_reindex, Basis.orientation_map]
      exact congrArg (fun q => _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 3) (c p))
        (finCongr A.finrank_eq) (_root_.Orientation.map _ A q)) hb₁
    refine exists_pos_det (L := φ (c p) ∘ₗ LinearMap.snd ℝ (Fin 0 → ℝ) _) (by simp)
      (hb₀.trans hb.symm) ⟨r, hiff.2 he, ?_⟩
    rw [← hdet]
    congr 1
    ext i j
    have h' : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) := by simp
    have hj : (stabilizedFrame (k := 0) (x := c p) (by simp) (⇑b₀) j).2 =
        A (b₁ (finCongr h' j)) := by
      rw [stabilizedFrame_zero_snd]
      simp only [b₀, Basis.reindex_apply, Basis.map_apply]
      rfl
    change φ (c p) (stabilizedFrame (k := 0) (x := c p) (by simp) (⇑b₀) j).2 i = _
    rw [hj, hA, hφc]
    refine congrArg (fun u => α.toFun p.2 u i) ?_
    refine Eq.trans ?_ (prodFrame_apply z e α.add_finrank h' j)
    exact Prod.ext (funext fun _ => (hz _).symm) rfl

end FurtherNotions.P1
