/-
Proper solid tori are embedded, and the open solid torus is spin.
-/
import Canon.Geometry.Conifold.SolidTorus
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.FramesSpinClass
import Canon.Lemmas.Matrix.DetPosBlock
import Canon.Manifold.SpinStructure
import Canon.Surface.Torus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The topology of parametrised solid tori

* `ConifoldTransition.isProperSolidTorus_iff`: proper solid tori are the smooth immersions that
  descend to a closed embedding of `Circle × ℂ`.
* `ConifoldTransition.exists_spinStructure_circle_prod_complex`: `Circle × ℂ` is spin; the frame
  `(∂_t, ∂_x, ∂_y)` sends its frame bundle to the positive frames of `ℝ³`, hence of `ℝ⁴`.
-/

open scoped Manifold ContDiff
open Module Real Manifold

noncomputable section

namespace ConifoldTransition

section Embedding

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {i : ℝ × ℂ → V}

/-- A proper solid torus is a closed embedding of `Circle × ℂ`. -/
theorem IsProperSolidTorus.exists_isClosedEmbedding (hi : IsProperSolidTorus i) :
    ∃ j : Circle × ℂ → V, Topology.IsClosedEmbedding j ∧
      ∀ t v, j (Circle.exp t, v) = i (t, v) := by
  obtain ⟨hs, hper, -, hinj, hbdd⟩ := hi
  have hj : ∀ t v, i (Complex.arg (Circle.exp t : Circle), v) = i (t, v) := fun t v => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [hm]
    exact (Function.Periodic.int_mul (f := fun s => i (s, v)) (fun s => hper s v) m) t
  let j : Circle × ℂ → V := fun p => i (Complex.arg p.1, p.2)
  have hπ : IsOpenQuotientMap (Prod.map Circle.exp (id : ℂ → ℂ)) :=
    ⟨Circle.exp_surjective.prodMap Function.surjective_id,
      Circle.exp.continuous.prodMap continuous_id,
      Circle.isCoveringMap_exp.isOpenMap.prodMap IsOpenMap.id⟩
  have hc : Continuous j := by
    rw [hπ.isQuotientMap.continuous_iff]
    exact hs.continuous.congr fun p => (hj p.1 p.2).symm
  have hij : Function.Injective j := by
    intro p q h
    obtain ⟨h2, k, hk⟩ := hinj _ _ h
    refine Prod.ext ?_ h2
    have h1 : Circle.exp (Complex.arg p.1) = Circle.exp (Complex.arg q.1) :=
      Circle.exp_eq_exp.2 ⟨k, by dsimp only at hk; linarith⟩
    rwa [Circle.exp_arg, Circle.exp_arg] at h1
  refine ⟨j, .of_continuous_injective_isClosedMap hc hij (IsProperMap.isClosedMap ?_), hj⟩
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  have hS : IsCompact {x : ℝ × ℂ | x.1 ∈ Set.Icc 0 (2 * π) ∧ ‖i x‖ ≤ r} :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_Icc.preimage continuous_fst).inter
        (isClosed_le hs.continuous.norm continuous_const)) (hbdd r)
  refine (hS.image hπ.continuous).of_isClosed_subset (hK.isClosed.preimage hc) fun p hp => ?_
  obtain ⟨t, ht, hte⟩ := Circle.periodic_exp.exists_mem_Ico₀ two_pi_pos (Complex.arg p.1)
  rw [Circle.exp_arg] at hte
  refine ⟨(t, p.2), ⟨⟨ht.1, ht.2.le⟩, ?_⟩, Prod.ext hte.symm rfl⟩
  rw [← hj t p.2, ← hte]
  exact hr _ hp

/-- A proper solid torus is an embedding of `Circle × ℂ`. -/
theorem IsProperSolidTorus.exists_isEmbedding (hi : IsProperSolidTorus i) :
    ∃ j : Circle × ℂ → V, Topology.IsEmbedding j ∧ ∀ t v, j (Circle.exp t, v) = i (t, v) :=
  hi.exists_isClosedEmbedding.imp fun _ h => ⟨h.1.isEmbedding, h.2⟩

/-- **Proper solid tori are the smooth immersions that descend to a closed embedding** of
`Circle × ℂ`. -/
theorem isProperSolidTorus_iff [ProperSpace V] :
    IsProperSolidTorus i ↔ ContDiff ℝ ∞ i ∧ (∀ x, Function.Injective (fderiv ℝ i x)) ∧
      ∃ j : Circle × ℂ → V, Topology.IsClosedEmbedding j ∧
        ∀ t v, j (Circle.exp t, v) = i (t, v) := by
  refine ⟨fun h => ⟨h.1, h.2.2.1, h.exists_isClosedEmbedding⟩, fun ⟨hs, hd, j, hj, h⟩ =>
    ⟨hs, fun t v => ?_, hd, fun x y hxy => ?_, fun r => ?_⟩⟩
  · rw [← h, ← h, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hj.injective (((h x.1 x.2).trans hxy).trans (h _ _).symm))
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h₁
    exact ⟨h₂, k, sub_eq_iff_eq_add'.2 hk⟩
  · have hK := hj.isCompact_preimage (isCompact_closedBall (0 : V) r)
    have hc : IsCompact (Set.Icc 0 (2 * π)) := isCompact_Icc
    refine (hc.prod (hK.image continuous_snd)).isBounded.subset fun x hx =>
      ⟨hx.1, (Circle.exp x.1, x.2), ?_, rfl⟩
    rw [Set.mem_preimage, h, mem_closedBall_zero_iff]
    exact hx.2

end Embedding

/-- The coordinate of a tangent vector of the circle at `z` in `∂_t` is the imaginary part of
`conj z` times its image in `ℂ`. -/
theorem circleFrame_repr_eq (v : TangentBundle (𝓡 1) Circle) :
    (Surface.circleFrame v.proj).repr v.2 0 =
      ((starRingEnd ℂ) (v.proj : ℂ) *
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)
          (tangentMap (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) v)).2).im := by
  obtain ⟨x, u⟩ := v
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  change _ = ((starRingEnd ℂ) (Circle.exp s : ℂ) * (show ℂ from
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp s) u)).im
  have hd : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp s)
      (Surface.circleTangent (Circle.exp s)) = (Circle.exp s : ℂ) * Complex.I := by
    rw [Surface.circleTangent_exp, one_smul]
    have h1 : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) ((Circle.exp s : ℂ) * Complex.I) s := by
      simp only [Circle.coe_exp]
      simpa using ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).cexp
    have h2 := mfderiv_comp s ((contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero)
      (Manifold.mdifferentiableAt_circleExp s)
    have h3 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h2.symm
    exact h3.trans ((congrArg (fun L : ℝ →L[ℝ] ℂ => L 1)
      h1.hasFDerivAt.hasMFDerivAt.mfderiv).trans (by simp))
  have hu : u = (Surface.circleFrame (Circle.exp s)).repr u 0 •
      Surface.circleTangent (Circle.exp s) := by
    conv_lhs => rw [← (Surface.circleFrame (Circle.exp s)).sum_repr u]
    simp [Surface.circleFrame_apply]
  conv_rhs => rw [hu, map_smul, hd]
  have key : ∀ (z : Circle) (a : ℝ),
      ((starRingEnd ℂ) (z : ℂ) * (a • ((z : ℂ) * Complex.I))).im = a := fun z a => by
    rw [Complex.real_smul, mul_left_comm, ← mul_assoc _ _ Complex.I,
      ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
    simp
  exact (key _ _).symm

/-- The frame `(∂_t, ∂_x, ∂_y)` of `Circle × ℂ`. -/
def solidTorusFrame (q : Circle × ℂ) :
    Basis (Fin 3) ℝ (TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) q) :=
  ((Surface.circleFrame q.1).prod Complex.basisOneI).reindex finSumFinEquiv

/-- The first vector of the frame is `∂_t`, the others are `∂_x` and `∂_y`. -/
theorem solidTorusFrame_apply (q : Circle × ℂ) (s : Fin 1 ⊕ Fin 2) :
    solidTorusFrame q (finSumFinEquiv s) =
      Sum.elim (fun _ => (Surface.circleTangent q.1, (0 : ℂ)))
        (fun i => (0, Complex.basisOneI i)) s := by
  refine (Basis.reindex_apply ((Surface.circleFrame q.1).prod Complex.basisOneI)
    finSumFinEquiv _).trans ?_
  rw [Equiv.symm_apply_apply]
  rcases s with s | s
  · exact Prod.ext ((Basis.prod_apply_inl_fst _ _ s).trans (Surface.circleFrame_apply q.1 s))
      (Basis.prod_apply_inl_snd (Surface.circleFrame q.1) _ s)
  · exact Prod.ext (Basis.prod_apply_inr_fst (Surface.circleFrame q.1) _ s)
      (Basis.prod_apply_inr_snd _ _ s)

/-- The coordinates in the frame are those of the two components. -/
theorem solidTorusFrame_repr (q : Circle × ℂ)
    (v : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) q) (s : Fin 1 ⊕ Fin 2) :
    (solidTorusFrame q).repr v (finSumFinEquiv s) =
      Sum.elim (fun i => (Surface.circleFrame q.1).repr v.1 i)
        (fun i => Complex.basisOneI.repr v.2 i) s := by
  refine (Basis.repr_reindex_apply ((Surface.circleFrame q.1).prod Complex.basisOneI) v
    finSumFinEquiv _).trans ?_
  rw [Equiv.symm_apply_apply]
  rcases s with s | s
  · exact Basis.prod_repr_inl _ _ _ _
  · exact Basis.prod_repr_inr _ _ _ _

/-- The model space of `Circle × ℂ` has dimension three. -/
theorem finrank_solidTorus : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) = 3 := by
  simp [Complex.finrank_real_complex]

/-- The frame of `Circle × ℂ` consists of continuous vector fields. -/
theorem continuous_solidTorusFrame (k : Fin 3) : Continuous fun q : Circle × ℂ =>
    (⟨q, solidTorusFrame q k⟩ : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) := by
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 1) (n := 2)).surjective k
  have hc : ∀ c : ℂ, Continuous fun z : ℂ => (⟨z, c⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) := fun c =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have h0 : Continuous fun z : Circle => (⟨z, 0⟩ : TangentBundle (𝓡 1) Circle) :=
    (Bundle.contMDiff_zeroSection (IB := 𝓡 1) (n := 0) ℝ
      (TangentSpace (𝓡 1) : Circle → Type _)).continuous
  have hsym := (contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓡 1) (M := Circle)
    (I' := 𝓘(ℝ, ℂ)) (M' := ℂ)).continuous
  rcases s with s | s
  · refine (hsym.comp ((Surface.continuous_circleTangent.comp continuous_fst).prodMk
      ((hc 0).comp continuous_snd))).congr fun q => ?_
    exact (congrArg (Bundle.TotalSpace.mk q) (solidTorusFrame_apply q (Sum.inl s))).symm
  · refine (hsym.comp ((h0.comp continuous_fst).prodMk
      ((hc (Complex.basisOneI s)).comp continuous_snd))).congr fun q => ?_
    exact (congrArg (Bundle.TotalSpace.mk q) (solidTorusFrame_apply q (Sum.inr s))).symm

/-- The orientation of `Circle × ℂ` in which `(∂_t, ∂_x, ∂_y)` is positive. -/
def solidTorusOrientation : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) where
  toFun q := ((solidTorusFrame q).reindex (finCongr finrank_solidTorus.symm)).orientation
  locally_const := Manifold.Orientation.eventually_map_frame_orientation finrank_solidTorus
    solidTorusFrame continuous_solidTorusFrame

open OrientedFrameBundle

/-- The coordinates of the vectors of a frame of `Circle × ℂ` in `(∂_t, ∂_x, ∂_y)`. -/
def solidTorusFrameMatrix (p : OrientedFrameBundle solidTorusOrientation) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (solidTorusFrame p.1.1).toMatrix fun k => vec p (finCongr finrank_solidTorus.symm k)

/-- The coordinates depend continuously on the frame. -/
theorem continuous_solidTorusFrameMatrix : Continuous solidTorusFrameMatrix := by
  refine continuous_pi fun l => continuous_pi fun k => ?_
  have hv : Continuous fun p : OrientedFrameBundle solidTorusOrientation =>
      equivTangentBundleProd (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ
        (p.1.2 (finCongr finrank_solidTorus.symm k)) :=
    (contMDiff_equivTangentBundleProd (n := 0)).continuous.comp
      ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val))
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 1) (n := 2)).surjective l
  rcases s with s | s
  · have hu := continuous_fst.comp hv
    have ht : Continuous (tangentMap (𝓡 1) 𝓘(ℝ, ℂ) fun z : Circle => (z : ℂ)) :=
      (contMDiff_circle_coe (n := 1)).continuous_tangentMap le_rfl
    have h := (Complex.continuous_conj.comp (continuous_subtype_val.comp
      ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 1))
        (TangentSpace (𝓡 1) : Circle → Type _)).comp hu))).mul
        ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous).comp
          (ht.comp hu))
    refine (Complex.continuous_im.comp h).congr fun p => ?_
    refine (circleFrame_repr_eq _).symm.trans ?_
    fin_cases s
    refine (congrArg (fun v : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) =>
      (Surface.circleFrame v.proj.1).repr v.2.1 0) (totalSpaceMk_vec p _).symm).trans ?_
    exact (solidTorusFrame_repr p.1.1 _ (Sum.inl 0)).symm
  · have hw := (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous).comp
      (continuous_snd.comp hv)
    refine ((LinearMap.continuous_of_finiteDimensional
      ((Finsupp.lapply s).comp Complex.basisOneI.repr.toLinearMap)).comp hw).congr fun p => ?_
    exact (solidTorusFrame_repr p.1.1 (vec p _) (Sum.inr s)).symm

/-- A positive frame has coordinates of positive determinant. -/
theorem det_solidTorusFrameMatrix_pos (p : OrientedFrameBundle solidTorusOrientation) :
    0 < (solidTorusFrameMatrix p).det := by
  obtain ⟨b, hb, hv⟩ := p.2
  have hvec : ∀ i, b i = vec p i := fun i => by
    change b i = (p.1.2 i).2
    rw [hv i]
  have h := (Basis.orientation_eq_iff_det_pos
    ((solidTorusFrame p.1.1).reindex (finCongr finrank_solidTorus.symm)) b).1 hb.symm
  rw [Basis.det_reindex] at h
  rw [solidTorusFrameMatrix, ← Basis.det_apply]
  refine h.trans_eq (congrArg _ (funext fun i => ?_))
  exact hvec _

/-- The map of the frame bundle of `Circle × ℂ` to the positive frames of `ℝ⁴`. -/
def solidTorusFourFrames :
    C(OrientedFrameBundle solidTorusOrientation, ClosedBall.PositiveFrames 4) where
  toFun p := ⟨fun k => WithLp.toLp 2 fun l => Matrix.succBlock (solidTorusFrameMatrix p) l k, by
    change 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det _
    rw [Basis.det_apply]
    have h : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix
        (fun k => WithLp.toLp 2 fun l => Matrix.succBlock (solidTorusFrameMatrix p) l k) =
        Matrix.succBlock (solidTorusFrameMatrix p) := by
      ext l k
      simp [Basis.toMatrix_apply]
    rw [h, Matrix.det_succBlock]
    exact det_solidTorusFrameMatrix_pos p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
    exact (continuous_apply k).comp ((continuous_apply l).comp
      (Matrix.continuous_succBlock.comp continuous_solidTorusFrameMatrix))

/-- The coordinates of a turned frame are the turned coordinates. -/
theorem solidTorusFrameMatrix_rotationLoop (p : OrientedFrameBundle solidTorusOrientation)
    (i j : Fin 3)
    (hij : finCongr finrank_solidTorus.symm i ≠ finCongr finrank_solidTorus.symm j) (z : Circle)
    (l k : Fin 3) :
    solidTorusFrameMatrix (rotationLoop p (finCongr finrank_solidTorus.symm i)
        (finCongr finrank_solidTorus.symm j) hij z) l k =
      if k = i then
        (z : ℂ).re * solidTorusFrameMatrix p l i + (z : ℂ).im * solidTorusFrameMatrix p l j
      else if k = j then
        -(z : ℂ).im * solidTorusFrameMatrix p l i + (z : ℂ).re * solidTorusFrameMatrix p l j
      else solidTorusFrameMatrix p l k := by
  unfold solidTorusFrameMatrix
  simp only [Basis.toMatrix_apply]
  change (solidTorusFrame p.1.1).repr
    (rotatedVec p _ _ z (finCongr finrank_solidTorus.symm k)) l = _
  unfold rotatedVec
  simp only [(finCongr finrank_solidTorus.symm).injective.eq_iff]
  split_ifs <;> simp

/-- The open solid torus `Circle × ℂ` has a spin structure. -/
theorem exists_spinStructure_circle_prod_complex :
    ∃ (_ : ConnectedSpace (Circle × ℂ))
      (o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))
      (p₀ : Manifold.OrientedFrameBundle o), Nonempty (Manifold.SpinStructureB o p₀) := by
  have hC : ConnectedSpace (Circle × ℂ) := inferInstance
  let b := (solidTorusFrame (1, 0)).reindex (finCongr finrank_solidTorus.symm)
  let p₀ : OrientedFrameBundle solidTorusOrientation :=
    ⟨((1, 0), fun k => ⟨(1, 0), b k⟩), b, rfl, fun _ => rfl⟩
  obtain ⟨ξ, hξ⟩ := ClosedBall.PositiveFrames.exists_monoidHom_four (solidTorusFourFrames p₀)
  refine ⟨hC, solidTorusOrientation, p₀, ⟨⟨ξ.comp (FundamentalGroup.map solidTorusFourFrames p₀),
    fun q i j h g hg => ?_⟩⟩⟩
  obtain ⟨i, rfl⟩ := (finCongr finrank_solidTorus.symm).surjective i
  obtain ⟨j, rfl⟩ := (finCongr finrank_solidTorus.symm).surjective j
  rw [MonoidHom.comp_apply]
  have h1 := hg.map solidTorusFourFrames
  have h2 : solidTorusFourFrames.comp (rotationLoop q (finCongr finrank_solidTorus.symm i)
      (finCongr finrank_solidTorus.symm j) h) =
      ClosedBall.PositiveFrames.rotationLoop (solidTorusFourFrames q) i.succ j.succ
        (fun h' => h (congrArg _ (Fin.succ_injective _ h'))) := by
    ext1 z
    apply Subtype.ext
    funext k
    rw [ClosedBall.PositiveFrames.coe_rotationLoop]
    ext l
    unfold ClosedBall.PositiveFrames.rotate solidTorusFourFrames
    refine Fin.cases ?_ (fun k' => ?_) k <;> refine Fin.cases ?_ (fun l' => ?_) l
    · simp [(Fin.succ_ne_zero _).symm]
    · simp [(Fin.succ_ne_zero _).symm]
    · simp only [Fin.succ_inj]
      split_ifs <;> simp
    · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Matrix.succBlock_succ_succ,
        Fin.succ_inj, solidTorusFrameMatrix_rotationLoop]
      split_ifs <;> simp
  rw [h2] at h1
  exact hξ _ _ _ _ _ h1

end ConifoldTransition
