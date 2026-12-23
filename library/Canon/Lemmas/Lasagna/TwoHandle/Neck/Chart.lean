/-
The chart of the model in the box of a fold.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Box
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ModelDiagrams

/-!
# The model in a fold box

The box of a fold, composed with the map to the coordinates of the paraboloid, is a positive
chart in which the surface is the surface of the model, oriented and framed like it, and the
discs over the positions of the box are the planes `x₀ = c`, `x₁ = 0`.

## Main results

* `Lasagna.FoldModel.norm_unstretchMap_lt`: the box reaches beyond the ball of radius `4`.
* `Lasagna.HandleChart.IsFoldBox.modelChart`: the chart.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

namespace FoldModel

open FoldProfile

/-- The stretch is bounded below. -/
theorem le_stretch (x : ℝ) : 2 / 25 ≤ stretch x := by
  rcases le_or_gt (87 / 100) |x| with h | h
  · rw [stretch_of_ge h]; norm_num
  obtain ⟨l1, l2⟩ := abs_lt.1 h
  have hr : 2 / 25 ≤ radius x := by
    rcases le_or_gt |x| (27 / 50) with h' | h'
    · rw [radius_waist h']; norm_num
    · unfold radius
      nlinarith [waistBump.nonneg (x := x), waistBump.le_one (x := x)]
  have hp : paraboloidRadius x ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hp0 := paraboloidRadius_pos (x := x) (by linarith)
  have hq : 2 / 25 ≤ radius x / paraboloidRadius x :=
    hr.trans ((le_div_iff₀ hp0).2 (mul_le_of_le_one_right (radius_pos x).le hp))
  obtain ⟨h0, h1⟩ := neckWeight_mem x
  unfold stretch
  nlinarith [mul_le_mul_of_nonneg_left hq h0]

/-- The map to the coordinates of the paraboloid carries the closed ball of radius `4` into the
open ball of radius `60`. -/
theorem norm_unstretchMap_lt {x : Space} (hx : ‖x‖ ≤ 4) : ‖unstretchMap x‖ < 60 := by
  have hs := le_stretch (x 0)
  have hf : 2 / 25 ≤ fieldLength := by
    have h5 := sq_sqrt_five
    have h0 := Real.sqrt_nonneg 5
    unfold fieldLength
    nlinarith
  have hdiv : ∀ a c : ℝ, 2 / 25 ≤ c → (a / c) ^ 2 ≤ 625 / 4 * a ^ 2 := fun a c hc => by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hc 2) (sq_nonneg a)]
  have h : ‖unstretchMap x‖ ^ 2 ≤ 625 / 4 * ‖x‖ ^ 2 := by
    rw [norm_sq, norm_sq]
    simp only [unstretchMap]
    simp
    nlinarith [hdiv (x 1) _ hs, hdiv (x 2) _ hs, hdiv (x 3) _ hf, sq_nonneg (x 0)]
  nlinarith [norm_nonneg (unstretchMap x), norm_nonneg x]

/-- The map to the coordinates of the paraboloid is a diffeomorphism. -/
theorem isLocalDiffeomorphAt_unstretchMap (x : Space) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ unstretchMap x :=
  let D : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space :=
    { toFun := unstretchMap
      invFun := stretchMap
      left_inv := stretchMap_unstretchMap
      right_inv := unstretchMap_stretchMap
      contMDiff_toFun := contDiff_unstretchMap.contMDiff
      contMDiff_invFun := contDiff_stretchMap.contMDiff }
  D.isLocalDiffeomorph x

/-- The map to the coordinates of the paraboloid preserves orientation. -/
theorem preservesAt_unstretchMap (x : Space) :
    (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
      unstretchMap x := by
  have h0 : (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
      unstretchMap 0 := by
    refine Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_
    set s := stretch 0 with hs
    let c : Fin 4 → ℝ := ![1, 1 / s, 1 / s, 1 / fieldLength]
    have hd : ∀ j, fderiv ℝ unstretchMap 0 (EuclideanSpace.single j 1) =
        c j • EuclideanSpace.single j 1 := by
      intro j
      have hl : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
      have h1 := ((contDiff_unstretchMap.differentiable (by simp)) (0 : Space)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      refine h1.unique ?_
      have he : (unstretchMap ∘ fun t : ℝ => t • EuclideanSpace.single j (1 : ℝ)) =
          fun t => t • c j • EuclideanSpace.single j (1 : ℝ) := by
        funext t
        ext i
        fin_cases j <;> fin_cases i <;> simp [unstretchMap, c, hs] <;> ring
      rw [he]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (c j • EuclideanSpace.single j (1 : ℝ))
    rw [show (fun j => fderiv ℝ unstretchMap 0 (EuclideanSpace.single j (1 : ℝ))) =
      fun j => c j • (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j from
        funext fun j => by rw [hd]; simp,
      AlternatingMap.map_smul_univ, Module.Basis.det_self]
    have := stretch_pos 0
    have := fieldLength_pos
    simp [c, Fin.prod_univ_four]
    positivity
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Manifold.Orientation.euclidean 4) (Manifold.Orientation.euclidean 4) (n := ∞) (by simp)
    isPreconnected_univ (fun x _ => isLocalDiffeomorphAt_unstretchMap x) with h | h
  · exact h x trivial
  · exact absurd (h 0 trivial) h0.not_neg

end FoldModel

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

open FoldModel

variable {H : HandleChart o g η T} {ι : Type} [Finite ι] {Ls : ι → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m}
  {pos : ℝ → ℂ} {K : FoldModel.Space → ℂ × ℂ}

/-- **The chart of the model**: the box, read in the coordinates of the model. -/
theorem IsFoldBox.modelChart (h : H.IsFoldBox i F pos 60 60 K) :
    IsOpen (unstretchMap ⁻¹' ball 0 60) ∧
      closedBall (0 : FoldModel.Space) 4 ⊆ unstretchMap ⁻¹' ball 0 60 ∧
      ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ (H i ∘ K ∘ unstretchMap) (unstretchMap ⁻¹' ball 0 60) ∧
      InjOn (H i ∘ K ∘ unstretchMap) (unstretchMap ⁻¹' ball 0 60) ∧
      (∀ x ∈ unstretchMap ⁻¹' ball 0 60,
        (Manifold.Orientation.euclidean 4).PreservesAt o (H i ∘ K ∘ unstretchMap) x ∧
        (𝓡∂ 4).IsInteriorPoint (H i (K (unstretchMap x))) ∧
        (∀ j, H i (K (unstretchMap x)) ∉ (F.ball j).image) ∧
        (H i (K (unstretchMap x)) ∈ F.surface.carrier ↔ x ∈ surface) ∧
        (∀ c, (K (unstretchMap x)).1 = pos c ↔ x 0 = c ∧ x 1 = 0)) ∧
      (∀ p ∈ orientedFrames, p.1.proj ∈ closedBall (0 : FoldModel.Space) 4 →
        Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) (H i ∘ K ∘ unstretchMap))
          (tangentMap (𝓡 4) (𝓡∂ 4) (H i ∘ K ∘ unstretchMap)) p ∈ F.surface.frames) ∧
      ∀ x ∈ surface, x ∈ closedBall (0 : FoldModel.Space) 4 →
        tangentMap (𝓡 4) (𝓡∂ 4) (H i ∘ K ∘ unstretchMap) (framing x) ∈ F.surface.normal := by
  have hU : IsOpen (unstretchMap ⁻¹' ball (0 : FoldModel.Space) 60) :=
    isOpen_ball.preimage contDiff_unstretchMap.continuous
  have h4 : closedBall (0 : FoldModel.Space) 4 ⊆ unstretchMap ⁻¹' ball 0 60 := fun x hx =>
    mem_ball_zero_iff.2 (norm_unstretchMap_lt (mem_closedBall_zero_iff.1 hx))
  have hKd : ∀ y ∈ ball (0 : FoldModel.Space) 60, MDifferentiableAt (𝓡 4) (𝓡∂ 4) (H i ∘ K) y :=
    fun y hy => MDifferentiableAt.comp y
      ((H.isLocalDiffeomorphAt' i _ (h.mapsTo hy)).mdifferentiableAt (by simp))
      ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
        (by simp)).mdifferentiableAt
  refine ⟨hU, h4, ?_, fun x hx y hy e => ?_, fun x hx => ⟨?_, ?_, h.notMem_image _ hx, ?_,
    fun c => ?_⟩, fun p hp hp4 => ?_, fun x hx hx4 => ?_⟩
  · exact (H.contMDiffOn_apply i).comp
      (h.contDiffOn.comp contDiff_unstretchMap.contDiffOn fun x hx => hx).contMDiffOn
      fun x hx => h.mapsTo hx
  · have e' := h.injOn hx hy (H.injOn_apply i (h.mapsTo hx) (h.mapsTo hy) e)
    rw [← stretchMap_unstretchMap x, e', stretchMap_unstretchMap]
  · exact (h.preservesAt _ hx).comp (preservesAt_unstretchMap x) (hKd _ hx)
      ((isLocalDiffeomorphAt_unstretchMap x).mdifferentiableAt (by simp))
  · exact H.isInteriorPoint' i _ (h.mapsTo hx)
  · rw [h.carrier_iff _ hx, mem_surface_iff]
  · rw [h.fst_eq_iff _ hx, unstretchMap_mem_plane_iff]
  · obtain ⟨_, ⟨y, u, v, -, hdet, rfl⟩, rfl⟩ := hp
    let e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun y => ((⟨y 0, y 1⟩ : ℂ), (0 : ℂ))
        map_add' := fun a b => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
        map_smul' := fun a b => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp }
    have he : ∀ y, e y = ((⟨y 0, y 1⟩ : ℂ), (0 : ℂ)) := fun y => rfl
    have hun : ∀ y, Fold.unflatten (e y) = unstretchMap (discMap (FlatDisc.plane y)) := fun y => by
      rw [show discMap (FlatDisc.plane y) = stretchMap !₂[13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2),
        y 0, y 1, 0] by rw [discMap_plane]; ext j; fin_cases j <;> simp [stretchMap],
        unstretchMap_stretchMap, he]
      ext j
      fin_cases j <;> simp [Fold.unflatten]
    have hw : unstretchMap (discMap (FlatDisc.plane y)) ∈ ball (0 : FoldModel.Space) 60 :=
      Set.mem_preimage.1 (h4 hp4)
    have key : ∀ z : EuclideanSpace ℝ (Fin 2),
        tangentMap (𝓡 4) (𝓡∂ 4) (H i ∘ K ∘ unstretchMap) (tangentMap (𝓡 4) (𝓡 4) discMap
          ⟨FlatDisc.plane y, FlatDisc.plane z⟩) =
        tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ K ∘ Fold.unflatten) ⟨e y, e z⟩ := fun z => by
      have hde : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ × ℂ) e y :=
        e.differentiableAt.mdifferentiableAt
      have hdp : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 4) FlatDisc.plane y :=
        FlatDisc.plane.differentiableAt.mdifferentiableAt
      have h1 : tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ × ℂ) e ⟨y, z⟩ = ⟨e y, e z⟩ := by
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ × ℂ) e y z = _
        rw [mfderiv_eq_fderiv, e.fderiv]
        rfl
      have h2 : tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 4) FlatDisc.plane ⟨y, z⟩ =
          ⟨FlatDisc.plane y, FlatDisc.plane z⟩ := by
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 4) FlatDisc.plane y z = _
        rw [mfderiv_eq_fderiv, FlatDisc.plane.fderiv]
        rfl
      have hq : MDifferentiableAt (𝓡 4) (𝓡∂ 4) (H i ∘ K ∘ unstretchMap)
          (discMap (FlatDisc.plane y)) := (hKd _ hw).comp _
        ((isLocalDiffeomorphAt_unstretchMap _).mdifferentiableAt (by simp))
      have hu : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ K ∘ Fold.unflatten) (e y) :=
        MDifferentiableAt.comp (g := H i ∘ K) (f := Fold.unflatten) (e y)
          (hKd _ (by rw [hun]; exact hw))
          ((Fold.contDiff_unflatten.differentiable (by simp)) _).mdifferentiableAt
      rw [← h1, ← h2, ← tangentMap_comp_at (⟨y, z⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) hu hde,
        ← tangentMap_comp_at (⟨y, z⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
          (discMap.mdifferentiable (by simp) _) hdp,
        ← tangentMap_comp_at (⟨y, z⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
          hq ((discMap.mdifferentiable (by simp) _).comp y hdp)]
      congr 1
      funext y
      show H i (K (unstretchMap (discMap (FlatDisc.plane y)))) = H i (K (Fold.unflatten (e y)))
      rw [hun]
    show (tangentMap (𝓡 4) (𝓡∂ 4) (H i ∘ K ∘ unstretchMap) (tangentMap (𝓡 4) (𝓡 4) discMap
        ⟨FlatDisc.plane y, FlatDisc.plane u⟩),
      tangentMap (𝓡 4) (𝓡∂ 4) (H i ∘ K ∘ unstretchMap) (tangentMap (𝓡 4) (𝓡 4) discMap
        ⟨FlatDisc.plane y, FlatDisc.plane v⟩)) ∈ F.surface.frames
    rw [key, key, he y, he u, he v]
    exact h.mem_frames _ _ _ (by rw [← he, hun]; exact hw) hdet
  · have hy : unstretchMap x ∈ ball (0 : FoldModel.Space) 60 := h4 hx4
    have hd : fderiv ℝ unstretchMap x (fieldLength • EuclideanSpace.single 3 1) =
        EuclideanSpace.single 3 1 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • fieldLength • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
          (fieldLength • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (fieldLength • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))).const_add x
      have h1 := ((contDiff_unstretchMap.differentiable (by simp)) x).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      refine h1.unique ?_
      have he : (unstretchMap ∘ fun t : ℝ =>
          x + t • fieldLength • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) =
          fun t => unstretchMap x + t • EuclideanSpace.single 3 1 := by
        funext t
        have := fieldLength_pos.ne'
        ext i
        fin_cases i <;> simp [unstretchMap]
        field_simp
      rw [he]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))).const_add (unstretchMap x)
    have key : tangentMap (𝓡 4) (𝓡∂ 4) (H i ∘ K ∘ unstretchMap) (framing x) =
        H.push i (K (unstretchMap x))
          (fderiv ℝ K (unstretchMap x) (EuclideanSpace.single 3 1)) := by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show mfderiv (𝓡 4) (𝓡∂ 4) (H i ∘ K ∘ unstretchMap) x
          (fieldLength • EuclideanSpace.single 3 1) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (K (unstretchMap x))
          (fderiv ℝ K (unstretchMap x) (EuclideanSpace.single 3 1))
      have hKu : DifferentiableAt ℝ (K ∘ unstretchMap) x :=
        ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).comp x
          ((contDiff_unstretchMap.differentiable (by simp)) x)
      rw [mfderiv_comp_apply x ((H.isLocalDiffeomorphAt' i _ (h.mapsTo hy)).mdifferentiableAt
          (by simp)) hKu.mdifferentiableAt, mfderiv_eq_fderiv,
        fderiv_comp x ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
          (by simp)) ((contDiff_unstretchMap.differentiable (by simp)) x)]
      show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (K (unstretchMap x))
        (fderiv ℝ K (unstretchMap x) (fderiv ℝ unstretchMap x _)) = _
      exact congrArg (fun a => mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (K (unstretchMap x))
        (fderiv ℝ K (unstretchMap x) a)) hd
    rw [key]
    exact h.mem_normal _ (mem_surface_iff.1 hx) (mem_ball_zero_iff.1 hy).le

end HandleChart

end Lasagna

end
