/-
The oriented frame bundle is a principal bundle for the matrices of positive determinant.
-/
import Canon.Lemmas.FurtherNotions.SpinReduction.PrincipalCover
import Canon.Lemmas.Topology.VectorBundleSum
import Canon.Lemmas.Manifold.FrameBundleTransport
import Canon.Published2.OrientedFrames.Principal
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The oriented frame bundle is a principal bundle

The translation function of the oriented frame bundle is continuous, and so is the right action of
the group `GL⁺(n, ℝ)`.  So the frames over a small open set `U` are the product of `U` and the
group, once a frame is chosen over every point of `U` in a continuous way.
-/

open scoped Manifold
open Manifold Module MulOpposite Matrix Topology

noncomputable section

namespace Published2.OrientedFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- The frame `p · A` depends continuously on the frame `p` and the matrix `A`. -/
theorem continuousSMul_rightAction (o : Manifold.Orientation I M) :
    letI := rightAction o
    ContinuousSMul (GLPos (Fin (finrank ℝ E)) ℝ)ᵐᵒᵖ (OrientedFrameBundle o) := by
  let := rightAction o
  refine ⟨?_⟩
  have hb : Continuous fun z : (GLPos (Fin (finrank ℝ E)) ℝ)ᵐᵒᵖ × OrientedFrameBundle o =>
      z.2.1.1 := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hA : Continuous fun z : (GLPos (Fin (finrank ℝ E)) ℝ)ᵐᵒᵖ × OrientedFrameBundle o =>
      z.1.unop.1.1 :=
    Units.continuous_val.comp (continuous_subtype_val.comp (continuous_unop.comp continuous_fst))
  refine Continuous.subtype_mk (hb.prodMk (continuous_pi fun j => ?_)) _
  refine Bundle.continuous_totalSpace_sum_smul (F := E) (E := fun x : M => TangentSpace I x)
    Finset.univ hb (c := fun i z => z.1.unop.1.1 i j) (v := fun i z => z.2.vec i) (fun i _ => ?_)
    fun i _ => ?_
  · exact Continuous.matrix_elem hA i j
  · exact ((continuous_apply i).comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_snd))).congr
        fun z => (OrientedFrameBundle.totalSpaceMk_vec z.2 i).symm

/-- The vectors of the frame `q` as combinations of the vectors of a frame `p` at the same point:
the coefficients are the entries of the matrix `translation p q h`. -/
theorem vec_eq_sum_translation (p q : OrientedFrameBundle o)
    (h : projection o p = projection o q) (j : Fin (finrank ℝ E)) :
    q.1.2 j = ⟨p.1.1, ∑ i, (translation p q h).1.1 i j • p.vec i⟩ :=
  (congrFun (congrArg (fun r : OrientedFrameBundle o => r.1.2) (smul_translation p q h)) j).symm

/-- The entries of the translation function depend continuously on the two frames. -/
theorem continuous_coe_translation (o : Manifold.Orientation I M) :
    Continuous fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2} => (translation z.1.1 z.1.2 z.2).1.1 := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨b', -, -⟩ := z₀.1.1.2
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := b'
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b₀
  let e := trivializationAt E (TangentSpace I) z₀.1.1.1.1
  have hx₀ : z₀.1.1.1.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  -- the matrix of a frame near the point, in the trivialisation `e` and the basis `b₀`
  let P : OrientedFrameBundle o → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ := fun r =>
    b₀.toMatrix fun i => (e (r.1.2 i)).2
  have hP : ∀ r : OrientedFrameBundle o, r.1.1 ∈ e.baseSet → ContinuousAt P r := by
    intro r hr
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    have h1 : ContinuousAt (fun r : OrientedFrameBundle o => r.1.2 j) r :=
      ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)).continuousAt
    have h2 : r.1.2 j ∈ e.source := by
      rw [← OrientedFrameBundle.totalSpaceMk_vec, e.mem_source]
      exact hr
    have h3 : Continuous fun v : E => b₀.repr v i :=
      LinearMap.continuous_of_finiteDimensional
        ((Finsupp.lapply i).comp b₀.repr.toLinearMap : E →ₗ[ℝ] ℝ)
    exact h3.continuousAt.comp (continuous_snd.continuousAt.comp
      (ContinuousAt.comp (f := fun r : OrientedFrameBundle o => r.1.2 j) (e.continuousAt h2) h1))
  have hPu : ∀ r : OrientedFrameBundle o, r.1.1 ∈ e.baseSet → IsUnit (P r).det := by
    intro r hr
    obtain ⟨b, -, hv⟩ := r.2
    let L := e.continuousLinearEquivAt ℝ r.1.1 hr
    have h1 : P r = b₀.toMatrix (b.map L.toLinearEquiv) := by
      refine congrArg b₀.toMatrix (funext fun i => ?_)
      rw [hv i]
      rfl
    rw [h1, ← Basis.det_apply]
    exact b₀.isUnit_det _
  have hPA : ∀ z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2}, z.1.1.1.1 ∈ e.baseSet →
        P z.1.2 = P z.1.1 * (translation z.1.1 z.1.2 z.2).1.1 := by
    intro z hz
    ext i j
    have h1 : (e (z.1.2.1.2 j)).2 =
        ∑ k, (translation z.1.1 z.1.2 z.2).1.1 k j • (e (z.1.1.1.2 k)).2 := by
      rw [vec_eq_sum_translation z.1.1 z.1.2 z.2 j]
      let L := e.continuousLinearEquivAt ℝ z.1.1.1.1 hz
      refine (map_sum L _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
      refine (map_smul L _ _).trans (congrArg _ ?_)
      rw [← OrientedFrameBundle.totalSpaceMk_vec]
      rfl
    change b₀.repr (e (z.1.2.1.2 j)).2 i = _
    rw [h1, map_sum, Finset.sum_apply', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hpr : ∀ z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2}, z.1.1.1.1 = z.1.2.1.1 := fun z => z.2
  have hc1 : Continuous fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2} => z.1.1 := continuous_fst.comp continuous_subtype_val
  have hc2 : Continuous fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2} => z.1.2 := continuous_snd.comp continuous_subtype_val
  have hinv : ContinuousAt (fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2} => (P z.1.1)⁻¹) z₀ := by
    have h1 : ContinuousAt Ring.inverse (P z₀.1.1).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hPu _ hx₀).ne_zero
    exact ContinuousAt.comp (f := fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2} => P z.1.1) (continuousAt_matrix_inv _ h1)
      (ContinuousAt.comp (f := fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
        projection o z.1 = projection o z.2} => z.1.1) (hP _ hx₀) hc1.continuousAt)
  have h2 : ContinuousAt (fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2} => P z.1.2) z₀ :=
    ContinuousAt.comp (f := fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2} => z.1.2) (hP _ (hpr z₀ ▸ hx₀)) hc2.continuousAt
  refine (hinv.mul h2).congr ?_
  have hb : Continuous fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2} => z.1.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp hc1)
  filter_upwards [hb.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)] with z hz
  change (P z.1.1)⁻¹ * P z.1.2 = _
  rw [hPA z hz, ← mul_assoc, Matrix.nonsing_inv_mul _ (hPu _ hz), one_mul]

/-- The translation function back from the second frame to the first is the inverse matrix. -/
theorem translation_inv (p q : OrientedFrameBundle o) (h : projection o p = projection o q) :
    (translation p q h)⁻¹ = translation q p h.symm := by
  let := rightAction o
  refine (existsUnique_smul_eq q p h.symm).unique ?_ (smul_translation q p h.symm)
  change op (translation p q h)⁻¹ • q = p
  rw [op_inv, inv_smul_eq_iff]
  exact (smul_translation p q h).symm

/-- The translation function is continuous. -/
theorem continuous_translation (o : Manifold.Orientation I M) :
    Continuous fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2} => translation z.1.1 z.1.2 z.2 := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨continuous_coe_translation o, ?_⟩) _
  have h1 : Continuous fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2} =>
      (⟨(z.1.2, z.1.1), z.2.symm⟩ : {z : OrientedFrameBundle o × OrientedFrameBundle o //
        projection o z.1 = projection o z.2}) := by fun_prop
  refine ((continuous_coe_translation o).comp h1).congr fun z => ?_
  change (translation z.1.2 z.1.1 z.2.symm).1.1 = _
  rw [← translation_inv]
  rfl

/-- The oriented frame bundle of a manifold of positive dimension is a principal bundle for the
group of matrices of positive determinant. -/
theorem isRightPrincipalBundle_projection (o : Manifold.Orientation I M) (hE : 0 < finrank ℝ E) :
    letI := rightAction o
    IsRightPrincipalBundle (GLPos (Fin (finrank ℝ E)) ℝ) (projection o) := by
  let := rightAction o
  have := continuousSMul_rightAction o
  refine FurtherNotions.SpinReduction.isRightPrincipalBundle_of_isOpenEmbedding fun b => ?_
  obtain ⟨U, hU, hb, T, hT, hTU, -⟩ := OrientedFrameBundle.exists_isOpen_transport o b
  obtain ⟨p₀, hp₀⟩ := OrientedFrameBundle.exists_proj_eq o hE b
  have hpU : OrientedFrameBundle.proj p₀ ∈ U := by
    rw [OrientedFrameBundle.proj_apply, hp₀]
    exact hb
  -- a frame over each point of `U`
  let s : U → OrientedFrameBundle o := fun y => T p₀ y
  have hs : Continuous s :=
    hT.comp_continuous (f := fun y : U => (p₀, (y : M))) (by fun_prop) fun y => ⟨hpU, y.2⟩
  have hsU : ∀ y, projection o (s y) = y := fun y => hTU p₀ y hpU y.2
  have hmem : ∀ z : U × GLPos (Fin (finrank ℝ E)) ℝ, op z.2 • s z.1 ∈ projection o ⁻¹' U :=
    fun z => by
    change projection o (s z.1) ∈ U
    rw [hsU]
    exact z.1.2
  have hV : IsOpen (projection o ⁻¹' U) := hU.preimage (map_continuous _)
  let y : projection o ⁻¹' U → U := fun q => ⟨_, q.2⟩
  have hy : Continuous y :=
    ((map_continuous (projection o)).comp continuous_subtype_val).subtype_mk _
  have hyU : ∀ q : projection o ⁻¹' U, projection o (s (y q)) = projection o q.1 := fun q => hsU _
  have key : ∀ (u v : U) (A : GLPos (Fin (finrank ℝ E)) ℝ), u = v →
      ∀ h : projection o (s u) = projection o (op A • s v),
        translation (s u) (op A • s v) h = A := by
    rintro u _ A rfl h
    exact (existsUnique_smul_eq (s u) (op A • s u) h).unique (smul_translation _ _ h) rfl
  let φ : U × GLPos (Fin (finrank ℝ E)) ℝ ≃ₜ projection o ⁻¹' U :=
    { toFun := fun z => ⟨op z.2 • s z.1, hmem z⟩
      invFun := fun q => (y q, translation (s (y q)) q (hyU q))
      left_inv := fun z => Prod.ext (Subtype.ext (hsU z.1))
        (key _ _ _ (Subtype.ext (hsU z.1)) (hyU ⟨_, hmem z⟩))
      right_inv := fun q => Subtype.ext (smul_translation _ _ (hyU q))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_op.comp continuous_snd).smul (hs.comp continuous_fst)
      continuous_invFun := hy.prodMk ((continuous_translation o).comp
        (((hs.comp hy).prodMk continuous_subtype_val).subtype_mk hyU)) }
  exact ⟨U, s, hU, hb, fun y A => hsU y, fun p hp => ⟨φ.symm ⟨p, hp⟩,
    congrArg Subtype.val (φ.apply_symm_apply ⟨p, hp⟩)⟩,
    hV.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding⟩

end Published2.OrientedFrames
