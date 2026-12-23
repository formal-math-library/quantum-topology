/-
The spectral flow on the disjoint union of a round and a large three-sphere.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedSphereRadialFlow
import Canon.Lemmas.InstantonFloer.ConstantFamily
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.SpectralFlow.Conjugation
import Canon.Lemmas.SpectralFlow.DirectSum

/-!
# Two three-spheres

The disjoint union of two three-spheres carries the quaternion frame on the first and `ε` times
it on the second, so that the second is round of radius `1 / ε`.  Along the connection that is
`s (i, j, k)` on the first sphere and trivial on the second the shifted flow is three.

* `GaugeAnalysis.SphereGrade.twoModel`: the frame.
* `GaugeAnalysis.SphereGrade.isSpectralFlow_twoForm`: the flow.
* `GaugeAnalysis.SphereGrade.hessian_twoModel`: constant cylinder functions keep the Hessians.
-/

open Set Module Topology
open InstantonFloer.Closed FarTopology.InstantonClosed
open scoped Manifold ContDiff Quaternion
open Manifold (RoundThree)

noncomputable section

namespace GaugeAnalysis.SphereGrade

/-- Two three-spheres. -/
abbrev TwoThree : Type := RoundThree ⊕ RoundThree

instance : BorelSpace TwoThree := by
  constructor
  refine le_antisymm (fun t ht => ?_) (MeasurableSpace.generateFrom_le fun t ht => ?_)
  · obtain ⟨h1, h2⟩ := measurableSet_sum_iff.1 ht
    have e : t = Sum.inl '' (Sum.inl ⁻¹' t) ∪ Sum.inr '' (Sum.inr ⁻¹' t) := by
      ext (x | x) <;> simp
    rw [e]
    have hl : @MeasurableSet TwoThree (borel TwoThree) (Sum.inl '' (Sum.inl ⁻¹' t)) := by
      borelize TwoThree
      exact IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.2 h1
    have hr : @MeasurableSet TwoThree (borel TwoThree) (Sum.inr '' (Sum.inr ⁻¹' t)) := by
      borelize TwoThree
      exact IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.2 h2
    exact @MeasurableSet.union TwoThree (borel TwoThree) _ _ hl hr
  · exact measurableSet_sum_iff.2
      ⟨(ht.preimage continuous_inl).measurableSet, (ht.preimage continuous_inr).measurableSet⟩

/-- The orientation: both spheres as boundaries of balls. -/
def twoOrientation : Manifold.Orientation (𝓡 3) TwoThree :=
  (Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)

/-- The quaternion frame on the first sphere and `ε` times it on the second. -/
def twoFields (ε : ℝ) (i : Fin 3) : (x : TwoThree) → TangentSpace (𝓡 3) x
  | Sum.inl x => (sphereModel.toFun i x : EuclideanSpace ℝ (Fin 3))
  | Sum.inr x => (ε • sphereModel.toFun i x : EuclideanSpace ℝ (Fin 3))

/-- The fields are smooth. -/
theorem contMDiff_twoFields (ε : ℝ) (i : Fin 3) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, twoFields ε i x⟩ : TangentBundle (𝓡 3) TwoThree) := by
  rintro (x | x)
  · let g : TwoThree → RoundThree := Sum.elim id fun _ => x
    have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g := contMDiff_id.sumElim contMDiff_const
    have hF := ((ContMDiff.inl (I := 𝓡 3) (M := RoundThree) (M' := RoundThree)
      (n := ∞)).contMDiff_tangentMap le_rfl).comp
        ((contMDiffOn_univ.1 (sphereModel.isFrame.contMDiffOn i)).comp hg)
    refine (hF _).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_range_inl.mem_nhds ⟨x, rfl⟩] with y hy
    obtain ⟨z, rfl⟩ := hy
    show _ = tangentMap (𝓡 3) (𝓡 3) Sum.inl _
    simp only [tangentMap, g, Function.comp_apply, Sum.elim_inl, id]
    rw [mfderiv_sumInl (p := (Sum.inl z : TwoThree))]
    rfl
  · let g : TwoThree → RoundThree := Sum.elim (fun _ => x) id
    have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g := contMDiff_const.sumElim contMDiff_id
    have hF := ((ContMDiff.inr (I := 𝓡 3) (M := RoundThree) (M' := RoundThree)
      (n := ∞)).contMDiff_tangentMap le_rfl).comp
        ((contMDiffOn_univ.1 ((sphereModel.isFrame.contMDiffOn i).const_smul_section (a := ε))).comp
          hg)
    refine (hF _).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_range_inr.mem_nhds ⟨x, rfl⟩] with y hy
    obtain ⟨z, rfl⟩ := hy
    show _ = tangentMap (𝓡 3) (𝓡 3) Sum.inr _
    simp only [tangentMap, g, Function.comp_apply, Sum.elim_inr, id]
    rw [mfderiv_sumInr]
    rfl

/-- They are a frame. -/
theorem isLocalFrameOn_twoFields {ε : ℝ} (hε : 0 < ε) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (twoFields ε) univ where
  linearIndependent {x} _ := by
    rcases x with x | x
    · exact sphereModel.isFrame.linearIndependent (mem_univ x)
    · exact (sphereModel.isFrame.linearIndependent (mem_univ x)).units_smul
        fun _ => Units.mk0 ε hε.ne'
  generating {x} _ := by
    rcases x with x | x
    · exact sphereModel.isFrame.generating (mem_univ x)
    · refine le_trans (sphereModel.isFrame.generating (mem_univ x)) (Submodule.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      show (sphereModel.toFun i x : EuclideanSpace ℝ (Fin 3)) ∈ Submodule.span ℝ
        (range fun k => (ε • sphereModel.toFun k x : EuclideanSpace ℝ (Fin 3)))
      rw [← inv_smul_smul₀ hε.ne' (sphereModel.toFun i x : EuclideanSpace ℝ (Fin 3))]
      exact Submodule.smul_mem (M := EuclideanSpace ℝ (Fin 3)) _ _
        (Submodule.subset_span (M := EuclideanSpace ℝ (Fin 3)) ⟨i, rfl⟩)
  contMDiffOn i := (contMDiff_twoFields ε i).contMDiffOn

/-- The frame is positive. -/
theorem positive_twoFields {ε : ℝ} (hε : 0 < ε) (x : TwoThree) :
    (((isLocalFrameOn_twoFields hε).toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = twoOrientation.toFun x := by
  rcases x with x | x
  · refine Eq.trans ?_ (sphereModel.positive x)
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun j => ?_)
    refine (Basis.reindex_apply _ _ j).trans (((isLocalFrameOn_twoFields hε).toBasisAt_coe
      (mem_univ (Sum.inl x : TwoThree)) _).trans ?_)
    exact ((Basis.reindex_apply _ _ j).trans
      (sphereModel.isFrame.toBasisAt_coe (mem_univ x) _)).symm
  · refine Eq.trans ?_ (sphereModel.positive x)
    let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      ((isLocalFrameOn_twoFields hε).toBasisAt (mem_univ (Sum.inr x : TwoThree))).reindex
        (finCongr finrank_euclideanSpace_fin.symm)
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (sphereModel.isFrame.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)
    show c.orientation = b.orientation
    symm
    rw [Basis.orientation_eq_iff_det_pos]
    have hfun : ⇑c = fun i => ε • b i := funext fun i => by
      refine ((Basis.reindex_apply _ _ i).trans ((isLocalFrameOn_twoFields hε).toBasisAt_coe
        (mem_univ (Sum.inr x : TwoThree)) _)).trans ?_
      show (ε • sphereModel.toFun _ x : EuclideanSpace ℝ (Fin 3)) = _
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => ε • v)
        ((Basis.reindex_apply _ _ i).trans (sphereModel.isFrame.toBasisAt_coe (mem_univ x) _)).symm
    rw [hfun, AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one]
    exact Finset.prod_pos fun _ _ => hε

/-- **The frame of the two spheres.** -/
def twoModel {ε : ℝ} (hε : 0 < ε) : OrientedFrame twoOrientation where
  toFun := twoFields ε
  isFrame := isLocalFrameOn_twoFields hε
  positive := positive_twoFields hε

variable {ε : ℝ} {hε : 0 < ε}

/-- The derivatives on the first sphere. -/
theorem deriv_twoModel_inl (a : Fin 3) (f : TwoThree → ℍ[ℝ]) (x : RoundThree) :
    (twoModel hε).deriv a f (Sum.inl x) = sphereModel.deriv a (f ∘ Sum.inl) x := by
  simp only [OrientedFrame.deriv, Manifold.frameDeriv]
  rw [Manifold.mfderiv_comp_inl]
  rfl

/-- The derivatives on the second sphere. -/
theorem deriv_twoModel_inr (a : Fin 3) (f : TwoThree → ℍ[ℝ]) (x : RoundThree) :
    (twoModel hε).deriv a f (Sum.inr x) = ε • sphereModel.deriv a (f ∘ Sum.inr) x := by
  simp only [OrientedFrame.deriv, Manifold.frameDeriv]
  rw [Manifold.mfderiv_comp_inr]
  exact (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f (Sum.inr x)).map_smul ε _

/-- The brackets on the first sphere. -/
theorem structureFunction_twoModel_inl (i j k : Fin 3) (x : RoundThree) :
    Manifold.structureFunction (twoModel hε).isFrame i j k (Sum.inl x) =
      Manifold.structureFunction sphereModel.isFrame i j k x := by
  have : Nonempty RoundThree := ⟨x⟩
  let φ := (IsOpenEmbedding.inl (X := RoundThree) (Y := RoundThree)).toOpenPartialHomeomorph
  have hj : Manifold.IsFrameIdentification (I' := 𝓡 3) (I := 𝓡 3) sphereModel.toFun (twoFields ε)
      φ := by
    refine ⟨ContMDiff.inl.contMDiffOn, ?_, fun y _ i => ?_⟩
    · refine ((contMDiff_id.sumElim (contMDiff_const (c := x))).contMDiffOn).congr fun y hy => ?_
      obtain ⟨z, rfl⟩ : y ∈ range (Sum.inl : RoundThree → TwoThree) := by simpa [φ] using hy
      exact φ.left_inv (show z ∈ φ.source by simp [φ])
    · show mfderiv (𝓡 3) (𝓡 3) Sum.inl y _ = _
      rw [mfderiv_sumInl (p := (Sum.inl y : TwoThree))]
      rfl
  exact (hj.structureFunction_eq (he := (twoModel hε).isFrame) (he' := sphereModel.isFrame)
    (x := x) (by simp [φ]) i j k).symm

/-- The brackets on the second sphere. -/
theorem structureFunction_twoModel_inr (i j k : Fin 3) (x : RoundThree) :
    Manifold.structureFunction (twoModel hε).isFrame i j k (Sum.inr x) =
      ε * Manifold.structureFunction sphereModel.isFrame i j k x := by
  have : Nonempty RoundThree := ⟨x⟩
  let φ := (IsOpenEmbedding.inr (X := RoundThree) (Y := RoundThree)).toOpenPartialHomeomorph
  set A : Matrix (Fin 3) (Fin 3) ℝ := ε • 1 with hAdef
  have hA : IsUnit A.det := by
    rw [hAdef, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_pos hε _).ne'.isUnit
  have hinv : A⁻¹ = ε⁻¹ • 1 := Matrix.inv_eq_right_inv (by
    rw [hAdef, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hε.ne', one_smul])
  have hj : Manifold.IsFrameIdentification (I' := 𝓡 3) (I := 𝓡 3)
      (fun i y => ∑ j, A i j • sphereModel.toFun j y) (twoFields ε) φ := by
    refine ⟨ContMDiff.inr.contMDiffOn, ?_, fun y _ i => ?_⟩
    · refine (((contMDiff_const (c := x)).sumElim contMDiff_id).contMDiffOn).congr fun y hy => ?_
      obtain ⟨z, rfl⟩ : y ∈ range (Sum.inr : RoundThree → TwoThree) := by simpa [φ] using hy
      exact φ.left_inv (show z ∈ φ.source by simp [φ])
    · show mfderiv (𝓡 3) (𝓡 3) Sum.inr y _ = _
      rw [mfderiv_sumInr]
      simp only [hAdef, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl
  refine ((hj.structureFunction_eq (he := (twoModel hε).isFrame)
    (he' := Manifold.isLocalFrameOn_matrix_smul sphereModel.isFrame hA)
    (x := x) (by simp [φ]) i j k).symm).trans ?_
  rw [Manifold.structureFunction_matrix_smul sphereModel.isFrame hA, hinv]
  simp only [hAdef, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  field_simp

/-- The frame has no divergence. -/
theorem frameDivergence_twoModel (i : Fin 3) (y : TwoThree) :
    Manifold.frameDivergence (twoModel hε).isFrame i y = 0 := by
  rcases y with x | x
  · have h := frameDivergence_sphereModel i x
    simp only [Manifold.frameDivergence] at h ⊢
    simp only [structureFunction_twoModel_inl, h]
  · have h := frameDivergence_sphereModel i x
    simp only [Manifold.frameDivergence] at h ⊢
    simp only [structureFunction_twoModel_inr, ← Finset.mul_sum, h, mul_zero]

/-- A pair on the two spheres is a pair on each. -/
def splitPair : Pair TwoThree ≃ₗ[ℝ] Pair RoundThree × Pair RoundThree where
  toFun u := ((u.1 ∘ Sum.inl, fun a => u.2 a ∘ Sum.inl), (u.1 ∘ Sum.inr, fun a => u.2 a ∘ Sum.inr))
  invFun w := (Sum.elim w.1.1 w.2.1, fun a => Sum.elim (w.1.2 a) (w.2.2 a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by simp [Sum.elim_comp_inl_inr]
  right_inv w := rfl

/-- The two parts of a pair. -/
@[simp]
theorem splitPair_apply (u : Pair TwoThree) : splitPair u =
    ((u.1 ∘ Sum.inl, fun a => u.2 a ∘ Sum.inl), (u.1 ∘ Sum.inr, fun a => u.2 a ∘ Sum.inr)) :=
  rfl

/-- The pair of two parts. -/
@[simp]
theorem splitPair_symm_apply (w : Pair RoundThree × Pair RoundThree) : splitPair.symm w =
    (Sum.elim w.1.1 w.2.1, fun a => Sum.elim (w.1.2 a) (w.2.2 a)) :=
  rfl

/-- It is smooth exactly when both parts are. -/
theorem isSmoothPair_split (u : Pair TwoThree) :
    IsSmoothPair u ↔ IsSmoothPair (splitPair u).1 ∧ IsSmoothPair (splitPair u).2 := by
  constructor
  · intro h
    exact ⟨⟨h.1.comp ContMDiff.inl, fun x => h.2.1 _, fun a => ⟨(h.2.2 a).1.comp ContMDiff.inl,
        fun x => (h.2.2 a).2 _⟩⟩,
      ⟨h.1.comp ContMDiff.inr, fun x => h.2.1 _, fun a => ⟨(h.2.2 a).1.comp ContMDiff.inr,
        fun x => (h.2.2 a).2 _⟩⟩⟩
  · rintro ⟨h, h'⟩
    rw [show u = splitPair.symm (splitPair u) from (splitPair.symm_apply_apply u).symm]
    exact ⟨h.1.sumElim h'.1, fun x => x.rec h.2.1 h'.2.1, fun a =>
      ⟨(h.2.2 a).1.sumElim (h'.2.2 a).1, fun x => x.rec (h.2.2 a).2 (h'.2.2 a).2⟩⟩

/-- The connection `s (i, j, k)` on the first sphere, trivial on the second. -/
def twoForm (s : ℝ) : Form TwoThree := fun a => Sum.elim (radialForm s a) fun _ => 0

/-- It is a connection. -/
theorem isConnection_twoForm (s : ℝ) : IsConnection (twoForm s) := fun a =>
  ⟨(isConnection_radialForm s a).1.sumElim contMDiff_const,
    fun x => x.rec (isConnection_radialForm s a).2 fun _ => by simp [twoForm]⟩

/-- It is linear in `s`. -/
theorem smul_twoForm (t s : ℝ) : t • twoForm s = twoForm (t * s) := by
  funext a x
  rcases x with x | x <;> simp [twoForm, radialForm, smul_smul]

/-- It is trivial for `s = 0`. -/
theorem twoForm_zero : twoForm 0 = 0 := by
  funext a x
  rcases x with x | x <;> simp [twoForm, radialForm]

/-- **The extended Hessian splits.** -/
theorem splitPair_extendedHessian (s : ℝ) (u : Pair TwoThree) :
    splitPair (extendedHessian (twoModel hε) (twoForm s) u) =
      (extendedHessian sphereModel (radialForm s) (splitPair u).1,
        ε • extendedHessian sphereModel 0 (splitPair u).2) := by
  refine Prod.ext ?_ ?_
  · refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [extendedHessian, covAdjoint, deriv_twoModel_inl, frameDivergence_twoModel,
        frameDivergence_sphereModel, twoForm]
    · simp [extendedHessian, covDeriv, starCovCurl, deriv_twoModel_inl,
        structureFunction_twoModel_inl, twoForm]
  · refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [extendedHessian, covAdjoint, deriv_twoModel_inr, frameDivergence_twoModel,
        frameDivergence_sphereModel, twoForm, Ring.lie_def, smul_add, Fin.sum_univ_three]
    · simp [extendedHessian, covDeriv, starCovCurl, deriv_twoModel_inr,
        structureFunction_twoModel_inr, twoForm, Ring.lie_def, Finset.smul_sum, smul_smul,
        smul_add, smul_sub]

/-- The smooth eigenpairs on the two spheres are pairs of eigenpairs. -/
theorem eigenpair_iff (s c : ℝ) (u : Pair TwoThree) :
    IsSmoothPair u ∧ extendedHessian (twoModel hε) (twoForm s) u = c • u ↔
      (IsSmoothPair (splitPair u).1 ∧
          extendedHessian sphereModel (radialForm s) (splitPair u).1 = c • (splitPair u).1) ∧
        IsSmoothPair (splitPair u).2 ∧
          extendedHessian sphereModel 0 (splitPair u).2 = (c / ε) • (splitPair u).2 := by
  rw [isSmoothPair_split, ← splitPair.injective.eq_iff, splitPair_extendedHessian, map_smul,
    Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, and_and_and_comm]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hε.ne']

/-- An operator on the fields as a partially defined operator on the pairs. -/
def pairOperator (T : End ℝ (PairFields sphereModel)) :
    Pair RoundThree →ₗ.[ℝ] Pair RoundThree where
  domain := LinearMap.range (toPair (e := sphereModel))
  toFun := toPair ∘ₗ T ∘ₗ (LinearEquiv.ofInjective toPair toPair_injective).symm.toLinearMap

/-- Its eigenvectors are the smooth eigenpairs. -/
theorem mem_eigenspace_pairOperator {T : End ℝ (PairFields sphereModel)}
    {H : Pair RoundThree → Pair RoundThree} (hT : ∀ v, toPair (T v) = H (toPair v)) {μ : ℝ}
    {u : Pair RoundThree} :
    u ∈ SpectralFlow.eigenspace (pairOperator T) μ ↔ IsSmoothPair u ∧ H u = μ • u := by
  rw [SpectralFlow.mem_eigenspace]
  constructor
  · rintro ⟨⟨v, rfl⟩, h⟩
    refine ⟨isSmoothPair_toPair v, ?_⟩
    have e : (LinearEquiv.ofInjective toPair toPair_injective).symm
        (⟨toPair v, v, rfl⟩ : LinearMap.range (toPair (e := sphereModel))) = v :=
      (LinearEquiv.ofInjective toPair toPair_injective).symm_apply_apply v
    rw [← h, ← hT]
    exact congrArg (fun w => toPair (T w)) e.symm
  · rintro ⟨hu, h⟩
    obtain ⟨v, rfl⟩ : ∃ v, toPair (e := sphereModel) v = u := ⟨_, toPair_ofPair u hu⟩
    refine ⟨⟨v, rfl⟩, ?_⟩
    have e : (LinearEquiv.ofInjective toPair toPair_injective).symm
        (⟨toPair v, v, rfl⟩ : LinearMap.range (toPair (e := sphereModel))) = v :=
      (LinearEquiv.ofInjective toPair toPair_injective).symm_apply_apply v
    refine Eq.trans ?_ h
    rw [← hT]
    exact congrArg (fun w => toPair (T w)) e

/-- **The flow is three.**  A family whose eigenvectors are the smooth eigenpairs of the extended
Hessian of the two spheres at `t` times the connection, shifted by a positive `δ` of at most the
value at `s`, has spectral flow three over `[0, 1]`. -/
theorem isSpectralFlow_twoForm {s δ : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1 / 50) (hδ : 0 < δ)
    (hδ1 : δ ≤ radialValue s) (D : ℝ → (Pair TwoThree →ₗ.[ℝ] Pair TwoThree))
    (hD : ∀ t μ u, u ∈ SpectralFlow.eigenspace (D t) μ ↔ IsSmoothPair u ∧
      extendedHessian (twoModel hε) (twoForm (t * s)) u = (μ + δ) • u) :
    SpectralFlow.IsSpectralFlow D 0 1 3 := by
  have h0 : IsConnection (0 : Form RoundThree) := fun _ => ⟨contMDiff_const, fun _ => by simp⟩
  let D₁ : ℝ → (Pair RoundThree →ₗ.[ℝ] Pair RoundThree) := fun t =>
    pairOperator (extendedHessianEnd (isConnection_radialForm (t * s)) - δ • LinearMap.id)
  let D₂ : Pair RoundThree →ₗ.[ℝ] Pair RoundThree :=
    pairOperator (ε • extendedHessianEnd h0 - δ • LinearMap.id)
  have m₁ : ∀ t μ u, u ∈ SpectralFlow.eigenspace (D₁ t) μ ↔ IsSmoothPair u ∧
      extendedHessian sphereModel (radialForm (t * s)) u = (μ + δ) • u := fun t μ u => by
    rw [mem_eigenspace_pairOperator
      (H := fun u => extendedHessian sphereModel (radialForm (t * s)) u - δ • u) fun v => by simp]
    rw [sub_eq_iff_eq_add, ← add_smul]
  have m₂ : ∀ μ u, u ∈ SpectralFlow.eigenspace D₂ μ ↔ IsSmoothPair u ∧
      extendedHessian sphereModel 0 u = ((μ + δ) / ε) • u := fun μ u => by
    rw [mem_eigenspace_pairOperator
      (H := fun u => ε • extendedHessian sphereModel 0 u - δ • u) fun v => by simp]
    rw [sub_eq_iff_eq_add, ← add_smul, div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hε.ne']
  have h1 := isSpectralFlow_radial hs hs1 hδ hδ1 D₁ m₁
  have h2 := isSpectralFlow_constant_trivial D₂ m₂
  refine SpectralFlow.IsSpectralFlow.of_eigenspace_eq_map splitPair.symm (fun t μ => ?_)
    (by simpa using h1.directSum h2)
  ext u
  rw [hD, eigenpair_iff, ← m₁, ← m₂]
  rw [Submodule.mem_map]
  constructor
  · exact fun h => ⟨splitPair u, SpectralFlow.mem_eigenspace_directSum.2 h,
      splitPair.symm_apply_apply u⟩
  · rintro ⟨w, hw, rfl⟩
    simpa using SpectralFlow.mem_eigenspace_directSum.1 hw

/-- Constant cylinder functions do not move the extended Hessians. -/
theorem hessian_twoModel (π : (loopFreeFamily (twoModel hε)).Element) (A : Form TwoThree)
    (u : Pair TwoThree) :
    hessian (loopFreeFamily (twoModel hε)) π A u = extendedHessian (twoModel hε) A u := by
  have h : (loopFreeFamily (twoModel hε)).gradientDeriv π A u.2 = 0 := by
    funext a x
    simp [PerturbationFamily.gradientDeriv, PerturbationFamily.gradient, loopFreeFamily,
      PerturbationFamily.ofConstant]
  rw [hessian, h, Prod.mk_zero_zero, add_zero]

end GaugeAnalysis.SphereGrade
