/-
The gravitational Chern-Simons integral of a framing exists and is unique.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.FrameSign
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Lemmas.Riemannian.OrthonormalLocalFrame
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Orthonormal framings and the gravitational Chern–Simons integral

A smooth framing of a three-manifold has for every metric exactly one Gram–Schmidt frame, which
is smooth, and therefore exactly one gravitational Chern–Simons integral.  On each component a
framing is positive or negative; a locally constant sign changes neither the integral nor the
connection of the Gram–Schmidt frame, and the Gram–Schmidt frame of a positive framing is a positive
orthonormal framing.

## Main results

* `Gauge.AxelrodSinger.exists_isGramSchmidtFrame`, `isGramSchmidtFrame_eq`.
* `Gauge.AxelrodSinger.existsUnique_isGravitationalChernSimons`.
* `Gauge.AxelrodSinger.exists_positive_framing`: the sign can be chosen.
* `Gauge.AxelrodSinger.exists_isOrthonormalFraming`: the framing that computes the integral.
* `Gauge.AxelrodSinger.repr_pos_of_isGramSchmidtFrame`: the frame is triangular in the framing
  with positive diagonal.
-/

open Set Module InnerProductSpace
open scoped Manifold ContDiff Bundle

noncomputable section

namespace Gauge.AxelrodSinger

open Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The fields of a framing at a point, as a basis. -/
def framingBasis (f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x) (x : M) :
    Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (f x)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The vectors of the basis of a framing are its fields. -/
theorem framingBasis_apply (f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    (x : M) (i : Fin 3) : framingBasis f x i = f x (EuclideanSpace.single i 1) := by
  simp [framingBasis]

/-- The Gram–Schmidt frame of a framing is unique. -/
theorem isGramSchmidtFrame_eq (h : IsGramSchmidtFrame g f e) (h' : IsGramSchmidtFrame g f e') :
    e' = e := by
  funext i x
  exact congrFun (eq_of_orthonormal_of_mem_span
    (LinearMap.mk₂ ℝ (fun v w => g.inner x v w) (by simp) (by simp) (by simp) (by simp))
    (f := fun j => f x (EuclideanSpace.single j 1)) (e := fun j => e j x) (e' := fun j => e' j x)
    (fun i j => (h x i).1 j) (fun i j => (h' x i).1 j) (fun i => (h x i).2.1)
    (fun i => (h' x i).2.1) (fun i => (h x i).2.2) (fun i => (h' x i).2.2)) i

/-- A smooth framing has a smooth Gram–Schmidt frame, in which each field of the framing is a
combination of the fields of the frame of at most the same index. -/
theorem exists_isGramSchmidtFrame
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => f x (EuclideanSpace.single i 1)) univ)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) :
    ∃ e, IsGramSchmidtFrame g f e ∧
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ ∧
      ∀ x, ∀ i j : Fin 3, j < i → g.inner x (e i x) (f x (EuclideanSpace.single j 1)) = 0 := by
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  obtain ⟨h1, h2⟩ := hf.gramSchmidtNormed
  refine ⟨_, fun x i => ?_, h1, fun x i j hji => ?_⟩
  · have hli : LinearIndependent ℝ fun k => f x (EuclideanSpace.single k 1) :=
      hf.linearIndependent (mem_univ x)
    refine ⟨fun j => (orthonormal_iff_ite.1 (h2 x (mem_univ x))) i j, ?_, ?_⟩
    · rw [← span_gramSchmidt_Iic ℝ (fun k => f x (EuclideanSpace.single k 1)) i,
        ← span_gramSchmidtNormed]
      exact Submodule.subset_span ⟨i, mem_Iic.2 le_rfl, rfl⟩
    · show 0 < inner ℝ (gramSchmidtNormed ℝ (fun k => f x (EuclideanSpace.single k 1)) i)
        (f x (EuclideanSpace.single i 1))
      have key : inner ℝ (gramSchmidt ℝ (fun k => f x (EuclideanSpace.single k 1)) i)
          (f x (EuclideanSpace.single i 1)) =
          inner ℝ (gramSchmidt ℝ (fun k => f x (EuclideanSpace.single k 1)) i)
            (gramSchmidt ℝ (fun k => f x (EuclideanSpace.single k 1)) i) := by
        conv_lhs =>
          rw [gramSchmidt_def'' ℝ (fun k => f x (EuclideanSpace.single k 1)) i]
        rw [inner_add_right, inner_sum, Finset.sum_eq_zero fun k hk => ?_, add_zero]
        rw [inner_smul_right, gramSchmidt_orthogonal ℝ _ (Finset.mem_Iio.1 hk).ne', mul_zero]
      rw [gramSchmidtNormed, inner_smul_left]
      refine mul_pos ?_ ?_
      · simp only [RCLike.ofReal_real_eq_id, id_eq, conj_trivial]
        exact inv_pos.2 (norm_pos_iff.2 (gramSchmidt_ne_zero i hli))
      · rw [key]
        exact real_inner_self_pos.2 (gramSchmidt_ne_zero i hli)
  · show inner ℝ (gramSchmidtNormed ℝ (fun k => f x (EuclideanSpace.single k 1)) i)
      (f x (EuclideanSpace.single j 1)) = 0
    rw [gramSchmidtNormed, inner_smul_left]
    exact mul_eq_zero_of_right _ (gramSchmidt_inv_triangular ℝ _ hji)

/-- The Gram–Schmidt frame is triangular in the framing, with positive diagonal. -/
theorem repr_pos_of_isGramSchmidtFrame
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => f x (EuclideanSpace.single i 1)) univ)
    (h : IsGramSchmidtFrame g f e) (x : M) (i : Fin 3) :
    0 < (framingBasis f x).repr (e i x) i ∧
      ∀ j, i < j → (framingBasis f x).repr (e i x) j = 0 := by
  obtain ⟨e₁, h₁, -, hzero⟩ := exists_isGramSchmidtFrame hf g
  obtain rfl : e = e₁ := isGramSchmidtFrame_eq h₁ h
  have hup : ∀ j, i < j → (framingBasis f x).repr (e i x) j = 0 := fun j hj => by
    have hsub : e i x ∈ Submodule.span ℝ ((framingBasis f x) '' Iic i) := by
      rw [show ((framingBasis f x) : Fin 3 → TangentSpace (𝓡 3) x) =
        fun j => f x (EuclideanSpace.single j 1) from funext (framingBasis_apply f x)]
      exact (h x i).2.1
    by_contra hne
    exact absurd ((Basis.mem_span_image _).1 hsub (Finsupp.mem_support_iff.2 hne))
      (fun hh => not_le.2 hj (mem_Iic.1 hh))
  refine ⟨?_, hup⟩
  have h1 : (1 : ℝ) = (framingBasis f x).repr (e i x) i *
      g.inner x (e i x) (f x (EuclideanSpace.single i 1)) := by
    have h2 : g.inner x (e i x) (∑ j, (framingBasis f x).repr (e i x) j • framingBasis f x j) =
        1 := by
      rw [(framingBasis f x).sum_repr, (h x i).1 i, if_pos rfl]
    rw [map_sum, Finset.sum_eq_single i (fun j _ hji => ?_)
      (fun hh => absurd (Finset.mem_univ i) hh)] at h2
    · rw [map_smul, framingBasis_apply, smul_eq_mul] at h2
      exact h2.symm
    · rw [map_smul, framingBasis_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [hzero x i j hlt, mul_zero]
      · rw [hup j hgt, zero_mul]
  exact pos_of_mul_pos_left (by rw [← h1]; exact one_pos) (h x i).2.2.le

/-- Three vectors triangular in a basis with positive diagonal have positive determinant. -/
theorem det_pos_of_triangular {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Basis (Fin 3) ℝ W) {v : Fin 3 → W} (hpos : ∀ i, 0 < b.repr (v i) i)
    (hzero : ∀ i j, i < j → b.repr (v i) j = 0) : 0 < b.det v := by
  rw [Basis.det_apply, Matrix.det_of_isUpperTriangular (fun i j hji => ?_)]
  · exact Finset.prod_pos fun i _ => hpos i
  · exact hzero j i hji

/-- **Existence and uniqueness of the gravitational Chern–Simons integral.** -/
theorem existsUnique_isGravitationalChernSimons [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => f x (EuclideanSpace.single i 1)) univ)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) :
    ∃! s, IsGravitationalChernSimons o g f s := by
  obtain ⟨e, he, hs, -⟩ := exists_isGramSchmidtFrame hf g
  refine ⟨_, ⟨e, he, hs, rfl⟩, ?_⟩
  rintro r ⟨e', he', hs', rfl⟩
  obtain rfl := isGramSchmidtFrame_eq he he'
  rfl

/-- The negation of a frame is a frame. -/
theorem isLocalFrameOn_neg (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i x => -e i x) univ :=
  AdditionalLemmas.isLocalFrameOn_of_sign (σ := fun _ => -1) (by simp) (by simp) he (.const _)

/-- The coframe of the negated frame is the negated coframe. -/
theorem coeff_neg_frame (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i x => -e i x) univ) (l : Fin 3)
    (x : M) (v : TangentSpace (𝓡 3) x) : he'.coeff l x v = -he.coeff l x v :=
  (AdditionalLemmas.coeff_eq_sign_mul (σ := fun _ => -1) (by simp) (by simp) he he' l x v).trans
    (neg_one_mul _)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value of a framing on the standard orientation is the orientation of its basis. -/
theorem map_euclidean_eq (f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    (x : M) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (f x)
        ((Manifold.Orientation.euclidean 3).toFun 0) =
      ((framingBasis f x).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation := by
  show _root_.Orientation.map _ (f x) (_root_.Orientation.reindex ℝ _ _ _) = _
  rw [← Basis.orientation_reindex, ← Basis.orientation_map]
  congr 1

/-- A framing times a locally constant sign is positive. -/
theorem exists_positive_framing [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => f x (EuclideanSpace.single i 1)) univ) :
    ∃ f' : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i x => f' x (EuclideanSpace.single i 1)) univ ∧
      (∀ p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (f' p)
        ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun p) ∧
      ∀ g r, IsGravitationalChernSimons o g f r ↔ IsGravitationalChernSimons o g f' r := by
  classical
  let o' : Manifold.Orientation (𝓡 3) M :=
    { toFun := fun x =>
        ((framingBasis f x).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation
      locally_const := Manifold.Orientation.eventually_map_frame_orientation
        finrank_euclideanSpace_fin (framingBasis f) fun i =>
          (contMDiffOn_univ.1 (hf.contMDiffOn i)).continuous.congr fun x => by
            rw [framingBasis_apply] }
  let σ : M → ℝ := fun x => if o.toFun x = o'.toFun x then 1 else -1
  have hσ : ∀ x, σ x * σ x = 1 := fun x => by simp only [σ]; split_ifs <;> norm_num
  have h0 : ∀ x, σ x ≠ 0 := fun x h0 => by simpa [h0] using hσ x
  have hloc : IsLocallyConstant σ := (IsLocallyConstant.iff_eventually_eq σ).2 fun x => by
    by_cases hx : o.toFun x = o'.toFun x
    · exact ((Manifold.Orientation.isOpen_setOf_eq o o').eventually_mem hx).mono fun y hy => by
        simp only [σ, if_pos hx, if_pos (show o.toFun y = o'.toFun y from hy)]
    · have hx' := (Manifold.Orientation.toFun_eq_or_eq_neg o o' x).resolve_left hx
      exact ((Manifold.Orientation.isOpen_setOf_eq_neg o o').eventually_mem hx').mono
        fun y (hy : o.toFun y = -o'.toFun y) => by
          have hy' : o.toFun y ≠ o'.toFun y := fun h => Module.Ray.ne_neg_self _ (h.symm.trans hy)
          simp only [σ, if_neg hx, if_neg hy']
  let f' : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x := fun x =>
    (f x).trans (LinearEquiv.smulOfNeZero ℝ _ (σ x) (h0 x))
  refine ⟨f', AdditionalLemmas.isLocalFrameOn_of_sign hσ (fun _ _ => rfl) hf hloc, fun p => ?_,
    fun g r => ⟨AdditionalLemmas.isGravitationalChernSimons_of_sign hσ hloc fun _ _ => rfl,
      AdditionalLemmas.isGravitationalChernSimons_of_sign hσ hloc fun x v => ?_⟩⟩
  · have hcomp : ∀ ρ, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))
        (f' p) ρ = _root_.Orientation.map _ (LinearEquiv.smulOfNeZero ℝ _ (σ p) (h0 p))
          (_root_.Orientation.map _ (f p) ρ) := fun ρ => by
      induction ρ using Module.Ray.ind with
      | h v hv => rfl
    have hdet : LinearMap.det (LinearEquiv.smulOfNeZero ℝ (TangentSpace (𝓡 3) p) (σ p)
        (h0 p)).toLinearMap = σ p ^ 3 := by
      rw [show (LinearEquiv.smulOfNeZero ℝ (TangentSpace (𝓡 3) p) (σ p) (h0 p)).toLinearMap =
        σ p • LinearMap.id from LinearMap.ext fun v => rfl, LinearMap.det_smul, LinearMap.det_id,
        mul_one, show finrank ℝ (TangentSpace (𝓡 3) p) = 3 from finrank_euclideanSpace_fin]
    have : FiniteDimensional ℝ (TangentSpace (𝓡 3) p) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    refine (hcomp _).trans ((congrArg _ (map_euclidean_eq f p)).trans ?_)
    by_cases hx : o.toFun p = o'.toFun p
    · refine ((_root_.Orientation.map_eq_iff_det_pos _ _ ((Fintype.card_fin _).trans rfl)).2
        ?_).trans hx.symm
      rw [hdet]
      norm_num [σ, hx]
    · refine ((_root_.Orientation.map_eq_neg_iff_det_neg _ _ ((Fintype.card_fin _).trans rfl)).2
        ?_).trans ((Manifold.Orientation.toFun_eq_or_eq_neg o o' p).resolve_left hx).symm
      rw [hdet]
      norm_num [σ, hx]
  · show f x v = σ x • σ x • f x v
    rw [smul_smul, hσ, one_smul]

/-- The Gram–Schmidt frame of a positive framing is a positive orthonormal framing, and its
connection computes the integral. -/
theorem exists_isOrthonormalFraming [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => f x (EuclideanSpace.single i 1)) univ)
    (hpos : ∀ p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (f p)
      ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun p)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) :
    ∃ (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (hτ : IsOrthonormalFraming g o τ),
      IsGramSchmidtFrame g f (fun i p => τ p (EuclideanSpace.single i 1)) ∧
      ∀ s, IsGravitationalChernSimons o g f s ↔
        s = 1 / (8 * Real.pi ^ 2) *
          integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry hτ.smooth)) := by
  obtain ⟨e, hge, he, -⟩ := exists_isGramSchmidtFrame hf g
  let τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun p =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv (he.toBasisAt (mem_univ p)) (Equiv.refl _)
  have hτe : (fun i p => τ p (EuclideanSpace.single i 1)) = e := by
    funext i p
    show ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv _ _) _ = _
    rw [← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis, Basis.equiv_apply,
      Equiv.refl_apply, he.toBasisAt_coe]
  have hsm : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ p (EuclideanSpace.single i 1)) univ := hτe ▸ he
  have hinner : ∀ p v w, g.inner p (τ p v) (τ p w) = inner ℝ v w := fun p v w => by
    have hexp : ∀ u : EuclideanSpace ℝ (Fin 3), τ p u = ∑ i, u i • e i p := fun u => by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u]
      simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [← hτe]
    rw [hexp, hexp]
    simp only [map_sum, map_smul, _root_.sum_apply,
      smul_apply, smul_eq_mul, fun i j => (hge p i).1 j,
      mul_ite, mul_one, mul_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp [mul_comm]
  have hposτ : ∀ p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (τ p)
      ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun p := fun p => by
    rw [← hpos p, map_euclidean_eq τ p, map_euclidean_eq f p, eq_comm,
      Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
    have hv : ((framingBasis τ p).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)) ∘
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) = fun i => e i p := funext fun i => by
      simp only [Function.comp_apply, Basis.reindex_apply, Equiv.symm_apply_apply]
      rw [framingBasis_apply]
      exact congrFun (congrFun hτe i) p
    rw [hv]
    exact det_pos_of_triangular _ (fun i => (repr_pos_of_isGramSchmidtFrame hf hge p i).1)
      fun i j hij => (repr_pos_of_isGramSchmidtFrame hf hge p i).2 j hij
  refine ⟨τ, ⟨hsm, hinner, hposτ⟩, hτe.symm ▸ hge, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨e', he', hs', rfl⟩
    obtain rfl := isGramSchmidtFrame_eq (hτe.symm ▸ hge) he'
    rfl
  · rintro rfl
    exact ⟨_, hτe.symm ▸ hge, hsm, rfl⟩

end Gauge.AxelrodSinger

end
