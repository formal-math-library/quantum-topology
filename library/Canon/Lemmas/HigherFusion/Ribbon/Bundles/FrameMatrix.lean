import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentFrames
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Matrices of linear maps of tangent spaces

In terms of the solid framings an injective linear map of tangent spaces is a matrix: on a plane the
matrix takes cross products to cross products.  It depends continuously on the map.

## Main definitions

* `HigherFusion.FramedFamily.IsFrameMatrix W w ν M`

## Main results

* `HigherFusion.FramedFamily.IsManifold.exists_frameMatrix`
* `HigherFusion.FramedFamily.IsManifold.exists_pathMatrix`: the matrices of maps along paths.
-/

open Set Filter Topology
open scoped ContDiff Matrix unitInterval

noncomputable section

namespace HigherFusion

/-- The columns of a linear map of `ℝ³`; for a map of a plane the third one is the cross product of
the others. -/
def frameColumns (p : Prop) (a : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  open scoped Classical in (Matrix.of ![a (Pi.single 0 1), a (Pi.single 1 1),
    if p then a (Pi.single 0 1) ⨯₃ a (Pi.single 1 1) else a (Pi.single 2 1)])ᵀ

variable {p : Prop} {a b : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}

/-- The columns depend continuously on the map of the plane or of the space. -/
theorem continuousWithinAt_frameColumns {X : Type*} [TopologicalSpace X] {S : Set X} {x : X}
    {a : X → (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (h : ∀ v : Fin 3 → ℝ, (p → v 2 = 0) → ContinuousWithinAt (fun x => a x v) S x) :
    ContinuousWithinAt (fun x => frameColumns p (a x)) S x := by
  have h0 := h (Pi.single 0 1) fun _ => rfl
  have h1 := h (Pi.single 1 1) fun _ => rfl
  refine continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => ?_
  fin_cases j
  · exact continuousWithinAt_pi.1 h0 i
  · exact continuousWithinAt_pi.1 h1 i
  · by_cases hp : p
    · have hc : Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (z.1 ⨯₃ z.2) i := by
        fin_cases i <;> simp [cross_apply] <;> fun_prop
      simpa [frameColumns, hp, Function.comp_def] using
        hc.continuousAt.comp_continuousWithinAt (h0.prodMk h1)
    · simpa [frameColumns, hp] using continuousWithinAt_pi.1 (h (Pi.single 2 1) (absurd · hp)) i

/-- The columns of a map of the space are its matrix. -/
theorem frameColumns_of_not (hp : ¬p) : frameColumns p a = LinearMap.toMatrix' a := by
  ext i j
  fin_cases j <;> simp [frameColumns, hp, LinearMap.toMatrix'_apply]

/-- The columns of an injective map are independent. -/
theorem det_frameColumns_ne_zero (ha : InjOn a {v | p → v 2 = 0}) :
    (frameColumns p a).det ≠ 0 := by
  by_cases hp : p
  · have hl : LinearIndependent ℝ ![a (Pi.single 0 1), a (Pi.single 1 1)] := by
      refine LinearIndependent.pair_iff.2 fun s t h => ?_
      have h' := ha (x₁ := s • Pi.single 0 1 + t • Pi.single 1 1) (x₂ := 0) (fun _ => by simp)
        (fun _ => rfl) (by simpa using h)
      exact ⟨by simpa using congrFun h' 0, by simpa using congrFun h' 1⟩
    rw [frameColumns, Matrix.det_transpose]
    change Matrix.det ![_, _, _] ≠ 0
    rw [if_pos hp, ← triple_product_eq_det, triple_product_permutation, triple_product_permutation]
    exact fun h => crossProduct_ne_zero_iff_linearIndependent.2 hl (dotProduct_self_eq_zero.1 h)
  · rw [frameColumns_of_not hp]
    intro h
    obtain ⟨v, hv, h'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [LinearMap.toMatrix'_mulVec] at h'
    exact hv (ha (absurd · hp) (absurd · hp) (h'.trans (map_zero a).symm))

/-- A matrix takes the columns of one map to those of another if and only if it takes the former map
to the latter and, for maps of planes, cross products to cross products. -/
theorem mul_frameColumns_iff (ha : InjOn a {v | p → v 2 = 0}) {M : Matrix (Fin 3) (Fin 3) ℝ} :
    M * frameColumns p a = frameColumns p b ↔ ∀ v : Fin 3 → ℝ, (p → v 2 = 0) → M *ᵥ a v = b v ∧
      (a '' {v | p → v 2 = 0} ≠ univ → ∀ v' : Fin 3 → ℝ, (p → v' 2 = 0) →
        M *ᵥ (a v ⨯₃ a v') = b v ⨯₃ b v') := by
  have hdet := det_frameColumns_ne_zero ha
  by_cases hp : p
  · have hcol (a : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) {v : Fin 3 → ℝ} (hv : p → v 2 = 0) :
        a v = v 0 • a (Pi.single 0 1) + v 1 • a (Pi.single 1 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext i
      fin_cases i <;> simp [hv hp]
    have hcross (a : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) {v v' : Fin 3 → ℝ} (hv : p → v 2 = 0)
        (hv' : p → v' 2 = 0) : a v ⨯₃ a v' =
          (v 0 * v' 1 - v 1 * v' 0) • (a (Pi.single 0 1) ⨯₃ a (Pi.single 1 1)) := by
      rw [hcol a hv, hcol a hv']
      ext i
      fin_cases i <;> simp [cross_apply] <;> ring
    have hM : M * frameColumns p a = frameColumns p b ↔ M *ᵥ a (Pi.single 0 1) = b (Pi.single 0 1) ∧
        M *ᵥ a (Pi.single 1 1) = b (Pi.single 1 1) ∧
          M *ᵥ (a (Pi.single 0 1) ⨯₃ a (Pi.single 1 1)) =
            b (Pi.single 0 1) ⨯₃ b (Pi.single 1 1) := by
      rw [frameColumns, if_pos hp, frameColumns, if_pos hp]
      refine ⟨fun h => ⟨funext fun i => congrFun (congrFun h i) 0, funext fun i =>
        congrFun (congrFun h i) 1, funext fun i => congrFun (congrFun h i) 2⟩, fun h => ?_⟩
      ext i j
      fin_cases j
      exacts [congrFun h.1 i, congrFun h.2.1 i, congrFun h.2.2 i]
    rw [hM]
    refine ⟨fun ⟨h0, h1, h2⟩ v hv => ⟨?_, fun _ v' hv' => ?_⟩, fun h => ?_⟩
    · rw [hcol a hv, hcol b hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, h1]
    · rw [hcross a hv hv', hcross b hv hv', Matrix.mulVec_smul, h2]
    · have h0 := h (Pi.single 0 1) fun _ => rfl
      have h1 := h (Pi.single 1 1) fun _ => rfl
      refine ⟨h0.1, h1.1, h0.2 (fun hu => ?_) _ fun _ => rfl⟩
      obtain ⟨v, hv, hv'⟩ := hu.ge (mem_univ (a (Pi.single 0 1) ⨯₃ a (Pi.single 1 1)))
      have hz : a (Pi.single 0 1) ⨯₃ a (Pi.single 1 1) = 0 := dotProduct_self_eq_zero.1 (by
        nth_rw 1 [← hv']
        simp [hcol a hv, dot_self_cross, dot_cross_self])
      refine hdet (Matrix.det_eq_zero_of_column_eq_zero 2 fun i => ?_)
      simpa [frameColumns, hp] using congrFun hz i
  · rw [frameColumns_of_not hp] at hdet ⊢
    rw [frameColumns_of_not hp]
    refine ⟨fun h v _ => ⟨?_, fun hne => absurd ?_ hne⟩, fun h =>
      Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
    · rw [← LinearMap.toMatrix'_mulVec a, Matrix.mulVec_mulVec, h, LinearMap.toMatrix'_mulVec]
    · refine eq_univ_of_forall fun u => ?_
      obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit) u
      exact ⟨v, (absurd · hp), (LinearMap.toMatrix'_mulVec a v).symm.trans hv⟩
    · simpa using (h v (absurd · hp)).1

namespace FramedFamily

variable {Q Q' : ParameterSpace} {W : FramedFamily Q} {W' : FramedFamily Q'} {B : Set Q.Point}
  {B' : Set Q'.Point} {w : Q.Points W.dim}

/-- The matrix `M` takes the images under the solid framing of the vectors tangent at `w` to their
images under `ν` and, if the former lie in a plane, cross products to cross products. -/
def IsFrameMatrix (W : FramedFamily Q) (w : Q.Points W.dim) (ν : (Fin W.dim → ℝ) → Fin 3 → ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ v ∈ W.tangent w, M *ᵥ (W.frame w *ᵥ v) = ν v ∧ ((W.frame w *ᵥ ·) '' W.tangent w ≠ univ →
    ∀ v' ∈ W.tangent w, M *ᵥ ((W.frame w *ᵥ v) ⨯₃ (W.frame w *ᵥ v')) = ν v ⨯₃ ν v')

/-- Near every point these matrices are given by continuous columns. -/
theorem IsManifold.exists_columns (hW : W.IsManifold B) (hw : w ∈ W.space) :
    ∃ (p : Prop) (K : Q.Points W.dim → (Fin 3 → ℝ) →L[ℝ] (Fin W.dim → ℝ)), ContinuousAt K w ∧
      ∀ᶠ w in 𝓝[W.space] w, (∀ v, (p → v 2 = 0) → K w v ∈ W.tangent w) ∧
        (frameColumns p ((W.frame w).mulVecLin ∘ₗ (K w).toLinearMap)).det ≠ 0 ∧
          ∀ ν : (Fin W.dim → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), InjOn ν (W.tangent w) →
            (frameColumns p (ν ∘ₗ (K w).toLinearMap)).det ≠ 0 ∧ ∀ M, W.IsFrameMatrix w ν M ↔
              M * frameColumns p ((W.frame w).mulVecLin ∘ₗ (K w).toLinearMap) =
                frameColumns p (ν ∘ₗ (K w).toLinearMap) := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  let K : Q.Points W.dim → (Fin 3 → ℝ) →L[ℝ] (Fin W.dim → ℝ) := fun w =>
    (fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2)).comp (.inl ℝ _ _)
  refine ⟨m.1 = {0}, K, ?_, ?_⟩
  · exact (ContinuousAt.comp (f := fun w : Q.Points W.dim => (φ (Q.toVec w), Q.vec w.2))
      (h.contDiffAt_symm.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
        h.continuousAt).clm_comp continuousAt_const
  · filter_upwards [h.tangent_eq, eventually_mem_nhdsWithin] with w ⟨hK, ht⟩ hw
    have hKt : ∀ v : Fin 3 → ℝ, (m.1 = {0} → v 2 = 0) → K w v ∈ W.tangent w := fun v hv =>
      ht.ge ⟨v, hv, rfl⟩
    have hinj : ∀ ν : (Fin W.dim → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), InjOn ν (W.tangent w) →
        InjOn (ν ∘ₗ (K w).toLinearMap) {v | m.1 = {0} → v 2 = 0} := fun ν hν v hv v' hv' h =>
      hK (hν (hKt v hv) (hKt v' hv') h)
    have hA := hinj (W.frame w).mulVecLin (hW.injOn w hw)
    refine ⟨hKt, det_frameColumns_ne_zero hA, fun ν hν => ⟨det_frameColumns_ne_zero (hinj ν hν),
      fun M => ?_⟩⟩
    have himage : ((W.frame w).mulVecLin ∘ₗ (K w).toLinearMap) '' {v | m.1 = {0} → v 2 = 0} =
        (W.frame w *ᵥ ·) '' W.tangent w := by
      rw [ht, image_image]
      rfl
    rw [mul_frameColumns_iff hA, himage]
    refine ⟨fun h v hv => ⟨(h _ (hKt v hv)).1, fun hne v' hv' =>
      (h _ (hKt v hv)).2 hne _ (hKt v' hv')⟩, fun h u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := ht.le hu
    refine ⟨(h v hv).1, fun hne u' hu' => ?_⟩
    obtain ⟨v', hv', rfl⟩ := ht.le hu'
    exact (h v hv).2 hne v' hv'

/-- There is at most one such matrix. -/
theorem IsManifold.isFrameMatrix_unique (hW : W.IsManifold B) (hw : w ∈ W.space)
    {ν : (Fin W.dim → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} (hν : InjOn ν (W.tangent w))
    {M M' : Matrix (Fin 3) (Fin 3) ℝ} (hM : W.IsFrameMatrix w ν M) (hM' : W.IsFrameMatrix w ν M') :
    M = M' := by
  obtain ⟨p, K, -, h⟩ := hW.exists_columns hw
  obtain ⟨-, ha, h⟩ := h.self_of_nhdsWithin hw
  rw [← Matrix.mul_nonsing_inv_cancel_right _ M ha.isUnit, ((h ν hν).2 M).1 hM,
    ← ((h ν hν).2 M').1 hM', Matrix.mul_nonsing_inv_cancel_right _ _ ha.isUnit]

/-- **Injective linear maps of tangent spaces are continuous families of matrices** in terms of the
solid framings. -/
theorem IsManifold.exists_frameMatrix (hW : W.IsManifold B) (hW' : W'.IsManifold B') {X : Type*}
    [TopologicalSpace X] {S : Set X} {e : X → Q.Points W.dim} {f : X → Q'.Points W'.dim}
    (he : ContinuousOn e S) (hf : ContinuousOn f S) (heS : MapsTo e S W.space)
    (hfS : MapsTo f S W'.space) {L : X → (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ)}
    (hL : ContinuousOn (fun z : X × (Fin W.dim → ℝ) => L z.1 z.2)
      {z | z.1 ∈ S ∧ z.2 ∈ W.tangent (e z.1)})
    (hLt : ∀ x ∈ S, MapsTo (L x) (W.tangent (e x)) (W'.tangent (f x)))
    (hLi : ∀ x ∈ S, InjOn (L x) (W.tangent (e x))) :
    ∃ M : X → Matrix (Fin 3) (Fin 3) ℝ, ContinuousOn M S ∧ (∀ x ∉ S, M x = 0) ∧ ∀ x ∈ S,
      (M x).det ≠ 0 ∧ W.IsFrameMatrix (e x) (fun v => W'.frame (f x) *ᵥ L x v) (M x) := by
  let ν : X → (Fin W.dim → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := fun x =>
    (W'.frame (f x)).mulVecLin ∘ₗ (L x).toLinearMap
  have hν : ∀ x ∈ S, InjOn (ν x) (W.tangent (e x)) := fun x hx =>
    (hW'.injOn _ (hfS hx)).comp (hLi x hx) (hLt x hx)
  have hex : ∀ x, ∃ M : Matrix (Fin 3) (Fin 3) ℝ, (x ∉ S → M = 0) ∧
      (x ∈ S → M.det ≠ 0 ∧ W.IsFrameMatrix (e x) (ν x) M) := fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨p, K, -, h⟩ := hW.exists_columns (heS hx)
      obtain ⟨-, ha, h⟩ := h.self_of_nhdsWithin (heS hx)
      obtain ⟨hb, h⟩ := h (ν x) (hν x hx)
      have hC := Matrix.nonsing_inv_mul_cancel_right _
        (frameColumns p (ν x ∘ₗ (K (e x)).toLinearMap)) ha.isUnit
      exact ⟨_, absurd hx, fun _ => ⟨fun h0 => hb (by rw [← hC, Matrix.det_mul, h0, zero_mul]),
        (h _).2 hC⟩⟩
    · exact ⟨0, fun _ => rfl, (absurd · hx)⟩
  choose M hM0 hM using hex
  refine ⟨M, fun x₀ hx₀ => ?_, hM0, hM⟩
  obtain ⟨p, K, hK, h⟩ := hW.exists_columns (heS hx₀)
  have he' : Tendsto e (𝓝[S] x₀) (𝓝[W.space] (e x₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨he x₀ hx₀, eventually_mem_nhdsWithin.mono heS⟩
  have hmul (n : ℕ) : Continuous fun z : Matrix (Fin 3) (Fin n) ℝ × (Fin n → ℝ) => z.1 *ᵥ z.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  have hKv (v : Fin 3 → ℝ) : ContinuousWithinAt (fun x => K (e x) v) S x₀ :=
    (hK.comp_continuousWithinAt (he x₀ hx₀)).clm_apply continuousWithinAt_const
  have hA : ContinuousWithinAt (fun x => frameColumns p
      ((W.frame (e x)).mulVecLin ∘ₗ (K (e x)).toLinearMap)) S x₀ :=
    continuousWithinAt_frameColumns fun v _ => (hmul _).continuousAt.comp_continuousWithinAt
      (f := fun x => (W.frame (e x), K (e x) v))
        ((hW.continuousOn.comp he heS x₀ hx₀).prodMk (hKv v))
  have hB : ContinuousWithinAt (fun x => frameColumns p (ν x ∘ₗ (K (e x)).toLinearMap)) S x₀ := by
    refine continuousWithinAt_frameColumns fun v hv => (hmul _).continuousAt.comp_continuousWithinAt
      (f := fun x => (W'.frame (f x), L x (K (e x) v)))
        ((hW'.continuousOn.comp hf hfS x₀ hx₀).prodMk ?_)
    have hT : Tendsto (fun x => (x, K (e x) v)) (𝓝[S] x₀)
        (𝓝[{z | z.1 ∈ S ∧ z.2 ∈ W.tangent (e z.1)}] (x₀, K (e x₀) v)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨continuousWithinAt_id.prodMk (hKv v), ?_⟩
      filter_upwards [he'.eventually h, eventually_mem_nhdsWithin] with x hx hxS
      exact ⟨hxS, hx.1 v hv⟩
    exact (hL (x₀, K (e x₀) v) ⟨hx₀, (h.self_of_nhdsWithin (heS hx₀)).1 v hv⟩).tendsto.comp hT
  have h₀ := h.self_of_nhdsWithin (heS hx₀)
  have hinv : ContinuousAt (Inv.inv : Matrix (Fin 3) (Fin 3) ℝ → _) (frameColumns p
      ((W.frame (e x₀)).mulVecLin ∘ₗ (K (e x₀)).toLinearMap)) := continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h₀.2.1)
  have hBA := (continuous_fst.matrix_mul continuous_snd).continuousAt.comp_continuousWithinAt
    (hB.prodMk (ContinuousAt.comp_continuousWithinAt (f := fun x => frameColumns p
      ((W.frame (e x)).mulVecLin ∘ₗ (K (e x)).toLinearMap)) hinv hA))
  refine hBA.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [he'.eventually h, eventually_mem_nhdsWithin] with x hx hxS
    exact (Matrix.mul_nonsing_inv_cancel_right _ (M x) hx.2.1.isUnit).symm.trans
      (congrArg (· * _) (((hx.2.2 (ν x) (hν x hxS)).2 (M x)).1 (hM x hxS).2))
  · exact (Matrix.mul_nonsing_inv_cancel_right _ (M x₀) h₀.2.1.isUnit).symm.trans
      (congrArg (· * _) (((h₀.2.2 (ν x₀) (hν x₀ hx₀)).2 (M x₀)).1 (hM x₀ hx₀).2))

/-- **Matrices along paths.**  If the paths `y` begin with the points of `S` and the linear maps `L`
of the tangent spaces along them with the identity, the matrices have positive determinants and
begin with `1`. -/
theorem IsManifold.exists_pathMatrix (hW : W.IsManifold B) {S : Set (Q.Points W.dim)}
    (hS : S ⊆ W.space) {y : Q.Points W.dim × I → Q.Points W.dim}
    {L : Q.Points W.dim × I → (Fin W.dim → ℝ) →L[ℝ] (Fin W.dim → ℝ)}
    (hy : ContinuousOn y (S ×ˢ univ)) (hyS : MapsTo y (S ×ˢ univ) W.space)
    (hL : ContinuousOn (fun z : (Q.Points W.dim × I) × (Fin W.dim → ℝ) => L z.1 z.2)
      {z | z.1 ∈ S ×ˢ univ ∧ z.2 ∈ W.tangent z.1.1})
    (hLt : ∀ w ∈ S, ∀ t, MapsTo (L (w, t)) (W.tangent w) (W.tangent (y (w, t))))
    (hLi : ∀ w ∈ S, ∀ t, InjOn (L (w, t)) (W.tangent w))
    (h0 : ∀ w ∈ S, y (w, 0) = w ∧ ∀ v ∈ W.tangent w, L (w, 0) v = v) :
    ∃ M : Q.Points W.dim → I → Matrix (Fin 3) (Fin 3) ℝ,
      ContinuousOn (fun z : Q.Points W.dim × I => M z.1 z.2) (S ×ˢ univ) ∧ (∀ w ∉ S, M w = 0) ∧
        ∀ w ∈ S, M w 0 = 1 ∧ ∀ t, 0 < (M w t).det ∧
          W.IsFrameMatrix w (fun v => W.frame (y (w, t)) *ᵥ L (w, t) v) (M w t) := by
  obtain ⟨M, hM, hM0, h⟩ := hW.exists_frameMatrix hW continuous_fst.continuousOn hy
    (fun z hz => hS hz.1) hyS hL (fun z hz => hLt z.1 hz.1 z.2) fun z hz => hLi z.1 hz.1 z.2
  have h1 : ∀ w ∈ S, M (w, 0) = 1 := fun w hw => by
    have hν : ∀ v ∈ W.tangent w, W.frame (y (w, 0)) *ᵥ L (w, 0) v = W.frame w *ᵥ v := fun v hv => by
      rw [(h0 w hw).1, (h0 w hw).2 v hv]
    refine hW.isFrameMatrix_unique (hS hw) (ν := (W.frame w).mulVecLin) (hW.injOn w (hS hw))
      (fun v hv => ?_) fun v _ => ⟨Matrix.one_mulVec _, fun _ v' _ => Matrix.one_mulVec _⟩
    have h2 := (h (w, 0) ⟨hw, mem_univ 0⟩).2 v hv
    exact ⟨h2.1.trans (hν v hv), fun hne v' hv' => (h2.2 hne v' hv').trans
      (congrArg₂ (fun a b => a ⨯₃ b) (hν v hv) (hν v' hv'))⟩
  refine ⟨fun w t => M (w, t), hM, fun w hw => funext fun t => hM0 _ fun h => hw h.1, fun w hw =>
    ⟨h1 w hw, fun t => ⟨not_le.1 fun hneg => ?_, (h (w, t) ⟨hw, mem_univ t⟩).2⟩⟩⟩
  have hd : Continuous fun t => (M (w, t)).det :=
    (hM.comp_continuous (.prodMk_right w) fun t => ⟨hw, mem_univ t⟩).matrix_det
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hd ⟨t, hneg⟩ ⟨0, by simp [h1 w hw]⟩
  exact (h (w, s) ⟨hw, mem_univ s⟩).1 hs

end FramedFamily

end HigherFusion

end
