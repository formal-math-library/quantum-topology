/-
Bordisms with given p₁-structures on their ends.
-/
import Canon.Lemmas.FurtherNotions.P1Number.CollarForms

/-!
# p₁-structures on bordisms with given ends

Every oriented bordism of dimension three carries a p₁-structure with given restrictions to its
ends.

## Main results

* `FurtherNotions.P1.exists_p1Cobordism`: the p₁-structure on a bordism.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Manifold BordismB BordismB.P1Cylinder

noncomputable section

namespace FurtherNotions.P1

theorem mfderiv_val_zero (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) 0 v = (1 : ℝ) * v 0 := by
  rw [(hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 (z := 0) (by simp)).mfderiv, one_mul]
  rfl

theorem mfderiv_val_one (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) 1 v = (-1 : ℝ) * v 0 := by
  rw [(hasMFDerivAt_subtypeVal_Icc_of_le 0 1 (z := 1) (by simp)).mfderiv, neg_one_mul]
  rfl

/-- The form of a collar on the vectors of the end. -/
theorem halfCylinderForm_end {P : ClosedOrientedManifold 2} (α : P1Lift P.orientation 1)
    {s : ℝ} (hs : s * s = 1) (y : P.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    halfCylinderForm α s ⟨(halfLineMk 0, y), (EuclideanSpace.single (0 : Fin 1) (s * u.1 0), u.2)⟩ =
      α.toFun y u := by
  refine congrArg (α.toFun y) (Prod.ext (funext fun i => ?_) rfl)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change s * (EuclideanSpace.single (0 : Fin 1) (s * u.1 0) : EuclideanSpace ℝ (Fin 1)) 0 = u.1 0
  rw [PiLp.single_apply, if_pos rfl, ← mul_assoc, hs, one_mul]

theorem orientation_upBasis_zero (t : EuclideanHalfSpace 1) :
    (upBasis 0).orientation = halfLine.toFun t := by
  rw [upBasis, if_pos (by simp)]
  rfl

theorem orientation_upBasis_one (t : EuclideanHalfSpace 1) :
    (upBasis 1).orientation = -halfLine.toFun t := by
  rw [upBasis, if_neg (by simp), Basis.orientation_map]
  exact Manifold.Orientation.map_neg_line

/-- **A bordism with given p₁-structures on its ends** carries a p₁-structure that restricts to
them. -/
theorem exists_p1Cobordism {M N : P1Surface} (W : BordismB M.manifold N.manifold) :
    ∃ X : P1Cobordism M N, X.bordism = W := by
  classical
  obtain ⟨φ₁, hc₁, hφ₁, hd₁⟩ := exists_collarForms W.orientation W.isLocalDiffeomorph_inCollar
    W.injective_inCollar M.p1Structure mfderiv_val_zero fun p => by
      rw [orientation_upBasis_zero p.1]
      exact W.preserves_inCollar p
  obtain ⟨φ₂, hc₂, hφ₂, hd₂⟩ := exists_collarForms W.orientation W.isLocalDiffeomorph_outCollar
    W.injective_outCollar N.p1Structure mfderiv_val_one fun p => by
      obtain ⟨A, hA, hAo⟩ := W.reverses_outCollar p
      refine ⟨A, hA, ?_⟩
      let oH : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := halfLine.toFun p.1
      let oN : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := N.manifold.orientation.toFun p.2
      have h : _root_.Orientation.prod (upBasis 1).orientation oN =
          -_root_.Orientation.prod oH oN :=
        (congrArg (_root_.Orientation.prod · oN) (orientation_upBasis_one p.1)).trans
          (_root_.Orientation.prod_neg_left oH oN)
      refine (congrArg (fun q => _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 3) (W.outCollar p))
        (finCongr A.finrank_eq) (_root_.Orientation.map _ A q)) h).trans ?_
      refine Eq.trans ?_ ((congrArg Neg.neg hAo).trans
        (neg_neg (W.orientation.toFun (W.outCollar p))))
      exact (congrArg (_root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq))
        (_root_.Orientation.map_neg A _)).trans (_root_.Orientation.reindex_neg _ _)
  have ho₁ := W.isLocalDiffeomorph_inCollar.isOpen_range
  have ho₂ := W.isLocalDiffeomorph_outCollar.isOpen_range
  let φ : ∀ w : W.carrier, TangentSpace (𝓡∂ 3) w →ₗ[ℝ] Fin 3 → ℂ := fun w =>
    if w ∈ range W.inCollar then φ₁ w else φ₂ w
  have e₁ : ∀ w ∈ range W.inCollar, φ w = φ₁ w := fun w hw => if_pos hw
  have e₂ : ∀ w ∈ range W.outCollar, φ w = φ₂ w := fun w hw =>
    if_neg fun h => W.disjoint_range.le_bot ⟨h, hw⟩
  have hπ : Continuous (Bundle.TotalSpace.proj : TangentBundle (𝓡∂ 3) W.carrier → W.carrier) :=
    FiberBundle.continuous_proj _ _
  have hφ : ContinuousOn (fun q : TangentBundle (𝓡∂ 3) W.carrier => φ q.proj q.2)
      (Bundle.TotalSpace.proj ⁻¹' (range W.inCollar ∪ range W.outCollar)) := by
    refine ContinuousOn.union_of_isOpen (hc₁.congr fun q hq => ?_) (hc₂.congr fun q hq => ?_)
      (ho₁.preimage hπ) (ho₂.preimage hπ)
    · exact LinearMap.congr_fun (e₁ _ hq) q.2
    · exact LinearMap.congr_fun (e₂ _ hq) q.2
  let i₁ : M.manifold.carrier → W.carrier := fun y => W.inCollar (halfLineMk 0, y)
  let i₂ : N.manifold.carrier → W.carrier := fun y => W.outCollar (halfLineMk 0, y)
  have hi₁ : Continuous i₁ :=
    W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hi₂ : Continuous i₂ :=
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ψ, hψ⟩ := exists_p1Structure_eq W.orientation (by simp) (ho₁.union ho₂)
    ((isCompact_range hi₁).isClosed.union (isCompact_range hi₂).isClosed)
    (union_subset_union (range_subset_iff.2 fun y => ⟨_, rfl⟩)
      (range_subset_iff.2 fun y => ⟨_, rfl⟩))
    hφ (by
      rintro w (hw | hw) b hb
      · rw [e₁ w hw]
        exact hd₁ w hw b hb
      · rw [e₂ w hw]
        exact hd₂ w hw b hb)
  refine ⟨⟨W, ψ, fun y u => ?_, fun y u => ?_⟩, rfl⟩
  · rw [hψ _ (Or.inl ⟨y, rfl⟩), e₁ _ ⟨_, rfl⟩]
    exact (hφ₁ _ _).trans (halfCylinderForm_end _ (one_mul 1) y u)
  · rw [hψ _ (Or.inr ⟨y, rfl⟩), e₂ _ ⟨_, rfl⟩]
    exact (hφ₂ _ _).trans (halfCylinderForm_end _ (by norm_num) y u)

end FurtherNotions.P1
