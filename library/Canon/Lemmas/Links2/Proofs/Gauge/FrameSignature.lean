/-
The signature operator of a frame is the odd signature operator of the trivial connection.
-/
import Canon.Gauge.OddSignatureOperator
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.SmoothStar
import Canon.Lemmas.Gauge.TorusCohomology
import Canon.Lemmas.Links2.Analysis.ExtDerivVectorFields
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.Lemmas.Manifold.HodgeStarFrame
import Canon.Lemmas.Manifold.HodgeStarInverse

/-!
# The signature operator of a frame

On a closed three-manifold with a frame the proofs write a function `φ` and a one-form `a` as one
quaternion valued function and use the operator `(φ, a) ↦ (d*a, dφ + ⋆da)`.  The official odd
signature operator acts on pairs of a one-form and a three-form.  For the metric and the orientation
in which the frame is orthonormal and positive, and for the trivial connection with real values, the
two operators agree when the function `φ` is written as the three-form `-⋆φ`.

## Main results

* `Published2.Links.Gauge.oddSignatureOperator_oddForms`: the operators agree.
* `Published2.Links.Gauge.oddSignatureOperator_eq_signatureAt`: the same on first-order jets.
-/

open Set Manifold Manifold.FrameHodge Module Quaternion
open _root_.Gauge (Connection hasSmoothStar lieAlgebraForms oddSignatureOperator)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)
  (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
  (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)

/-- The pair of a one-form and a three-form for the quaternion valued function `q`: the one-form has
the imaginary coordinates of `q` as its components in the frame, and the three-form is `-⋆φ` for the
real coordinate `φ` of `q`. -/
def oddForms (q : M → ℍ[ℝ]) :
    ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) ×
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) :=
  (ofFrame he fun i x => imCoord i (q x),
    -Manifold.hodgeStar g o 3 fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) x) (Fin 0) (reCoord (q x)))

omit [T2Space M] [CompactSpace M] in
/-- The forms with values in the Lie algebra of the multiplicative monoid of the real numbers are
the smooth real forms. -/
theorem mem_lieAlgebraForms_top {k : ℕ} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ} :
    η ∈ lieAlgebraForms (𝓡 3) M (⊤ : Submonoid ℝ) k ↔ IsSmoothForm (𝓡 3) η :=
  and_iff_left fun _ _ => Submodule.subset_span fun _ => Submonoid.mem_top _

omit [T2Space M] [CompactSpace M] in
/-- The one-form and the function, as a form, of a smooth quaternion valued function are smooth. -/
theorem isSmoothForm_coord {q : M → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    IsSmoothForm (𝓡 3) (ofFrame he fun i x => imCoord i (q x)) ∧
      IsSmoothForm (𝓡 3) fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) x)
        (Fin 0) (reCoord (q x)) :=
  ⟨isSmoothForm_ofFrame he fun i => (imCoord i).contMDiff.comp hq,
    (isSmoothForm_constOfIsEmpty_iff _).2 (reCoord.contMDiff.comp hq)⟩

/-- The pair of forms of a smooth function lies in the domain of the odd signature operator. -/
theorem oddForms_mem_domain {q : M → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    oddForms he g o q ∈
      (oddSignatureOperator (Connection.trivial (𝓡 3) M (⊤ : Submonoid ℝ)) g o).domain := by
  obtain ⟨h1, h0⟩ := isSmoothForm_coord he hq
  have hs := hasSmoothStar g o ℝ
  have h3 : IsSmoothForm (𝓡 3) (oddForms he g o q).2 := (hs 0 3 _ h0).neg
  exact ⟨⟨mem_lieAlgebraForms_top.2 h1, mem_lieAlgebraForms_top.2 h3⟩,
    ⟨mem_lieAlgebraForms_top.2 (hs 1 2 _ h1), mem_lieAlgebraForms_top.2 (hs 3 0 _ h3)⟩⟩

include hg ho in
/-- **The signature operator of a frame is the odd signature operator.**  In a closed oriented
Riemannian three-manifold with a positive orthonormal frame, the odd signature operator of the
trivial connection with real values takes the pair of forms of a smooth function `q` to that of the
function which the operator of the proofs makes of `q`. -/
theorem oddSignatureOperator_oddForms {q : M → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    oddSignatureOperator (Connection.trivial (𝓡 3) M (⊤ : Submonoid ℝ)) g o
      ⟨oddForms he g o q, oddForms_mem_domain he g o hq⟩ = oddForms he g o (signature he q) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨h1, h0⟩ := isSmoothForm_coord he hq
  have hqd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) q x := fun x =>
    (hq x).mdifferentiableAt (by simp)
  have hb : ∀ x i, he.toBasisAt (mem_univ x) i = e i x := fun x i => he.toBasisAt_coe (mem_univ x) i
  have hB : ∀ x i j, g.inner x (he.toBasisAt (mem_univ x) i) (he.toBasisAt (mem_univ x) j) =
      if i = j then 1 else 0 := fun x i j => by rw [hb, hb, hg]
  set a := ofFrame he fun i x => imCoord i (q x) with ha
  set φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] ℝ := fun x =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) x) (Fin 0) (reCoord (q x)) with hφ
  refine Prod.ext ?_ ?_
  · show Manifold.hodgeStar g o 1
        ((Connection.trivial (𝓡 3) M (⊤ : Submonoid ℝ)).covariantExtDeriv a) -
      (Connection.trivial (𝓡 3) M (⊤ : Submonoid ℝ)).covariantExtDeriv
        (Manifold.hodgeStar g o 0 (-Manifold.hodgeStar g o 3 φ)) =
          ofFrame he fun i x => imCoord i (signature he q x)
    rw [Connection.covariantExtDeriv_trivial, Connection.covariantExtDeriv_trivial, map_neg,
      hodgeStar_hodgeStar_function g o hdim, ← neg_one_smul ℝ φ, Manifold.extDeriv_smul]
    funext x
    refine form_ext_frame he fun v => ?_
    have hv : (fun i => e (v i) x) = ![e (v 0) x] := funext fun i => by fin_cases i; rfl
    have hstar := hodgeStar_two_form_apply_orthonormal_basis g o hdim (he.toBasisAt (mem_univ x))
      (hB x) (ho x) (Manifold.extDeriv (𝓡 3) a) (v 0)
    have hda := extDeriv_ofFrame_apply he (a := fun i x => imCoord i (q x))
      (fun i => (imCoord i).contMDiff.comp hq) (v 0 + 1) (v 0 + 2) x
    have hdφ := extDeriv_constOfIsEmpty_apply (I := 𝓡 3) (fun x => reCoord (q x)) x
      (reCoord.mdifferentiableAt.comp x (hqd x)) (e (v 0) x)
    rw [hb, hb, hb] at hstar
    rw [hv, ofFrame_apply_frame, imCoord_signature he (hqd x), frameCurl]
    have key : ∀ s t : ℝ, s - -1 * t = t + s := fun s t => by ring
    exact (congrArg₂ (· - -1 * ·) (hstar.trans hda) hdφ).trans (key _ _)
  · show (Connection.trivial (𝓡 3) M
      (⊤ : Submonoid ℝ)).covariantExtDeriv (Manifold.hodgeStar g o 2 a) =
        -Manifold.hodgeStar g o 3 fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace (𝓡 3) x) (Fin 0) (reCoord (signature he q x))
    rw [Connection.covariantExtDeriv_trivial, ← sub_eq_zero]
    funext x
    refine ContinuousAlternatingMap.toAlternatingMap_injective
      ((AlternatingMap.map_basis_eq_zero_iff (he.toBasisAt (mem_univ x)) _).1 ?_)
    have hv : ⇑(he.toBasisAt (mem_univ x)) = ![e 0 x, e 1 x, e 2 x] :=
      funext fun i => by rw [hb]; fin_cases i <;> rfl
    have hd := Links.Manifold.extDeriv_two_form_apply_frame he (hasSmoothStar g o ℝ 1 2 a h1) x
    simp only [hodgeStar_one_form_apply_frame g o hdim he hg ho, ha, ofFrame_apply_frame,
      smul_eq_mul] at hd
    have hs := hodgeStar_function_apply g o hdim (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 3) x) (Fin 0) (reCoord (signature he q x))) x (he.toBasisAt (mem_univ x))
      (hB x) (ho x)
    rw [hb, hb, hb] at hs
    rw [hv]
    refine (congrArg₂ (· - -·) hd hs).trans ?_
    rw [ContinuousAlternatingMap.constOfIsEmpty_apply, reCoord_signature he (hqd x), codifferential]
    exact (sub_neg_eq_add _ _).trans (add_neg_cancel _)

include hg ho in
/-- The linear maps on first-order jets that the proofs use at each point describe the odd signature
operator: its value on the pair of forms of a smooth function `q` is, at each point, given by the
jet of `q` there. -/
theorem oddSignatureOperator_eq_signatureAt {q : M → ℍ[ℝ]}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    oddSignatureOperator (Connection.trivial (𝓡 3) M (⊤ : Submonoid ℝ)) g o
      ⟨oddForms he g o q, oddForms_mem_domain he g o hq⟩ =
        oddForms he g o fun x => signatureAt he x (q x, fun i => frameDeriv e i q x) :=
  oddSignatureOperator_oddForms he g o hg ho hq

end Published2.Links.Gauge
