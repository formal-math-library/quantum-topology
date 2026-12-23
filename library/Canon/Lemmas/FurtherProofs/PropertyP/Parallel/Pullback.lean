/-
Connections on framed manifolds in coordinates.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Forms

/-!
# Connections in coordinates

A one-form on a framed manifold is pulled back along a map `p` from a vector space, which need only
be smooth near the points considered.  The curvature of the pull-back of a connection is the
pull-back of its curvature, and gauge transformations are pulled back as functions.

## Main definitions

* `FurtherProofs.PropertyP.formPullback he p A x v`: the pull-back.

## Main results

* `FurtherProofs.PropertyP.contDiffOn_formPullback`: it is smooth.
* `FurtherProofs.PropertyP.curvature_formPullback`: its curvature.
* `FurtherProofs.PropertyP.formPullback_comp`: changes of coordinates.
* `FurtherProofs.PropertyP.formPullback_smul`: the group of a twist.
* `FurtherProofs.PropertyP.formPullback_gaugeTransform`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The one-form with the components `A` on the images of the vectors of `P` under the map `p`. -/
def formPullback (he : IsLocalFrameOn I E ∞ e univ) (p : P → M) (A : ι → M → ℍ[ℝ]) (x : P) :
    P →L[ℝ] ℍ[ℝ] :=
  ((Manifold.ofFrameMap he A (p x)).toContinuousLinearMap).comp
    (show P →L[ℝ] E from mfderiv 𝓘(ℝ, P) I p x)

variable {he : IsLocalFrameOn I E ∞ e univ} {p : P → M} {A : ι → M → ℍ[ℝ]} {x : P}

theorem formPullback_apply (v : P) : formPullback he p A x v =
    ∑ i, he.coeff i (p x) (mfderiv 𝓘(ℝ, P) I p x v) • A i (p x) := rfl

omit [FiniteDimensional ℝ E] in
/-- A tangent vector in the frame. -/
theorem eq_sum_coeff (he : IsLocalFrameOn I E ∞ e univ) {x : M} (z : TangentSpace I x) :
    z = ∑ i, he.coeff i x z • e i x :=
  (Module.Basis.sum_repr (he.toBasisAt (mem_univ x)) z).symm.trans
    (Finset.sum_congr rfl fun i _ => by
      rw [he.toBasisAt_coe]
      exact congrArg (· • e i x) (he.coeff_apply_of_mem (mem_univ x) (fun _ => z) i).symm)

/-- The pull-back of a form with imaginary values has imaginary values. -/
theorem re_formPullback (hA : ∀ i x, (A i x).re = 0) (v : P) :
    (formPullback he p A x v).re = 0 :=
  Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0) (fun a b ha hb => by simp [ha, hb]) rfl
    fun i _ => by simp [hA]

/-- The pull-back depends only on the map near the point. -/
theorem formPullback_congr {p' : P → M} (h : p =ᶠ[𝓝 x] p') :
    formPullback he p A x = formPullback he p' A x := by
  let F : M → E →L[ℝ] ℍ[ℝ] := fun y => (Manifold.ofFrameMap he A y).toContinuousLinearMap
  have h1 : (show P →L[ℝ] E from mfderiv 𝓘(ℝ, P) I p x) = mfderiv 𝓘(ℝ, P) I p' x :=
    h.mfderiv_eq (I := 𝓘(ℝ, P)) (I' := I)
  show (F (p x)).comp _ = (F (p' x)).comp _
  rw [h1, h.eq_of_nhds]

/-- **Changes of coordinates.** -/
theorem formPullback_comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {φ : P' → P}
    {y : P'} (hp : MDifferentiableAt 𝓘(ℝ, P) I p (φ y)) (hφ : DifferentiableAt ℝ φ y) :
    formPullback he (p ∘ φ) A y = (formPullback he p A (φ y)).comp (fderiv ℝ φ y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := mfderiv_comp y hp hφ.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (Manifold.ofFrameMap he A (p (φ y))) (DFunLike.congr_fun h v)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [Fintype ι] in
/-- The neutral element of the group of a twist acts by a sign. -/
theorem IsTwist.apply_one {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    (ht : IsTwist e q) : q 1 = 1 ∨ q 1 = -1 := by
  have h0 := ht.ne_zero 1
  rcases ht.mul 1 1 with h | h <;> rw [mul_one] at h
  · exact Or.inl (mul_left_cancel₀ h0 (by rw [← h, mul_one]))
  · exact Or.inr (mul_left_cancel₀ h0 (by rw [mul_neg, mul_one, neg_eq_iff_eq_neg.1 h.symm]))

/-- If an element of the group of a twist changes the components of a form by a linear map, it
changes the pull-back by this map. -/
theorem formPullback_smul_of_forall {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    (ht : IsTwist e q) {g : G} {T : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} (hA : ∀ i y, A i (g • y) = T (A i y))
    (hp : MDifferentiableAt 𝓘(ℝ, P) I p x) (v : P) :
    formPullback he (fun y => g • p y) A x v = T (formPullback he p A x v) := by
  have hg := ht.isFrameIdentification g
  have h := mfderiv_comp x (hg.mdifferentiableAt (x := p x) (mem_univ _)) hp
  have h1 : ∀ i, he.coeff i (g • p x) (mfderiv 𝓘(ℝ, P) I (fun y => g • p y) x v) =
      he.coeff i (p x) (mfderiv 𝓘(ℝ, P) I p x v) := fun i =>
    (congrArg (he.coeff i (g • p x)) (DFunLike.congr_fun h v)).trans
      (hg.coeff_mfderiv (mem_univ _) i _)
  simp only [formPullback_apply, h1, hA, map_sum, map_smul]

/-- **An element of the group of a twist** conjugates the pull-back of a connection. -/
theorem formPullback_smul {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} (ht : IsTwist e q)
    (hA : IsConnection I q A) (hp : MDifferentiableAt 𝓘(ℝ, P) I p x) (g : G) (v : P) :
    formPullback he (fun y => g • p y) A x v = q g * formPullback he p A x v * (q g)⁻¹ :=
  formPullback_smul_of_forall ht (T := LinearMap.mulLeftRight ℝ (q g, (q g)⁻¹))
    (fun i y => (hA i).2.2 g y) hp v

/-- **Gauge transformations** are pulled back as functions. -/
theorem formPullback_gaugeTransform {u : M → ℍ[ℝ]} (hp : MDifferentiableAt 𝓘(ℝ, P) I p x)
    (hu : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u (p x)) :
    formPullback he p (gaugeTransform e u A) x =
      gaugeForm (u ∘ p) (formPullback he p A) x := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := mfderiv_comp x hu hp
  rw [mfderiv_eq_fderiv] at h
  have h1 : fderiv ℝ (u ∘ p) x v =
      ∑ i, he.coeff i (p x) (mfderiv 𝓘(ℝ, P) I p x v) • frameDeriv e i u (p x) := by
    refine (DFunLike.congr_fun h v).trans ?_
    refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) u (p x)) (eq_sum_coeff he _)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [gaugeForm_apply, h1]
  simp only [formPullback_apply, gaugeTransform, Function.comp_apply, smul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

theorem pullback_ofFrame_apply (v : P) :
    Manifold.pullback 𝓘(ℝ, P) I p (Manifold.ofFrame he A) x ![v] = formPullback he p A x v := rfl

omit [FiniteDimensional ℝ E] in
/-- An alternating form of two arguments in the frame. -/
theorem twoForm_eq_sum (he : IsLocalFrameOn I E ∞ e univ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {x : M} (F : TangentSpace I x [⋀^Fin 2]→L[ℝ] V) (p q : TangentSpace I x) :
    F ![p, q] = ∑ i, ∑ j, (he.coeff i x p * he.coeff j x q) • F ![e i x, e j x] := by
  have hsum : ∀ c d : ι → ℝ, F ![∑ i, c i • e i x, ∑ i, d i • e i x] =
      ∑ i, ∑ j, (c i * d j) • F ![e i x, e j x] := fun c d => by
    have h := F.toAlternatingMap.toMultilinearMap.map_sum
      (g := fun k i => (![c, d] k i) • e i x)
    have h' : F ![∑ i, c i • e i x, ∑ i, d i • e i x] =
        ∑ r : Fin 2 → ι, F fun k => (![c, d] k (r k)) • e (r k) x := by
      refine Eq.trans (congrArg F ?_) h
      funext k
      fin_cases k <;> rfl
    rw [h', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finTwoArrowEquiv ι) _ _ fun r => ?_
    refine (F.toAlternatingMap.toMultilinearMap.map_smul_univ (fun k => ![c, d] k (r k))
      fun k => e (r k) x).trans ?_
    rw [Fin.prod_univ_two]
    refine congrArg (_ • ·) (congrArg F ?_)
    funext k
    fin_cases k <;> rfl
  conv_lhs => rw [eq_sum_coeff he p, eq_sum_coeff he q]
  exact hsum _ _

variable [BoundarylessManifold I M] {W : Set P}

/-- The pull-back as an alternating form. -/
private theorem contDiffAt_pullback (hW : IsOpen W) (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p W)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hx : x ∈ W) :
    ContDiffAt ℝ ∞ (show P → P [⋀^Fin 1]→L[ℝ] ℍ[ℝ] from
      Manifold.pullback 𝓘(ℝ, P) I p (Manifold.ofFrame he A)) x := by
  have h := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, P)) (x := x)
    ((hW.eventually_mem hx).mono fun y hy => hp.contMDiffAt (hW.mem_nhds hy))
    ((Manifold.isSmoothForm_ofFrame he hA).contDiffWithinAt (p x))
  rw [Manifold.formInChart_modelSpace] at h
  exact contDiffWithinAt_univ.1 (by simpa [chartAt_self_eq] using h)

/-- **The pull-back of a smooth form is smooth** where the map is. -/
theorem contDiffOn_formPullback (hW : IsOpen W) (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p W)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) : ContDiffOn ℝ ∞ (formPullback he p A) W :=
  fun _ hx => ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := P) (F := ℍ[ℝ])
    (0 : Fin 1)).symm.contDiff.contDiffAt.comp _
      (contDiffAt_pullback (he := he) hW hp hA hx)).contDiffWithinAt

/-- **The curvature of the pull-back** of a connection is the pull-back of its curvature. -/
theorem curvature_formPullback (hW : IsOpen W) (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p W)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hx : x ∈ W) (v w : P) :
    formCurvature (formPullback he p A) x v w =
      ∑ i, ∑ j, (he.coeff i (p x) (mfderiv 𝓘(ℝ, P) I p x v) *
        he.coeff j (p x) (mfderiv 𝓘(ℝ, P) I p x w)) • curvature he A i j (p x) := by
  let β : P → P [⋀^Fin 1]→L[ℝ] ℍ[ℝ] := Manifold.pullback 𝓘(ℝ, P) I p (Manifold.ofFrame he A)
  have hβ : DifferentiableAt ℝ β x :=
    (contDiffAt_pullback (he := he) hW hp hA hx).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (formPullback he p A) x :=
    ((contDiffOn_formPullback hW hp hA).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hder : ∀ u z, fderiv ℝ (formPullback he p A) x u z = fderiv ℝ (fun y => β y ![z]) x u :=
    fun u z => by
      have h : HasFDerivAt (fun y => formPullback he p A y z) _ x :=
        hd.hasFDerivAt.clm_apply (hasFDerivAt_const z x)
      exact Eq.symm ((DFunLike.congr_fun h.fderiv u).trans (by simp))
  have h1 := Manifold.extDeriv_oneForm_apply hβ v w
  have h2 : Manifold.extDeriv 𝓘(ℝ, P) β x = _ := Manifold.extDeriv_pullback_apply
    ((hW.eventually_mem hx).mono fun y hy => hp.contMDiffAt (hW.mem_nhds hy))
    ((Manifold.isSmoothForm_ofFrame he hA).differentiableWithinAt (p x))
  have h3 : Manifold.extDeriv 𝓘(ℝ, P) β x ![v, w] =
      Manifold.extDeriv I (Manifold.ofFrame he A) (p x)
        ![mfderiv 𝓘(ℝ, P) I p x v, mfderiv 𝓘(ℝ, P) I p x w] := by
    rw [h2]
    refine congrArg (Manifold.extDeriv I (Manifold.ofFrame he A) (p x)) ?_
    funext k
    fin_cases k <;> rfl
  rw [formCurvature, hder, hder, ← h1, h3, twoForm_eq_sum he]
  simp only [Manifold.extDeriv_ofFrame_apply he hA, formPullback_apply, curvature, extDeriv,
    smul_add, Finset.sum_add_distrib]
  refine congrArg _ ?_
  simp only [Ring.lie_def, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub,
    Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_comm.trans ?_)
  simp only [mul_comm]

/-- The curvature on two vectors which are mapped to the frame. -/
theorem formCurvature_eq_curvature (hW : IsOpen W) (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p W)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hx : x ∈ W) {v w : P} {i j : ι}
    (hv : mfderiv 𝓘(ℝ, P) I p x v = e i (p x)) (hw : mfderiv 𝓘(ℝ, P) I p x w = e j (p x)) :
    formCurvature (formPullback he p A) x v w = curvature he A i j (p x) := by
  have h1 := curvature_formPullback (he := he) hW hp hA hx v w
  simp only [hv, hw] at h1
  have h2 : ∀ (i : ι) (a : ι → M → ℍ[ℝ]), ∑ k, he.coeff k (p x) (e i (p x)) • a k (p x) =
      a i (p x) := fun i a => Manifold.ofFrame_apply_frame he a i (p x)
  simp only [mul_smul, ← Finset.smul_sum] at h1
  rwa [h2 i fun k y => ∑ l, he.coeff l (p x) (e j (p x)) • curvature he A k l y,
    h2 j fun l => curvature he A i l] at h1

/-- A connection is flat at a point if it is so in coordinates. -/
theorem curvature_eq_zero_of_formCurvature (hW : IsOpen W) (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p W)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hx : x ∈ W)
    (hs : Function.Surjective (mfderiv 𝓘(ℝ, P) I p x))
    (h : ∀ v w, formCurvature (formPullback he p A) x v w = 0) (i j : ι) :
    curvature he A i j (p x) = 0 := by
  obtain ⟨v, hv⟩ := hs (e i (p x))
  obtain ⟨w, hw⟩ := hs (e j (p x))
  exact (formCurvature_eq_curvature hW hp hA hx hv hw).symm.trans (h v w)

end FurtherProofs.PropertyP
