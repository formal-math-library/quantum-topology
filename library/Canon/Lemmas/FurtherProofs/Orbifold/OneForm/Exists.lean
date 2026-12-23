/-
One-forms without zeros over closed three-dimensional orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.Orbifold.OneForm.SameSign
import Canon.Lemmas.FurtherProofs.Orbifold.OneForm.ZeroCount
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Lemmas.FurtherProofs.Orbifold.SlightComplement

/-!
# One-forms without zeros

Over a closed three-dimensional orbifold whose local groups have order at most two off finitely many
points, a one-form without zeros at the singular points is changed on a compact set of regular
points so that it has no zeros.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.exists_isSmooth_ne_zero`
-/

open scoped Quaternion
open Function Module Set
open Quaternion (linearIsometryEquivTuple)
open FurtherProofs.InstantonKnot (consForm)
open FurtherProofs.PropertyP (quaternionBasis)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- One-forms as imaginary quaternions. -/
private def imag : E3 →ₗ[ℝ] ℍ[ℝ] :=
  ((consForm 3 ℝ).trans linearIsometryEquivTuple.symm).toLinearEquiv.toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℝ (ℝ × E3)).symm.toLinearMap ∘ₗ LinearMap.prod 0 LinearMap.id

private theorem imag_eq_zero_iff {p : E3} : imag p = 0 ↔ p = 0 := by
  refine ⟨fun h => PiLp.ext fun i => ?_, fun h => h ▸ map_zero imag⟩
  fin_cases i
  exacts [congrArg (fun q : ℍ[ℝ] => q.imI) h, congrArg (fun q : ℍ[ℝ] => q.imJ) h,
    congrArg (fun q : ℍ[ℝ] => q.imK) h]

private theorem det_imag (a : Fin 3 → E3) :
    quaternionBasis.det (Fin.cons 1 fun i => imag (a i)) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det a := by
  have h : quaternionBasis.toMatrix (Fin.cons 1 fun i => imag (a i)) =
      !![1, 0, 0, 0; 0, a 0 0, a 1 0, a 2 0; 0, a 0 1, a 1 1, a 2 1; 0, a 0 2, a 1 2, a 2 2] := by
    ext i j
    rw [Basis.toMatrix_apply, PropertyP.coe_quaternionBasis_repr]
    fin_cases j <;> fin_cases i <;> rfl
  rw [Basis.det_apply, Basis.det_apply, h, Matrix.det_fin_three]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Basis.toMatrix_apply]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

private theorem isParallel_imag (T : MetricFrame I X 3) :
    IsParallel (MetricBundle.trivial T ℝ).forms T.formAlgebra.toMetricBundle imag :=
  IsParallel.comp T.isParallel_formAlgebra (IsParallel.toLp_prod
    ⟨fun _ _ => map_zero _, fun _ _ _ => map_zero _⟩ ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩)

variable [I.Boundaryless] [T2Space X]

/-- A smooth form with compact support in the regular part, extended by zero. -/
private theorem isSmooth_extend {T : MetricFrame I X 3} {f : RegularPart I X → E3}
    (hf : (InstantonKnot.MetricBundle.trivial T.onRegular ℝ).forms.IsSmooth f)
    (hc : HasCompactSupport f) : (MetricBundle.trivial T ℝ).forms.IsSmooth (extend val f 0) := by
  refine MetricBundle.isSmooth_extend (InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => ?_) hc
  have h := (MetricBundle.trivial T ℝ).isBelow_onRegular.toIsBelow.trivial (V := ℝ)
  have h1 := h.forms.isSmoothAt_comp_iff (f := extend val f 0) (x := y)
  have h2 := (MetricBundle.trivial T ℝ).forms.isBelow_onRegular.isSmoothAt_comp_iff
    (f := extend val f 0) (x := y)
  rw [extend_comp isOpenEmbedding_val.injective] at h1 h2
  exact h2.2 (h1.1 (hf.isSmoothAt y))

variable [CompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace H] [IsNearlyDouble I X]

/-- **One-forms without zeros** exist if there is one without zeros at the singular points. -/
theorem MetricFrame.exists_isSmooth_ne_zero (T : MetricFrame I X 3) (hE : finrank ℝ E = 3)
    {w : X → EuclideanSpace ℝ (Fin 3)} (hw : (MetricBundle.trivial T ℝ).forms.IsSmooth w)
    (hw0 : ∀ x, lift x ∉ (regular : Set (Cover I X)) → w x ≠ 0) :
    ∃ v, (MetricBundle.trivial T ℝ).forms.IsSmooth v ∧ ∀ x, v x ≠ 0 := by
  have hR : PreconnectedSpace (RegularPart I X) := by
    refine ⟨isOpenEmbedding_val.isInducing.isPreconnected_image.1 ?_⟩
    have h1 : val '' (univ : Set (RegularPart I X)) =
        univ ∩ {x | lift x ∈ (regular : Set (Cover I X))} := by
      rw [image_univ, univ_inter]
      exact Subtype.range_val
    rw [h1]
    refine isPreconnected_of_isSlight (I := I) ?_ isOpen_univ isPreconnected_univ
    convert T.isSlight_compl_regular (by omega) using 2
    exact Set.ext fun y => lift_mem_regular_iff
  have hG := ((MetricBundle.trivial T ℝ).isBelow_onRegular.toIsBelow.trivial (V := ℝ)).forms
  have hF (k : T.onRegular.Index) (x) (a : Fin 3 → E3) :
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i =>
        (InstantonKnot.MetricBundle.trivial T.onRegular ℝ).forms.turn k x (a i)) =
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det a := by
    have h1 : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix (fun i =>
        (InstantonKnot.MetricBundle.trivial T.onRegular ℝ).forms.turn k x (a i)) =
          T.onRegular.turn k x * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix a := by
      ext i j
      simp [Basis.toMatrix_apply, Matrix.mul_apply, InstantonKnot.MetricBundle.forms_turn_apply]
    rw [Basis.det_apply, Basis.det_apply, h1, Matrix.det_mul,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (T.onRegular.turn_mem k x)).2, one_mul]
  have hK : IsCompact (val ⁻¹' {x | w x = 0} : Set (RegularPart I X)) := by
    refine isOpenEmbedding_val.isInducing.isCompact_preimage' ?_ fun x hx => ?_
    · simp only [← norm_eq_zero (E := E3)]
      exact (isClosed_eq hw.continuous_norm continuous_const).isCompact
    · exact ⟨⟨x, not_not.1 fun h => hw0 x h hx⟩, rfl⟩
  obtain ⟨v₀, L, s, hv₀, hL, hv₀w, hfin, hs, hsign⟩ :=
    InstantonKnot.MetricBundle.exists_isSmooth_sign_eq hE hF (hG.isSmooth_comp hw) hK fun x hx => hx
  -- the section over the orbifold
  have hvc : HasCompactSupport fun y => v₀ y - w y.val := .intro hL fun y hy =>
    sub_eq_zero.2 (hv₀w y hy)
  let v : X → E3 := fun x => w x + extend val (fun y => v₀ y - w y.val) 0 x
  have hv : (MetricBundle.trivial T ℝ).forms.IsSmooth v :=
    hw.add (isSmooth_extend (hv₀.sub (hG.isSmooth_comp hw)) hvc)
  have hvv (y : RegularPart I X) : v y.val = v₀ y := by
    simp [v, isOpenEmbedding_val.injective.extend_apply]
  have hv0 (x : X) (hx : lift x ∉ (regular : Set (Cover I X))) : v x ≠ 0 := by
    have h1 : extend val (fun y => v₀ y - w y.val) 0 x = 0 := extend_apply' _ _ _ fun ⟨y, hy⟩ =>
      hx (hy ▸ y.2)
    simpa [v, h1] using hw0 x hx
  have hi := isParallel_imag T
  have hvd (y : RegularPart I X) : quaternionBasis.det (Fin.cons 1 fun i =>
      T.formAlgebra.deriv i (fun x => imag (v x)) y.val) =
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
          (InstantonKnot.MetricBundle.trivial T.onRegular ℝ).forms.deriv i v₀ y := by
    rw [← det_imag]
    refine congrArg _ (congrArg _ (funext fun i => ?_))
    rw [hi.deriv (hv.isDiffAt _), ← hG.deriv_comp (hv.isDiffAt _)]
    exact congrArg (fun f => imag (InstantonKnot.MetricBundle.deriv _ i f y)) (funext hvv)
  have hvs (y : RegularPart I X) (hy : imag (v y.val) = 0) : SignType.sign (quaternionBasis.det
      (Fin.cons 1 fun i => T.formAlgebra.deriv i (fun x => imag (v x)) y.val)) = s := by
    rw [hvd]
    exact hsign y (hvv y ▸ imag_eq_zero_iff.1 hy)
  have hfin' : {y : RegularPart I X | imag (v y.val) = 0}.Finite := by
    simpa only [imag_eq_zero_iff, hvv] using hfin
  have h0 := QuaternionBundle.sum_sign_eq_zero (F := T.formAlgebra) (u := fun x => imag (v x)) hE
    (hi.isSmooth hv) (fun _ => rfl) (fun x hx h => hv0 x hx (imag_eq_zero_iff.1 h))
    (fun y hy => (linearIndependent_finCons.1 (quaternionBasis.is_basis_iff_det.2
      (isUnit_iff_ne_zero.2 fun h => hs (by rw [← hvs y hy, h, sign_zero]))).1).1) hfin'
  rw [Finset.sum_congr rfl fun y hy => by rw [hvs y (hfin'.mem_toFinset.1 hy)], Finset.sum_const,
    nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at h0
  have hs' : (s : ℝ) ≠ 0 := by cases s <;> simp_all
  refine ⟨v, hv, fun x hx => ?_⟩
  have hxr : lift x ∈ (regular : Set (Cover I X)) := not_not.1 fun h => hv0 x h hx
  have h1 : (⟨x, hxr⟩ : RegularPart I X) ∈ hfin'.toFinset :=
    hfin'.mem_toFinset.2 (imag_eq_zero_iff.2 hx)
  rw [h0.resolve_right hs'] at h1
  exact Finset.notMem_empty _ h1

end FurtherProofs.Orbifold
