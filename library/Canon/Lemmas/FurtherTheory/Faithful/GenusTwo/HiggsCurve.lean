/-
One-forms of twisted holomorphic forms along curves of representations, reducible ones included.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.DualForm
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsForm
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuaternionRep
import Canon.Lemmas.FurtherTheory.Faithful.Locus.VarietyCurve
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.SurfaceFamily
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentSum

/-!
# One-forms along curves of representations

A field of twisted holomorphic forms is a one-form on the irreducible locus.  Along a smooth curve
of representations, reducible ones included, its value on the velocity is smooth in the time and in
the marking of the surface, as soon as the twisted forms are.

## Main definitions

* `FurtherTheory.Faithful.varietyAdjoint`: the adjoint representation.
* `FurtherTheory.Faithful.IsVarietyForm`: twisted holomorphic forms.

## Main results

* `FurtherTheory.Faithful.exists_higgsForm_curve`
-/

open Complex Matrix MeasureTheory Set Filter Topology
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- A holomorphic form with values in the dual that is invariant under the generators is invariant
under the group. -/
theorem isFlatDualForm_of_forall_of {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ι : RelatorGroup g →* SL(2, ℝ)} {R : RelatorGroup g →* (V ≃ₗᵢ[ℂ] V)} {b : ℂ → V →L[ℂ] ℂ}
    (hb : DifferentiableOn ℂ b upperHalfPlaneSet)
    (h : ∀ x, ∀ z ∈ upperHalfPlaneSet, ∀ v, deriv (moebius (ι (PresentedGroup.of x))) z *
      b (moebius (ι (PresentedGroup.of x)) z) (R (PresentedGroup.of x) v) = b z v) :
    IsFlatDualForm ι R b := by
  let H : Subgroup (RelatorGroup g) :=
    { carrier := {γ | ∀ z ∈ upperHalfPlaneSet, ∀ v,
        deriv (moebius (ι γ)) z * b (moebius (ι γ) z) (R γ v) = b z v}
      one_mem' := fun z hz v => by
        have h1 : moebius (1 : SL(2, ℝ)) =ᶠ[𝓝 z] id :=
          eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun w hw => moebius_one hw
        rw [map_one, map_one, h1.deriv_eq, moebius_one hz, deriv_id, one_mul]
        rfl
      mul_mem' := fun {γ δ} hγ hδ z hz v => by
        rw [map_mul, deriv_moebius_mul _ _ hz, moebius_mul _ _ hz, map_mul, ← hδ z hz v,
          ← hγ _ (moebius_mem _ hz) (R δ v), ← mul_assoc, mul_comm (deriv (moebius (ι δ)) z)]
        rfl
      inv_mem' := fun {γ} hγ z hz v => by
        have e := hγ _ (moebius_mem (ι γ⁻¹) hz) (R γ⁻¹ v)
        have e1 := deriv_moebius_inv (ι γ⁻¹) hz
        rw [← map_inv, inv_inv] at e1
        rw [← e, ← mul_assoc, mul_comm (deriv _ z), e1, one_mul, map_inv ι, map_inv R,
          moebius_moebius_inv _ hz]
        exact congrArg (b z) ((R γ).apply_symm_apply v) }
  exact ⟨hb, fun γ => PresentedGroup.generated_by _ H (fun x z hz => h x z hz) γ⟩

section Variety

variable (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))

/-- The values of a representation at the words in the generators, as matrices. -/
def wordHom : FreeGroup (Fin g × Fin 2) →* Matrix (Fin n) (Fin n) ℂ :=
  (specialUnitaryGroup (Fin n) ℂ).subtype.comp (FreeGroup.lift fun x => ρ.1 (some x))

/-- The value at the inverse of a word. -/
theorem wordHom_inv (w : FreeGroup (Fin g × Fin 2)) : wordHom ρ w⁻¹ = star (wordHom ρ w) := by
  simp only [wordHom, MonoidHom.comp_apply, map_inv]
  rfl

/-- The adjoint representation of the surface group, also at a reducible representation. -/
def varietyAdjoint : RelatorGroup g →*
    (EuclideanSpace ℂ (Fin n × Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × Fin n)) :=
  PresentedGroup.toGroup (f := fun x => adjointHom (ρ.1 (some x))) <| by
    rintro r rfl
    rw [show (FreeGroup.lift fun x => adjointHom (ρ.1 (some x))) =
      adjointHom.comp (FreeGroup.lift fun x => ρ.1 (some x)) from
        FreeGroup.ext_hom _ _ fun x => by simp, MonoidHom.comp_apply, lift_variety]
    exact adjointHom_eq_one_of_commute _ fun A => by simp [specialUnitaryCentre]

/-- The adjoint representation conjugates by the values at the words. -/
theorem varietyAdjoint_mk (w : FreeGroup (Fin g × Fin 2)) (A : Matrix (Fin n) (Fin n) ℂ) :
    varietyAdjoint ρ (PresentedGroup.mk _ w) (toVec A) =
      toVec (wordHom ρ w * A * star (wordHom ρ w)) := by
  have e : (varietyAdjoint ρ).comp (PresentedGroup.mk _) =
      adjointHom.comp (FreeGroup.lift fun x => ρ.1 (some x)) :=
    FreeGroup.ext_hom _ _ fun x => by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact PresentedGroup.toGroup.of _
  rw [← MonoidHom.comp_apply, e]
  exact adjointIso_toVec _ _

/-- The value at a relation of the surface group is the same for all representations. -/
theorem exists_wordHom_eq {w : FreeGroup (Fin g × Fin 2)}
    (hw : PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} w = 1) (n : ℕ) (d : ZMod n) :
    ∃ A, ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d), wordHom ρ w = A := by
  let K : Subgroup (FreeGroup (Fin g × Fin 2)) :=
    { carrier := {w | ∃ z : Subgroup.center (specialUnitaryGroup (Fin n) ℂ),
        ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d),
          FreeGroup.lift (fun x => ρ.1 (some x)) w = z}
      one_mem' := ⟨1, fun ρ => by simp⟩
      mul_mem' := fun {v w} ⟨y, hy⟩ ⟨z, hz⟩ => ⟨y * z, fun ρ => by simp [hy, hz]⟩
      inv_mem' := fun {w} ⟨z, hz⟩ => ⟨z⁻¹, fun ρ => by simp [hz]⟩ }
  have hK : K.Normal := ⟨fun w ⟨z, hz⟩ v => ⟨z, fun ρ => by
    rw [map_mul, map_mul, map_inv, hz, Subgroup.mem_center_iff.1 z.2, mul_inv_cancel_right]⟩⟩
  obtain ⟨z, hz⟩ := Subgroup.normalClosure_le_normal (N := K) (by
    rintro _ rfl
    exact ⟨specialUnitaryCentre n d, lift_variety⟩) ((QuotientGroup.eq_one_iff w).1 hw)
  exact ⟨z.1.1, fun ρ => congrArg Subtype.val (hz ρ)⟩

end Variety

section Curve

variable {γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)}

/-- The velocity of a curve of representations at the time `t`, as a function on the words. -/
def curveVelocity (γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) (t : ℝ) :
    FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ :=
  variation (fun s => wordHom (γ s)) t 1

/-- The values of a smooth curve of representations at a word are smooth. -/
theorem IsSmoothCurve.contDiff_wordHom (hγ : IsSmoothCurve γ) (w : FreeGroup (Fin g × Fin 2)) :
    ContDiff ℝ ∞ fun t => wordHom (γ t) w := by
  refine contDiff_iff_contDiffAt.2 fun t => contDiffAt_matrix_iff.2 fun i j => ?_
  have h := hγ.contDiff_lift (FreeGroup.map some w) i j
  have e : ∀ t, FreeGroup.lift (γ t).1 (FreeGroup.map some w) =
      FreeGroup.lift (fun x => (γ t).1 (some x)) w := fun t =>
    congrArg (fun φ : FreeGroup (Fin g × Fin 2) →* _ => φ w) (FreeGroup.ext_hom
      ((FreeGroup.lift (γ t).1).comp (FreeGroup.map some)) _ fun x => by simp)
  simp only [e] at h
  exact h.contDiffAt

variable (hγ : IsSmoothCurve γ)
include hγ

/-- The velocity of a smooth curve is a cocycle. -/
theorem IsSmoothCurve.curveVelocity_mul (t : ℝ) (v w : FreeGroup (Fin g × Fin 2)) :
    curveVelocity γ t (v * w) = curveVelocity γ t v +
      wordHom (γ t) v * curveVelocity γ t w * star (wordHom (γ t) v) := by
  have h := fun w => (hγ.contDiff_wordHom w).differentiable (by simp) t
  rw [curveVelocity, variation_mul 1 (h v) (h w), wordHom_inv]

/-- The velocity of a smooth curve is a function on the surface group. -/
theorem IsSmoothCurve.surfaceCocycle_mk (t : ℝ) (w : FreeGroup (Fin g × Fin 2)) :
    surfaceCocycle (curveVelocity γ t) (PresentedGroup.mk _ w) = toVec (curveVelocity γ t w) := by
  refine congrArg toVec ?_
  set v := Function.surjInv (PresentedGroup.mk_surjective _)
    (PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} w) with hv
  have h1 : PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} v = PresentedGroup.mk _ w :=
    Function.surjInv_eq _ _
  obtain ⟨A, hA⟩ := exists_wordHom_eq (w := v⁻¹ * w) (by rw [map_mul, map_inv, h1, inv_mul_cancel])
    n d
  have h2 : curveVelocity γ t (v⁻¹ * w) = 0 := by simp [curveVelocity, variation, hA]
  rw [← mul_inv_cancel_left v w, hγ.curveVelocity_mul, h2, mul_zero, zero_mul, add_zero]

/-- The velocity of a smooth curve is a cocycle of the surface group. -/
theorem IsSmoothCurve.surfaceCocycle_mul (t : ℝ) (a b : RelatorGroup g) :
    surfaceCocycle (curveVelocity γ t) (a * b) = surfaceCocycle (curveVelocity γ t) a +
      varietyAdjoint (γ t) a (surfaceCocycle (curveVelocity γ t) b) := by
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ a
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ b
  rw [← map_mul, hγ.surfaceCocycle_mk, hγ.surfaceCocycle_mk, hγ.surfaceCocycle_mk,
    hγ.curveVelocity_mul, map_add, varietyAdjoint_mk]

/-- The velocity of a smooth curve is smooth in the time. -/
theorem IsSmoothCurve.contDiff_surfaceCocycle (a : RelatorGroup g) :
    ContDiff ℝ ∞ fun t => surfaceCocycle (curveVelocity γ t) a := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ a
  simp only [hγ.surfaceCocycle_mk]
  exact ((toVecCLM n).restrictScalars ℝ).contDiff.comp
    ((((hγ.contDiff_wordHom w).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).mul
      (hγ.contDiff_wordHom w⁻¹))

end Curve

section Form

variable (n) in
/-- A matrix as a linear form on the matrices, read as vectors, by the trace of the product. -/
def traceDual : Matrix (Fin n) (Fin n) ℂ →L[ℂ] EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℂ (fun A v => (A * toVec.symm v).trace) (fun A B v => by simp [add_mul])
      (fun c A v => by simp) (fun A v w => by simp [mul_add]) fun c A v => by simp)

/-- The values of the linear form. -/
theorem traceDual_toVec (A B : Matrix (Fin n) (Fin n) ℂ) :
    traceDual n A (toVec B) = (A * B).trace :=
  rfl

/-- The one-form `b dz` is a holomorphic one-form on the marked surface with values in the
endomorphisms of the flat bundle of `ρ`, which may be reducible. -/
structure IsVarietyForm (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (b : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ b upperHalfPlaneSet
  apply_moebius : ∀ x, ∀ z ∈ upperHalfPlaneSet,
    deriv (moebius (markedGenerator h x)) z • b (moebius (markedGenerator h x) z) =
      (ρ.1 (some x)).1 * b z * star (ρ.1 (some x)).1

/-- Twisted holomorphic forms as forms with values in the dual of the adjoint bundle. -/
theorem IsVarietyForm.isFlatDualForm {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)} {b : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : IsVarietyForm h ρ b) (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) :
    IsFlatDualForm (markingHom h) (varietyAdjoint ρ) fun z => traceDual n (b z) := by
  refine isFlatDualForm_of_forall_of ((traceDual n).differentiable.comp_differentiableOn
    hb.differentiableOn) fun x z hz v => ?_
  obtain ⟨B, rfl⟩ := toVec.surjective v
  have h1 : wordHom ρ (FreeGroup.of x) = (ρ.1 (some x)).1 := by simp [wordHom]
  have h2 : star (ρ.1 (some x)).1 * (ρ.1 (some x)).1 = 1 := su_star_mul _
  rw [markingHom_of hg hh, show (PresentedGroup.of x : RelatorGroup g) =
    PresentedGroup.mk _ (FreeGroup.of x) from rfl, varietyAdjoint_mk, traceDual_toVec,
    traceDual_toVec, h1, ← smul_eq_mul, ← Matrix.trace_smul, ← smul_mul_assoc,
    hb.apply_moebius x z hz, mul_assoc, ← mul_assoc (star _) (_ * B), ← mul_assoc (star _) _ B, h2,
    one_mul, mul_assoc, Matrix.trace_mul_comm, mul_assoc, mul_assoc, h2, mul_one]

end Form

/-- **One-forms along curves of representations**, reducible ones included: the value of the
one-form of a field of twisted holomorphic forms on the velocity is smooth in the time and in the
marking. -/
theorem exists_higgsForm_curve (Q : QuantumModuli g n d) {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [FiniteDimensional ℝ T] {W : Set T} (hW : IsOpen W)
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hh : ∀ z ∈ W, IsTeichmullerPoint (h z))
    (hs : ∀ z ∈ W, ∀ x i j, ContDiffAt ℝ ∞ (fun z => (markedGenerator (h z) x).1 i j) z)
    {γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)} (hγ : IsSmoothCurve γ)
    {b : T → ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hbs : ContDiffOn ℝ ∞ (fun y : (T × ℝ) × ℂ => b y.1.1 y.1.2 y.2)
      ((W ×ˢ univ) ×ˢ upperHalfPlaneSet)) (hb : ∀ z ∈ W, ∀ t, IsVarietyForm (h z) (γ t) (b z t))
    {O : T → Set (irreducibleModuli g n d)}
    {B : T → IrreducibleRep g n d → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hO : ∀ z ∈ W, ∀ (ρ : IrreducibleRep g n d) t, ρ.1 = γ t →
      ρ.toModuli ∈ O z ∧ EqOn (B z ρ) (b z t) upperHalfPlaneSet)
    {β : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hβ : letI := Q.charted
      ∀ z ∈ W, ∀ (γ : ℝ → IrreducibleRep g n d) (χ : ℂ → ℝ) (p : ℂ → Matrix (Fin n) (Fin n) ℂ)
        (ι : RelatorGroup g →* SL(2, ℝ)), IsSmoothRepCurve γ → (γ 0).toModuli ∈ O z →
        (∀ x, ι (PresentedGroup.of x) = markedGenerator (h z) x) → IsCutoff ι χ →
        IsAffineSection (h z) (γ 0) (fun x => velocity γ (FreeGroup.of x)) p →
        β z (γ 0).toModuli (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n))) = conj (higgsPairing χ (B z (γ 0)) p)) :
    letI := Q.charted
    ∃ f : T × ℝ → ℂ, ContDiffOn ℝ ∞ f (W ×ˢ univ) ∧
      ∀ z ∈ W, ∀ (γ' : ℝ → IrreducibleRep g n d) (t : ℝ), (∀ᶠ s in 𝓝 t, (γ' s).1 = γ s) →
        f (z, t) = β z (γ' t).toModuli
          (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun s => (γ' s).toModuli) t (1 : ℝ) :
            EuclideanSpace ℝ (Fin (moduliDim g n))) := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  rcases isEmpty_or_nonempty (IrreducibleRep g n d) with h0 | ⟨⟨ρ₀⟩⟩
  · exact ⟨0, contDiffOn_const, fun _ _ γ' => (h0.false (γ' 0)).elim⟩
  have hS : IsSurfaceFamily h (fun _ => ρ₀) W := ⟨hW, hh, hs, fun _ _ => isSmoothFamilyAt_const _ _⟩
  obtain ⟨f, hf, hfp⟩ := exists_contDiffOn_dualPairing (P := T × ℝ) (U := W ×ˢ univ)
    (ι := fun q => markingHom (h q.1)) (R := fun q => varietyAdjoint (γ q.2))
    (c := fun q => surfaceCocycle (curveVelocity γ q.2))
    (b := fun q x => traceDual n (b q.1 q.2 x)) (hW.prod isOpen_univ)
    (fun q hq => isProperCocompact_markingHom hg (hh _ hq.1))
    (fun q hq δ i j => (hS.contDiffAt_markingHom hg hq.1 δ i j).comp q contDiffAt_fst)
    (fun q _ δ => (hγ.contDiff_surfaceCocycle δ).contDiffAt.comp q contDiffAt_snd)
    (fun q _ => hγ.surfaceCocycle_mul q.2)
    (((traceDual n).restrictScalars ℝ).contDiff.comp_contDiffOn hbs)
    (fun q hq => (hb _ hq.1 q.2).isFlatDualForm hg (hh _ hq.1))
  refine ⟨fun q => conj ((π : ℂ)⁻¹ * f q), conjCLE.contDiff.comp_contDiffOn
    (contDiffOn_const.mul hf), fun z hz γ' t hγ' => ?_⟩
  have hF : ∀ᶠ s in 𝓝 t, IsSmoothFamilyAt 𝓘(ℝ, ℝ) γ' s := by
    filter_upwards [hγ'.eventually_nhds] with s hs x i j
    exact ((hγ x i j).contDiffAt.congr_of_eventuallyEq
      (hs.mono fun r hr => by simp [IrreducibleRep.holonomy, hr])).contMDiffAt
  obtain ⟨c, rfl, hcd, hcs⟩ := exists_curve_of_isSmoothFamilyAt hF 1
  have hd := (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff (by omega)
    hF.self_of_nhds).mdifferentiableAt (by simp)
  have h1 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => A 1)
    (mfderiv_comp (I := 𝓘(ℝ)) (0 : ℝ) hd hcd.differentiableAt.mdifferentiableAt)
  have h2 : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) c 0 (1 : ℝ) : ℝ) = 1 :=
    (congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) mfderiv_eq_fderiv).trans
      (fderiv_apply_one_eq_deriv.trans hcd.deriv)
  have hw : ∀ᶠ s in 𝓝 0, ∀ w, (γ' (c s)).holonomy w = wordHom (γ (c s)) w :=
    (hcd.continuousAt.eventually hγ').mono fun s hs w => by rw [← hs]; rfl
  have hv : ∀ w, velocity (fun s => γ' (c s)) w = curveVelocity γ (c 0) w := fun w => by
    have e : HasDerivAt (fun s => (γ' (c s)).holonomy w)
        (fderiv ℝ (fun s => wordHom (γ s) w) (c 0) 1) 0 :=
      (((hγ.contDiff_wordHom w).differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0
        hcd).congr_of_eventuallyEq (hw.mono fun s hs => hs w)
    have e1 : ∀ i j, deriv (fun s => (γ' (c s)).holonomy w i j) 0 =
        fderiv ℝ (fun s => wordHom (γ s) w) (c 0) 1 i j := fun i j =>
      ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 e).deriv
    simp only [velocity, e1, hw.self_of_nhds, curveVelocity, variation, wordHom_inv]
    rfl
  have hpc := isProperCocompact_markingHom hg (hh z hz)
  obtain ⟨χ, hχ⟩ := exists_isCutoff hpc
  obtain ⟨p, hp, hps, -⟩ := exists_harmonic_equivariant hpc (hγ.surfaceCocycle_mul (c 0))
  have h3 := hfp (z, c 0) ⟨hz, mem_univ _⟩ χ p hχ hp hps
  obtain ⟨h4, h5⟩ := hO z hz (γ' (c 0)) (c 0) hγ'.self_of_nhds
  have h6 := hβ z hz (fun s => γ' (c s)) χ (fun x => matCLM n (p x)) (markingHom (h z)) hcs h4
    (markingHom_of hg (hh z hz)) hχ ⟨?_, fun x y hy => ?_⟩
  · refine Eq.trans ?_ (h6.symm.trans (congrArg (β z (γ' (c 0)).toModuli) (h1.trans
      (congrArg (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun s => (γ' s).toModuli) (c 0)) h2))))
    refine congrArg conj (congrArg ((π : ℂ)⁻¹ * ·) (h3.symm.trans
      (integral_congr_ae (Eventually.of_forall fun x => ?_))))
    by_cases hx : x ∈ upperHalfPlaneSet
    · beta_reduce
      rw [h5 hx, (dz_clm (matCLM n) ((hps.differentiableOn (by simp)).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hx))).2]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport fun hn => hx (hχ.tsupport_subset hn)]
  · exact ((matCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn hps
  · have h7 := hp (PresentedGroup.mk _ (FreeGroup.of x)) y hy
    obtain ⟨A, hA⟩ := toVec.surjective (p y)
    rw [hγ.surfaceCocycle_mk, ← hA, varietyAdjoint_mk, ← map_add] at h7
    beta_reduce
    rw [← markingHom_of hg (hh z hz), hv, hw.self_of_nhds, ← hA]
    exact congrArg toVec.symm h7

end FurtherTheory.Faithful
