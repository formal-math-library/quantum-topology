/-
The twisted operators as an affine family.
-/
import Canon.Lemmas.Gauge.TwistedSignature.Transport
import Canon.Lemmas.SpectralFlow.AffineFamily
import Canon.Lemmas.SpectralFlow.QuaternionicPairs

/-!
# The affine family of twisted operators

A regular realisation of the twisted operators makes them an affine family over the skew
coefficient forms, so that the flow along a segment is a number and a cocycle. Constant maps of
the values that commute with both ends of a segment act on all its eigenspaces.

## Main results

* `Gauge.RegularRealisation.family`: the affine family.
* `Gauge.RegularRealisation.flow_eq_iff`: its flows are the flows along segments.
* `Gauge.IsSegmentFlow.eight_dvd`: segments with two interchanged quaternionic parts.
-/

open scoped Manifold ContDiff
open AffineMap

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The operator of a realisation, up to its value at zero, is linear. -/
def RegularRealisation.linearPart (R : RegularRealisation W g o S) :
    skewCoefficients I M W →ₗ[ℝ] Module.End ℝ S where
  toFun Φ := R.op Φ.1 - R.op 0
  map_add' Φ Ψ := by
    have h := R.op_add_smul Φ.1 Φ.2 Ψ.1 Ψ.2 1
    simp only [one_smul] at h
    simp only [Submodule.coe_add, h]
    abel
  map_smul' c Φ := by
    have h := R.op_add_smul 0 (zero_mem _) Φ.1 Φ.2 c
    simp only [zero_add] at h
    simp only [Submodule.coe_smul, h, RingHom.id_apply, add_sub_cancel_left]

/-- The operators of a realisation as an affine map. -/
def RegularRealisation.model (R : RegularRealisation W g o S) :
    skewCoefficients I M W →ᵃ[ℝ] Module.End ℝ S where
  toFun Φ := R.linearPart Φ + R.op 0
  linear := R.linearPart
  map_vadd' Φ Ψ := by simp only [vadd_eq_add, map_add, add_assoc]

/-- The model at a coefficient form is its operator. -/
theorem RegularRealisation.model_apply (R : RegularRealisation W g o S)
    (Φ : skewCoefficients I M W) : R.model Φ = R.op Φ.1 :=
  sub_add_cancel (R.op Φ.1) (R.op 0)

/-- The twisted operators of skew coefficient forms as an affine family. -/
def RegularRealisation.family (R : RegularRealisation W g o S) :
    SpectralFlow.AffineFamily (skewCoefficients I M W) S
      (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) ×
        ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W)) where
  operator Φ := twistedSignature Φ.1 g o
  model := R.model
  embed := R.embed
  embed_injective := R.injective_embed
  eigenspace_eq Φ μ := by
    rw [R.model_apply]
    exact R.eigenspace_eq Φ.1 Φ.2 μ
  regular Φ := by
    rw [R.model_apply]
    exact R.regularOperator Φ.1 Φ.2
  bounded Φ Ψ := by
    obtain ⟨C₁, h₁⟩ := R.exists_bound Φ.1 Φ.2
    obtain ⟨C₂, h₂⟩ := R.exists_bound Ψ.1 Ψ.2
    refine ⟨C₂ + C₁, fun v => ?_⟩
    rw [R.model_apply, R.model_apply]
    calc _ = ‖(R.op Ψ.1 v - R.op 0 v) - (R.op Φ.1 v - R.op 0 v)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (h₂ v) (h₁ v))
      _ = _ := (add_mul C₂ C₁ _).symm

/-- The segments of the family are segments of coefficients. -/
theorem RegularRealisation.segment_family (R : RegularRealisation W g o S)
    (Φ Ψ : skewCoefficients I M W) :
    R.family.segment Φ Ψ = fun t => twistedSignature
      ((Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) + t • (Ψ.1 - Φ.1)) g o := by
  funext t
  refine congrArg (fun Θ => twistedSignature Θ g o) ?_
  rw [lineMap_apply_module', Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, add_comm]

/-- The flow of the family is the flow along the segment of coefficients. -/
theorem RegularRealisation.flow_eq_iff (R : RegularRealisation W g o S)
    {Φ Ψ : skewCoefficients I M W} {n : ℤ} :
    R.family.flow Φ Ψ = n ↔ IsSegmentFlow g o Φ.1 Ψ.1 n := by
  have h := R.family.isSpectralFlow_flow Φ Ψ
  rw [R.segment_family] at h
  exact ⟨fun e => e ▸ h, fun hn => h.unique hn⟩

/-- A smooth field of invertible maps that turns the ends of one segment into those of another
keeps the flow. -/
theorem RegularRealisation.flow_eq_of_turns (R : RegularRealisation W g o S) (L P : M → W →L[ℝ] W)
    (hL : ContMDiff I 𝓘(ℝ, W →L[ℝ] W) ∞ L) (hP : ContMDiff I 𝓘(ℝ, W →L[ℝ] W) ∞ P)
    (hPL : ∀ x w, P x (L x w) = w) (hLP : ∀ x w, L x (P x w) = w)
    (Φ Ψ Φ' Ψ' : skewCoefficients I M W) (hΦ : Turns L Φ.1 Φ'.1) (hΨ : Turns L Ψ.1 Ψ'.1) :
    R.family.flow Φ' Ψ' = R.family.flow Φ Ψ :=
  R.flow_eq_iff.mpr ((R.flow_eq_iff.mp rfl).compForm hL hP hPL hLP hΦ hΨ)

/-- **Two interchanged quaternionic parts.** If two anticommuting constant complex structures, an
involution commuting with them and a complex structure anticommuting with the involution commute
with the coefficients at both ends of a segment, eight divides its flow. -/
theorem IsSegmentFlow.eight_dvd (J K P τ : W →L[ℝ] W) (hJ : ∀ w, J (J w) = -w)
    (hK : ∀ w, K (K w) = -w) (hJK : ∀ w, K (J w) = -J (K w)) (hP : ∀ w, P (P w) = w)
    (hτ : ∀ w, τ (τ w) = -w) (hPJ : ∀ w, P (J w) = J (P w)) (hPK : ∀ w, P (K w) = K (P w))
    (hτP : ∀ w, τ (P w) = -P (τ w))
    {Φ Ψ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : ∀ R ∈ [J, K, P, τ], ∀ x v w, Φ x v (R w) = R (Φ x v w))
    (hΨ : ∀ R ∈ [J, K, P, τ], ∀ x v w, Ψ x v (R w) = R (Ψ x v w))
    {n : ℤ} (h : IsSegmentFlow g o Φ Ψ n) : (8 : ℤ) ∣ n := by
  have hturn : ∀ (T : W →L[ℝ] W) (Θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)),
      (∀ x v w, Θ x v (T w) = T (Θ x v w)) → Turns (fun _ : M => T) Θ Θ := fun T Θ hT x v w => by
    rw [mfderiv_const]
    exact (add_zero _).trans (hT x ![v] w)
  have hmap : ∀ T ∈ [J, K, P, τ], ∀ T' : W →L[ℝ] W, (∀ w, T' (T w) = w) → ∀ (t : ℝ) μ,
      (SpectralFlow.eigenspace (twistedSignature (Φ + t • (Ψ - Φ)) g o) μ).map
          ((Gauge.compForm (I := I) (fun _ : M => T) 1).prodMap
            (Gauge.compForm (I := I) (fun _ : M => T) 3)) ≤
        SpectralFlow.eigenspace (twistedSignature (Φ + t • (Ψ - Φ)) g o) μ :=
    fun T hT T' hT' t μ => ((hturn T Φ (hΦ T hT)).segment (hturn T Ψ (hΨ T hT)) t).map_eigenspace_le
      (P := fun _ => T') contMDiff_const contMDiff_const (fun _ => hT') μ
  let L : (W →L[ℝ] W) → Module.End ℝ (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) ×
      ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W)) := fun T =>
    (Gauge.compForm (I := I) (fun _ : M => T) 1).prodMap
      (Gauge.compForm (I := I) (fun _ : M => T) 3)
  refine SpectralFlow.IsSpectralFlow.eight_dvd_of_map_le (L J) (L K) (L P) (L τ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  rotate_right
  · intro R hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl
    exacts [hmap J (by simp) (-J) fun w => by simp [hJ],
      hmap K (by simp) (-K) fun w => by simp [hK], hmap P (by simp) P hP,
      hmap τ (by simp) (-τ) fun w => by simp [hτ]]
  all_goals
    refine LinearMap.ext fun q => Prod.ext ?_ ?_ <;> funext x <;> ext v
  exacts [hJ _, hJ _, hK _, hK _, hJK _, hJK _, hP _, hP _, hτ _, hτ _, hPJ _, hPJ _, hPK _,
    hPK _, hτP _, hτP _]

end Gauge

end
