/-
Isomorphic bundles over a closed three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Transfers
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Signs

/-!
# Isomorphic bundles over a closed three-orbifold

An isomorphism of quaternionic bundles over a closed three-orbifold is an isomorphism of the forms
over the cylinders. It carries the critical connections along, when the perturbations of the
Chern-Simons functions have the same values at corresponding connections.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_isomorphism`: the isomorphism of the
  forms.
-/

open scoped Quaternion
open Set
open FurtherProofs.InstantonKnot (ImaginaryForm consForm formMap_one_apply imaginaryPair toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.QuaternionBundle.IsTurn

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} {F F' : QuaternionBundle T}
  {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Gauge transformations correspond. -/
private theorem mem_gaugeGroup (h : F'.IsTurn F U c) {u : X → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) :
    (fun x => (U x).symm (u x)) ∈ F'.gaugeGroup :=
  ⟨MetricBundle.isSmooth_iff.2 fun x => h.isBundleMap.isSmoothAt_comp (x := x) trivial
    (hu.1.isSmoothAt _), fun x => by simp [hu.2]⟩

/-- The gauge transformations which correspond. -/
private def gauge (h : F'.IsTurn F U c) : F.gaugeGroup ≃ F'.gaugeGroup where
  toFun u := ⟨_, h.mem_gaugeGroup u.2⟩
  invFun u := ⟨_, h.symm.mem_gaugeGroup u.2⟩
  left_inv _ := Subtype.ext (funext fun x => (U x).apply_symm_apply _)
  right_inv _ := Subtype.ext (funext fun x => (U x).symm_apply_apply _)

/-- The image of a section and a one-form. -/
private def pair (h : F'.IsTurn F U c) (v : SmoothSection F.imaginaryPairs) :
    SmoothSection F'.imaginaryPairs :=
  .mk F'.imaginaryPairs (fun x => ⟨WithLp.toLp 2 ((U x).symm (v x).1.fst,
    WithLp.toLp 2 fun i => (U x).symm ((v x).1.snd i)), by
      have h1 (q : ℍ[ℝ]) (hq : q.re = 0) : ((U x).symm q).re = 0 :=
        (InstantonKnot.re_apply_of_map_mul (h.symm_mul x) q).trans hq
      exact ⟨h1 _ (v x).2.1, fun i => h1 _ ((v x).2.2 i)⟩⟩) <| by
    have h1 := h.isConnection_formMap (isConnection_snd v)
    refine isSmooth_imaginaryPairs.2 ⟨MetricBundle.isSmooth_iff.2 fun x =>
      h.isBundleMap.isSmoothAt_comp (mem_univ x)
        ((isSmooth_imaginaryPairs.1 v.isSmooth).1.isSmoothAt x), ?_⟩
    convert h1.1 using 2 with x
    exact PiLp.ext fun i => (formMap_one_apply _ _ i).symm

omit [I.Boundaryless] in
/-- The components of the image of a form over the cylinder. -/
private theorem imaginaryPair_variation (h : F'.IsTurn F U c) [CompactSpace X] (p : ℝ × X)
    (q : ImaginaryForm 4) :
    (imaginaryPair (h.cylinder.variation p q)).1.fst = (U p.2).symm (imaginaryPair q).1.fst ∧
      ∀ i, (imaginaryPair (h.cylinder.variation p q)).1.snd i =
        (U p.2).symm ((imaginaryPair q).1.snd i) := by
  have h1 (a : ImaginaryForm 4) : consForm 3 ℍ[ℝ] (imaginaryPair a).1 = toForm a :=
    (consForm 3 ℍ[ℝ]).apply_symm_apply _
  have h2 (i : Fin 4) : consForm 3 ℍ[ℝ] (imaginaryPair (h.cylinder.variation p q)).1 i =
      (U p.2).symm (consForm 3 ℍ[ℝ] (imaginaryPair q).1 i) := by
    rw [h1, h1, h.cylinder.toForm_variation, formMap_one_apply]
  exact ⟨h2 0, fun i => h2 i.succ⟩

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The isometry of the pairs of sections and one-forms. -/
private theorem exists_pairIsometry (h : F'.IsTurn F U c) :
    ∃ Φ : SmoothSection F.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection F'.imaginaryPairs, ∀ v x q,
      v x = imaginaryPair q → Φ v x = imaginaryPair (h.cylinder.variation (0, x) q) := by
  have h2 {G : QuaternionBundle T} (u v : SmoothSection G.imaginaryPairs)
      (hf : ∀ x, (u x).1.fst = (v x).1.fst) (ha : ∀ x i, (u x).1.snd i = (v x).1.snd i) : u = v :=
    DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <|
      Prod.ext (hf x) (PiLp.ext (ha x))
  have h3 (u : SmoothSection F.imaginaryPairs) : ‖h.pair u‖ = ‖u‖ := by
    have h4 (x : X) : ‖h.pair u x‖ = ‖u x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [Submodule.coe_norm, Submodule.coe_norm, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact congrArg₂ (· + ·) (congrArg (· ^ 2) ((U x).symm.norm_map _))
        (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ((U x).symm.norm_map _))
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
      SmoothSection.inner_def]
    simp only [real_inner_self_eq_norm_sq, h4]
  refine ⟨{
    toFun := h.pair
    invFun := h.symm.pair
    map_add' := fun u v => h2 _ _ (fun x => map_add _ _ _) fun x i => map_add _ _ _
    map_smul' := fun c u => h2 _ _ (fun x => map_smul (U x).symm c _) fun x i =>
      map_smul (U x).symm c _
    left_inv := fun u => h2 _ _ (fun x => (U x).apply_symm_apply _) fun x i =>
      (U x).apply_symm_apply _
    right_inv := fun u => h2 _ _ (fun x => (U x).symm_apply_apply _) fun x i =>
      (U x).symm_apply_apply _
    norm_map' := h3 }, fun v x q hq => ?_⟩
  have h5 := h.imaginaryPair_variation (0, x) q
  rw [← hq] at h5
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h5.1.symm (PiLp.ext fun i => (h5.2 i).symm)))

end Pairs

/-- The connections which correspond. -/
private theorem isomorphism_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M]
    [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F F' : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}
    {h : F'.IsTurn F U b} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ}
    (hP : h.IsImage P P') {A A' : M → FormSpace} (hA : h.carry A = A') :
    hP.transfer.isomorphism.field A = A' := hA

open SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {B : QuaternionBundle N.frame}
  {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : B.IsTurn N.bundle U b) {P : SliceTerm B}
  (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A)

private theorem isStatic : IsStatic (N' := N.withBundle B P) (h.isImage_family hP (Λ := Unit)
    (f := fun _ _ => ()) (f' := fun _ _ => ()) fun _ _ => rfl).transfer id fun y => (U y).symm :=
  ⟨h.symm_mul, fun _ => rfl, h.cylinder.toForm_variation, fun _ _ => rfl⟩

/-- **The isomorphism of the slices** which an isomorphism of bundles gives. -/
theorem exists_isomorphism : ∃ Ψ : N.Isomorphism (N.withBundle B P),
    Ψ.jets = (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.jets ∧
    Ψ.values = (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.values () ∧ ∀ A, (Ψ.critical A).1 = h.carry A.1 := by
  obtain ⟨Φ, hΦ⟩ := h.exists_pairIsometry
  exact (h.isStatic hP).exists_isomorphism (Φ := Φ) hΦ (c := h.carry)
    (fun A => isomorphism_field _ (funext fun p => h.carry_eq_liftForm_iff.2 rfl))
    (fun A => h.isConnection_carry.2) (fun A => (h.isCritical_carry hP).symm) (g := h.gauge)
    (fun _ _ => rfl) fun u A => (h.gaugeTransform_carry (u⁻¹).2 (fun x =>
      (InstantonKnot.map_inv_of_map_mul (h.symm_mul x) (u.1 x)).symm) A).symm

end FurtherProofs.Orbifold.QuaternionBundle.IsTurn
