/-
Isomorphisms of the bundles of two model connections over a cobordism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RemovableSet
import Canon.Lemmas.FurtherProofs.SingularCobordism.Gauge

/-!
# Isomorphisms of bundles over a cobordism

Two model connections over `ℝ × S³` for a surface and a sheet give two bundles over the same
orbifold, which are trivial over the complement of the surface and the sheet.  An isomorphism of the
bundles is there the conjugation by unit quaternions.  If these can be chosen smoothly, then
connections which it carries to each other are gauge equivalent over the complement.  Conversely, a
gauge transformation over the complement, which carries a connection on one bundle to a connection
on the other, extends to an isomorphism of the bundles, because the surface and the sheet are thin.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.mem_cobordismGaugeOrbit_of_isBundleMap`
* `FurtherProofs.Orbifold.IsCobordism.exists_isBundleMap_of_mem_cobordismGaugeOrbit`
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Set Filter
open FurtherProofs.InstantonKnot (component readPath readPath_add formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.IsCobordism

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T₁ T₂ : MetricFrame I X 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {M₁ M₂ A₁ A₂ : PairPath} {F₁ : QuaternionBundle T₁}
  {F₂ : QuaternionBundle T₂} {r : X → ℝ × ℍ[ℝ]} {a₁ a₂ b : X → FormSpace} {x : X}
  {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {u : X → ℍ[ℝ]} {O : Set X} {hO : IsOpen O}

/-- **Constants over the complement** are smooth sections, and the model connection gives their
derivatives. -/
theorem isSmoothAt_const {T : MetricFrame I X 4} {M : PairPath} {F : QuaternionBundle T}
    (h : IsCobordism W G M R F r) (hx : (r x).2 ∈ W (r x).1) (q : ℍ[ℝ]) :
    F.IsSmoothAt (fun _ => q) x ∧ ∀ i, F.deriv i (fun _ => q) x = ⁅readPath R r M x i, q⁆ := by
  have hx' : ((r ∘ proj) (lift x : Cover I X)).2 ∈ W ((r ∘ proj) (lift x : Cover I X)).1 := by
    rwa [Function.comp_apply, proj_lift]
  obtain ⟨k, hk, h1⟩ := h.isReading.exists_gauge hx'
  refine ⟨(InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
    ((contMDiffAt_const (c := q)).congr_of_eventuallyEq ?_), fun i => ?_⟩
  · filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 q
  · refine ((h.isReading.isDiffAt_and_deriv_eq hx' mdifferentiableAt_const).2 i).trans ?_
    rw [Manifold.frameDeriv, mfderiv_const, readPath, readPath, Function.comp_apply, proj_lift]
    exact zero_add _

/-- The complement of surface and sheet is open in the orbifold. -/
theorem isOpen_complement {T : MetricFrame I X 4} {M : PairPath} {F : QuaternionBundle T}
    (h : IsCobordism W G M R F r) : IsOpen {x | (r x).2 ∈ W (r x).1} := by
  simpa [h.norm_eq_one] using h.isReading.isOpen.preimage h.continuous

/-- **Smooth sections over the complement** are smooth functions. -/
theorem isSmoothAt_iff {T : MetricFrame I X 4} {M : PairPath} {F : QuaternionBundle T}
    (h : IsCobordism W G M R F r) {y : Cover I X} (hy : (r (proj y)).2 ∈ W (r (proj y)).1)
    {φ : Cover I X → ℍ[ℝ]} : F.onCover.IsSmoothAt φ y ↔ ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ φ y := by
  obtain ⟨k, hk, h1⟩ := h.isReading.exists_gauge hy
  have h2 : F.onCover.read k φ =ᶠ[𝓝 y] φ := by
    filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _
  exact (InstantonKnot.MetricBundle.isSmoothAt_iff hk).trans
    ⟨fun h => h.congr_of_eventuallyEq h2.symm, fun h => h.congr_of_eventuallyEq h2⟩

variable [I.Boundaryless]

/-- The difference of two model connections over an open part of the complement, for an isomorphism
of the bundles which is a conjugation there. -/
theorem formMap_add_eq (h₁ : IsCobordism W G M₁ R F₁ r) (h₂ : IsCobordism W G M₂ R F₂ r)
    (hU : F₁.IsBundleMap F₂ ((OpenPartialHomeomorph.refl X).restrOpen O hO) U (fun _ => 1) b)
    (hOW : ∀ x ∈ O, (r x).2 ∈ W (r x).1) (hu : ∀ x ∈ O, F₁.IsSmoothAt u x ∧ ‖u x‖ = 1)
    (hUu : ∀ x ∈ O, ∀ q, U x q = (u x)⁻¹ * q * u x) (a : X → FormSpace) (hx : x ∈ O) :
    formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (F₁.gaugeTransform u a x - readPath R r (M₂ - M₁) x) + b x = a x := by
  have h0 {y : X} (hy : y ∈ O) : u y ≠ 0 := norm_ne_zero_iff.1 (by simp [hu y hy])
  have hUs {y : X} (hy : y ∈ O) (q : ℍ[ℝ]) : (U y).symm q = u y * q * (u y)⁻¹ := by
    rw [LinearIsometryEquiv.symm_apply_eq, hUu y hy]
    simp [mul_assoc, h0 hy]
  have hre {M : PairPath} {T : MetricFrame I X 4} {F : QuaternionBundle T}
      (h : IsCobordism W G M R F r) (i : Fin 4) : (readPath R r M x i).re = 0 :=
    InstantonKnot.QuaternionBundle.re_sum_eq_zero fun ν => by simp [h.re_eq_zero ν (hOW x hx)]
  have h4 : readPath R r (M₂ - M₁) x = readPath R r M₂ x - readPath R r M₁ x := by
    rw [eq_sub_iff_add_eq, ← readPath_add, sub_add_cancel]
  refine PiLp.ext fun i => ?_
  set p := u x
  set d := F₁.deriv i u x
  set δ := readPath R r (M₂ - M₁) x i
  -- the difference of the connections commutes with all quaternions
  have key : p⁻¹ * d - δ + p⁻¹ * b x i * p = 0 := by
    refine InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun q => ?_
    · have h5 := ((QuaternionBundle.isConnection_zero (F := F₁)).isSmoothAt_gaugeTransform
        (eventually_of_mem (hO.mem_nhds hx) hu)).2 i
      rw [QuaternionBundle.gaugeTransform_apply, Pi.zero_apply, PiLp.zero_apply, mul_zero, zero_mul,
        zero_add] at h5
      have h6 : (p⁻¹ * b x i * p).re = 0 := by
        rw [← hUu x hx, InstantonKnot.re_apply_of_map_mul (hU.map_mul x), hU.re_eq_zero]
      rw [Quaternion.re_add, Quaternion.re_sub, h5, h6, show δ = _ from congrArg (· i) h4,
        PiLp.sub_apply, Quaternion.re_sub, hre h₁, hre h₂]
      norm_num
    · obtain ⟨h5, h6⟩ := isSmoothAt_const h₁ (hOW x hx) q
      obtain ⟨h7, h8⟩ := isSmoothAt_const h₂ (hOW x hx) q
      have h9 := QuaternionBundle.deriv_mul (i := i) (hu x hx).1.isDiffAt h5.isDiffAt
      have h10 := QuaternionBundle.deriv_mul (i := i) (f := fun y => (U y).symm q)
        (hU.isSmoothAt_comp ⟨mem_univ x, hx⟩ h7).isDiffAt (hu x hx).1.isDiffAt
      have h11 : (fun y => (U y).symm q * u y) =ᶠ[𝓝 x] fun y => u y * q := by
        filter_upwards [hO.mem_nhds hx] with y hy
        rw [hUs hy, inv_mul_cancel_right₀ (h0 hy)]
      have h12 : F₁.deriv i (fun y => (U y).symm q) x = (U x).symm (∑ l,
          (1 : Matrix (Fin 4) (Fin 4) ℝ) i l • F₂.deriv l (fun _ => q) x) -
            ⁅b x i, (U x).symm q⁆ :=
        hU.deriv_comp (φ := fun _ => q) i ⟨mem_univ x, hx⟩ h7.isDiffAt
      rw [MetricBundle.deriv_congr_of_eventuallyEq h11, h9, h12, h6] at h10
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, h8, hUs hx] at h10
      replace h10 := congrArg (p⁻¹ * ·) h10
      simp only [Ring.lie_def, mul_add, mul_sub, sub_mul, mul_assoc, p,
        inv_mul_cancel_left₀ (h0 hx), inv_mul_cancel₀ (h0 hx), mul_one] at h10
      rw [show δ = _ from congrArg (· i) h4, PiLp.sub_apply, Ring.lie_def]
      simp only [p, d, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
      rw [← sub_eq_zero.2 h10]
      abel
  have h5 : F₁.gaugeTransform u a x i - δ = p⁻¹ * (a x i - b x i) * p := by
    rw [QuaternionBundle.gaugeTransform_apply, mul_sub, sub_mul, ← sub_eq_zero, ← key]
    abel
  rw [PiLp.add_apply, formMap_one_apply, PiLp.sub_apply]
  refine (congrArg (· + b x i) ((congrArg (U x).symm h5).trans (hUs hx _))).trans ?_
  simp [p, mul_assoc, h0 hx]

section

variable (h₁ : IsCobordism W G M₁ R F₁ r) (h₂ : IsCobordism W G M₂ R F₂ r)
  (hU : F₁.IsBundleMap F₂ (.refl X) U (fun _ => 1) b)
  (hu : ∀ x, (r x).2 ∈ W (r x).1 → F₁.IsSmoothAt u x ∧ ‖u x‖ = 1)
  (hUu : ∀ x, (r x).2 ∈ W (r x).1 → ∀ q, U x q = (u x)⁻¹ * q * u x)
  (hA₁ : ∀ x, (r x).2 ∈ W (r x).1 → a₁ x = readPath R r (A₁ - M₁) x)
  (hA₂ : ∀ x, (r x).2 ∈ W (r x).1 → a₂ x = readPath R r (A₂ - M₂) x)
  (e : ∀ x, formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a₂ x) + b x = a₁ x)
include h₁ h₂ hU hu hUu hA₂ e

/-- **Isomorphic connections** on the bundles of two model connections are gauge transforms of each
other over the complement, if the isomorphism is a conjugation there. -/
theorem gaugeTransform_eq_of_isBundleMap (hx : (r x).2 ∈ W (r x).1) :
    F₁.gaugeTransform u a₁ x = readPath R r (A₂ - M₁) x := by
  have h3 := add_right_cancel ((formMap_add_eq h₁ h₂ (hU.restrOpen h₁.isOpen_complement)
    (fun _ => id) hu hUu a₁ hx).trans (e x).symm)
  have h4 : F₁.gaugeTransform u a₁ x - readPath R r (M₂ - M₁) x = a₂ x := PiLp.ext fun i =>
    (U x).symm.injective (by simpa only [formMap_one_apply] using congrArg (· i) h3)
  rw [← sub_add_cancel A₂ M₂, add_sub_assoc, readPath_add, ← hA₂ x hx, ← h4, sub_add_cancel]

include hA₁ in
/-- **Isomorphic connections** on the bundles of two model connections are gauge equivalent over the
complement, if the isomorphism is a conjugation there. -/
theorem mem_cobordismGaugeOrbit_of_isBundleMap : A₂ ∈ cobordismGaugeOrbit W A₁ :=
  (h₁.mem_cobordismGaugeOrbit_iff hA₁).2 ⟨u, fun x hx =>
    ⟨hu x hx, gaugeTransform_eq_of_isBundleMap h₁ h₂ hU hu hUu hA₂ e hx⟩⟩

end

/-- **Gauge transformations over an open part of the complement** are isomorphisms of the bundles of
two model connections. -/
theorem exists_isBundleMap_of_isOpen
    (hr : ∀ y : Cover I X, (r (proj y)).2 ∈ W (r (proj y)).1 → y ∈ regular)
    (hT : T₁.IsIdentification T₂ (.refl X)) (h₁ : IsCobordism W G M₁ R F₁ r)
    (h₂ : IsCobordism W G M₂ R F₂ r) (hO : IsOpen O) (hOW : ∀ x ∈ O, (r x).2 ∈ W (r x).1)
    (hu : ∀ x ∈ O, F₁.IsSmoothAt u x ∧ ‖u x‖ = 1) :
    ∃ U b, F₁.IsBundleMap F₂ ((OpenPartialHomeomorph.refl X).restrOpen O hO) U (fun _ => 1) b ∧
      ∀ x ∈ O, ∀ q, U x q = (u x)⁻¹ * q * u x := by
  classical
  have hw (x : X) : ‖if x ∈ O then u x else 1‖ = 1 := by
    split_ifs with hx
    exacts [(hu x hx).2, norm_one]
  choose V hV using fun x => exists_forall_eq_mul_mul_inv (hw x)
  have hVu {x : X} (hx : x ∈ O) (q : ℍ[ℝ]) : V x q = u x * q * (u x)⁻¹ := by rw [hV, if_pos hx]
  have h0 {x : X} (hx : x ∈ O) : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hu x hx).2])
  have h3 (x : X) (p q : ℍ[ℝ]) : (V x).symm (p * q) = (V x).symm p * (V x).symm q := by
    have h4 (p q : ℍ[ℝ]) : V x (p * q) = V x p * V x q := by
      simp only [hV, mul_assoc,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.1 ((hw x).trans_ne one_ne_zero))]
    exact (V x).injective (by simp [h4])
  obtain ⟨U, b, hU, hUV⟩ := (hT.restrOpen hO).exists_isBundleMap (F := F₂)
    (F' := F₁) (U := fun x => (V x).symm) h3 fun x hx => ⟨_, fun y => (V (proj y)).symm,
      (isLift_refl x).restrOpen hO hx.2,
      InstantonKnot.MetricBundle.isCovered_of_forall fun φ y hy hφ => by
        have h4 : F₁.onCover.IsSmoothAt (u ∘ proj) y :=
          MetricBundle.isSmoothAt_proj.1 (hu _ hy.2).1
        refine (InstantonKnot.QuaternionBundle.isSmoothAt_mul
          (InstantonKnot.QuaternionBundle.isSmoothAt_mul h4
            ((isSmoothAt_iff h₁ (hOW _ hy.2)).2 ((isSmoothAt_iff h₂ (hOW _ hy.2)).1 hφ)))
          (InstantonKnot.QuaternionBundle.isSmoothAt_inv h4 (h0 hy.2))).congr_of_eventuallyEq ?_
        filter_upwards [(hO.preimage continuous_proj).mem_nhds hy.2] with z hz
        exact hVu hz _, fun _ _ => rfl⟩
  refine ⟨U, b, hU, fun x hx q => ?_⟩
  rw [hUV x ⟨mem_univ x, hx⟩ (hr _ (by rw [proj_lift]; exact hOW x hx)),
    LinearIsometryEquiv.symm_apply_eq, hVu hx]
  simp [mul_assoc, h0 hx]

/-- **Gauge equivalent connections** on the bundles of two model connections are isomorphic.  Over
the complement the isomorphism is the conjugation with the gauge transformation. -/
theorem exists_isBundleMap_of_mem_cobordismGaugeOrbit [T2Space X]
    (hr : ∀ y : Cover I X, (r (proj y)).2 ∈ W (r (proj y)).1 → y ∈ regular)
    (hT : T₁.IsIdentification T₂ (.refl X)) (h₁ : IsCobordism W G M₁ R F₁ r)
    (h₂ : IsCobordism W G M₂ R F₂ r) (ha₁ : F₁.IsConnection a₁) (ha₂ : F₂.IsConnection a₂)
    (hA₁ : ∀ x, (r x).2 ∈ W (r x).1 → a₁ x = readPath R r (A₁ - M₁) x)
    (hA₂ : ∀ x, (r x).2 ∈ W (r x).1 → a₂ x = readPath R r (A₂ - M₂) x)
    (h : A₂ ∈ cobordismGaugeOrbit W A₁) :
    ∃ U b u, F₁.IsBundleMap F₂ (.refl X) U (fun _ => 1) b ∧
      (∀ x, formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a₂ x) + b x = a₁ x) ∧
        ∀ x, (r x).2 ∈ W (r x).1 →
          (F₁.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ ∀ q, U x q = (u x)⁻¹ * q * u x := by
  obtain ⟨u, hu⟩ := (h₁.mem_cobordismGaugeOrbit_iff hA₁).1 h
  set S := {x : X | (r x).2 ∉ W (r x).1}
  have hS : IsClosed S := isClosed_of_isThin h₁.isThin_complement
  have hu' (x : X) (hx : x ∈ Sᶜ) := (hu x (not_not.1 hx)).1
  obtain ⟨U₁, b₁, hU₁, hU₁u⟩ := exists_isBundleMap_of_isOpen hr hT h₁ h₂ hS.isOpen_compl
    (fun _ => not_not.1) hu'
  obtain ⟨U, b, hU, hUa, hU'⟩ := hU₁.exists_isBundleMap_of_isThin (S := S) hT h₂.isThin_complement
    ha₂ ha₁ fun x hx => by
      refine Eq.trans (congrArg (fun v => formMap 1 ((U₁ x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v + b₁ x) ?_)
        (formMap_add_eq h₁ h₂ hU₁ (fun _ => not_not.1) hu' hU₁u a₁ hx)
      rw [(hu x (not_not.1 hx)).2, hA₂ x (not_not.1 hx), eq_sub_iff_add_eq, ← readPath_add,
        sub_add_sub_cancel]
  exact ⟨U, b, u, hU, hUa, fun x hx => ⟨(hu x hx).1, fun q => by
    rw [hU' x (not_not.2 hx) (hr _ (by rwa [proj_lift])), hU₁u x (not_not.2 hx)]⟩⟩

end FurtherProofs.Orbifold.IsCobordism
