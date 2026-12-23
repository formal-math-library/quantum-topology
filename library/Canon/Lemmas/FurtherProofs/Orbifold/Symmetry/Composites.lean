/-
Composites of automorphisms of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.GapTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Bordism
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Derivatives

/-!
# Composites of automorphisms

The covariant derivatives of sections determine a connection.  So automorphisms of a bundle over an
orbifold which agree carry connections to the same connections, and gauge transformations carry them
to their transforms.  If the composites of the automorphisms `U` are among them, up to gauge
transformations, then the connections which correspond to one connection are closed under the
automorphisms, up to gauge equivalence.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.carry_eq`: automorphisms which agree.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.gaugeTransform_eq_carry`: automorphisms which
  are gauge transformations.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.carry_gaugeTransform`: automorphisms which differ
  by a gauge transformation.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.isGaugeEquivalent_carry_carry`,
  `FurtherProofs.Orbifold.QuaternionBundle.AreClosed.isGaugeEquivalent`: composites.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B C : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

variable (F) in
/-- The isomorphisms `Θ` of the fibres carry the connection `B` to the connection `A`. -/
private def Carries (Θ : M → ℍ[ℝ] → ℍ[ℝ]) (A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∀ f, F.IsSmooth f → F.IsSmooth (fun x => Θ x (f x)) ∧
    ∀ x i, Θ x (F.covForm B f x i) = F.covForm A (fun y => Θ y (f y)) x i

omit [I.Boundaryless] in
/-- Composites. -/
private theorem Carries.comp {Θ Θ' : M → ℍ[ℝ] → ℍ[ℝ]} (h : F.Carries Θ A B)
    (h' : F.Carries Θ' B C) : F.Carries (fun x q => Θ x (Θ' x q)) A C := fun f hf => by
  obtain ⟨h1, h2⟩ := h' f hf
  exact ⟨(h _ h1).1, fun x i => (congrArg (Θ x) (h2 x i)).trans ((h _ h1).2 x i)⟩

/-- Automorphisms. -/
private theorem IsTurn.carries {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F.IsTurn F U b)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.Carries (fun x => U x) A (h.carry A) := fun f hf => by
  have h1 : F.IsSmooth fun x => U x (f x) := MetricBundle.isSmooth_iff.2 fun x =>
    h.symm.isBundleMap.isSmoothAt_comp (mem_univ x) (hf.isSmoothAt x)
  refine ⟨h1, fun x i => ?_⟩
  have h2 := h.covForm_carry A (h1.isDiffAt x) i
  simp only [LinearIsometryEquiv.symm_apply_apply] at h2
  exact (congrArg (U x) h2).trans ((U x).apply_symm_apply _)

/-- Gauge transformations. -/
private theorem carries_gaugeTransform {v : M → ℍ[ℝ]} (hv : v ∈ F.gaugeGroup)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.Carries (fun x q => v x * q * (v x)⁻¹) A (F.gaugeTransform v A) := fun f hf => by
  have h1 : F.IsSmooth fun x => v x * f x * (v x)⁻¹ :=
    isSmooth_mul (isSmooth_mul hv.1 hf) (inv_mem_gaugeGroup hv).1
  refine ⟨h1, fun x i => ?_⟩
  have h0 := ne_zero_of_mem_gaugeGroup hv
  have h2 := covForm_gaugeTransform (A := A) (hv.1.isSmoothAt x) (h0 x) (h1.isDiffAt x) i
  have h3 (y : M) : (v y)⁻¹ * (v y * f y * (v y)⁻¹) * v y = f y := by
    simp [mul_assoc, h0 y]
  simp only [h3] at h2
  rw [h2]
  simp [mul_assoc, h0 x]

variable [T2Space M]

/-- **Covariant derivatives determine connections.** -/
private theorem Carries.eq {Θ : M → ℍ[ℝ] → ℍ[ℝ]} (h : F.Carries Θ A B) (h' : F.Carries Θ A C)
    (hΘ : ∀ x, Function.Injective (Θ x)) (hB : F.IsConnection B) (hC : F.IsConnection C) :
    B = C := by
  refine (isOpenQuotientMap_proj I M).surjective.injective_comp_right
    (InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (F := F.forms.cover) hB.1 hC.1 dense_regular
      fun y hy => ?_)
  show B (proj y) = C (proj y)
  refine PiLp.ext fun i => sub_eq_zero.1
    (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun q => ?_)
  · rw [Quaternion.re_sub, hB.2, hC.2, sub_zero]
  obtain ⟨f, hf, h1⟩ := F.exists_read_eventuallyEq hy (T.cover.mem_source_index y)
    (F.cover.turn (T.cover.index y) y q)
  have h2 : f (proj y) = q := (F.cover.turn _ y).injective h1.self_of_nhds
  have h3 := hΘ _ (((h f hf).2 (proj y) i).trans ((h' f hf).2 (proj y) i).symm)
  rw [covForm_apply, covForm_apply, add_right_inj, h2, Ring.lie_def, Ring.lie_def] at h3
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, sub_eq_zero]
  exact h3

section

variable {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {h : F.IsTurn F U b}

/-- **Automorphisms which agree** carry connections to the same connections. -/
theorem IsTurn.carry_eq (h : F.IsTurn F U b) {b' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h' : F.IsTurn F U b') (hA : F.IsConnection A) : h.carry A = h'.carry A :=
  (h.carries A).eq (h'.carries A) (fun x => (U x).injective) (h.isConnection_carry.2 hA)
    (h'.isConnection_carry.2 hA)

/-- **Automorphisms which are gauge transformations** carry connections to their transforms. -/
theorem IsTurn.gaugeTransform_eq_carry (h : F.IsTurn F U b) {v : M → ℍ[ℝ]} (hv : v ∈ F.gaugeGroup)
    (hvU : ∀ x q, (U x).symm q = (v x)⁻¹ * q * v x) (hA : F.IsConnection A) :
    F.gaugeTransform v A = h.carry A := by
  have h0 := ne_zero_of_mem_gaugeGroup hv
  have h1 : (fun x => ⇑(U x)) = fun x q => v x * q * (v x)⁻¹ := funext₂ fun x q =>
    (eq_mul_inv_iff_mul_eq₀ (h0 x)).2 ((inv_mul_eq_iff_eq_mul₀ (h0 x)).1 (by
      rw [← mul_assoc, ← hvU, LinearIsometryEquiv.symm_apply_apply]))
  have h2 : F.Carries (fun x => ⇑(U x)) A (F.gaugeTransform v A) := h1 ▸ carries_gaugeTransform hv A
  exact h2.eq (h.carries A) (fun x => (U x).injective) (hA.gaugeTransform hv)
    (h.isConnection_carry.2 hA)

/-- Automorphisms which are gauge transformations carry connections to equivalent ones. -/
theorem IsTurn.IsInner.isGaugeEquivalent (hi : h.IsInner) (hA : F.IsConnection A) :
    F.IsGaugeEquivalent A (h.carry A) :=
  let ⟨v, hv, hvU⟩ := hi
  ⟨v, hv, h.gaugeTransform_eq_carry hv hvU hA⟩

end

/-- **Automorphisms which differ by a gauge transformation** carry a connection and its transform to
the same connection. -/
theorem IsTurn.carry_gaugeTransform {U U' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b b' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F.IsTurn F U b) (h' : F.IsTurn F U' b')
    {v : M → ℍ[ℝ]} (hv : v ∈ F.gaugeGroup) (hvU : ∀ x q, U x q = v x * U' x q * (v x)⁻¹)
    (hA : F.IsConnection A) : h'.carry (F.gaugeTransform v A) = h.carry A := by
  refine Carries.eq (Θ := fun x q => U x q) ?_ (h.carries A) (fun x => (U x).injective)
    (h'.isConnection_carry.2 (hA.gaugeTransform hv)) (h.isConnection_carry.2 hA)
  simp only [hvU]
  exact (carries_gaugeTransform hv A).comp (h'.carries _)

/-- **An automorphism which is a composite** up to a gauge transformation carries connections to
equivalent ones. -/
theorem IsTurn.isGaugeEquivalent_carry_carry {U U' U'' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b b' b'' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F.IsTurn F U b) (h' : F.IsTurn F U' b')
    (h'' : F.IsTurn F U'' b'') {v : M → ℍ[ℝ]} (hv : v ∈ F.gaugeGroup)
    (hvU : ∀ x q, U x (U' x q) = v x * U'' x q * (v x)⁻¹) (hA : F.IsConnection A) :
    F.IsGaugeEquivalent (h''.carry A) (h'.carry (h.carry A)) := by
  have h1 := Carries.eq (Θ := fun x q => U x (U' x q)) (by
    simp only [hvU]
    exact (carries_gaugeTransform hv A).comp (h''.carries _)) ((h.carries A).comp (h'.carries _))
      (fun x => (U x).injective.comp (U' x).injective)
      (h''.isConnection_carry.2 (hA.gaugeTransform hv))
      (h'.isConnection_carry.2 (h.isConnection_carry.2 hA))
  rw [← h1, h''.isGaugeEquivalent_carry]
  exact ⟨v, hv, rfl⟩

variable {Γ : Type*} {U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : Γ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Composites** of the automorphisms carry a connection to an equivalent one, or one of the
automorphisms does. -/
theorem AreClosed.isGaugeEquivalent (hU : F.AreClosed U) (h : ∀ g, F.IsTurn F (U g) (b g))
    (g g' : Γ) : (∀ A, F.IsConnection A → F.IsGaugeEquivalent A ((h g').carry ((h g).carry A))) ∨
      ∃ k, ∀ A, F.IsConnection A →
        F.IsGaugeEquivalent ((h k).carry A) ((h g').carry ((h g).carry A)) := by
  obtain ⟨v, hv, hvU⟩ := hU g g'
  refine hvU.imp (fun hvU A hA => ⟨v, hv, ?_⟩) (.imp fun k hvU A hA =>
    (h g).isGaugeEquivalent_carry_carry (h g') (h k) hv hvU hA)
  exact Carries.eq (Θ := fun x q => U g x (U g' x q)) (by
    simp only [hvU]
    exact carries_gaugeTransform hv A) (((h g).carries A).comp ((h g').carries _))
      (fun x => (U g x).injective.comp (U g' x).injective) (hA.gaugeTransform hv)
      ((h g').isConnection_carry.2 ((h g).isConnection_carry.2 hA))

end FurtherProofs.Orbifold.QuaternionBundle
