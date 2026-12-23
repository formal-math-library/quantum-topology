/-
The gauge classes of connections over a cobordism of links with an arc and their orbits.
-/
import Canon.Lemmas.InstantonFloer.GaugeClass
import Canon.Lemmas.InstantonFloer.GaugeLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LocalConjugate
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.ThinComplement
import Canon.Lemmas.FurtherProofs.SingularCobordism.Gauge
import Canon.Lemmas.FurtherProofs.SingularCobordism.OfficialForms
import Canon.Lemmas.FurtherProofs.SingularCobordism.SmoothForms
import Canon.Lemmas.FurtherProofs.SingularCobordism.SquareSpaces

/-!
# Gauge classes of connections over a cobordism

The gauge transformations between two spaces of connections over a cobordism are smooth on the
orbifold and respect the limits on the ends.  Every smooth function with values in the unit
quaternions off the surface and the sheet that carries a connection of one space to a connection of
the other is such a gauge transformation.  So the gauge classes are the orbits under all these
functions, cut down to the spaces of connections.

## Main results

* `Supplements.CobordismGauge.mem_gaugeTransformations`: **smooth functions between
  connections are gauge transformations**.
* `Supplements.CobordismGauge.connectionClass_eq`: classes and orbits.
* `Supplements.CobordismGauge.connectionClass_eq_iff`: two connections have the same class when
  they have the same orbit.
-/

open scoped Manifold Quaternion
open SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)
open FurtherProofs.InstantonKnot.QuaternionBundle (conjForm norm_conjForm)
open FurtherProofs.Orbifold (ConeStructure IsCobordism IsStructureOf MetricFrame OrbifoldSpace
  cylinderPoint
  QuaternionBundle)
open FurtherProofs.Orbifold.OrbifoldSpace (Cover proj)

noncomputable section

namespace Supplements.CobordismGauge

variable {S : Set (ℝ × ℍ[ℝ])} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {V : ℝ → Form → Form}
  {A₀ Aₒ Aₒ' A A' B B' : PairPath} {g : ℝ → ℍ[ℝ] → ℍ[ℝ]}

/-- The connections that differ from `A₀` by a form of the orbifold and from `Aₒ` by a smooth form
that decays on the ends. -/
def connectionSpace (S : Set (ℝ × ℍ[ℝ])) (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (_V : ℝ → Form → Form)
    (A₀ Aₒ : PairPath) : Set PairPath :=
  {A | IsOrbifoldForm S W G A₀ (A - A₀) ∧
    (∀ μ, IsSmoothOver W (component (fun t => restrict (W t) (A t - Aₒ t)) μ)) ∧
    IsDecaying W (formNorm G) (fun t => restrict (W t) (A t - Aₒ t))}

/-- The gauge transformations that are smooth on the orbifold and carry the limits of `Aₒ` to those
of `Aₒ'`. -/
def gaugeTransformations (S : Set (ℝ × ℍ[ℝ])) (W : ℝ → Set ℍ[ℝ]) (G : Gram4)
    (A₀ Aₒ' Aₒ : PairPath) : Set (ℝ → ℍ[ℝ] → ℍ[ℝ]) :=
  {g | IsSmoothOver W g ∧ (∀ t, ∀ x ∈ W t, ‖g t x‖ = 1) ∧
    IsOrbifoldForm S W G A₀ (gaugePullback g Aₒ - Aₒ') ∧
    IsDecaying W (formNorm G) (gaugePullback g Aₒ - Aₒ')}

/-- The connections that differ from `A₀` by a form of the orbifold. -/
def orbifoldConnections (S : Set (ℝ × ℍ[ℝ])) (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (A₀ : PairPath) :
    Set PairPath :=
  {A | IsOrbifoldForm S W G A₀ (A - A₀)}

/-- The smooth functions with values in the unit quaternions. -/
def unitFunctions (W : ℝ → Set ℍ[ℝ]) : Set (ℝ → ℍ[ℝ] → ℍ[ℝ]) :=
  {g | IsSmoothOver W g ∧ ∀ t, ∀ x ∈ W t, ‖g t x‖ = 1}

/-- The gauge class of `A` in the spaces of connections that the pairs in `Z` give: the connections
of these spaces to which gauge transformations between the spaces carry `A`.  The limits of `A` may
move. -/
def spaceClass (S : Set (ℝ × ℍ[ℝ])) (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (Z : Set (PairPath × PairPath))
    (A : PairPath) : Set PairPath :=
  {A' | ∃ p ∈ Z, ∃ p' ∈ Z, A ∈ connectionSpace S W G (fun _ => id) p.1 p.2 ∧
    A' ∈ connectionSpace S W G (fun _ => id) p'.1 p'.2 ∧
    ∃ g ∈ gaugeTransformations S W G p'.1 p'.2 p.2,
      ∀ t, restrict (W t) (A' t) = restrict (W t) (gaugePullback g A t)}

/-- Gauge classes lie in orbits. -/
private theorem mem_orbit_of_mem_spaceClass {Z : Set (PairPath × PairPath)}
    (hA' : A' ∈ spaceClass S W G Z A) : A' ∈ cobordismGaugeOrbit W A := by
  obtain ⟨_, _, _, _, _, _, g, hg, e⟩ := hA'
  have e' (t : ℝ) := restrict_eq_gaugePullback_iff.1 (e t)
  exact ⟨g, hg.1, hg.2.1, e'⟩

/-- The connection `Aₒ` differs from the model connection `A₀` by a smooth form of the orbifold. -/
def IsReference (S : Set (ℝ × ℍ[ℝ])) (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (A₀ Aₒ : PairPath) : Prop :=
  IsOrbifoldForm S W G A₀ (Aₒ - A₀) ∧ ∀ μ, IsSmoothOver W (component (Aₒ - A₀) μ)

/-- The connections of the space of a smooth reference connection are smooth off the singular
set. -/
theorem isSmoothOver_of_mem (hₒ : IsReference S W G A₀ Aₒ) (hA : A ∈ connectionSpace S W G V A₀ Aₒ)
    (μ : Fin 4) : IsSmoothOver W (component (A - A₀) μ) := by
  have h1 (μ : Fin 4) : IsSmoothOver W (component (fun t => restrict (W t) (A t - Aₒ t)) μ) :=
    hA.2.1 μ
  refine ((h1 μ).add (hₒ.2 μ)).congr fun p (hp : ‖p.2‖⁻¹ • p.2 ∈ W p.1) => ?_
  refine μ.cases ?_ fun k => ?_ <;>
  · refine Eq.trans ?_ (congrArg (· + _) (Set.indicator_of_mem hp _).symm)
    exact (sub_add_sub_cancel _ _ _).symm

/-- Two gauge transformations in turn, at a point. -/
private theorem gauge_mul {p : ℍ[ℝ]} (hp : p ≠ 0) (q c d e : ℍ[ℝ]) :
    q⁻¹ * (p⁻¹ * c * p + p⁻¹ * d) * q + q⁻¹ * e =
      (p * q)⁻¹ * c * (p * q) + (p * q)⁻¹ * (d * q + p * e) := by
  simp only [mul_inv_rev, mul_add, add_mul, mul_assoc, inv_mul_cancel_left₀ hp, add_assoc]

/-- The inverse of a gauge transformation, at a point. -/
private theorem gauge_inv {p : ℍ[ℝ]} (hp : p ≠ 0) (c d : ℍ[ℝ]) :
    (p⁻¹)⁻¹ * (p⁻¹ * c * p + p⁻¹ * d) * p⁻¹ + (p⁻¹)⁻¹ * -(p⁻¹ * d * p⁻¹) = c := by
  simp only [inv_inv, mul_add, add_mul, mul_neg, mul_assoc, mul_inv_cancel_left₀ hp,
    mul_inv_cancel₀ hp, mul_one, add_neg_cancel_right]

/-- A gauge transformation in a frame, at a point. -/
private theorem gauge_sum {q : ℍ[ℝ]} (hq : q ≠ 0) (r : Fin 4 → ℝ) (c c₀ c' d : Fin 4 → ℍ[ℝ])
    (e : ∀ μ, c' μ = q⁻¹ * c μ * q + q⁻¹ * d μ) :
    q⁻¹ * (∑ μ, r μ • (c μ - c₀ μ)) * q + q⁻¹ * (∑ μ, r μ • d μ +
      ((∑ μ, r μ • c₀ μ) * q - q * ∑ μ, r μ • c₀ μ)) = ∑ μ, r μ • (c' μ - c₀ μ) := by
  have e1 : ∑ μ, r μ • (q⁻¹ * c μ * q) = q⁻¹ * (∑ μ, r μ • c μ) * q := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have e2 : ∑ μ, r μ • (q⁻¹ * d μ) = q⁻¹ * ∑ μ, r μ • d μ := by
    simp only [Finset.mul_sum, mul_smul_comm]
  simp only [e, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e1, e2]
  simp only [mul_sub, mul_add, sub_mul, mul_assoc, inv_mul_cancel_left₀ hq]
  abel

/-- Gauge transformations of forms on the sphere in terms of the derivative. -/
private theorem gaugeTransform_eq_fderiv (a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖⁻¹ • x = x)
    (f : ℍ[ℝ] → ℍ[ℝ]) (hf : DifferentiableAt ℝ (fun y => f (‖y‖⁻¹ • y)) x) (B : Form) :
    gaugeTransform f B a x =
      (f x)⁻¹ * B a x * f x + (f x)⁻¹ * fderiv ℝ (fun y => f (‖y‖⁻¹ • y)) x (x * imUnit a) := by
  have hu (s : ℝ) : ‖Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp
    fin_cases a <;> simp [imUnit, Real.cos_sq_add_sin_sq]
  have hd' : HasDerivAt
      (fun s : ℝ => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))
      (x * (-Real.sin 0 • (1 : ℍ[ℝ]) + Real.cos 0 • imUnit a)) 0 :=
    (((Real.hasDerivAt_cos 0).smul_const (1 : ℍ[ℝ])).add
      ((Real.hasDerivAt_sin 0).smul_const (imUnit a))).const_mul x
  have hd : HasDerivAt
      (fun s : ℝ => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)) (x * imUnit a) 0 := by
    simpa only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] using hd'
  obtain ⟨c, hc0, hcd, hcn, hcf⟩ : ∃ c : ℝ → ℍ[ℝ], c 0 = x ∧ HasDerivAt c (x * imUnit a) 0 ∧
      (∀ s, ‖c s‖⁻¹ • c s = c s) ∧ ∀ (f : ℍ[ℝ] → ℍ[ℝ]) (B : Form), gaugeTransform f B a x =
        (f x)⁻¹ * B a x * f x + (f x)⁻¹ * deriv (fun s => f (c s)) 0 :=
    ⟨fun s => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a), by simp, hd,
      fun s => by
        show ‖x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)‖⁻¹ •
          (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)) =
            x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)
        rw [norm_mul, hu, mul_one, ← smul_mul_assoc, hx],
      fun _ _ => rfl⟩
  have h1 : HasFDerivAt (fun y => f (‖y‖⁻¹ • y)) (fderiv ℝ (fun y => f (‖y‖⁻¹ • y)) x) (c 0) := by
    rw [hc0]
    exact hf.hasFDerivAt
  have h2 := h1.comp_hasDerivAt 0 hcd
  have h3 : (fun s => f (c s)) = (fun y => f (‖y‖⁻¹ • y)) ∘ c :=
    funext fun s => (congrArg f (hcn s)).symm
  rw [hcf, h3, h2.deriv]

/-- Gauge transformations of forms on the sphere in terms of a derivative. -/
private theorem exists_gaugeTransform_eq (a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖⁻¹ • x = x) :
    ∃ v : ℍ[ℝ], ∀ f : ℍ[ℝ] → ℍ[ℝ], DifferentiableAt ℝ (fun y => f (‖y‖⁻¹ • y)) x →
      ∀ B : Form, gaugeTransform f B a x =
        (f x)⁻¹ * B a x * f x + (f x)⁻¹ * fderiv ℝ (fun y => f (‖y‖⁻¹ • y)) x v :=
  ⟨x * imUnit a, gaugeTransform_eq_fderiv a hx⟩

/-- The derivative of the inverse of a function with values in a division ring. -/
private theorem fderiv_inv_apply_eq {N K : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedDivisionRing K] [NormedAlgebra ℝ K] {f : N → K} {x : N} (hf : DifferentiableAt ℝ f x)
    (h0 : f x ≠ 0) (v : N) :
    fderiv ℝ (fun y => (f y)⁻¹) x v = -((f x)⁻¹ * fderiv ℝ f x v * (f x)⁻¹) := by
  have h1 : HasFDerivAt (fun q : K => q⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ K (f x)⁻¹ (f x)⁻¹) (f x) := hasFDerivAt_inv' h0
  have h2 := h1.comp x hf.hasFDerivAt
  have h3 : HasFDerivAt (fun y => (f y)⁻¹) _ x := h2
  rw [h3.fderiv]
  simp

/-- Two gauge transformations of forms on the sphere in turn. -/
private theorem gaugeTransform_comp {f k : ℍ[ℝ] → ℍ[ℝ]} {B C : Form} {a : Fin 3} {x : ℍ[ℝ]}
    (hx : ‖x‖⁻¹ • x = x) (hf : DifferentiableAt ℝ (fun y => f (‖y‖⁻¹ • y)) x)
    (hk : DifferentiableAt ℝ (fun y => k (‖y‖⁻¹ • y)) x) (h0 : f x ≠ 0)
    (e : C a x = gaugeTransform f B a x) :
    gaugeTransform k C a x = gaugeTransform (fun y => f y * k y) B a x := by
  obtain ⟨v, hv⟩ := exists_gaugeTransform_eq a hx
  have e2 : fderiv ℝ (fun y => f (‖y‖⁻¹ • y) * k (‖y‖⁻¹ • y)) x v =
      f (‖x‖⁻¹ • x) * fderiv ℝ (fun y => k (‖y‖⁻¹ • y)) x v +
        fderiv ℝ (fun y => f (‖y‖⁻¹ • y)) x v * k (‖x‖⁻¹ • x) :=
    congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L v) (hf.hasFDerivAt.mul' hk.hasFDerivAt).fderiv
  rw [hx, add_comm] at e2
  have hfk := hf.mul hk
  rw [hv k hk, e, hv f hf]
  exact ((gauge_mul h0 _ _ _ _).trans (congrArg (fun d => (f x * k x)⁻¹ * B a x *
    (f x * k x) + (f x * k x)⁻¹ * d) e2.symm)).trans (hv (fun y => f y * k y) hfk B).symm

/-- The inverse of a gauge transformation of forms on the sphere. -/
private theorem eq_gaugeTransform_inv {f : ℍ[ℝ] → ℍ[ℝ]} {B C : Form} {a : Fin 3} {x : ℍ[ℝ]}
    (hx : ‖x‖⁻¹ • x = x) (hf : DifferentiableAt ℝ (fun y => f (‖y‖⁻¹ • y)) x) (h0 : f x ≠ 0)
    (e : C a x = gaugeTransform f B a x) :
    B a x = gaugeTransform (fun y => (f y)⁻¹) C a x := by
  obtain ⟨v, hv⟩ := exists_gaugeTransform_eq a hx
  have h0' : f (‖x‖⁻¹ • x) ≠ 0 := by rwa [hx]
  have e2 : fderiv ℝ (fun y => (f (‖y‖⁻¹ • y))⁻¹) x v =
      -((f (‖x‖⁻¹ • x))⁻¹ * fderiv ℝ (fun y => f (‖y‖⁻¹ • y)) x v * (f (‖x‖⁻¹ • x))⁻¹) :=
    fderiv_inv_apply_eq (f := fun y : ℍ[ℝ] => f (‖y‖⁻¹ • y)) hf h0' v
  rw [hx] at e2
  have hi : DifferentiableAt ℝ (fun q : ℍ[ℝ] => q⁻¹) (f (‖x‖⁻¹ • x)) :=
    HasFDerivAt.differentiableAt (hasFDerivAt_inv' h0')
  have hfi := hi.comp x (f := fun y => f (‖y‖⁻¹ • y)) hf
  refine (gauge_inv h0 (B a x) (fderiv ℝ (fun y => f (‖y‖⁻¹ • y)) x v)).symm.trans ?_
  rw [← hv f hf B, ← e, ← e2]
  exact (hv (fun y => (f y)⁻¹) hfi C).symm

/-- The inverse of a smooth function with values in the unit quaternions is smooth. -/
private theorem contDiffOn_inv {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {m : WithTop ENat} {f : N → ℍ[ℝ]} {s : Set N} (hf : ContDiffOn ℝ m f s)
    (h1 : ∀ x ∈ s, ‖f x‖ = 1) : ContDiffOn ℝ m (fun x => (f x)⁻¹) s := by
  have hb : IsBoundedLinearMap ℝ (star : ℍ[ℝ] → ℍ[ℝ]) :=
    IsLinearMap.with_bound ⟨star_add, fun c x => Quaternion.star_smul c x⟩ 1 fun x => by
      rw [one_mul]
      exact (Quaternion.norm_star x).le
  refine (hb.contDiff.comp_contDiffOn hf).congr fun p hp => ?_
  have h2 : star (f p) * f p = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h1 p hp, one_mul,
      Quaternion.coe_one]
  exact inv_eq_of_mul_eq_one_left h2

/-- Gauge transformations of an end are differentiable. -/
private theorem differentiableAt_of_mem_gaugeGroup {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {f : ℍ[ℝ] → ℍ[ℝ]}
    (hf : f ∈ gaugeGroup Γ.complement) {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) :
    ‖x‖⁻¹ • x = x ∧ DifferentiableAt ℝ (fun y => f (‖y‖⁻¹ • y)) x := by
  have h1 : ‖x‖ = 1 := by
    first
      | exact hx.1
      | exact mem_sphere_zero_iff_norm.1 hx.1
  have h2 : ‖x‖⁻¹ • x = x := by rw [h1, inv_one, one_smul]
  have hx' : ‖x‖⁻¹ • x ∈ Γ.complement := by rwa [h2]
  have ho : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ Γ.complement} := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    have hn : ‖y‖ ≠ 0 := fun h0 => by
      have h3 := hy.1
      simp [h0] at h3
    have hc : ContinuousAt (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y :=
      (continuous_norm.continuousAt.inv₀ hn).smul continuousAt_id
    filter_upwards [hc.preimage_mem_nhds (Γ.isClosed_singularSet.isOpen_compl.mem_nhds hy.2),
      continuous_norm.continuousAt.eventually_ne hn] with z hz hz0
    exact ⟨by simp [norm_smul, hz0], hz⟩
  exact ⟨h2, (ContDiffOn.contDiffAt hf.1 (ho.mem_nhds hx')).differentiableAt (by simp)⟩

/-- The elements of a gauge class of an end have the same gauge class. -/
private theorem gaugeClass_eq_gaugeClass {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M β C : Form} {a : AuxData Γ M}
    (hC : C ∈ a.gaugeClass β) : a.gaugeClass C = a.gaugeClass β := by
  have h0 {f : ℍ[ℝ] → ℍ[ℝ]} (hf : f ∈ gaugeGroup Γ.complement) {x : ℍ[ℝ]}
      (hx : x ∈ Γ.complement) : f x ≠ 0 := norm_ne_zero_iff.1 (by simp [hf.2 x hx])
  have ht {B C D : Form} (hC : C ∈ a.gaugeClass B) (hD : D ∈ a.gaugeClass C) :
      D ∈ a.gaugeClass B := by
    obtain ⟨h1, -, f, hf, e⟩ := hC
    obtain ⟨-, h2, k, hk, e'⟩ := hD
    refine ⟨h1, h2, fun x => f x * k x, ⟨ContDiffOn.mul hf.1 hk.1, fun x hx => by
      rw [norm_mul, hf.2 x hx, hk.2 x hx, one_mul]⟩, fun i x hx => ?_⟩
    obtain ⟨hx', df⟩ := differentiableAt_of_mem_gaugeGroup hf hx
    exact (e' i x hx).trans (gaugeTransform_comp (f := f) (k := k) hx' df
      (differentiableAt_of_mem_gaugeGroup hk hx).2 (h0 hf hx) (e i x hx))
  have hs : β ∈ a.gaugeClass C := by
    obtain ⟨h1, h2, f, hf, e⟩ := hC
    refine ⟨h2, h1, fun x => (f x)⁻¹, ⟨contDiffOn_inv hf.1 fun x hx => hf.2 _ hx, fun x hx => by
      rw [norm_inv, hf.2 x hx, inv_one]⟩, fun i x hx => ?_⟩
    obtain ⟨hx', df⟩ := differentiableAt_of_mem_gaugeGroup hf hx
    exact eq_gaugeTransform_inv (f := f) hx' df (h0 hf hx) (e i x hx)
  exact Set.ext fun D => ⟨fun hD => ht hC hD, fun hD => ht hs hD⟩

/-- Isometries that depend smoothly on a point, as a smooth function. -/
private theorem exists_clm {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] {τ : M → N ≃ₗᵢ[ℝ] N} {y : M}
    (h : ∀ p, ContMDiffAt I 𝓘(ℝ, N) ((⊤ : ENat) : WithTop ENat) (fun z => τ z p) y) :
    ∃ C : M → N →L[ℝ] N, (∀ z p, C z p = τ z p) ∧
      ContMDiffAt I 𝓘(ℝ, N →L[ℝ] N) ((⊤ : ENat) : WithTop ENat) C y := by
  have b := Module.finBasis ℝ N
  let Φ₀ : (Fin (Module.finrank ℝ N) → N) →ₗ[ℝ] (N →L[ℝ] N) :=
    ((LinearMap.toContinuousLinearMap : (N →ₗ[ℝ] N) ≃ₗ[ℝ] (N →L[ℝ] N)) :
      (N →ₗ[ℝ] N) →ₗ[ℝ] (N →L[ℝ] N)).comp (b.constr ℝ).toLinearMap
  let Φ : (Fin (Module.finrank ℝ N) → N) →L[ℝ] (N →L[ℝ] N) := LinearMap.toContinuousLinearMap Φ₀
  refine ⟨fun z => Φ fun i => τ z (b i), fun z p => ?_, ?_⟩
  · have e : b.constr ℝ (fun i => τ z (b i)) = (τ z).toLinearEquiv.toLinearMap :=
      b.ext fun i => b.constr_basis ℝ _ i
    exact LinearMap.congr_fun e p
  · have h1 : ContMDiffAt I 𝓘(ℝ, Fin (Module.finrank ℝ N) → N) ((⊤ : ENat) : WithTop ENat)
        (fun z i => τ z (b i)) y := contMDiffAt_pi_space.2 fun i => h (b i)
    exact Φ.contDiff.contMDiff.contMDiffAt.comp y h1

/-- The derivative of a linear map applied to a vector when both depend on a point. -/
private theorem exists_hasMFDerivAt_apply {E H M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup N] [NormedSpace ℝ N] {C : M → N →L[ℝ] N} {f : M → N}
    {y : M} {C' : E →L[ℝ] N →L[ℝ] N} {L : E →L[ℝ] N}
    (hC : HasMFDerivAt I 𝓘(ℝ, N →L[ℝ] N) C y C') (hf : HasMFDerivAt I 𝓘(ℝ, N) f y L) :
    ∃ K : E →L[ℝ] N, HasMFDerivAt I 𝓘(ℝ, N) (fun z => C z (f z)) y K ∧
      ∀ v, K v = C y (L v) + C' v (f y) := by
  have hp : HasMFDerivAt I 𝓘(ℝ, (N →L[ℝ] N) × N) (fun z => (C z, f z)) y (C'.prod L) := by
    first
      | exact ⟨hC.1.prodMk hf.1, hC.2.prodMk hf.2⟩
      | exact hC.prodMk_space hf
  have hb₁ : HasFDerivAt (fun p : (N →L[ℝ] N) × N => p.1)
      (ContinuousLinearMap.fst ℝ (N →L[ℝ] N) N) (C y, f y) := hasFDerivAt_fst
  have hb₂ : HasFDerivAt (fun p : (N →L[ℝ] N) × N => p.2)
      (ContinuousLinearMap.snd ℝ (N →L[ℝ] N) N) (C y, f y) := hasFDerivAt_snd
  have hb : HasFDerivAt (fun p : (N →L[ℝ] N) × N => p.1 p.2)
      ((C y).comp (ContinuousLinearMap.snd ℝ (N →L[ℝ] N) N) +
        (ContinuousLinearMap.fst ℝ (N →L[ℝ] N) N).flip (f y)) (C y, f y) :=
    hb₁.clm_apply hb₂
  have h := hb.hasMFDerivAt.comp y hp
  exact ⟨_, h, fun _ => rfl⟩

/-- The inverse of a trivial isometry is trivial. -/
private theorem symm_eq_self {t : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : ∀ q, t q = q) (p : ℍ[ℝ]) :
    t.symm p = p := by
  have e := t.symm_apply_apply p
  rwa [h] at e

/-- The derivations of the quaternions. -/
private theorem exists_derivation {D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (hm : ∀ p q, D (p * q) = D p * q + p * D q) : ∃ b c d : ℝ, ∀ q : ℍ[ℝ],
      D q = ⟨0, -(c * q.imJ) - b * q.imK, c * q.imI - d * q.imK, b * q.imI + d * q.imJ⟩ := by
  obtain ⟨i, i0, i1, i2, i3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, j0, j1, j2, j3⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h1 : D 1 = 0 := by simpa using hm 1 1
  have hii : i * i = -1 := by ext <;> simp [i0, i1, i2, i3]
  have hjj : j * j = -1 := by ext <;> simp [j0, j1, j2, j3]
  have hij : i * j + j * i = 0 := by ext <;> simp [i0, i1, i2, i3, j0, j1, j2, j3]
  have ei : D i * i + i * D i = 0 := by rw [← hm, hii, map_neg, h1, neg_zero]
  have ej : D j * j + j * D j = 0 := by rw [← hm, hjj, map_neg, h1, neg_zero]
  have eij : D i * j + i * D j + (D j * i + j * D i) = 0 := by
    rw [← hm, ← hm, ← map_add, hij, map_zero]
  have a1 := congrArg (fun x : ℍ[ℝ] => x.re) ei
  have a2 := congrArg (fun x : ℍ[ℝ] => x.imI) ei
  have a3 := congrArg (fun x : ℍ[ℝ] => x.re) ej
  have a4 := congrArg (fun x : ℍ[ℝ] => x.imJ) ej
  have a5 := congrArg (fun x : ℍ[ℝ] => x.re) eij
  simp [i0, i1, i2, i3] at a1 a2
  simp [j0, j1, j2, j3] at a3 a4
  simp [i0, i1, i2, i3, j0, j1, j2, j3] at a5
  have x1 : (D i).imI = 0 := by linarith
  have x2 : (D i).re = 0 := by linarith
  have x3 : (D j).imJ = 0 := by linarith
  have x4 : (D j).re = 0 := by linarith
  have x5 : (D j).imI = -(D i).imJ := by linarith
  refine ⟨(D i).imK, (D i).imJ, (D j).imK, fun q => ?_⟩
  have hq : q = q.re • (1 : ℍ[ℝ]) + q.imI • i + q.imJ • j + q.imK • (i * j) := by
    ext <;> simp [i0, i1, i2, i3, j0, j1, j2, j3]
  have hD : D q = q.imI • D i + q.imJ • D j + q.imK • (D i * j + i * D j) := by
    refine (congrArg D hq).trans ?_
    simp only [map_add, map_smul, h1, smul_zero, zero_add, hm]
  rw [hD]
  ext <;> simp [i0, i1, i2, i3, j0, j1, j2, j3, x1, x2, x3, x4, x5] <;> ring

section Thin

open ENNReal (ofReal)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  {μ : MeasureTheory.Measure M} {D : Fin 4 → (M → ℝ) → M → ℝ}

/-- The operators `D i` are derivatives along the vectors of a frame that is measurable and locally
bounded. -/
private structure IsFrameDeriv (I : ModelWithCorners ℝ E H) (μ : MeasureTheory.Measure M)
    (D : Fin 4 → (M → ℝ) → M → ℝ) : Prop where
  exists_apply : ∀ i x, ∃ v : E, ∀ (f : M → ℝ) (L : E →L[ℝ] ℝ),
    HasMFDerivAt I 𝓘(ℝ, ℝ) f x L → D i f x = L v
  aemeasurable : ∀ i (f : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) f →
    AEMeasurable (D i f) μ
  exists_bound : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) f →
    ∀ K : Set M, IsCompact K → ∃ b : ℝ, ∀ x ∈ K, ∀ i, |D i f x| ≤ b

/-- The function `η` vanishes near `N` and is `1` off a set of volume `ε`, with energy `C`. -/
private def IsCutoff (I : ModelWithCorners ℝ E H) (μ : MeasureTheory.Measure M)
    (D : Fin 4 → (M → ℝ) → M → ℝ) (N : Set M) (ε C : ENNReal) (η : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) η ∧ (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ᶠ x in nhdsSet N, η x = 0) ∧ μ (tsupport fun x => 1 - η x) ≤ ε ∧
      ∀ i, ∫⁻ x, ofReal ((D i η x) ^ 2) ∂μ ≤ C

omit [MeasurableSpace M] in
/-- Smooth functions have derivatives. -/
private theorem exists_deriv {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) f) (x : M) :
    ∃ L : E →L[ℝ] ℝ, HasMFDerivAt I 𝓘(ℝ, ℝ) f x L :=
  ⟨_, ((hf.contMDiffAt (x := x)).mdifferentiableAt (by simp)).hasMFDerivAt⟩

omit [MeasurableSpace M] in
/-- Smooth functions of two smooth functions. -/
private theorem smooth_comp₂ {f k : M → ℝ} {Φ : ℝ × ℝ → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) f)
    (hk : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) k)
    (hΦ : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) Φ) :
    ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) (fun z => Φ (f z, k z)) :=
  hΦ.contMDiff.comp (hf.prodMk_space hk)

/-- The derivative of a function of two functions. -/
private theorem frame_comp₂ (hD : IsFrameDeriv I μ D) {f k : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) f)
    (hk : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) k) (i : Fin 4) (x : M)
    {Φ : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ →L[ℝ] ℝ} (hΦ : HasFDerivAt Φ Ψ (f x, k x)) :
    D i (fun z => Φ (f z, k z)) x = Ψ (D i f x, D i k x) := by
  obtain ⟨v, hv⟩ := hD.exists_apply i x
  obtain ⟨L, hL⟩ := exists_deriv hf x
  obtain ⟨K, hK⟩ := exists_deriv hk x
  have hp : HasMFDerivAt I 𝓘(ℝ, ℝ × ℝ) (fun z => (f z, k z)) x (L.prod K) := by
    first
      | exact ⟨hL.1.prodMk hK.1, hL.2.prodMk hK.2⟩
      | exact hL.prodMk_space hK
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun z => Φ (f z, k z)) x (Ψ.comp (L.prod K)) :=
    hΦ.hasMFDerivAt.comp x hp
  rw [hv _ _ h1, hv _ _ hL, hv _ _ hK]
  rfl

/-- The derivative of a function that is constant near a point. -/
private theorem frame_const (hD : IsFrameDeriv I μ D) {f : M → ℝ} {x : M} {c : ℝ}
    (hf : f =ᶠ[nhds x] fun _ => c) (i : Fin 4) : D i f x = 0 := by
  obtain ⟨v, hv⟩ := hD.exists_apply i x
  have h0 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun _ : M => c) x (0 : E →L[ℝ] ℝ) := hasMFDerivAt_const _ _
  exact hv f 0 (h0.congr_of_eventuallyEq hf)

/-- Derivatives are local. -/
private theorem frame_congr (hD : IsFrameDeriv I μ D) {f k : M → ℝ} {x : M}
    (hk : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) k) (h : f =ᶠ[nhds x] k) (i : Fin 4) :
    D i f x = D i k x := by
  obtain ⟨v, hv⟩ := hD.exists_apply i x
  obtain ⟨L, hL⟩ := exists_deriv hk x
  rw [hv f L (hL.congr_of_eventuallyEq h), hv k L hL]

/-- Finite sums of smooth functions and their derivatives. -/
private theorem frame_sum (hD : IsFrameDeriv I μ D) {w : ℕ → M → ℝ}
    (hw : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) (w n)) (s : Finset ℕ) :
    ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) (fun z => ∑ n ∈ s, w n z) ∧
      ∀ i x, D i (fun z => ∑ n ∈ s, w n z) x = ∑ n ∈ s, D i (w n) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contMDiff_const, fun i x => frame_const hD (c := 0) Filter.EventuallyEq.rfl i⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine ⟨smooth_comp₂ (hw a) ih.1 (Φ := fun p => p.1 + p.2) (contDiff_fst.add contDiff_snd),
      fun i x => ?_⟩
    rw [← ih.2 i x]
    have h1 (q : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => p.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
    have h2 (q : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
    exact frame_comp₂ hD (hw a) ih.1 i x (Φ := fun p => p.1 + p.2) ((h1 _).add (h2 _))

omit [TopologicalSpace M] in
/-- Integrals of sums. -/
private theorem lintegral_le {u f₁ f₂ f₃ : M → ℝ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h₁ : AEMeasurable f₁ μ) (h₂ : AEMeasurable f₂ μ)
    (h : ∀ x, u x ≤ p * f₁ x + q * f₂ x + f₃ x) :
    ∫⁻ x, ofReal (u x) ∂μ ≤ ofReal p * (∫⁻ x, ofReal (f₁ x) ∂μ) +
      ofReal q * (∫⁻ x, ofReal (f₂ x) ∂μ) + ∫⁻ x, ofReal (f₃ x) ∂μ := by
  have e₁ : AEMeasurable (fun x => ofReal p * ofReal (f₁ x)) μ := h₁.ennreal_ofReal.const_mul _
  have e₂ : AEMeasurable (fun x => ofReal q * ofReal (f₂ x)) μ := h₂.ennreal_ofReal.const_mul _
  have e₃ : AEMeasurable (fun x => ofReal p * ofReal (f₁ x) + ofReal q * ofReal (f₂ x)) μ :=
    e₁.add e₂
  have h3 : ∫⁻ x, ofReal (u x) ∂μ ≤
      ∫⁻ x, (ofReal p * ofReal (f₁ x) + ofReal q * ofReal (f₂ x) + ofReal (f₃ x)) ∂μ := by
    refine MeasureTheory.lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (h x)).trans ?_
    exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
      (add_le_add (ENNReal.ofReal_mul hp).le (ENNReal.ofReal_mul hq).le)) le_rfl)
  refine h3.trans_eq ?_
  rw [MeasureTheory.lintegral_add_left' e₃, MeasureTheory.lintegral_add_left' e₁,
    MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

omit [TopologicalSpace M] in
/-- Integrals over a subset. -/
private theorem lintegral_indicator_ofReal (s : Set M) (f : M → ℝ) :
    ∫⁻ x, ofReal (s.indicator f x) ∂μ ≤ ∫⁻ x in s, ofReal (f x) ∂μ := by
  have e : (fun x => ofReal (s.indicator f x)) = s.indicator fun x => ofReal (f x) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [e]
  exact MeasureTheory.lintegral_indicator_le _ _

/-- The mean of two cutoff functions has less energy. -/
private theorem exists_cutoff_step (hD : IsFrameDeriv I μ D) {N : Set M} {c δ : ℝ} (hc : 0 ≤ c)
    (hδ : 0 < δ) (h : ∀ ε : ENNReal, 0 < ε → ∃ η, IsCutoff I μ D N ε (ofReal c) η) :
    ∀ ε : ENNReal, 0 < ε → ∃ η, IsCutoff I μ D N ε (ofReal (3 / 4 * c + δ)) η := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨η₁, s1, r1, z1, v1, e1⟩ := h (ε / 2) hε2
  have hk (i : Fin 4) : ∃ κ : ENNReal, 0 < κ ∧ ∀ s : Set M, μ s < κ →
      ∫⁻ x in s, ofReal ((D i η₁ x) ^ 2) ∂μ < ofReal δ := by
    obtain ⟨κ, hκ, h'⟩ := MeasureTheory.exists_pos_setLIntegral_lt_of_measure_lt
      ((e1 i).trans_lt ENNReal.ofReal_lt_top).ne (ENNReal.ofReal_pos.2 hδ).ne'
    exact ⟨κ, hκ, h'⟩
  choose κ hκ hκ' using hk
  obtain ⟨t, ht0, ht⟩ := exists_between
    ((Finset.lt_inf_iff (s := Finset.univ) (f := κ) ENNReal.zero_lt_top).2 fun i _ => hκ i)
  obtain ⟨η₂, s2, r2, z2, v2, e2⟩ := h (min (ε / 2) t) (lt_min hε2 ht0)
  have h1 (q : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => p.1)
    (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have h2 (q : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => p.2)
    (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  refine ⟨fun x => (η₁ x + η₂ x) * (1 / 2), smooth_comp₂ s1 s2
    (Φ := fun p => (p.1 + p.2) * (1 / 2)) ((contDiff_fst.add contDiff_snd).mul contDiff_const),
    fun x => ?_, ?_, ?_, fun i => ?_⟩
  · have a := r1 x
    have b := r2 x
    exact ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩
  · filter_upwards [z1, z2] with x a b
    rw [a, b]
    norm_num
  · have hs : tsupport (fun x => 1 - (η₁ x + η₂ x) * (1 / 2)) ⊆
        tsupport (fun x => 1 - η₁ x) ∪ tsupport (fun x => 1 - η₂ x) := by
      refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
      by_contra hn
      have a : 1 - η₁ x = 0 := by_contra fun h0 =>
        hn (Or.inl (subset_tsupport (fun x => 1 - η₁ x) h0))
      have b : 1 - η₂ x = 0 := by_contra fun h0 =>
        hn (Or.inr (subset_tsupport (fun x => 1 - η₂ x) h0))
      have c : 1 - (η₁ x + η₂ x) * (1 / 2) = 0 := by linarith
      exact hx c
    exact (MeasureTheory.measure_mono hs).trans ((MeasureTheory.measure_union_le _ _).trans
      ((add_le_add v1 (v2.trans (min_le_left _ _))).trans (ENNReal.add_halves ε).le))
  · have hd (x : M) : D i (fun x => (η₁ x + η₂ x) * (1 / 2)) x =
        1 / 2 * (D i η₁ x + D i η₂ x) :=
      frame_comp₂ hD s1 s2 i x (Φ := fun p => (p.1 + p.2) * (1 / 2))
        (((h1 _).add (h2 _)).mul_const (1 / 2))
    have hi : ∫⁻ x, ofReal ((tsupport fun x => 1 - η₂ x).indicator
        (fun x => (D i η₁ x) ^ 2) x) ∂μ ≤ ofReal δ :=
      (lintegral_indicator_ofReal _ _).trans (hκ' i _ ((v2.trans (min_le_right _ _)).trans_lt
        (ht.trans_le (Finset.inf_le (Finset.mem_univ i))))).le
    refine (lintegral_le (p := 1 / 4) (q := 1 / 2) (f₁ := fun x => (D i η₁ x) ^ 2)
      (f₂ := fun x => (D i η₂ x) ^ 2) (f₃ := (tsupport fun x => 1 - η₂ x).indicator
        fun x => (D i η₁ x) ^ 2) (by norm_num) (by norm_num)
      ((hD.aemeasurable i η₁ s1).pow_const 2) ((hD.aemeasurable i η₂ s2).pow_const 2)
      fun x => ?_).trans ?_
    · rw [hd]
      by_cases hx : x ∈ tsupport fun x => 1 - η₂ x
      · rw [Set.indicator_of_mem hx]
        nlinarith [sq_nonneg (D i η₁ x - D i η₂ x), sq_nonneg (D i η₁ x)]
      · have h0 : η₂ =ᶠ[nhds x] fun _ => 1 := by
          filter_upwards [(isClosed_tsupport fun x => 1 - η₂ x).isOpen_compl.mem_nhds hx]
            with z hz
          have a : 1 - η₂ z = 0 := by_contra fun h0 =>
            hz (subset_tsupport (fun x => 1 - η₂ x) h0)
          linarith
        rw [Set.indicator_of_notMem hx, frame_const hD h0 i]
        nlinarith [sq_nonneg (D i η₁ x)]
    · refine (add_le_add (add_le_add (mul_le_mul' le_rfl (e1 i)) (mul_le_mul' le_rfl (e2 i)))
        hi).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 1 / 4 * c)
          (by positivity : (0 : ℝ) ≤ 1 / 2 * c),
        ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 1 / 4 * c + 1 / 2 * c) hδ.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Thin sets have cutoff functions of small energy. -/
private theorem exists_cutoff_small (hD : IsFrameDeriv I μ D) {N : Set M} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε : ENNReal, 0 < ε → ∃ η, IsCutoff I μ D N ε (ofReal c) η) :
    ∀ ε : ENNReal, 0 < ε → ∃ η, IsCutoff I μ D N ε ε η := by
  intro ε hε
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr0' : (0 : ℝ) < r := NNReal.coe_pos.2 (ENNReal.coe_pos.1 hr0)
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ 5 * δ = r := ⟨r / 5, by positivity, by ring⟩
  have key (n : ℕ) : ∀ ε : ENNReal, 0 < ε →
      ∃ η, IsCutoff I μ D N ε (ofReal (c * (3 / 4) ^ n + 4 * δ)) η := by
    induction n with
    | zero =>
      intro ε hε
      obtain ⟨η, a, b, d, e, f⟩ := h ε hε
      exact ⟨η, a, b, d, e, fun i => (f i).trans (ENNReal.ofReal_le_ofReal (by
        rw [pow_zero]
        linarith))⟩
    | succ n ih =>
      have h1 := exists_cutoff_step hD (by positivity : (0 : ℝ) ≤ c * (3 / 4) ^ n + 4 * δ) hδ ih
      have h2 : 3 / 4 * (c * (3 / 4) ^ n + 4 * δ) + δ = c * (3 / 4) ^ (n + 1) + 4 * δ := by ring
      rwa [h2] at h1
  have hc1 : 0 < c + 1 := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hc1) (by norm_num : (3 / 4 : ℝ) < 1)
  rw [lt_div_iff₀ hc1] at hn
  have hp : (0 : ℝ) ≤ (3 / 4) ^ n := by positivity
  obtain ⟨η, a, b, d, e, f⟩ := key n ε hε
  refine ⟨η, a, b, d, e, fun i => (f i).trans (le_trans (ENNReal.ofReal_le_ofReal
    (q := (r : ℝ)) (by nlinarith)) ?_)⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact hr.le

/-- Division by a number that is at least one. -/
private theorem exists_mul_eq {m γ : ENNReal} (h1 : 1 ≤ m) (ht : m ≠ ⊤) (hγ : 0 < γ) :
    ∃ κ : ENNReal, 0 < κ ∧ κ * m = γ ∧ κ ≤ γ := by
  have m0 : m ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have e : γ / m * m = γ := ENNReal.div_mul_cancel m0 ht
  exact ⟨γ / m, ENNReal.div_pos hγ.ne' ht, e,
    ((mul_one _).symm.le.trans (mul_le_mul' le_rfl h1)).trans_eq e⟩

/-- The part of a cutoff function in a compact set. -/
private theorem exists_piece [OpensMeasurableSpace M] (hD : IsFrameDeriv I μ D) {P N K : Set M}
    (hK : IsCompact K) (hN : P ∩ K ⊆ N)
    (h : ∀ ε : ENNReal, 0 < ε → ∃ η, IsCutoff I μ D N ε ε η) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) f) (f0 : ∀ x, 0 ≤ f x)
    (f1 : ∀ x, f x ≤ 1) (fK : tsupport f ⊆ K) {γ : ENNReal} (hγ : 0 < γ) :
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) w ∧
      (∀ x, 0 ≤ w x ∧ w x ≤ f x) ∧ (∀ x ∈ P, w =ᶠ[nhds x] f) ∧ μ (tsupport w) ≤ γ ∧
        ∀ i, ∫⁻ x, ofReal ((D i w x) ^ 2) ∂μ ≤ γ := by
  have hz {x : M} (hx : x ∉ K) : f =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun h => hx (fK h)] with z hz
    exact by_contra fun h0 => hz (subset_tsupport f h0)
  obtain ⟨b, hb⟩ := hD.exists_bound f hf K hK
  have hb' (i : Fin 4) (x : M) : (D i f x) ^ 2 ≤ b ^ 2 := by
    by_cases hx : x ∈ K
    · exact sq_le_sq' (abs_le.1 (hb x hx i)).1 (abs_le.1 (hb x hx i)).2
    · rw [frame_const hD (hz hx) i]
      nlinarith [sq_nonneg b]
  obtain ⟨κ, hκ, hκγ, hle⟩ := exists_mul_eq (m := ofReal (2 * b ^ 2) + ofReal 2 + 1)
    le_add_self (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, ENNReal.one_ne_top⟩) hγ
  obtain ⟨η, s, r, z, v, e⟩ := h κ hκ
  have h1 (q : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => p.1)
    (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have h2 (q : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => p.2)
    (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  refine ⟨fun x => f x * (1 - η x), smooth_comp₂ hf s (Φ := fun p => p.1 * (1 - p.2))
    (contDiff_fst.mul (contDiff_const.sub contDiff_snd)), fun x => ?_, fun x hx => ?_, ?_,
    fun i => ?_⟩
  · have a := r x
    exact ⟨mul_nonneg (f0 x) (by linarith [a.2]),
      mul_le_of_le_one_right (f0 x) (by linarith [a.1])⟩
  · by_cases hxK : x ∈ K
    · filter_upwards [z.filter_mono (nhds_le_nhdsSet (hN ⟨hx, hxK⟩))] with y hy
      rw [hy, sub_zero, mul_one]
    · filter_upwards [hz hxK] with y hy
      rw [hy, zero_mul]
  · have hs : tsupport (fun x => f x * (1 - η x)) ⊆ tsupport fun x => 1 - η x := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
      have h0 : 1 - η x ≠ 0 := fun h0 => hx (by
        show f x * (1 - η x) = 0
        rw [h0, mul_zero])
      exact subset_tsupport (fun x => 1 - η x) h0
    exact (MeasureTheory.measure_mono hs).trans (v.trans hle)
  · have hd (x : M) : D i (fun x => f x * (1 - η x)) x =
        f x * -(D i η x) + (1 - η x) * D i f x :=
      frame_comp₂ hD hf s i x (Φ := fun p => p.1 * (1 - p.2))
        ((h1 _).mul ((h2 _).const_sub 1))
    have hS : MeasurableSet (tsupport fun x => 1 - η x) := (isClosed_tsupport _).measurableSet
    have hi : ∫⁻ x, ofReal ((tsupport fun x => 1 - η x).indicator (fun _ => (1 : ℝ)) x) ∂μ ≤ κ :=
      (lintegral_indicator_ofReal _ _).trans (by simpa using v)
    refine (lintegral_le (p := 2 * b ^ 2) (q := 2)
      (f₁ := (tsupport fun x => 1 - η x).indicator fun _ => (1 : ℝ))
      (f₂ := fun x => (D i η x) ^ 2) (f₃ := fun _ => 0) (by positivity) (by norm_num)
      (measurable_const.indicator hS).aemeasurable ((hD.aemeasurable i η s).pow_const 2)
      fun x => ?_).trans ?_
    · rw [hd]
      have a := r x
      have k1 : (f x * -(D i η x) + (1 - η x) * D i f x) ^ 2 ≤
          2 * (f x * D i η x) ^ 2 + 2 * ((1 - η x) * D i f x) ^ 2 := by
        nlinarith [sq_nonneg (f x * D i η x + (1 - η x) * D i f x)]
      have k2 : (f x * D i η x) ^ 2 ≤ (D i η x) ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (f0 x) (f1 x))
      by_cases hx : x ∈ tsupport fun x => 1 - η x
      · rw [Set.indicator_of_mem hx]
        have k3 : ((1 - η x) * D i f x) ^ 2 ≤ (D i f x) ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (by linarith [a.2]) (by linarith [a.1]))
        linarith [hb' i x]
      · have h0 : 1 - η x = 0 := by_contra fun h0 => hx (subset_tsupport (fun x => 1 - η x) h0)
        rw [Set.indicator_of_notMem hx]
        have k3 : ((1 - η x) * D i f x) ^ 2 = 0 := by rw [h0, zero_mul, sq, zero_mul]
        linarith
    · have h0 : ∫⁻ _ : M, ofReal 0 ∂μ ≤ κ := by simp
      refine (add_le_add (add_le_add (mul_le_mul' le_rfl hi) (mul_le_mul' le_rfl (e i)))
        h0).trans_eq ?_
      rw [← hκγ]
      ring

/-- The square of a sum with weights. -/
private theorem sq_sum_le (a : ℕ → ℝ) (s : Finset ℕ) :
    (∑ n ∈ s, a n) ^ 2 ≤ ∑ n ∈ s, 2 * 2 ^ n * (a n) ^ 2 := by
  have h1 : (∑ n ∈ s, a n) ^ 2 ≤
      (∑ n ∈ s, (1 : ℝ) / 2 / 2 ^ n) * ∑ n ∈ s, 2 * 2 ^ n * (a n) ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s (fun n _ => by positivity)
      (fun n _ => by positivity) fun n _ => by
        have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp
  have h2 : ∑ n ∈ s, (1 : ℝ) / 2 / 2 ^ n ≤ 1 :=
    sum_le_hasSum s (fun n _ => by positivity) (hasSum_geometric_two' 1)
  exact h1.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun n _ => by positivity) h2)

/-- Cutoff functions for the parts of a set in compact sets give cutoff functions for the set. -/
private theorem exists_cutoff_of_isCompact [FiniteDimensional ℝ E]
    [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [SigmaCompactSpace M]
    [OpensMeasurableSpace M] (hD : IsFrameDeriv I μ D) {P : Set M}
    (h : ∀ K : Set M, IsCompact K → ∃ N : Set M, P ∩ K ⊆ N ∧
      ∀ ε : ENNReal, 0 < ε → ∃ η, IsCutoff I μ D N ε ε η) {ε : ENNReal} (hε : 0 < ε) :
    ∃ η, IsCutoff I μ D P ε 1 η := by
  haveI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨f, fs, f0, f1, fl, fsum, fK⟩ : ∃ f : ℕ → M → ℝ,
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) (f n)) ∧ (∀ n x, 0 ≤ f n x) ∧
      (∀ n x, f n x ≤ 1) ∧ LocallyFinite (fun n => tsupport (f n)) ∧
      (∀ x, finsum (fun n => f n x) = 1) ∧
      ∀ n, ∃ K : Set M, IsCompact K ∧ tsupport (f n) ⊆ K := by
    let K := CompactExhaustion.choice M
    obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I
      (isClosed_univ : IsClosed (Set.univ : Set M)) (fun n : ℕ => interior (K (n + 1)))
      (fun n => isOpen_interior) (fun x _ => by
        obtain ⟨n, hn⟩ := K.exists_mem x
        exact Set.mem_iUnion.2 ⟨n, K.subset_interior_succ n hn⟩)
    exact ⟨fun n x => f n x, fun n => (f n).contMDiff, fun n x => f.nonneg n x,
      fun n x => f.le_one n x, f.locallyFinite.closure, fun x => f.sum_eq_one (Set.mem_univ x),
      fun n => ⟨K (n + 1), K.isCompact _, (hf n).trans interior_subset⟩⟩
  obtain ⟨δ, hδ, hδs⟩ := ENNReal.exists_pos_sum_of_countable'
    (lt_min hε (zero_lt_one : (0 : ENNReal) < 1)).ne' ℕ
  have hw (n : ℕ) : ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) w ∧
      (∀ x, 0 ≤ w x ∧ w x ≤ f n x) ∧ (∀ x ∈ P, w =ᶠ[nhds x] f n) ∧ μ (tsupport w) ≤ δ n ∧
        ∀ i, ofReal (2 * 2 ^ n) * (∫⁻ x, ofReal ((D i w x) ^ 2) ∂μ) ≤ δ n := by
    obtain ⟨K, hK, hfK⟩ := fK n
    obtain ⟨N, hN, hη⟩ := h K hK
    have h1 : (1 : ℝ) ≤ 2 * 2 ^ n := by
      have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
      linarith
    obtain ⟨κ, hκ, e, hle⟩ := exists_mul_eq (m := ofReal (2 * 2 ^ n))
      (ENNReal.one_le_ofReal.2 h1) ENNReal.ofReal_ne_top (hδ n)
    obtain ⟨w, a, b, c, d, e'⟩ := exists_piece hD hK hN hη (fs n) (f0 n) (f1 n) hfK hκ
    exact ⟨w, a, b, c, d.trans hle, fun i =>
      (mul_le_mul' le_rfl (e' i)).trans_eq ((mul_comm _ _).trans e)⟩
  choose w ws w01 wP wv we using hw
  have w0 {n : ℕ} {z : M} (h0 : f n z = 0) : w n z = 0 :=
    le_antisymm ((w01 n z).2.trans_eq h0) (w01 n z).1
  have hloc (x : M) : ∃ s : Finset ℕ, ∀ᶠ z in nhds x,
      finsum (fun n => w n z) = ∑ n ∈ s, w n z ∧ ∑ n ∈ s, f n z = 1 := by
    obtain ⟨U, hU, hfin⟩ := fl x
    refine ⟨hfin.toFinset, ?_⟩
    filter_upwards [hU] with z hz
    have h0 (n : ℕ) (hn : n ∉ hfin.toFinset) : f n z = 0 := by_contra fun h0 =>
      hn (hfin.mem_toFinset.2 ⟨z, subset_tsupport (f n) h0, hz⟩)
    refine ⟨finsum_eq_sum_of_support_subset _ fun n hn => ?_,
      (finsum_eq_sum_of_support_subset _ fun n hn => ?_).symm.trans (fsum z)⟩
    · exact by_contra fun hs => hn (w0 (h0 n fun h => hs (Finset.mem_coe.2 h)))
    · exact by_contra fun hs => hn (h0 n fun h => hs (Finset.mem_coe.2 h))
  have h1 (q : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => p.1)
    (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have hg (s : Finset ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat)
      (fun z => 1 - ∑ n ∈ s, w n z) :=
    smooth_comp₂ (frame_sum hD ws s).1 (frame_sum hD ws s).1 (Φ := fun p => 1 - p.1)
      (contDiff_const.sub contDiff_fst)
  have hev (x : M) : ∃ s : Finset ℕ, (fun z => 1 - finsum fun n => w n z) =ᶠ[nhds x]
      fun z => 1 - ∑ n ∈ s, w n z := by
    obtain ⟨s, hs⟩ := hloc x
    exact ⟨s, hs.mono fun z hz => congrArg (fun r : ℝ => 1 - r) hz.1⟩
  refine ⟨fun z => 1 - finsum fun n => w n z, fun x => ?_, fun x => ?_, ?_, ?_, fun i => ?_⟩
  · obtain ⟨s, hs⟩ := hev x
    exact (hg s).contMDiffAt.congr_of_eventuallyEq hs
  · obtain ⟨s, hs⟩ := hloc x
    obtain ⟨a, b⟩ := hs.self_of_nhds
    have c : 0 ≤ ∑ n ∈ s, w n x := Finset.sum_nonneg fun n _ => (w01 n x).1
    have d : ∑ n ∈ s, w n x ≤ ∑ n ∈ s, f n x := Finset.sum_le_sum fun n _ => (w01 n x).2
    show 1 - (finsum fun n => w n x) ∈ Set.Icc (0 : ℝ) 1
    rw [a]
    exact ⟨by linarith, by linarith⟩
  · refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    obtain ⟨s, hs⟩ := hloc x
    have hall : ∀ᶠ z in nhds x, ∀ n ∈ s, w n z = f n z :=
      (Filter.eventually_all_finset s).2 fun n _ => wP n x hx
    filter_upwards [hs, hall] with z a b
    rw [a.1, Finset.sum_congr rfl b, a.2, sub_self]
  · have hsub (n : ℕ) : tsupport (w n) ⊆ tsupport (f n) := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
      have h0 : f n x ≠ 0 := fun h0 => hx (w0 h0)
      exact subset_tsupport (f n) h0
    have hs : tsupport (fun x => 1 - (1 - finsum fun n => w n x)) ⊆ ⋃ n, tsupport (w n) := by
      refine closure_minimal (fun x hx => ?_)
        ((fl.subset hsub).isClosed_iUnion fun n => isClosed_tsupport _)
      by_contra hn
      have h0 (n : ℕ) : w n x = 0 := by_contra fun h0 =>
        hn (Set.mem_iUnion.2 ⟨n, subset_tsupport (w n) h0⟩)
      have h2 : 1 - (1 - finsum fun n => w n x) = 0 := by simp [h0]
      exact hx h2
    exact (MeasureTheory.measure_mono hs).trans ((MeasureTheory.measure_iUnion_le _).trans
      ((ENNReal.tsum_le_tsum wv).trans (hδs.le.trans (min_le_left _ _))))
  · have key (x : M) : ofReal ((D i (fun z => 1 - finsum fun n => w n z) x) ^ 2) ≤
        ∑' n, ofReal (2 * 2 ^ n) * ofReal ((D i (w n) x) ^ 2) := by
      obtain ⟨s, hs⟩ := hev x
      have e1 : D i (fun z => 1 - ∑ n ∈ s, w n z) x = -D i (fun z => ∑ n ∈ s, w n z) x :=
        frame_comp₂ hD (frame_sum hD ws s).1 (frame_sum hD ws s).1 i x (Φ := fun p => 1 - p.1)
          ((h1 _).const_sub 1)
      rw [frame_congr hD (hg s) hs i, e1, (frame_sum hD ws s).2 i x, neg_sq]
      refine (ENNReal.ofReal_le_ofReal (sq_sum_le (fun n => D i (w n) x) s)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
      refine (Finset.sum_le_sum fun n _ => ?_).trans (ENNReal.sum_le_tsum s)
      exact (ENNReal.ofReal_mul (by positivity)).le
    refine (MeasureTheory.lintegral_mono key).trans ?_
    rw [MeasureTheory.lintegral_tsum fun n =>
      ((hD.aemeasurable i (w n) (ws n)).pow_const 2).ennreal_ofReal.const_mul _]
    refine (ENNReal.tsum_le_tsum fun n => ?_).trans (hδs.le.trans (min_le_right _ _))
    rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact we n i

omit [MeasurableSpace M] in
/-- The derivative of a smooth function along a continuous vector field is continuous. -/
private theorem continuousOn_mfderiv_apply [IsManifold I ((⊤ : ENat) : WithTop ENat) M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) f)
    {v : (x : M) → TangentSpace I x} {s : Set M}
    (hv : ContinuousOn (fun x => (⟨x, v x⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun x => (mfderiv I 𝓘(ℝ, ℝ) f x (v x) : ℝ)) s := by
  have h1 : Continuous (tangentMap I 𝓘(ℝ, ℝ) f) := hf.continuous_tangentMap (by simp)
  have h2 : Continuous (fun p : TangentBundle 𝓘(ℝ, ℝ) ℝ => (p.2 : ℝ)) := by
    first
      | exact continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous
      | exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := 0)).continuous
  exact h2.comp_continuousOn (h1.comp_continuousOn hv)

/-- An orthogonal matrix and its transpose in turn. -/
private theorem sum_turn {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (d : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j, A j i * ∑ l, A j l * d l = d i := by
  have h : star A * A = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1
  have e : Matrix.mulVec (star A) (Matrix.mulVec A d) = d := by
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  exact congrFun e i

/-- The entries of an orthogonal matrix. -/
private theorem abs_turn_le {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (j i : Fin 4) : |A j i| ≤ 1 := by
  have h : star A * A = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1
  have e : ∑ j, A j i * A j i = 1 :=
    (congrFun (congrFun h i) i).trans (Matrix.one_apply_eq i)
  have h1 : A j i * A j i ≤ ∑ j, A j i * A j i :=
    Finset.single_le_sum (f := fun j => A j i * A j i) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  rw [e] at h1
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- Derivatives along a frame that orthogonal matrices turn to smooth frames. -/
private theorem isFrameDeriv_of_turn [IsManifold I ((⊤ : ENat) : WithTop ENat) M]
    [OpensMeasurableSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {ι : Type*} [Countable ι]
    {U : ι → Set M} {A : ι → M → Matrix (Fin 4) (Fin 4) ℝ} (hU : ∀ k, IsOpen (U k))
    (hUx : ∀ x, ∃ k, x ∈ U k)
    (hA : ∀ k x, A k x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAm : ∀ k i j, Measurable fun x => A k x i j)
    (he : ∀ k j, ContinuousOn
      (fun x => (⟨x, ∑ l, A k x j l • e l x⟩ : TangentBundle I M)) (U k))
    (hDe : ∀ i (f : M → ℝ) x (L : E →L[ℝ] ℝ), HasMFDerivAt I 𝓘(ℝ, ℝ) f x L →
      D i f x = L (e i x)) : IsFrameDeriv I μ D := by
  have hL (L : E →L[ℝ] ℝ) (c : Fin 4 → ℝ) (b : Fin 4 → E) :
      L (∑ l, c l • b l) = ∑ l, c l * L (b l) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul L _ _
  have key {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) f) (k : ι) :
      ∃ q : Fin 4 → M → ℝ, (∀ j, ContinuousOn (q j) (U k)) ∧
        ∀ i x, D i f x = ∑ j, A k x j i * q j x := by
    refine ⟨fun j x => mfderiv I 𝓘(ℝ, ℝ) f x (∑ l, A k x j l • e l x),
      fun j => continuousOn_mfderiv_apply hf (he k j), fun i x => ?_⟩
    obtain ⟨L, hL'⟩ := exists_deriv hf x
    have hq (j : Fin 4) : (mfderiv I 𝓘(ℝ, ℝ) f x (∑ l, A k x j l • e l x) : ℝ) =
        ∑ l, A k x j l * D l f x := by
      have e1 : (mfderiv I 𝓘(ℝ, ℝ) f x (∑ l, A k x j l • e l x) : ℝ) =
          L (∑ l, A k x j l • e l x) :=
        congrArg (fun N : E →L[ℝ] ℝ => N (∑ l, A k x j l • e l x)) hL'.mfderiv
      refine e1.trans ((hL L (fun l => A k x j l) fun l => e l x).trans ?_)
      exact Finset.sum_congr rfl fun l _ =>
        congrArg (fun r : ℝ => A k x j l * r) (hDe l f x L hL').symm
    refine (sum_turn (hA k x) (fun l => D l f x) i).symm.trans ?_
    exact Finset.sum_congr rfl fun j _ => congrArg (fun r : ℝ => A k x j i * r) (hq j).symm
  refine ⟨fun i x => ⟨e i x, fun f L h => hDe i f x L h⟩, fun i f hf => ?_, fun f hf K hK => ?_⟩
  · have h1 (k : ι) : AEMeasurable (D i f) (μ.restrict (U k)) := by
      obtain ⟨q, hq, hd⟩ := key hf k
      have m (j : Fin 4) : AEMeasurable (fun x => A k x j i * q j x) (μ.restrict (U k)) :=
        (hAm k j i).aemeasurable.mul ((hq j).aemeasurable (hU k).measurableSet)
      have e1 : D i f = fun x => A k x 0 i * q 0 x + A k x 1 i * q 1 x + A k x 2 i * q 2 x +
          A k x 3 i * q 3 x := funext fun x => (hd i x).trans (Fin.sum_univ_four _)
      rw [e1]
      exact (((m 0).add (m 1)).add (m 2)).add (m 3)
    have h2 := aemeasurable_iUnion_iff.2 h1
    have h3 : ⋃ k, U k = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hUx x)
    rwa [h3, MeasureTheory.Measure.restrict_univ] at h2
  · refine hK.induction_on (p := fun t => ∃ b : ℝ, ∀ x ∈ t, ∀ i, |D i f x| ≤ b)
      ⟨0, fun x hx => hx.elim⟩ (fun s t hst ⟨b, hb⟩ => ⟨b, fun x hx => hb x (hst hx)⟩)
      (fun s t ⟨b, hb⟩ ⟨c, hc⟩ => ⟨max b c, fun x hx i => hx.elim
        (fun hx => (hb x hx i).trans (le_max_left _ _))
        fun hx => (hc x hx i).trans (le_max_right _ _)⟩) fun x _ => ?_
    obtain ⟨k, hk⟩ := hUx x
    obtain ⟨q, hq, hd⟩ := key hf k
    have h1 : ∀ᶠ z in nhds x, ∀ j, |q j z| < |q j x| + 1 := Filter.eventually_all.2 fun j =>
      ((hq j).continuousAt ((hU k).mem_nhds hk)).abs.eventually
        (eventually_lt_nhds (lt_add_one _))
    refine ⟨{z | ∀ j, |q j z| < |q j x| + 1}, mem_nhdsWithin_of_mem_nhds h1,
      ∑ j, (|q j x| + 1), fun z hz i => ?_⟩
    rw [hd i z]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_turn_le (hA k z) j i)).trans (hz j).le

end Thin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {j : X → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hD : IsStructureOf D S G)
  (hj : ∀ y : Cover I X, D.IsCoverAt I (j ∘ proj) y) (hjs : Function.Surjective j)
  (h : IsCobordism W G A₀ R F (cylinderPoint ∘ j)) (hW : ∀ t, ∀ x ∈ W t, (t, x) ∉ S)

/-- The projection from the cover is continuous. -/
private theorem continuous_proj_cover : Continuous (proj : Cover I X → X) := by
  first
    | exact FurtherProofs.Orbifold.OrbifoldSpace.continuous_proj
    | exact FurtherProofs.Orbifold.OrbifoldSpace.continuous_proj ..
    | exact FurtherProofs.Orbifold.OrbifoldSpace.proj_continuous
    | exact FurtherProofs.Orbifold.OrbifoldSpace.isOpenQuotientMap_proj.continuous
    | exact FurtherProofs.Orbifold.OrbifoldSpace.isQuotientMap_proj.continuous
    | fun_prop
    | continuity

/-- The derivatives along the frame of the cover. -/
private theorem isFrameDeriv_cover : IsFrameDeriv I T.cover.volume
    (fun i (f : Cover I X → ℝ) x => Manifold.frameDeriv T.cover.frame i f x) := by
  haveI := T.cover.countable_index
  refine isFrameDeriv_of_turn (e := T.cover.frame) (U := T.cover.source) (A := T.cover.turn)
    T.cover.isOpen_source T.cover.exists_mem_source T.cover.turn_mem
    (fun k i j => (T.cover.measurable_turn k i j).mono OpensMeasurableSpace.borel_le le_rfl)
    (fun k i => ((T.cover.isLocalFrameOn k).contMDiffOn i).continuousOn) fun i f x L hL => ?_
  first
    | exact congrArg (fun N : E →L[ℝ] ℝ => N (T.cover.frame i x)) hL.mfderiv
    | (unfold Manifold.frameDeriv; rw [hL.mfderiv])
    | simp [Manifold.frameDeriv, hL.mfderiv]

/-- A closed set is thin over the orbifold when its parts in compact sets are. -/
private theorem isThin_of_forall_isCompact {Q : Set X}
    (hc : IsClosed ((proj : Cover I X → X) ⁻¹' Q))
    (hQ : ∀ K : Set X, IsCompact K → FurtherProofs.InstantonKnot.IsThin T.cover
      ((proj : Cover I X → X) ⁻¹' (K ∩ Q))) :
    FurtherProofs.InstantonKnot.IsThin T.cover ((proj : Cover I X → X) ⁻¹' Q) := by
  haveI : LocallyCompactSpace (Cover I X) := Manifold.locallyCompact_of_finiteDimensional I
  haveI : SigmaCompactSpace (Cover I X) := inferInstance
  have hq (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]
  have hF := isFrameDeriv_cover (T := T)
  refine ⟨hc, 1, fun ε hε => ?_⟩
  obtain ⟨η, s, r, z, v, e⟩ := exists_cutoff_of_isCompact hF
    (P := (proj : Cover I X → X) ⁻¹' Q) (fun K hK => by
      refine ⟨(proj : Cover I X → X) ⁻¹' (proj '' K ∩ Q),
        fun y hy => ⟨⟨y, hy.2, rfl⟩, hy.1⟩, ?_⟩
      obtain ⟨C, hC⟩ := (hQ _ (hK.image continuous_proj_cover)).exists_bound
      refine exists_cutoff_small hF C.2 fun ε hε => ?_
      obtain ⟨η, s, r, z, v, e⟩ := hC ε hε
      refine ⟨η, s, r, z, v, fun i => ?_⟩
      have e1 := e i
      simp only [hq] at e1
      exact e1.trans_eq (ENNReal.ofReal_coe_nnreal (p := C)).symm) hε
  refine ⟨η, s, r, z, v, fun i => ?_⟩
  simp only [hq]
  exact (e i).trans_eq ENNReal.coe_one.symm

/-- The chosen gauge at a point is defined there. -/
private theorem mem_source_index (y : Cover I X) : y ∈ T.cover.source (T.cover.index y) := by
  first
    | exact (T.cover.exists_mem_source y).choose_spec
    | exact T.cover.mem_source_index y
    | exact T.cover.mem_source y
    | exact T.cover.mem_index y

/-- The changes from a gauge with trivial turns are smooth. -/
private theorem contMDiffAt_turn {y : Cover I X} {k₀ k : T.cover.Index}
    (h₀ : y ∈ T.cover.source k₀) (hk : y ∈ T.cover.source k)
    (hF : ∀ z ∈ T.cover.source k, ∀ q : ℍ[ℝ], F.onCover.turn k z q = q) (p : ℍ[ℝ]) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ((⊤ : ENat) : WithTop ENat) (fun z => F.cover.turn k₀ z p) y := by
  have h1 := (F.cover.contMDiffOn_turn k₀ k p).contMDiffAt
    (((T.cover.isOpen_source k₀).inter (T.cover.isOpen_source k)).mem_nhds ⟨h₀, hk⟩)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz
  exact (congrArg (F.cover.turn k₀ z)
    (symm_eq_self (t := F.cover.turn k z) (hF z hz) p)).symm

/-- Functions that are smooth in a gauge with trivial turns are smooth over the orbifold. -/
private theorem isSmoothAt_of_turn {f : X → ℍ[ℝ]} {x : X} {y : Cover I X}
    (hy : y = FurtherProofs.Orbifold.OrbifoldSpace.lift x) {k : T.cover.Index}
    (hk : y ∈ T.cover.source k)
    (hF : ∀ z ∈ T.cover.source k, ∀ q : ℍ[ℝ], F.onCover.turn k z q = q)
    (hf : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ((⊤ : ENat) : WithTop ENat)
      (f ∘ (proj : Cover I X → X)) y) : F.IsSmoothAt f x := by
  obtain ⟨C, hC, hC'⟩ := exists_clm (τ := F.cover.turn (T.cover.index y)) (y := y)
    (contMDiffAt_turn (mem_source_index y) hk hF)
  have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ((⊤ : ENat) : WithTop ENat)
      (fun z => F.cover.turn (T.cover.index y) z ((f ∘ (proj : Cover I X → X)) z)) y :=
    (hC'.clm_apply hf).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (hC z _).symm)
  subst hy
  exact h1

/-- The covariant derivative in any gauge in terms of a gauge with trivial turns. -/
private theorem turn_symm_deriv {f : Cover I X → ℍ[ℝ]} {y : Cover I X} {k₀ k : T.cover.Index}
    (h₀ : y ∈ T.cover.source k₀) (hk : y ∈ T.cover.source k)
    (hF : ∀ z ∈ T.cover.source k, ∀ q : ℍ[ℝ], F.onCover.turn k z q = q) {L : E →L[ℝ] ℍ[ℝ]}
    (hL : HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) f y L) (i : Fin 4) :
    (F.cover.turn k₀ y).symm
      (Manifold.frameDeriv T.cover.frame i (fun z => F.cover.turn k₀ z (f z)) y +
        F.cover.form k₀ i y (F.cover.turn k₀ y (f y))) =
      L (T.cover.frame i y) + F.cover.form k i y (f y) := by
  have hfd {u : Cover I X → ℍ[ℝ]} {K : E →L[ℝ] ℍ[ℝ]} (hu : HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) u y K) :
      Manifold.frameDeriv T.cover.frame i u y = K (T.cover.frame i y) := by
    first
      | exact congrArg (fun N : E →L[ℝ] ℍ[ℝ] => N (T.cover.frame i y)) hu.mfderiv
      | (unfold Manifold.frameDeriv; rw [hu.mfderiv])
      | simp [Manifold.frameDeriv, hu.mfderiv]
  obtain ⟨C, hC, hC'⟩ := exists_clm (τ := F.cover.turn k₀) (y := y) (contMDiffAt_turn h₀ hk hF)
  obtain ⟨N, hN⟩ : ∃ N : E →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ],
      HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) C y N :=
    ⟨_, (hC'.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have hc : HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) (fun _ : Cover I X => f y) y (0 : E →L[ℝ] ℍ[ℝ]) :=
    hasMFDerivAt_const _ _
  obtain ⟨K, hK, hKv⟩ := exists_hasMFDerivAt_apply hN hL
  obtain ⟨K', hK', hKv'⟩ := exists_hasMFDerivAt_apply hN hc
  have e1 : Manifold.frameDeriv T.cover.frame i (fun z => F.cover.turn k₀ z (f z)) y =
      F.cover.turn k₀ y (L (T.cover.frame i y)) + N (T.cover.frame i y) (f y) :=
    (hfd (hK.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (hC z _).symm))).trans
        ((hKv _).trans (congrArg (· + _) (hC y _)))
  have hev : (fun z => F.cover.turn k₀ z ((F.cover.turn k z).symm (f y))) =ᶠ[nhds y]
      fun z => C z (f y) := by
    filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz
    exact (congrArg (F.cover.turn k₀ z)
      (symm_eq_self (t := F.cover.turn k z) (hF z hz) (f y))).trans (hC z _).symm
  have e2 : Manifold.frameDeriv T.cover.frame i
      (fun z => F.cover.turn k₀ z ((F.cover.turn k z).symm (f y))) y =
        N (T.cover.frame i y) (f y) :=
    (hfd (hK'.congr_of_eventuallyEq hev)).trans
      ((hKv' _).trans ((congrArg (· + _) (map_zero (C y))).trans (zero_add _)))
  have e3 : F.cover.turn k₀ y (F.cover.form k i y (f y)) =
      N (T.cover.frame i y) (f y) + F.cover.form k₀ i y (F.cover.turn k₀ y (f y)) := by
    have hs := symm_eq_self (t := F.cover.turn k y) (hF y hk)
    have e := F.cover.turn_form k₀ k i y (f y) h₀ hk
    rw [hs, hs] at e
    exact e.trans (congrArg (· + _) e2)
  rw [e1, add_assoc, ← e3, ← map_add (F.cover.turn k₀ y), LinearIsometryEquiv.symm_apply_apply]

/-- The connection form is the commutator with the potential. -/
private theorem form_eq_commutator (k : T.cover.Index) (i : Fin 4) (y : Cover I X) (p : ℍ[ℝ]) :
    F.onCover.form k i y p =
      F.onCover.potential k i y * p - p * F.onCover.potential k i y := by
  obtain ⟨b, c, d, hq⟩ := exists_derivation (D := F.onCover.form k i y)
    (F.onCover.form_mul k i y)
  first
    | exact F.onCover.form_eq ..
    | exact F.onCover.form_apply ..
    | exact F.onCover.form_eq_lie ..
    | exact F.onCover.form_eq_potential ..
    | exact F.onCover.form_eq_lie_potential ..
    | exact F.onCover.form_eq_commutator ..
    | exact F.onCover.form_eq_sub ..
    | exact F.onCover.form_apply_eq ..
    | exact F.onCover.form_potential ..
    | exact F.onCover.potential_spec ..
    | exact (F.onCover.lie_potential ..).symm
    | exact (F.onCover.potential_lie ..).symm
    | (unfold FurtherProofs.InstantonKnot.QuaternionBundle.potential
       generalize_proofs h
       first
         | exact h.choose_spec p
         | exact h.choose_spec.2 p
         | exact h.choose_spec.1 p
         | exact (h.choose_spec p).symm)
    | (unfold FurtherProofs.InstantonKnot.QuaternionBundle.potential
       simp only [hq]
       ext <;> simp [imUnit, Fin.sum_univ_succ] <;> ring
       done)
    | (unfold FurtherProofs.InstantonKnot.QuaternionBundle.potential
       rfl)

/-- The covariant derivative in a gauge with trivial turns. -/
private theorem deriv_eq_of_turn {f : X → ℍ[ℝ]} {x : X} {y : Cover I X}
    (hy : y = FurtherProofs.Orbifold.OrbifoldSpace.lift x) (hyx : proj y = x)
    {k : T.cover.Index} (hk : y ∈ T.cover.source k)
    (hF : ∀ z ∈ T.cover.source k, ∀ q : ℍ[ℝ], F.onCover.turn k z q = q) {L : E →L[ℝ] ℍ[ℝ]}
    (hL : HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) (f ∘ (proj : Cover I X → X)) y L) (i : Fin 4) :
    F.deriv i f x = L (T.cover.frame i y) +
      (F.onCover.potential k i y * f x - f x * F.onCover.potential k i y) := by
  have e1 := turn_symm_deriv (F := F) (f := f ∘ (proj : Cover I X → X))
    (k₀ := T.cover.index y) (mem_source_index y) hk hF hL i
  have e2 : F.deriv i f x = L (T.cover.frame i y) + F.cover.form k i y (f (proj y)) := by
    subst hy
    exact e1
  rw [hyx] at e2
  exact e2.trans (congrArg (L (T.cover.frame i y) + ·) (form_eq_commutator (F := F) k i y (f x)))

/-- Smooth functions over a cobordism on the cover, and their derivatives along the frame. -/
private theorem exists_hasMFDerivAt {c : Cover I X → ℝ × ℍ[ℝ]}
    (hR : FurtherProofs.InstantonKnot.IsCobordismReading W G A₀ R F.onCover c)
    (hg : IsSmoothOver W g) {f : Cover I X → ℍ[ℝ]}
    (hf : ∀ z, (c z).2 ∈ W (c z).1 → f z = g (c z).1 (c z).2) {y : Cover I X}
    (hy : (c y).2 ∈ W (c y).1) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ((⊤ : ENat) : WithTop ENat) f y ∧
      ∃ L : E →L[ℝ] ℍ[ℝ], HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) f y L ∧ ∀ i : Fin 4,
        L (T.cover.frame i y) =
          R (c y).1 (c y).2 i 0 • deriv (fun s => g s (c y).2) (c y).1 +
            ∑ a : Fin 3, R (c y).1 (c y).2 i a.succ •
              fderiv ℝ (fun z => g (c y).1 (‖z‖⁻¹ • z)) (c y).2 ((c y).2 * imUnit a) := by
  have hn (z : Cover I X) : ‖(c z).2‖⁻¹ • (c z).2 = (c z).2 := by
    rw [hR.norm_eq_one z, inv_one, one_smul]
  have hP : ContMDiff I 𝓘(ℝ, ℝ × ℍ[ℝ]) ((⊤ : ENat) : WithTop ENat) c := hR.contMDiff
  have ho : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1} := hR.isOpen
  have hy' : c y ∈ {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1} := by
    rw [Set.mem_setOf_eq, hn]
    exact hy
  have hG : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat)
      (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) (c y) :=
    ContDiffOn.contDiffAt hg (ho.mem_nhds hy')
  have hev : f =ᶠ[nhds y] (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) ∘ c := by
    filter_upwards [hP.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hy')] with z hz
    have hz' : ‖(c z).2‖⁻¹ • (c z).2 ∈ W (c z).1 := hz
    rw [hn] at hz'
    show f z = g (c z).1 (‖(c z).2‖⁻¹ • (c z).2)
    rw [hn]
    exact hf z hz'
  refine ⟨(hG.contMDiffAt.comp y hP.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℍ[ℝ] →L[ℝ] ℍ[ℝ],
      HasFDerivAt (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) L (c y) :=
    ⟨_, (hG.differentiableAt (by simp)).hasFDerivAt⟩
  have h1 := (hP.contMDiffAt (x := y)).mdifferentiableAt (by simp) |>.hasMFDerivAt
  refine ⟨_, (hL.hasMFDerivAt.comp y h1).congr_of_eventuallyEq hev, fun i => ?_⟩
  have hs (r : ℝ) (w : ℍ[ℝ]) : L (r, w) = r • L (1, 0) + L (0, w) := by
    rw [← map_smul, ← map_add]
    simp
  have d1 : HasDerivAt (fun s => g s (‖(c y).2‖⁻¹ • (c y).2)) (L (1, 0)) (c y).1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (c y).2)) (c y).1 hL
      ((hasDerivAt_id (c y).1).prodMk (hasDerivAt_const (c y).1 (c y).2))
  rw [hn y] at d1
  have d2 (w : ℍ[ℝ]) :
      fderiv ℝ (fun z => g (c y).1 (‖z‖⁻¹ • z)) (c y).2 w = L (0, w) :=
    congrArg (fun M : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => M w)
      (HasFDerivAt.comp (f := fun z : ℍ[ℝ] => ((c y).1, z)) (c y).2 hL
        ((hasFDerivAt_const (c y).1 (c y).2).prodMk (hasFDerivAt_id (c y).2))).fderiv
  have e : L (R (c y).1 (c y).2 i 0,
      ∑ a : Fin 3, R (c y).1 (c y).2 i a.succ • ((c y).2 * imUnit a)) =
        R (c y).1 (c y).2 i 0 • deriv (fun s => g s (c y).2) (c y).1 +
          ∑ a : Fin 3, R (c y).1 (c y).2 i a.succ •
            fderiv ℝ (fun z => g (c y).1 (‖z‖⁻¹ • z)) (c y).2 ((c y).2 * imUnit a) := by
    rw [hs, ← d2, map_sum, d1.deriv]
    simp only [map_smul]
  exact (congrArg L (hR.mfderiv_frame i hy)).trans e

/-- Points of the orbifold lift to the cover. -/
private theorem exists_eq_lift (x : X) : ∃ y : Cover I X,
    y = FurtherProofs.Orbifold.OrbifoldSpace.lift x ∧ proj y = x :=
  ⟨_, rfl, by
    first
      | exact FurtherProofs.Orbifold.OrbifoldSpace.proj_lift x
      | exact FurtherProofs.Orbifold.OrbifoldSpace.proj_lift
      | simp
      | exact Function.surjInv_eq _ x⟩

include h in
/-- Smooth functions over a cobordism are differentiable in both variables. -/
private theorem differentiableAt_of_isSmoothOver (hg : IsSmoothOver W g) {t : ℝ} {x : ℍ[ℝ]}
    (hx : x ∈ W t) : ‖x‖⁻¹ • x = x ∧ DifferentiableAt ℝ (fun s => g s x) t ∧
      DifferentiableAt ℝ (fun y => g t (‖y‖⁻¹ • y)) x := by
  obtain ⟨y, hy⟩ := h.mem_range hx
  have h1 : ‖x‖ = 1 := by
    have h2 : (cylinderPoint (j y)).2 = x := congrArg Prod.snd hy
    have h3 : ‖((j y).2 : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere _
    rw [← h2]
    first
      | exact (LinearIsometryEquiv.norm_map toQuaternion _).trans h3
      | exact (LinearIsometryEquiv.norm_map Quaternion.linearIsometryEquivTuple.symm _).trans h3
      | simp [cylinderPoint, toQuaternion, h3]
  have h2 : ‖x‖⁻¹ • x = x := by rw [h1, inv_one, one_smul]
  have hx' : ‖x‖⁻¹ • x ∈ W t := by rwa [h2]
  have ho : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1} := h.isReading.isOpen
  have h3 : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) (t, x) :=
    (ContDiffOn.contDiffAt hg (ho.mem_nhds hx')).differentiableAt (by simp)
  refine ⟨h2, ?_, h3.comp x (f := fun y => (t, y))
    ((differentiableAt_const t).prodMk differentiableAt_id)⟩
  have h4 := h3.comp t (f := fun s => (s, x)) (differentiableAt_id.prodMk (differentiableAt_const x))
  simpa only [Function.comp_def, h2] using h4

include h in
/-- Two orbits are equal when one contains a point of the other. -/
private theorem orbit_eq_iff_mem :
    cobordismGaugeOrbit W A = cobordismGaugeOrbit W B ↔ B ∈ cobordismGaugeOrbit W A := by
  have hr (A : PairPath) : A ∈ cobordismGaugeOrbit W A := by
    have hc : IsSmoothOver W (fun _ _ => (1 : ℍ[ℝ])) := contDiffOn_const
    refine ⟨fun _ _ => 1, hc, fun _ _ _ => norm_one, fun t x hx =>
      ⟨by simp, fun a => ?_⟩⟩
    obtain ⟨v, hv⟩ := exists_gaugeTransform_eq a (differentiableAt_of_isSmoothOver h hc hx).1
    exact ((hv (fun _ => 1) (differentiableAt_const _) (A t).2).trans (by simp)).symm
  have hm {A B C : PairPath} (hB : B ∈ cobordismGaugeOrbit W A)
      (hC : C ∈ cobordismGaugeOrbit W B) : C ∈ cobordismGaugeOrbit W A := by
    obtain ⟨g, hg, g1, eg⟩ := hB
    obtain ⟨k, hk, k1, ek⟩ := hC
    refine ⟨fun t x => g t x * k t x, ContDiffOn.mul hg hk, fun t x hx => by
      rw [norm_mul, g1 t x hx, k1 t x hx, one_mul], fun t x hx => ?_⟩
    obtain ⟨h2, dg, dg'⟩ := differentiableAt_of_isSmoothOver h hg hx
    obtain ⟨-, dk, dk'⟩ := differentiableAt_of_isSmoothOver h hk hx
    have hg0 : g t x ≠ 0 := norm_ne_zero_iff.1 (by simp [g1 t x hx])
    refine ⟨?_, fun a => ?_⟩
    · have e1 : deriv (fun s => g s x * k s x) t =
          deriv (fun s => g s x) t * k t x + g t x * deriv (fun s => k s x) t :=
        (dg.hasDerivAt.mul dk.hasDerivAt).deriv
      refine (ek t x hx).1.trans ?_
      rw [(eg t x hx).1]
      exact (gauge_mul hg0 _ _ _ _).trans (congrArg (fun d => (g t x * k t x)⁻¹ * (A t).1 x *
        (g t x * k t x) + (g t x * k t x)⁻¹ * d) e1.symm)
    · exact ((ek t x hx).2 a).trans
        (gaugeTransform_comp (f := g t) (k := k t) h2 dg' dk' hg0 ((eg t x hx).2 a))
  have hs {A B : PairPath} (hB : B ∈ cobordismGaugeOrbit W A) : A ∈ cobordismGaugeOrbit W B := by
    obtain ⟨g, hg, g1, eg⟩ := hB
    refine ⟨fun t x => (g t x)⁻¹, contDiffOn_inv hg fun p hp => g1 _ _ hp,
      fun t x hx => by rw [norm_inv, g1 t x hx, inv_one], fun t x hx => ?_⟩
    obtain ⟨h2, dg, dg'⟩ := differentiableAt_of_isSmoothOver h hg hx
    have hg0 : g t x ≠ 0 := norm_ne_zero_iff.1 (by simp [g1 t x hx])
    refine ⟨?_, fun a => ?_⟩
    · have e1 : deriv (fun s => (g s x)⁻¹) t =
          -((g t x)⁻¹ * deriv (fun s => g s x) t * (g t x)⁻¹) :=
        fderiv_inv_apply_eq (f := fun s : ℝ => g s x) dg hg0 1
      refine (gauge_inv hg0 ((A t).1 x) (deriv (fun s => g s x) t)).symm.trans ?_
      rw [← (eg t x hx).1, ← e1]
    · exact eq_gaugeTransform_inv (f := g t) h2 dg' hg0 ((eg t x hx).2 a)
  exact ⟨fun e => by rw [e]; exact hr B, fun hB =>
    Set.Subset.antisymm (fun _ hC => hm (hs hB) hC) fun _ hC => hm hB hC⟩

/-- The derivative of a function that carries one connection to another. -/
private theorem deriv_eq_of_gaugeTransform_eq {v : X → ℍ[ℝ]}
    {a a' : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : X} (h0 : v x ≠ 0)
    (e : F.gaugeTransform v a x = a' x) (i : Fin 4) :
    F.deriv i v x = v x * a' x i - a x i * v x := by
  have e1 : F.gaugeTransform v a x i =
      (v x)⁻¹ * a x i * v x + (v x)⁻¹ * F.deriv i v x := rfl
  rw [← e, e1]
  simp only [mul_add, mul_assoc, mul_inv_cancel_left₀ h0, add_sub_cancel_left]

include h in
/-- Smooth functions over a cobordism are smooth over the orbifold off the singular set. -/
private theorem isSmoothAt_of_isSmoothOver (hg : IsSmoothOver W g) {x : X}
    (hx : (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1) :
    F.IsSmoothAt (fun x => g (cylinderPoint (j x)).1 (cylinderPoint (j x)).2) x := by
  obtain ⟨y, hy, hyx⟩ := exists_eq_lift (I := I) x
  subst hyx
  obtain ⟨k, hk, hz⟩ := h.isReading.exists_gauge (y := y) hx
  exact isSmoothAt_of_turn hy hk (fun z hz' => (hz z hz').2.2.1)
    (exists_hasMFDerivAt h.isReading hg (fun _ _ => rfl) hx).1

include h in
/-- Gauge transformations over a cobordism are those over the orbifold. -/
private theorem gaugeTransform_eq_readPath (hg : IsSmoothOver W g)
    (h1 : ∀ t, ∀ x ∈ W t, ‖g t x‖ = 1)
    (e : ∀ t, restrict (W t) (A' t) = restrict (W t) (gaugePullback g A t)) {u : X → ℍ[ℝ]}
    (hu : ∀ x, (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1 →
      u x = g (cylinderPoint (j x)).1 (cylinderPoint (j x)).2)
    {a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (ha : ∀ x, (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1 →
      a x = readPath R (cylinderPoint ∘ j) (A - A₀) x) {x : X}
    (hx : (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1) :
    F.gaugeTransform u a x = readPath R (cylinderPoint ∘ j) (A' - A₀) x := by
  have e' := restrict_eq_gaugePullback_iff.1 (e (cylinderPoint (j x)).1) _ hx
  obtain ⟨hn, -, dg⟩ := differentiableAt_of_isSmoothOver h hg hx
  have h0 : g (cylinderPoint (j x)).1 (cylinderPoint (j x)).2 ≠ 0 :=
    norm_ne_zero_iff.1 ((h1 _ _ hx).trans_ne one_ne_zero)
  obtain ⟨y, hy, hyx⟩ := exists_eq_lift (I := I) x
  subst hyx
  obtain ⟨k, hk, hz⟩ := h.isReading.exists_gauge (y := y) hx
  obtain ⟨-, L, hL, hLi⟩ := exists_hasMFDerivAt h.isReading hg
    (f := u ∘ (proj : Cover I X → X)) (fun z hz => hu (proj z) hz) (y := y) hx
  obtain ⟨d, hd0, hds⟩ : ∃ d : Fin 4 → ℍ[ℝ],
      d 0 = deriv (fun s => g s (cylinderPoint (j (proj y))).2) (cylinderPoint (j (proj y))).1 ∧
      ∀ a : Fin 3, d a.succ =
        fderiv ℝ (fun z => g (cylinderPoint (j (proj y))).1 (‖z‖⁻¹ • z))
          (cylinderPoint (j (proj y))).2 ((cylinderPoint (j (proj y))).2 * imUnit a) :=
    ⟨Fin.cons (α := fun _ : Fin 4 => ℍ[ℝ])
      (deriv (fun s => g s (cylinderPoint (j (proj y))).2) (cylinderPoint (j (proj y))).1)
      fun a : Fin 3 => fderiv ℝ (fun z => g (cylinderPoint (j (proj y))).1 (‖z‖⁻¹ • z))
        (cylinderPoint (j (proj y))).2 ((cylinderPoint (j (proj y))).2 * imUnit a),
      rfl, fun _ => rfl⟩
  refine PiLp.ext fun i => ?_
  have e1 : F.gaugeTransform u a (proj y) i = (u (proj y))⁻¹ * a (proj y) i * u (proj y) +
      (u (proj y))⁻¹ * F.deriv i u (proj y) := rfl
  have e2 (B : PairPath) : readPath R (cylinderPoint ∘ j) B (proj y) i =
      ∑ μ, R (cylinderPoint (j (proj y))).1 (cylinderPoint (j (proj y))).2 i μ •
        component B μ (cylinderPoint (j (proj y))).1 (cylinderPoint (j (proj y))).2 := by
    first
      | rfl
      | simp [readPath]
  have e3 : F.onCover.potential k i y =
      ∑ μ, R (cylinderPoint (j (proj y))).1 (cylinderPoint (j (proj y))).2 i μ •
        component A₀ μ (cylinderPoint (j (proj y))).1 (cylinderPoint (j (proj y))).2 :=
    ((hz y hk).2.2.2 i).trans (e2 A₀)
  have e4 : L (T.cover.frame i y) =
      ∑ μ, R (cylinderPoint (j (proj y))).1 (cylinderPoint (j (proj y))).2 i μ • d μ := by
    refine (hLi i).trans (Eq.symm ((Fin.sum_univ_succ fun μ : Fin 4 =>
      R (cylinderPoint (j (proj y))).1 (cylinderPoint (j (proj y))).2 i μ • d μ).trans ?_))
    simp only [hd0, hds] <;> rfl
  have e5 (μ : Fin 4) :
      component A' μ (cylinderPoint (j (proj y))).1 (cylinderPoint (j (proj y))).2 =
        (g (cylinderPoint (j (proj y))).1 (cylinderPoint (j (proj y))).2)⁻¹ *
          component A μ (cylinderPoint (j (proj y))).1 (cylinderPoint (j (proj y))).2 *
            g (cylinderPoint (j (proj y))).1 (cylinderPoint (j (proj y))).2 +
          (g (cylinderPoint (j (proj y))).1 (cylinderPoint (j (proj y))).2)⁻¹ * d μ := by
    induction μ using Fin.cases with
    | zero =>
      rw [hd0]
      exact e'.1
    | succ b =>
      rw [hds]
      exact (e'.2 b).trans (gaugeTransform_eq_fderiv b hn _ dg _)
  have e6 (B : PairPath) (μ : Fin 4) (t : ℝ) (z : ℍ[ℝ]) :
      component (B - A₀) μ t z = component B μ t z - component A₀ μ t z := by
    induction μ using Fin.cases <;> rfl
  rw [e1, e2, deriv_eq_of_turn hy rfl hk (fun z hz' => (hz z hz').2.2.1) hL i, e3, e4, ha _ hx,
    e2, hu _ hx]
  simp only [e6]
  exact gauge_sum h0 _ _ _ _ _ e5

include h in
set_option maxHeartbeats 1000000 in
/-- Smooth functions over a cobordism that carry one connection to another extend to gauge
transformations over the orbifold. -/
private theorem exists_mem_gaugeGroup {a a' : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (ha : F.IsConnection a) (ha' : F.IsConnection a')
    (haA : ∀ x, (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1 →
      a x = readPath R (cylinderPoint ∘ j) (A - A₀) x)
    (haA' : ∀ x, (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1 →
      a' x = readPath R (cylinderPoint ∘ j) (A' - A₀) x)
    (hg : IsSmoothOver W g) (h1 : ∀ t, ∀ x ∈ W t, ‖g t x‖ = 1)
    (e : ∀ t, restrict (W t) (A' t) = restrict (W t) (gaugePullback g A t)) :
    ∃ u ∈ F.gaugeGroup, ∀ x, (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1 →
      u x = g (cylinderPoint (j x)).1 (cylinderPoint (j x)).2 := by
  obtain ⟨v, hv⟩ : ∃ v : X → ℍ[ℝ],
      v = fun x => g (cylinderPoint (j x)).1 (cylinderPoint (j x)).2 := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : Set X, ∀ x, x ∈ D' ↔
      (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1 :=
    ⟨{x | (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1}, fun _ => Iff.rfl⟩
  have hvx (x : X) : v x = g (cylinderPoint (j x)).1 (cylinderPoint (j x)).2 := congrFun hv x
  have ht (K : Set X) (hK : IsCompact K) : FurtherProofs.InstantonKnot.IsThin T.cover
      ((proj : Cover I X → X) ⁻¹' (K ∩ D'ᶜ)) := by
    have e1 : D'ᶜ = {x | ((cylinderPoint ∘ j) x).2 ∉ W ((cylinderPoint ∘ j) x).1} :=
      Set.ext fun x => not_congr (hD' x)
    rw [e1]
    exact h.isThin hK
  have hcl : IsClosed ((proj : Cover I X → X) ⁻¹' D'ᶜ) := by
    have hP : ContMDiff I 𝓘(ℝ, ℝ × ℍ[ℝ]) ((⊤ : ENat) : WithTop ENat)
        ((cylinderPoint ∘ j) ∘ (proj : Cover I X → X)) := h.isReading.contMDiff
    have ho : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1} := h.isReading.isOpen
    have e1 : (proj : Cover I X → X) ⁻¹' D'ᶜ = (((cylinderPoint ∘ j) ∘ (proj : Cover I X → X)) ⁻¹'
        {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1})ᶜ := by
      refine Set.ext fun y => not_congr ((hD' (proj y)).trans ?_)
      have hn : ‖(cylinderPoint (j (proj y))).2‖ = 1 := h.isReading.norm_eq_one y
      show _ ↔ ‖(cylinderPoint (j (proj y))).2‖⁻¹ • (cylinderPoint (j (proj y))).2 ∈
        W (cylinderPoint (j (proj y))).1
      rw [hn, inv_one, one_smul]
    rw [e1]
    exact (ho.preimage hP.continuous).isClosed_compl
  have ht' : FurtherProofs.InstantonKnot.IsThin T.cover ((proj : Cover I X → X) ⁻¹' D')ᶜ :=
    isThin_of_forall_isCompact (Q := D'ᶜ) hcl ht
  have hs : ∀ x ∈ D', F.IsSmoothAt v x := fun x hx => by
    rw [hv]
    exact isSmoothAt_of_isSmoothOver h hg ((hD' x).1 hx)
  have hn : ∀ x ∈ D', ‖v x‖ = 1 := fun x hx =>
    (congrArg norm (hvx x)).trans (h1 _ _ ((hD' x).1 hx))
  have hd : ∀ i : Fin 4, ∀ x ∈ D', F.deriv i v x = v x * a' x i - a x i * v x := fun i x hx => by
    have hx' := (hD' x).1 hx
    have e1 : F.gaugeTransform v a x = a' x :=
      (gaugeTransform_eq_readPath h hg h1 e (fun y _ => hvx y) haA hx').trans (haA' x hx').symm
    exact deriv_eq_of_gaugeTransform_eq
      (norm_ne_zero_iff.1 ((hn x hx).trans_ne one_ne_zero)) e1 i
  obtain ⟨u, hu, hug, -⟩ := QuaternionBundle.exists_mem_gaugeGroup_of_isThin (F := F) (D := D')
    (v := v) ht' ha ha' hs hn hd
  exact ⟨u, hu, fun x hx => (hug ((hD' x).2 hx)).trans (hvx x)⟩

include hD hj h hW

/-- The connections of the space of a smooth reference connection are connections over the
orbifold. -/
theorem exists_isConnection (hₒ : IsReference S W G A₀ Aₒ)
    (hA : A ∈ connectionSpace S W G V A₀ Aₒ) : ∃ a, F.IsConnection a ∧ ∀ x,
      (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1 →
        a x = readPath R (cylinderPoint ∘ j) (A - A₀) x :=
  hD.exists_isConnection_of_isCoverAt hj h hW hA.1 (isSmoothOver_of_mem hₒ hA)

include hjs

/-- Connections over the orbifold are smooth reference connections. -/
theorem isReference_of_isConnection {b : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hb : F.IsConnection b)
    (e : ∀ x, (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1 →
      b x = readPath R (cylinderPoint ∘ j) (Aₒ - A₀) x) : IsReference S W G A₀ Aₒ := by
  refine ⟨hD.isOrbifoldForm_of_isCoverAt hj hjs h hW hb e, fun μ => ?_⟩
  have h1 := h.isSmoothSection_ofPath hb
  rw [← h.restrict_eq_ofPath fun x hx => (e x hx).symm] at h1
  have h2 : IsSmoothOver W (component (fun t => restrict (W t) ((Aₒ - A₀) t)) μ) :=
    μ.cases h1.1 h1.2.1
  refine h2.congr fun p (hp : ‖p.2‖⁻¹ • p.2 ∈ W p.1) => ?_
  exact μ.cases (Set.indicator_of_mem hp _).symm fun _ => (Set.indicator_of_mem hp _).symm

set_option maxHeartbeats 1000000 in
/-- **Smooth functions between connections are gauge transformations.**  A smooth function with
values in the unit quaternions off the singular set that carries a connection of one space to one of
another is smooth over the orbifold and carries the limits to the limits. -/
theorem mem_gaugeTransformations (hₒ : IsReference S W G A₀ Aₒ) (hₒ' : IsReference S W G A₀ Aₒ')
    (hA : A ∈ connectionSpace S W G V A₀ Aₒ) (hA' : A' ∈ connectionSpace S W G V A₀ Aₒ')
    (hg : IsSmoothOver W g) (h1 : ∀ t, ∀ x ∈ W t, ‖g t x‖ = 1)
    (e : ∀ t, restrict (W t) (A' t) = restrict (W t) (gaugePullback g A t)) :
    g ∈ gaugeTransformations S W G A₀ Aₒ' Aₒ := by
  obtain ⟨a, ha, haA⟩ := exists_isConnection hD hj h hW hₒ hA
  obtain ⟨a', ha', haA'⟩ := exists_isConnection hD hj h hW hₒ' hA'
  obtain ⟨b, hb, hbA⟩ := hD.exists_isConnection_of_isCoverAt hj h hW hₒ.1 hₒ.2
  obtain ⟨b', hb', hbA'⟩ := hD.exists_isConnection_of_isCoverAt hj h hW hₒ'.1 hₒ'.2
  obtain ⟨u, hu, hug⟩ := exists_mem_gaugeGroup h ha ha' haA haA' hg h1 e
  have hr (v w : PairPath) (x : X) : readPath R (cylinderPoint ∘ j) (v - w) x =
      readPath R (cylinderPoint ∘ j) (v - A₀) x - readPath R (cylinderPoint ∘ j) (w - A₀) x := by
    rw [eq_sub_iff_add_eq, ← FurtherProofs.InstantonKnot.readPath_add, sub_add_sub_cancel]
  have h2 (x : X) (hx : (cylinderPoint (j x)).2 ∈ W (cylinderPoint (j x)).1) :
      (F.gaugeTransform u b - b') x =
        readPath R (cylinderPoint ∘ j) (gaugePullback g Aₒ - Aₒ') x := by
    rw [hr, ← hbA' x hx, ← gaugeTransform_eq_readPath (A' := gaugePullback g Aₒ) h hg h1
      (fun _ => rfl) hug hbA hx]
    rfl
  obtain ⟨δ, hδ, C, hC⟩ := exists_forall_le_exp hA'.2.2 hA.2.2
  refine ⟨hg, h1, hD.isOrbifoldForm_of_isCoverAt hj hjs h hW ((hb.gaugeTransform hu).sub hb') h2,
    δ, hδ, C + C, fun t x hx => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hC t x hx).1 (hC t x hx).2)
  have hN (v : PairPath) (y : X) (hy : cylinderPoint (j y) = (t, x)) :
      formNorm G v t x = ‖readPath R (cylinderPoint ∘ j) v y‖ := by
    rw [h.isNormFrame_formNorm.norm_eq v hx, ← hy]
    rfl
  obtain ⟨y, hy⟩ := h.mem_range hx
  have hyW : (cylinderPoint (j y)).2 ∈ W (cylinderPoint (j y)).1 := by
    rwa [show cylinderPoint (j y) = (t, x) from hy]
  have h3 : F.gaugeTransform u a y = a' y :=
    (gaugeTransform_eq_readPath h hg h1 e hug haA hyW).trans (haA' y hyW).symm
  have h4 : F.gaugeTransform u b y - b' y = (a' y - b' y) - conjForm u (a - b) y := by
    have h5 := congrFun (QuaternionBundle.gaugeTransform_add (F := F) u b (a - b)) y
    rw [add_sub_cancel, Pi.add_apply, h3] at h5
    rw [h5]
    abel
  have h5 : ‖conjForm u (a - b) y‖ = ‖a y - b y‖ := norm_conjForm (hu.2 y)
  have hN' (B B' : PairPath) : formNorm G (fun t => restrict (W t) (B t - B' t)) t x =
      formNorm G (B - B') t x := formNorm_restrict hx
  rw [hN', hN', hN _ y hy, hN _ y hy, hN _ y hy, ← h2 y hyW, hr A', hr A, ← haA' y hyW,
    ← haA y hyW, ← hbA y hyW, ← hbA' y hyW, ← h5]
  exact (congrArg norm h4).trans_le (norm_sub_le _ _)

/-- **Gauge classes and orbits.**  For smooth reference connections the gauge class of a connection
is the part of its orbit that lies in the spaces of connections. -/
theorem connectionClass_eq {Z : Set (PairPath × PairPath)}
    (hZ : ∀ p ∈ Z, p.1 = A₀ ∧ IsReference S W G A₀ p.2)
    (hA : ∃ p ∈ Z, A ∈ connectionSpace S W G V p.1 p.2) :
    spaceClass S W G Z A =
      {A' ∈ cobordismGaugeOrbit W A | ∃ p ∈ Z, A' ∈ connectionSpace S W G V p.1 p.2} := by
  refine Set.Subset.antisymm (fun C hC => ⟨mem_orbit_of_mem_spaceClass hC, ?_⟩) ?_
  · obtain ⟨_, _, p, hp, _, hC', _⟩ := hC
    exact ⟨p, hp, hC'⟩
  rintro A' ⟨⟨g, hg, h1, e⟩, p', hp', hA'⟩
  obtain ⟨p, hp, hA⟩ := hA
  have e' (t : ℝ) : restrict (W t) (A' t) = restrict (W t) (gaugePullback g A t) :=
    restrict_eq_gaugePullback_iff.2 (e t)
  obtain ⟨h2, h3⟩ := hZ p hp
  obtain ⟨h4, h5⟩ := hZ p' hp'
  refine ⟨p, hp, p', hp', hA, hA', g, ?_, e'⟩
  rw [h4]
  exact mem_gaugeTransformations (V := V) hD hj hjs h hW h3 h5 (h2 ▸ hA) (h4 ▸ hA') hg h1 e'

/-- Two connections have the same gauge class when they have the same orbit. -/
theorem connectionClass_eq_iff {Z : Set (PairPath × PairPath)}
    (hZ : ∀ p ∈ Z, p.1 = A₀ ∧ IsReference S W G A₀ p.2)
    (hA : ∃ p ∈ Z, A ∈ connectionSpace S W G V p.1 p.2)
    (hB : ∃ p ∈ Z, B ∈ connectionSpace S W G V p.1 p.2) :
    spaceClass S W G Z A = spaceClass S W G Z B ↔
      cobordismGaugeOrbit W A = cobordismGaugeOrbit W B := by
  rw [connectionClass_eq hD hj hjs h hW hZ hA, connectionClass_eq hD hj hjs h hW hZ hB]
  exact ⟨fun e => (orbit_eq_iff_mem h).2
    (e.ge ⟨(orbit_eq_iff_mem h).1 rfl, hB⟩).1, fun e => by rw [e]⟩

/-- Gauge classes are equal or disjoint. -/
theorem connectionClass_eq_of_mem {Z : Set (PairPath × PairPath)}
    (hZ : ∀ p ∈ Z, p.1 = A₀ ∧ IsReference S W G A₀ p.2)
    (hB : B ∈ spaceClass S W G Z A) :
    spaceClass S W G Z B = spaceClass S W G Z A := by
  have hA : ∃ p ∈ Z, A ∈ connectionSpace S W G (fun _ => id) p.1 p.2 :=
    let ⟨p, hp, _, _, hA, _⟩ := hB; ⟨p, hp, hA⟩
  have hB' := (connectionClass_eq hD hj hjs h hW hZ hA).subset hB
  exact (connectionClass_eq_iff hD hj hjs h hW hZ hB'.2 hA).2
    ((orbit_eq_iff_mem h).2 hB'.1).symm

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ β₁' β₀' : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {ρ : Form → Form → PairPath} {O O' : Set PairPath}

variable (S W G V A₀) in
/-- The connections in the orbit of `A` whose limits are critical points, where `ρ β₁ β₀` is a
connection between `β₁` and `β₀`. -/
def limitOrbit (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) (ρ : Form → Form → PairPath)
    (A : PairPath) : Set PairPath :=
  {B ∈ cobordismGaugeOrbit W A | ∃ β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
    ∃ β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation,
      B ∈ connectionSpace S W G V A₀ (ρ β₁ β₀)}

omit hD hj hjs h hW in
/-- Connections in one orbit give the same connections with critical points as limits. -/
theorem limitOrbit_congr (e : cobordismGaugeOrbit W A = cobordismGaugeOrbit W B) :
    limitOrbit S W G V A₀ a₁ a₀ ρ A = limitOrbit S W G V A₀ a₁ a₀ ρ B := by
  rw [limitOrbit, limitOrbit, e]

variable (hE : HasEnds W G a₁ a₀ ρ)
  (hρ : ∀ β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
    ∀ β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation, IsReference S W G A₀ (ρ β₁ β₀))
  (hO : O = spaceClass S W G
    (Set.image2 (fun B₁ B₀ => (A₀, ρ B₁ B₀)) (a₁.gaugeClass β₁) (a₀.gaugeClass β₀)) A')
  (hA : A ∈ O)
include hE hρ hO hA

/-- **Points of moduli spaces and orbits.**  The gauge class of a connection between two critical
points consists of all connections in the orbit of any of its elements that have critical points as
limits. -/
theorem class_eq_limitOrbit : O = limitOrbit S W G V A₀ a₁ a₀ ρ A := by
  have hZ : ∀ p ∈ Set.image2 (fun B₁ B₀ => (A₀, ρ B₁ B₀)) (a₁.gaugeClass β₁) (a₀.gaugeClass β₀),
      p.1 = A₀ ∧ IsReference S W G A₀ p.2 := by
    rintro _ ⟨B₁, h₁, B₀, h₀, rfl⟩
    exact ⟨rfl, hρ B₁ h₁.2.1 B₀ h₀.2.1⟩
  subst hO
  have hA₁ := hA
  obtain ⟨_, _, _, ⟨B₁, h₁, B₀, h₀, rfl⟩, _, hA₂, _⟩ := hA₁
  have hA' : A ∈ connectionSpace S W G V A₀ (ρ B₁ B₀) := hA₂
  have hd {C Cₒ : PairPath} (hC : C ∈ connectionSpace S W G V A₀ Cₒ) :
      IsDecaying W (formNorm G) (C - Cₒ) := by
    obtain ⟨δ, hδ, K, hK⟩ := hC.2.2
    exact ⟨δ, hδ, K, fun t x hx => (formNorm_restrict hx).ge.trans (hK t x hx)⟩
  rw [← connectionClass_eq_of_mem hD hj hjs h hW hZ hA,
    connectionClass_eq (V := V) hD hj hjs h hW hZ ⟨_, ⟨B₁, h₁, B₀, h₀, rfl⟩, hA'⟩]
  refine Set.Subset.antisymm ?_ ?_
  · rintro C ⟨hC, _, ⟨C₁, k₁, C₀, k₀, rfl⟩, hC'⟩
    exact ⟨hC, C₁, k₁.2.1, C₀, k₀.2.1, hC'⟩
  · rintro C ⟨hC, C₁, k₁, C₀, k₀, hC'⟩
    obtain ⟨h2, h3⟩ := hE.mem_gaugeClass h₁.2.1 h₀.2.1 k₁ k₀ (hd hA') (hd hC') hC
    exact ⟨hC, _, ⟨C₁, gaugeClass_eq_gaugeClass h₁ ▸ h2, C₀,
      gaugeClass_eq_gaugeClass h₀ ▸ h3, rfl⟩, hC'⟩

/-- Gauge classes of connections between critical points are equal when a connection in one of them
and a connection in the other have the same orbit. -/
theorem class_eq_iff
    (hO' : O' = spaceClass S W G
      (Set.image2 (fun B₁ B₀ => (A₀, ρ B₁ B₀)) (a₁.gaugeClass β₁') (a₀.gaugeClass β₀')) B')
    (hB : B ∈ O') :
    O = O' ↔ cobordismGaugeOrbit W A = cobordismGaugeOrbit W B := by
  have h1 := class_eq_limitOrbit (V := fun _ => id) hD hj hjs h hW hE hρ hO hA
  refine ⟨fun e => (orbit_eq_iff_mem h).2 (h1.subset (e.ge hB)).1, fun e => ?_⟩
  rw [h1, class_eq_limitOrbit (V := fun _ => id) hD hj hjs h hW hE hρ hO' hB, limitOrbit_congr e]

end Supplements.CobordismGauge
