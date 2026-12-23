/-
Open parts of an orbifold which determine what happens over the orbifold, and the one-forms which no
cylinder function over them sees.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.InvariantBump
import Canon.Lemmas.FurtherProofs.InstantonKnot.Tori.Noncompact
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Readings

/-!
# Cylinder functions on a trivialised part of an orbifold

A bundle over an orbifold of dimension three is trivialised over an open part of the orbifold, and
the part is so large that connections over the orbifold which are gauge equivalent over the part are
gauge equivalent.  Cylinder functions over the part detect the one-forms which are orthogonal to the
gauge orbit of a connection without parallel sections.  They also tell such a connection apart from
finitely many connections in other gauge classes.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsWide`: large parts.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsWide.exists_deriv_eval_ne_zero`:
  **the detection of one-forms**.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsWide.exists_separating`: loops tell
  connections apart.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsWide.exists_eval_separating`: the
  cylinder function.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace Filter
open InstantonFloer.Closed (CylinderData OrientedFrame Form covDeriv)
open FarTopology.InstantonClosed (IsFlatPath curveTransport curveVariation loopVariation
  exists_covDeriv_eq_of_re_mul_eq_zero exists_gauge_of_re_transport_eq)
open FurtherProofs.InstantonKnot (exists_invariant_separating exists_seq_cylinderData
  re_conj_unit)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Trivialization

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T}

/-- The part determines what happens over the orbifold: it is connected, connections which are gauge
equivalent over the part are gauge equivalent, those without parallel sections are irreducible over
the part, and coclosed one-forms which are exact over the part vanish. -/
structure IsWide (V : F.Trivialization e) : Prop where
  preconnectedSpace : PreconnectedSpace U
  isGaugeEquivalent {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {g : U → ℍ[ℝ]} :
    F.IsConnection a → F.IsConnection b → g ∈ InstantonFloer.Closed.gaugeGroup U →
      InstantonFloer.Closed.gaugeTransform e g (V.connection a) = V.connection b →
        F.IsGaugeEquivalent a b
  isIrreducible {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : F.IsConnection a →
    (∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0) →
      InstantonFloer.Closed.IsIrreducible e (V.connection a)
  eq_zero_of_covDeriv {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {ξ : U → ℍ[ℝ]} :
    F.IsConnection a → F.IsConnection b → F.covDivergence a b = 0 →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → covDeriv e (V.connection a) ξ = V.form b → b = 0

variable {V : F.Trivialization e} {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Connections which are close on the orbifold are close over the part. -/
theorem norm_connection_sub_le (V : F.Trivialization e) {ε : ℝ} (h : ∀ x, ‖b x - a x‖ ≤ ε)
    (i : Fin 3) (x : U) : ‖(V.connection b - V.connection a) i x‖ ≤ ε := by
  rw [connection_sub]
  exact (V.norm_form_le i x).trans (h _)

namespace IsWide

variable (hV : V.IsWide) (ha : F.IsConnection a)
  (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0)
include hV ha h0

/-- **Detection of one-forms** which are orthogonal to the gauge orbit. -/
theorem exists_deriv_eval_ne_zero [T2Space X] (hb : F.IsConnection b) (hd : F.covDivergence a b = 0)
    (hb0 : b ≠ 0) : ∃ D : CylinderData U,
      deriv (fun s : ℝ => D.eval e (V.connection a + s • V.form b)) 0 ≠ 0 := by
  by_contra! h1
  have := hV.preconnectedSpace
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  let R : (Fin 1 → ℍ[ℝ]) →L[ℝ] ℝ := (innerSL ℝ (1 : ℍ[ℝ])).comp (ContinuousLinearMap.proj 0)
  have hR (v) : R v = (v 0).re := by simp [R, Quaternion.inner_def]
  have h2 (x₀ c) (hc : IsFlatPath x₀ x₀ c) : (curveTransport e (V.connection a) c 1 *
      curveVariation e (V.connection a) (V.form b) c 1).re = 0 := by
    obtain ⟨D, hD, -, -⟩ := exists_seq_cylinderData e (c := fun _ : Fin 1 => c) (fun _ => hc)
      R.contDiff fun q v hq => by rw [hR, hR, re_conj_unit hq]
    have h2 := hD _ _ (V.isConnection_connection ha) (V.isConnection_form hb)
    rw [loopVariation, R.fderiv, hR, Quaternion.re_neg] at h2
    exact neg_eq_zero.1 (tendsto_nhds_unique h2
      (tendsto_const_nhds.congr fun n => (h1 (D n)).symm))
  obtain ⟨ξ, hξ, -, h3⟩ := exists_covDeriv_eq_of_re_mul_eq_zero e (V.isConnection_connection ha)
    (hV.isIrreducible ha h0) (V.isConnection_form hb) h2
  exact hb0 (hV.eq_zero_of_covDeriv ha hb hd hξ h3)

/-- A loop tells a connection apart from a connection in another class. -/
private theorem exists_re_ne (hb : F.IsConnection b) (hab : ¬F.IsGaugeEquivalent a b) (x₀ : U) :
    ∃ c, IsFlatPath x₀ x₀ c ∧ (curveTransport e (V.connection b) c 1).re ≠
      (curveTransport e (V.connection a) c 1).re := by
  have := hV.preconnectedSpace
  by_contra! h1
  obtain ⟨g, hg, hgb⟩ := exists_gauge_of_re_transport_eq e (V.isConnection_connection ha)
    (hV.isIrreducible ha h0) (V.isConnection_connection hb) x₀ h1
  exact hab (hV.isGaugeEquivalent ha hb hg hgb)

variable {Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} (hΓ : Γ.Finite)
  (hΓa : ∀ γ ∈ Γ, F.IsConnection γ ∧ ¬F.IsGaugeEquivalent a γ)
include hΓ hΓa

/-- **Loops tell a connection apart** from finitely many connections in other classes. -/
theorem exists_separating : ∃ (x₀ : U) (n : ℕ) (c : Fin n → ℝ → U),
    (∀ j, IsFlatPath x₀ x₀ (c j)) ∧ ∃ η > 0, ∀ γ ∈ Γ,
      η ≤ ∑ j, ((curveTransport e (V.connection γ) (c j) 1).re -
        (curveTransport e (V.connection a) (c j) 1).re) ^ 2 := by
  obtain ⟨x₀⟩ := V.nonempty
  have := hΓ.to_subtype
  choose c hc hre using fun γ : Γ => hV.exists_re_ne ha h0 (hΓa γ γ.2).1 (hΓa γ γ.2).2 x₀
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ γ : Γ, η ≤ ((curveTransport e (V.connection γ) (c γ) 1).re -
      (curveTransport e (V.connection a) (c γ) 1).re) ^ 2 := eventually_all.2 fun γ =>
    (eventually_le_nhds (sq_pos_iff.2 (sub_ne_zero.2 (hre γ)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hη, h1⟩ := (eventually_mem_nhdsWithin.and h1).exists
  let f := Finite.equivFin Γ
  refine ⟨x₀, _, fun j => c (f.symm j), fun j => hc _, η, hη, fun γ hγ => ?_⟩
  have h2 := Finset.single_le_sum (f := fun j => ((curveTransport e (V.connection γ)
    (c (f.symm j)) 1).re - (curveTransport e (V.connection a) (c (f.symm j)) 1).re) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ (f ⟨γ, hγ⟩))
  rw [f.symm_apply_apply] at h2
  exact (h1 ⟨γ, hγ⟩).trans h2

/-- **A cylinder function** which is zero near a connection and one near finitely many connections
in other classes. -/
theorem exists_eval_separating [T2Space X] : ∃ D : CylinderData U, ∃ ε > 0,
    ∀ b, F.IsConnection b → ((∀ x, ‖b x - a x‖ ≤ ε) → D.eval e (V.connection b) = 0) ∧
      ∀ γ ∈ Γ, (∀ x, ‖b x - γ x‖ ≤ ε) → D.eval e (V.connection b) = 1 := by
  obtain ⟨x₀⟩ := V.nonempty
  have := hΓ.to_subtype
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  choose c hc hre using fun γ : Γ => hV.exists_re_ne ha h0 (hΓa γ γ.2).1 (hΓa γ γ.2).2 x₀
  let f := Finite.equivFin Γ
  obtain ⟨φ, hφ, hinv, h1, h2⟩ := exists_invariant_separating
    (fun j => curveTransport e (V.connection a) (c (f.symm j)) 1)
    (fun k j => curveTransport e (V.connection (f.symm k)) (c (f.symm j)) 1)
    fun k => hre (f.symm k)
  obtain ⟨D, -, -, hD⟩ := exists_seq_cylinderData e (fun j => hc (f.symm j)) hφ hinv
  obtain ⟨ε₀, hε₀, h3⟩ := hD _ (V.isConnection_connection ha) h1
  choose ε hε h4 using fun k => hD _ (V.isConnection_connection (hΓa _ (f.symm k).2).1) (h2 k)
  obtain ⟨n, h3, h4⟩ := (h3.and (eventually_all.2 h4)).exists
  have h5 {r : ℝ} (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ r :=
    (eventually_le_nhds hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0, hδk⟩ := (eventually_mem_nhdsWithin.and
    ((h5 hε₀).and (eventually_all.2 fun k => h5 (hε k)))).exists
  refine ⟨D n, δ, hδ, fun b hb => ⟨fun h6 => h3 _ (V.isConnection_connection hb)
    fun i x => (V.norm_connection_sub_le h6 i x).trans hδ0, fun γ hγ h6 => h4 (f ⟨γ, hγ⟩) _
      (V.isConnection_connection hb) fun i x => (V.norm_connection_sub_le ?_ i x).trans (hδk _)⟩⟩
  rwa [f.symm_apply_apply]

end IsWide

end FurtherProofs.Orbifold.QuaternionBundle.Trivialization
