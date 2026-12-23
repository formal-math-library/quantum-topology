/-
One-forms on orbifolds that no cylinder function sees.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.InvariantBump
import Canon.Lemmas.FurtherProofs.InstantonKnot.Tori.Noncompact
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Gauge
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Sections

/-!
# Cylinder functions on a trivial part of an orbifold

The frame of an orbifold of dimension three and a bundle are trivial over an open part of the
orbifold, off a thin set.  Cylinder functions over this part detect the one-forms which are
orthogonal to the gauge orbit of a connection without parallel sections.  They also tell such a
connection apart from finitely many connections in other gauge classes.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_deriv_eval_ne_zero`: **the detection of
  one-forms**.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_separating`: loops tell connections
  apart.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_eval_separating`: the cylinder function.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace Filter
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FarTopology.InstantonClosed (IsFlatPath curveTransport curveVariation loopVariation
  exists_covDeriv_eq_of_re_mul_eq_zero exists_gauge_of_re_transport_eq)
open FurtherProofs.InstantonKnot (exists_invariant_separating exists_seq_cylinderData
  re_conj_unit)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsPart

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The part is not empty. -/
private theorem nonempty [Nonempty X] (h : F.IsPart e A₀) : Nonempty U := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Nonempty (Cover (𝓡 3) X) := ⟨lift x⟩
  obtain ⟨y, hy⟩ := h.isThin.dense_compl.nonempty
  obtain ⟨hy, hyU⟩ := not_forall_not.1 hy
  exact ⟨_, hyU⟩

/-- The connections over the part. -/
private theorem isConnection_add (h : F.IsPart e A₀) (ha : F.IsConnection a) :
    InstantonFloer.Closed.IsConnection (A₀ + onPart U a) :=
  h.isConnection.add (h.isConnection_onPart ha)

/-- Forms which are close on the orbifold are close over the part. -/
private theorem norm_sub_le {ε : ℝ} (h : ∀ x, ‖b x - a x‖ ≤ ε) (i : Fin 3) (x : U) :
    ‖(A₀ + onPart U b - (A₀ + onPart U a)) i x‖ ≤ ε := by
  rw [add_sub_add_left_eq_sub]
  exact (PiLp.norm_apply_le (b x.1.1 - a x.1.1) i).trans (h _)

variable [ConnectedSpace X] (h : F.IsPart e A₀) (ha : F.IsConnection a)
  (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0)
include h ha h0

/-- **Detection of one-forms** which are orthogonal to the gauge orbit. -/
theorem exists_deriv_eval_ne_zero [T2Space X] [CompactSpace X] (hb : F.IsConnection b)
    (hd : F.covDivergence a b = 0) (hb0 : b ≠ 0) : ∃ D : CylinderData U,
      deriv (fun s : ℝ => D.eval e (A₀ + onPart U a + s • onPart U b)) 0 ≠ 0 := by
  by_contra! h1
  have := h.preconnectedSpace
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  let R : (Fin 1 → ℍ[ℝ]) →L[ℝ] ℝ := (innerSL ℝ (1 : ℍ[ℝ])).comp (ContinuousLinearMap.proj 0)
  have hR (v) : R v = (v 0).re := by simp [R, Quaternion.inner_def]
  have h2 (x₀ c) (hc : IsFlatPath x₀ x₀ c) : (curveTransport e (A₀ + onPart U a) c 1 *
      curveVariation e (A₀ + onPart U a) (onPart U b) c 1).re = 0 := by
    obtain ⟨D, hD, -, -⟩ := exists_seq_cylinderData e (c := fun _ : Fin 1 => c) (fun _ => hc)
      R.contDiff fun q v hq => by rw [hR, hR, re_conj_unit hq]
    have h2 := hD _ _ (h.isConnection_add ha) (h.isConnection_onPart hb)
    rw [loopVariation, R.fderiv, hR, Quaternion.re_neg] at h2
    exact neg_eq_zero.1 (tendsto_nhds_unique h2
      (tendsto_const_nhds.congr fun n => (h1 (D n)).symm))
  obtain ⟨ξ, hξ, -, h3⟩ := exists_covDeriv_eq_of_re_mul_eq_zero e (h.isConnection_add ha)
    (h.isIrreducible ha h0) (h.isConnection_onPart hb) h2
  exact hb0 (h.eq_zero_of_covDeriv ha hb hd hξ h3)

/-- A loop tells a connection apart from a connection in another class. -/
private theorem exists_re_ne (hb : F.IsConnection b) (hab : ¬F.IsGaugeEquivalent a b) (x₀ : U) :
    ∃ c, IsFlatPath x₀ x₀ c ∧ (curveTransport e (A₀ + onPart U b) c 1).re ≠
      (curveTransport e (A₀ + onPart U a) c 1).re := by
  have := h.preconnectedSpace
  by_contra! h1
  obtain ⟨g, hg, hgb⟩ := exists_gauge_of_re_transport_eq e (h.isConnection_add ha)
    (h.isIrreducible ha h0) (h.isConnection_add hb) x₀ h1
  obtain ⟨u, hu, -, hub⟩ := h.exists_mem_gaugeGroup ha hb hg hgb
  exact hab ⟨u, hu, hub⟩

variable {Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} (hΓ : Γ.Finite)
  (hΓa : ∀ γ ∈ Γ, F.IsConnection γ ∧ ¬F.IsGaugeEquivalent a γ)
include hΓ hΓa

/-- **Loops tell a connection apart** from finitely many connections in other classes. -/
theorem exists_separating : ∃ (x₀ : U) (n : ℕ) (c : Fin n → ℝ → U),
    (∀ j, IsFlatPath x₀ x₀ (c j)) ∧ ∃ η > 0, ∀ γ ∈ Γ,
      η ≤ ∑ j, ((curveTransport e (A₀ + onPart U γ) (c j) 1).re -
        (curveTransport e (A₀ + onPart U a) (c j) 1).re) ^ 2 := by
  obtain ⟨x₀⟩ := h.nonempty
  have := hΓ.to_subtype
  choose c hc hre using fun γ : Γ => h.exists_re_ne ha h0 (hΓa γ γ.2).1 (hΓa γ γ.2).2 x₀
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ γ : Γ, η ≤ ((curveTransport e (A₀ + onPart U γ) (c γ) 1).re -
      (curveTransport e (A₀ + onPart U a) (c γ) 1).re) ^ 2 := eventually_all.2 fun γ =>
    (eventually_le_nhds (sq_pos_iff.2 (sub_ne_zero.2 (hre γ)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hη, h1⟩ := (eventually_mem_nhdsWithin.and h1).exists
  let f := Finite.equivFin Γ
  refine ⟨x₀, _, fun j => c (f.symm j), fun j => hc _, η, hη, fun γ hγ => ?_⟩
  have h2 := Finset.single_le_sum (f := fun j => ((curveTransport e (A₀ + onPart U γ)
    (c (f.symm j)) 1).re - (curveTransport e (A₀ + onPart U a) (c (f.symm j)) 1).re) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ (f ⟨γ, hγ⟩))
  rw [f.symm_apply_apply] at h2
  exact (h1 ⟨γ, hγ⟩).trans h2

/-- **A cylinder function** which is zero near a connection and one near finitely many connections
in other classes. -/
theorem exists_eval_separating [T2Space X] : ∃ D : CylinderData U, ∃ ε > 0, ∀ b, F.IsConnection b →
    ((∀ x, ‖b x - a x‖ ≤ ε) → D.eval e (A₀ + onPart U b) = 0) ∧
      ∀ γ ∈ Γ, (∀ x, ‖b x - γ x‖ ≤ ε) → D.eval e (A₀ + onPart U b) = 1 := by
  obtain ⟨x₀⟩ := h.nonempty
  have := hΓ.to_subtype
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  choose c hc hre using fun γ : Γ => h.exists_re_ne ha h0 (hΓa γ γ.2).1 (hΓa γ γ.2).2 x₀
  let f := Finite.equivFin Γ
  obtain ⟨φ, hφ, hinv, h1, h2⟩ := exists_invariant_separating
    (fun j => curveTransport e (A₀ + onPart U a) (c (f.symm j)) 1)
    (fun k j => curveTransport e (A₀ + onPart U (f.symm k)) (c (f.symm j)) 1)
    fun k => hre (f.symm k)
  obtain ⟨D, -, -, hD⟩ := exists_seq_cylinderData e (fun j => hc (f.symm j)) hφ hinv
  obtain ⟨ε₀, hε₀, h3⟩ := hD _ (h.isConnection_add ha) h1
  choose ε hε h4 using fun k => hD _ (h.isConnection_add (hΓa _ (f.symm k).2).1) (h2 k)
  obtain ⟨n, h3, h4⟩ := (h3.and (eventually_all.2 h4)).exists
  have h5 {r : ℝ} (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ r :=
    (eventually_le_nhds hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0, hδk⟩ := (eventually_mem_nhdsWithin.and
    ((h5 hε₀).and (eventually_all.2 fun k => h5 (hε k)))).exists
  refine ⟨D n, δ, hδ, fun b hb => ⟨fun h6 => h3 _ (h.isConnection_add hb)
    fun i x => (norm_sub_le h6 i x).trans hδ0, fun γ hγ h6 => h4 (f ⟨γ, hγ⟩) _
      (h.isConnection_add hb) fun i x => (norm_sub_le ?_ i x).trans (hδk _)⟩⟩
  rwa [f.symm_apply_apply]

end FurtherProofs.Orbifold.QuaternionBundle.IsPart
