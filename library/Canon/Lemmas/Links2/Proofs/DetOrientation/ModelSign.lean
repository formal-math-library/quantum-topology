/-
Orientations of the normal forms on the strip are orientations of their determinant lines.
-/
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ModelSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Potentials
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Canon.Lemmas.Links2.DetOrientation.Realised
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Orientations of normal forms

The proofs on coherent orientations choose signs for the framings of the normal forms
`ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + S ξ` on the strip whose potentials `S` have given ends.  With the topology of
uniform convergence on the potentials and for generic ends, this is a continuous family of Fredholm
operators, and the signs are the official orientations of its determinant lines.

## Main definitions

* `Published2.Links.DetOrientation.Potentials a b`: the space of potentials.

## Main results

* `Published2.Links.DetOrientation.transportSign_congr`: families that agree for `0 ≤ t ≤ 1`.
* `Published2.Links.DetOrientation.isModelSign_iff`: the two notions of an orientation agree.
-/

open Set Filter Topology HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open scoped UniformConvergence

namespace Published2.Links.DetOrientation

section Transport

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- The transport of framings along a family depends only on its members for `0 ≤ t ≤ 1`. -/
theorem transportSign_congr {D D' : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, D t = D' t) {f f' : Border U T} {σ : ℤ}
    (hs : TransportSign D U0 T0 Q0 f f' σ) : TransportSign D' U0 T0 Q0 f f' σ := by
  obtain ⟨hl, N, r, g, h0, h1, hm, hfr, hc, rfl⟩ := hs
  have hr : ∀ i, r i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨h0 ▸ hm.monotone (Fin.zero_le i), h1 ▸ hm.monotone (Fin.le_last i)⟩
  have hsub : ∀ (i : Fin (N + 1)), ∀ t ∈ Icc (r i.castSucc) (r i.succ), D t = D' t :=
    fun i t ht => h t (Icc_subset_Icc (hr _).1 (hr _).2 ht)
  refine ⟨fun t ht => h t ht ▸ hl t ht, N, r, g, h0, h1, hm,
    fun i t ht => hsub i t ht ▸ hfr i t ht, fun i w hw y => ⟨(hc i w hw y).1.congr fun t ht => ?_,
      fun q hq => ((hc i w hw y).2 q hq).congr fun t ht => ?_⟩, ?_⟩
  · simp only [hsub i t ht]
  · simp only [hsub i t ht]
  · have e : ∀ i : Fin N, D (r i.succ.castSucc) = D' (r i.succ.castSucc) := fun i => h _ (hr _)
    simp only [h 0 (by simp), h 1 (by simp), e]

end Transport

variable {d : ℕ} {a b : Fin d → ℝ}

/-- The potentials on the strip with the ends `i diag a` and `i diag b`. -/
def Potentials (a b : Fin d → ℝ) : Type :=
  {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) // IsPotential a b S}

/-- The topology of uniform convergence on the strip. -/
noncomputable instance : TopologicalSpace (Potentials a b) :=
  .induced (fun S => UniformFun.ofFun fun p : strip => S.1 p) inferInstance

/-- A family of potentials is continuous exactly when it is so uniformly on the strip. -/
theorem continuousOn_iff {P : Type*} [TopologicalSpace P] {S : P → Potentials a b} {K : Set P} :
    ContinuousOn S K ↔ IsSupContinuous (fun τ => (S τ).1) K := by
  refine forall₂_congr fun τ hτ => ?_
  rw [ContinuousWithinAt, nhds_induced, tendsto_comap_iff, UniformFun.tendsto_iff_tendstoUniformly,
    Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with σ hσ p hp
    rw [← dist_eq_norm, dist_comm]
    exact (hσ ⟨p, hp⟩).le
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with σ hσ p
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [dist_comm, dist_eq_norm]
    exact hσ p p.2

/-- The space of potentials is locally path connected: nearby potentials are joined by segments. -/
instance : LocallyPathConnectedSpace (Potentials a b) := by
  have hB (S : Potentials a b) : (𝓝 S).HasBasis (fun ε : ℝ => 0 < ε) fun ε =>
      {S' | ∀ p ∈ strip, dist (S.1 p) (S'.1 p) < ε} := by
    rw [nhds_induced]
    refine ((UniformFun.hasBasis_nhds_of_basis _ _ _
      Metric.uniformity_basis_dist).comap _).to_hasBasis
      (fun ε hε => ⟨ε, hε, fun S' h p => h p p.2⟩) fun ε hε => ⟨ε, hε, fun S' h p hp => h ⟨p, hp⟩⟩
  refine .of_bases hB fun S ε hε => ⟨S, fun p _ => by simpa using hε, fun {S'} hS' => ?_⟩
  have hS0 : ∀ t ∈ Icc (0 : ℝ) 1, IsPotential a b ((1 - t) • S.1 + t • S'.1) := fun t ht =>
    convex_isPotential a b S.2 S'.2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hc : IsSupContinuous (fun t : unitInterval => (1 - (t : ℝ)) • S.1 + (t : ℝ) • S'.1) univ :=
    isSupContinuous_segment continuous_subtype_val.continuousOn fun p hp => by
      rw [← dist_eq_norm, dist_comm]
      exact (hS' p hp).le
  refine ⟨⟨⟨fun t => ⟨_, hS0 t t.2⟩, continuousOn_univ.1 (continuousOn_iff.2 hc)⟩,
    Subtype.ext (funext fun p => ?_), Subtype.ext (funext fun p => ?_)⟩, fun t p hp => ?_⟩
  · show (1 - (0 : ℝ)) • S.1 p + (0 : ℝ) • S'.1 p = S.1 p
    module
  · show (1 - (1 : ℝ)) • S.1 p + (1 : ℝ) • S'.1 p = S'.1 p
    module
  · have e : S.1 p - ((1 - (t : ℝ)) • S.1 p + (t : ℝ) • S'.1 p) = (t : ℝ) • (S.1 p - S'.1 p) := by
      module
    show dist (S.1 p) ((1 - (t : ℝ)) • S.1 p + (t : ℝ) • S'.1 p) < ε
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg t.2.1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg t.2.2).trans_lt (hS' p hp)

/-- **Orientations of normal forms.**  Signs for the framings of the normal forms with given generic
ends are an orientation in the sense of the proofs exactly when they are an official orientation of
the determinant lines over the space of potentials with these ends. -/
theorem isModelSign_iff (ha : IsGeneric a) (hb : IsGeneric b)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} :
    IsModelSign a b sgn ↔ Published2.DetOrientation.IsOrientation
      (fun S : Potentials a b => modelOperator S.1) (stripSections d) (stripTargets d)
        (stripForms d) fun S => sgn S.1 := by
  constructor
  · intro h
    refine ⟨Published2.DetOrientation.isFredholmFamily_of_realises (realisation d)
      (fun S => (stripModel d).realises a b S.1 ha hb S.2)
      (fun S => (stripModel d).isFredholm a b S.1 ha hb S.2) (continuousOn_univ.1
        ((stripModel d).continuousOn univ (fun S : Potentials a b => S.1) a b ha hb (fun S _ => S.2)
          (continuousOn_iff.1 continuous_id.continuousOn))),
      fun S f => h.eq_one_or S.1 f S.2, fun p q γ f g σ hf hg hσ => ?_⟩
    have key := h.transport (fun t => (γ.extend t).1) f g σ (fun τ _ => (γ.extend τ).2)
      (continuousOn_iff.1 γ.continuous_extend.continuousOn)
    simp only [Path.extend_zero, Path.extend_one] at key
    exact key hf hg hσ
  · intro h
    refine ⟨fun S f hS => h.eq_one_or ⟨S, hS⟩ f, fun S f g hS hf hg => ?_,
      fun S f g σ hS hc hf hg hσ => ?_⟩
    · rw [mul_comm]
      exact h.transport ⟨S, hS⟩ ⟨S, hS⟩ (Path.refl _) f g _ hf hg
        (FarFloer.Taubes.transportSign_const (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
          (isLinearMap_fieldOperator _ _) hg)
    · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
      let γ : Path (X := Potentials a b) ⟨S 0, hS 0 h0⟩ ⟨S 1, hS 1 h1⟩ :=
        { toFun := fun t => ⟨S t, hS t t.2⟩
          continuous_toFun := continuousOn_univ.1 <| continuousOn_iff.2 <|
            hc.comp continuous_subtype_val.continuousOn fun t _ => t.2
          source' := rfl
          target' := rfl }
      refine h.transport _ _ γ f g σ hf hg (transportSign_congr (fun t ht => ?_) hσ)
      rw [Path.extend_apply γ ht]
      rfl

end Published2.Links.DetOrientation
