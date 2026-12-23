/-
The action of a vector field on the infinitesimal automorphisms and deformations of a curve.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CurveDeformations
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The action of a vector field on the deformations of a curve

Let `C` be a compact curve with nodes and marked points, given by its normalisation.  A vector field
of the normalisation that vanishes at the branches of the nodes and at the marked points generates
automorphisms of `C`.  These act on all that is natural in `C`.

## Main definitions

* `RiemannSurface.fieldAction`: the action on the infinitesimal automorphisms.
* `GromovWitten.FixedMaps.Deformations`: the infinitesimal deformations of `C`.
* `GromovWitten.FixedMaps.deformationAction`: the action on the infinitesimal deformations.

## Main results

* `RiemannSurface.HasSimpleResidue.lieDerivative`: the residue of a Lie derivative.
-/

open Filter Set StableMappingClass.Moduli
open scoped Manifold TensorProduct Topology

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {k : ℤ} {v s t : atlas ℂ X → ℂ → ℂ}

theorem lieDerivative_add {e : atlas ℂ X} {z : ℂ}
    (h : v e z = 0 ∨ DifferentiableAt ℂ (s e) z ∧ DifferentiableAt ℂ (t e) z) :
    lieDerivative k v (s + t) e z = lieDerivative k v s e z + lieDerivative k v t e z := by
  have h' : v e z * deriv (s e + t e) z = v e z * (deriv (s e) z + deriv (t e) z) := by
    rcases h with h | h
    · rw [h, zero_mul, zero_mul]
    · rw [deriv_add h.1 h.2]
  simp only [lieDerivative, Pi.add_apply, h']
  ring

theorem lieDerivative_smul (c : ℂ) : lieDerivative k v (c • t) = c • lieDerivative k v t := by
  funext e z
  simp only [lieDerivative, Pi.smul_apply, smul_eq_mul]
  rw [show deriv (c • t e) z = c * deriv (t e) z from deriv_const_mul_field c]
  ring

/-- The Lie derivative along a vector field of a tensor with a simple pole at a zero of the field
has again a simple pole at most. -/
theorem HasSimpleResidue.lieDerivative {x : X} {r : ℂ} (ht : HasSimpleResidue t x r)
    (hd : ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, DifferentiableAt ℂ (t ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩) z)
    (hv : AnalyticAt ℂ (v ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩) (chartAt ℂ x x))
    (h0 : v ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) = 0) :
    HasSimpleResidue (lieDerivative k v t) x
      ((k - 1) * deriv (v ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩) (chartAt ℂ x x) * r) := by
  unfold HasSimpleResidue RiemannSurface.lieDerivative at *
  generalize chartAt ℂ x x = p at *
  generalize t ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ = f at *
  generalize v ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ = u at *
  set g : ℂ → ℂ := Function.update (fun z => (z - p) * f z) p r
  have hgz {z : ℂ} (h : z ≠ p) : g z = (z - p) * f z := Function.update_of_ne h _ _
  have hgp : g p = r := Function.update_self _ _ _
  have hge {z : ℂ} (h : z ≠ p) : g =ᶠ[𝓝 z] fun w => (w - p) * f w :=
    eventually_of_mem (isOpen_ne.mem_nhds h) fun _ => hgz
  have hga : AnalyticAt ℂ g p := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.2 ht)
    filter_upwards [hd, self_mem_nhdsWithin] with z hz hne
    exact ((differentiableAt_id.sub_const p).mul hz).congr_of_eventuallyEq (hge hne)
  have hlim : Tendsto (fun z => u z * deriv g z - slope u p z * g z + k * deriv u z * g z) (𝓝[≠] p)
      (𝓝 (u p * deriv g p - deriv u p * g p + k * deriv u p * g p)) :=
    have hc {h : ℂ → ℂ} (hh : AnalyticAt ℂ h p) : Tendsto h (𝓝[≠] p) (𝓝 (h p)) :=
      hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    (((hc hv).mul (hc hga.deriv)).sub
      (hv.differentiableAt.hasDerivAt.tendsto_slope.mul (hc hga))).add
        (((hc hv.deriv).const_mul _).mul (hc hga))
  rw [h0, hgp, zero_mul, zero_sub, neg_add_eq_sub, ← sub_mul, ← sub_one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hd, self_mem_nhdsWithin] with z hz hne
  have h1 : deriv g z = f z + (z - p) * deriv f z := by
    rw [(hge hne).deriv_eq]
    exact (((hasDerivAt_id z).sub_const p).mul hz.hasDerivAt).deriv.trans (by rw [one_mul]; rfl)
  have := sub_ne_zero.2 hne
  rw [h1, hgz hne, slope_def_field, h0, sub_zero]
  field_simp
  ring

variable [RiemannSurface X] {S : Set X}

omit [RiemannSurface X] in
/-- A vector field that vanishes on `S` does so in all charts. -/
theorem apply_eq_zero_of_mem (hv : v ∈ vectorFieldsVanishing S) (e : atlas ℂ X) {z : ℂ}
    (hz : z ∈ e.1.target) (hS : e.1.symm z ∈ S) : v e z = 0 := by
  have h := (hv.1 e ⟨chartAt ℂ (e.1.symm z), chart_mem_atlas ℂ _⟩).2.2
    (chartAt ℂ (e.1.symm z) (e.1.symm z))
    ⟨mem_chart_target ℂ _, by
      change (chartAt ℂ (e.1.symm z)).symm _ ∈ e.1.source
      rw [(chartAt ℂ (e.1.symm z)).left_inv (mem_chart_source ℂ _)]
      exact e.1.map_target hz⟩
  rw [hv.2 _ hS, zero_mul] at h
  rwa [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    (chartAt ℂ (e.1.symm z)).left_inv (mem_chart_source ℂ _), e.1.right_inv hz] at h

/-- The Lie bracket of two vector fields that vanish on `S` does so too. -/
theorem lieDerivative_mem_vectorFieldsVanishing (hv : v ∈ vectorFieldsVanishing S)
    (ht : t ∈ vectorFieldsVanishing S) : lieDerivative (-1) v t ∈ vectorFieldsVanishing S := by
  refine ⟨fun e e' => ⟨?_, fun z hz => ?_, fun z hz => ?_⟩, fun x hx => ?_⟩
  · have hd {u : atlas ℂ X → ℂ → ℂ} (hu : u ∈ vectorFieldsVanishing S) := (hu.1 e e).1
    exact ((hd hv).mul ((hd ht).deriv e.1.open_target)).add
      ((((hd hv).deriv e.1.open_target).const_mul _).mul (hd ht))
  · simp only [lieDerivative, (hv.1 e e).2.1 hz, (ht.1 e e).2.1 hz, Pi.zero_apply, zero_mul,
      mul_zero, add_zero]
  · have h := lieDerivative_transition (k := -1) hv.1 hz
      ((ht.1 e e).1.differentiableAt (e.1.open_target.mem_nhds
        ((e'.1.symm.trans e.1).map_source hz).1))
      (eventually_of_mem ((e'.1.symm.trans e.1).open_source.mem_nhds hz) fun w hw => by
        rw [(ht.1 e e').2.2 w hw, zpow_neg_one,
          mul_inv_cancel_right₀ (deriv_transition_ne_zero e e' hw)])
    rw [h, zpow_neg_one, inv_mul_cancel_right₀ (deriv_transition_ne_zero e e' hz)]
  · simp only [lieDerivative, hv.2 x hx, ht.2 x hx, zero_mul, mul_zero, add_zero]

/-- Near a point there are no points of a finite set, except perhaps the point itself. -/
theorem eventually_symm_notMem (hS : S.Finite) (x : X) : ∀ᶠ z in 𝓝[≠] chartAt ℂ x x,
    z ∈ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' Sᶜ := by
  have h := ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)).preimage_mem_nhds
    ((hS.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds (by
      rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact fun h => h.2 rfl))
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))] with z hz hne ht
  exact ⟨ht, fun hzS => hz ⟨hzS, fun hx => hne (by
    rw [mem_singleton_iff, ← (chartAt ℂ x).right_inv ht, mem_singleton_iff.1 hx])⟩⟩

/-- The Lie derivative of a quadratic differential with poles in `S` along a vector field that
vanishes on `S` has its poles in `S`. -/
theorem lieDerivative_mem_quadraticDifferentials (hS : S.Finite) (hv : v ∈ vectorFieldsVanishing S)
    (ht : t ∈ quadraticDifferentials S) : lieDerivative 2 v t ∈ quadraticDifferentials S := by
  have hU (e : atlas ℂ X) : IsOpen (e.1.target ∩ e.1.symm ⁻¹' Sᶜ) :=
    e.1.symm.isOpen_inter_preimage hS.isClosed.isOpen_compl
  have h0 (e : atlas ℂ X) {z : ℂ} (hz : z ∉ e.1.target ∩ e.1.symm ⁻¹' Sᶜ) :
      lieDerivative 2 v t e z = 0 := by
    have h : v e z = 0 := by
      by_cases h1 : z ∈ e.1.target
      · exact apply_eq_zero_of_mem hv e h1 (not_not.1 fun h2 => hz ⟨h1, h2⟩)
      · exact (hv.1 e e).2.1 h1
    simp only [lieDerivative, (ht.1 e e).2.1 hz, h, Pi.zero_apply, zero_mul, mul_zero, add_zero]
  refine ⟨fun e e' => ⟨?_, fun z hz => h0 e hz, fun z hz => ?_⟩, fun x hx => ?_⟩
  · have hd := (hv.1 e e).1.mono (inter_subset_left (t := e.1.symm ⁻¹' Sᶜ))
    exact (hd.mul ((ht.1 e e).1.deriv (hU e))).add
      (((hd.deriv (hU e)).const_mul _).mul (ht.1 e e).1)
  · have hT := ((e'.1.symm.trans e.1).map_source hz).1
    by_cases h1 : e'.1.symm z ∈ S
    · rw [h0 e' fun h => h.2 h1, h0 e fun h => h.2 ((symm_transition e e' hz).symm ▸ h1), zero_mul]
    · exact lieDerivative_transition (k := 2) hv.1 hz
        ((ht.1 e e).1.differentiableAt ((hU e).mem_nhds ⟨hT, by
          rwa [mem_preimage, symm_transition e e' hz]⟩))
        (eventually_of_mem ((e'.1.symm.trans e.1).open_source.mem_nhds hz) fun w hw =>
          (ht.1 e e').2.2 w hw)
  · obtain ⟨r, hr⟩ := ht.2 x hx
    exact ⟨_, hr.lieDerivative ((eventually_symm_notMem hS x).mono fun z hz =>
      (ht.1 _ ⟨_, chart_mem_atlas ℂ x⟩).1.differentiableAt ((hU _).mem_nhds hz))
      ((hv.1 _ ⟨_, chart_mem_atlas ℂ x⟩).1.analyticAt
        ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))) (hv.2 x hx)⟩

/-- The weight of a vector field on the tangent line at one of its zeros: its derivative there. -/
def zeroWeight (v : atlas ℂ X → ℂ → ℂ) (x : X) : ℂ :=
  deriv (v ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩) (chartAt ℂ x x)

/-- The Lie bracket with a vector field of the vector fields that vanish on `S`. -/
def lieField (v : vectorFieldsVanishing S) : Module.End ℂ (vectorFieldsVanishing S) where
  toFun t := ⟨lieDerivative (-1) v t, lieDerivative_mem_vectorFieldsVanishing v.2 t.2⟩
  map_add' s t := by
    refine Subtype.ext (funext fun e => funext fun z => lieDerivative_add ?_)
    by_cases hz : z ∈ e.1.target
    · have hd (u : vectorFieldsVanishing S) : DifferentiableAt ℂ (u.1 e) z :=
        (u.2.1 e e).1.differentiableAt (e.1.open_target.mem_nhds hz)
      exact Or.inr ⟨hd s, hd t⟩
    · exact Or.inl ((v.2.1 e e).2.1 hz)
  map_smul' c t := Subtype.ext (lieDerivative_smul c)

/-- The action of a vector field `v` on the vector fields that vanish on `S`: the flow of `v` moves
the field `t` with the velocity `-[v, t]`. -/
def fieldAction (v : vectorFieldsVanishing S) : Module.End ℂ (vectorFieldsVanishing S) :=
  -lieField v

/-- The Lie derivative of the quadratic differentials with poles in `S`. -/
def lieQuadratic (hS : S.Finite) (v : vectorFieldsVanishing S) :
    Module.End ℂ (quadraticDifferentials S) where
  toFun t := ⟨lieDerivative 2 v t, lieDerivative_mem_quadraticDifferentials hS v.2 t.2⟩
  map_add' s t := by
    refine Subtype.ext (funext fun e => funext fun z => lieDerivative_add ?_)
    by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' Sᶜ
    · have hd (u : quadraticDifferentials S) : DifferentiableAt ℂ (u.1 e) z :=
        (u.2.1 e e).1.differentiableAt
          ((e.1.symm.isOpen_inter_preimage hS.isClosed.isOpen_compl).mem_nhds hz)
      exact Or.inr ⟨hd s, hd t⟩
    · refine Or.inl ?_
      by_cases h1 : z ∈ e.1.target
      · exact apply_eq_zero_of_mem v.2 e h1 (not_not.1 fun h2 => hz ⟨h1, h2⟩)
      · exact (v.2.1 e e).2.1 h1
  map_smul' c t := Subtype.ext (lieDerivative_smul c)

end RiemannSurface

namespace GromovWitten.FixedMaps

open RiemannSurface

variable {n : ℕ} (C : NodalCurve n)

/-- The line in which a node is smoothed: the product of the tangent lines at its branches. -/
abbrev SmoothingLine (k : Fin C.nodes) : Type :=
  TangentSpace 𝓘(ℂ) (C.node k).1 ⊗[ℂ] TangentSpace 𝓘(ℂ) (C.node k).2

/-- The **infinitesimal deformations** of a curve `C` with nodes and marked points.  Those that keep
the nodes are dual to the quadratic differentials of the normalisation with simple poles at most at
the branches and the marked points. -/
abbrev Deformations : Type :=
  Module.Dual ℂ (quadraticDifferentials C.specialSet) × ∀ k, SmoothingLine C k

variable {C}

/-- The action of a vector field on the lines in which the nodes are smoothed. -/
def smoothingAction (v : vectorFieldsVanishing C.specialSet) :
    Module.End ℂ (∀ k, SmoothingLine C k) :=
  LinearMap.pi fun k => (zeroWeight v (C.node k).1 + zeroWeight v (C.node k).2) • LinearMap.proj k

/-- The action of a vector field on the infinitesimal deformations.  A differential `q` moves with
the velocity `-L q`, for the Lie derivative `L`, so a functional `φ` with the velocity `φ ∘ L`. -/
def deformationAction (v : vectorFieldsVanishing C.specialSet) : Module.End ℂ (Deformations C) :=
  (lieQuadratic C.finite_specialSet v).dualMap.prodMap (smoothingAction v)

end GromovWitten.FixedMaps
