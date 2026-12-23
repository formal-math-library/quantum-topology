/-
Maps of bordisms with one incoming and one outgoing end.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Maps

/-!
# Maps of bordisms from one slice to another

The values of a bordism with one incoming and one outgoing end are those of a linear map.  It
commutes with the operators of surfaces and of points which may be moved through the bordism, and it
is injective if a second bordism leads back to the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.Values.exists_linearMap`: the map.
* `FurtherProofs.InstantonKnot.Bordism.IsLined.map_mu`,
  `FurtherProofs.InstantonKnot.Bordism.IsLined.map_muPoint`: surfaces and points.
* `FurtherProofs.InstantonKnot.Values.injective_of_value_eq_sum`: injectivity.
-/

open scoped Manifold ContDiff
open Set Manifold Function Module InstantonFloer.Admissible

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toAddCommGroup NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {N K : FloerSlice} {L : Bordism (fun _ : Unit => N) fun _ : Unit => K}
  {f : N.homology →ₗ[ℂ] K.homology} {F : Values}

variable (F L) in
/-- **The map of a bordism** with one incoming and one outgoing end. -/
theorem Values.exists_linearMap : ∃ f : N.homology →ₗ[ℂ] K.homology,
    ∀ x ξ, F.value L x ξ = ξ () (f (x ())) := by
  obtain ⟨m, hm⟩ := F.exists_map L (k := ()) fun _ => rfl
  exact ⟨(MultilinearMap.ofSubsingleton ℂ N.homology K.homology ()).symm m,
    fun x ξ => (hm x ξ).symm⟩

/-- The map is injective if a second bordism leads back to the cylinder. -/
theorem Values.injective_of_value_eq_sum (hf : ∀ x ξ, F.value L x ξ = ξ () (f (x ())))
    {R : Bordism (fun _ : Unit => K) fun _ : Unit => N}
    {τ : (Unit → ZMod 2) → (Unit → ZMod 2) → (Unit → ZMod 2) → ℂ} {σ : ℂ} (hσ : σ ≠ 0)
    (h : ∀ {β : Unit → Type} [∀ k, Fintype (β k)] (b : ∀ k, Basis (β k) ℂ K.homology)
      (d : ∀ k, β k → ZMod 2), (∀ k i, b k i ∈ K.part (d k i)) →
      (∀ k i, ∀ v ∈ K.part (d k i + 1), (b k).coord i v = 0) →
      ∀ (x : Unit → N.homology) (ξ : Unit → Dual ℂ N.homology) p q,
        FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
          σ * ξ () (x ()) = ∑ i : ∀ k, β k, τ p q (fun k => d k (i k)) *
            F.value L x (fun k => (b k).coord (i k)) * F.value R (fun k => b k (i k)) ξ) :
    Injective f := by
  obtain ⟨s, hs⟩ := F.exists_degree L
  obtain ⟨β, _, v, d, hv, hv'⟩ := K.exists_basis
  obtain ⟨β', _, w, d', -, hw'⟩ := N.exists_basis
  have h2 {p x} (hx : x ∈ N.part p) {j} (hj : v.coord j (f x) ≠ 0) : d j = p + s := by
    simpa using hs (fun _ => x) (fun _ => v.coord j) (fun _ => p) (fun _ => d j) (fun _ => hx)
      (fun _ => hv' j) (by rwa [hf])
  have h3 {p x} (hx : x ∈ N.part p) (h0 : f x = 0) : x = 0 := by
    refine w.ext_elem fun i => ?_
    have h4 := h (fun _ => v) (fun _ => d) (fun _ => hv) (fun _ => hv') (fun _ => x)
      (fun _ => w.coord i) (fun _ => p) (fun _ => d' i) (fun _ => hx) fun _ => hw' i
    rw [Finset.sum_eq_zero fun j _ => by rw [hf, h0, map_zero, mul_zero, zero_mul]] at h4
    simpa using (mul_eq_zero.1 h4).resolve_left hσ
  refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.1
    ((N.isCompl_part 0).sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [map_add] at hx
  have h4 : f x₀ = 0 := by
    refine v.ext_elem fun j => by_contra fun hj => ?_
    have h5 : v.coord j (f x₀) ≠ 0 := by simpa using hj
    refine h5 ?_
    have h6 := congrArg (v.coord j) hx
    by_cases h7 : v.coord j (f x₁) = 0
    · rwa [map_add, h7, add_zero, map_zero] at h6
    · exact absurd (add_right_cancel ((h2 hx₀ h5).symm.trans (h2 hx₁ h7))) (by decide)
  rw [h3 hx₀ h4, h3 hx₁ (by rwa [h4, zero_add] at hx), add_zero]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {P : M → Matrix (Fin 2) (Fin 2) ℂ} {U : Set M} {e : ℝ × N.Space → M} {e' : ℝ × K.Space → M} {a S}

namespace Bordism.IsLined

/-- **Surfaces** may be moved through the bordism. -/
theorem map_mu (h : L.IsLined T P U (fun _ => e) (fun _ => e') a S)
    (hf : ∀ x ξ, F.value L x ξ = ξ () (f (x ()))) {θ : M → ℂ}
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ θ U) (h1 : ∀ x ∈ U, ‖θ x‖ = 1)
    {g : N.Space → ℂ} {g' : K.Space → ℂ} (hg : ∀ p, p.1 < -1 → θ (e p) = g p.2)
    (hg' : ∀ p, 1 < p.1 → θ (e' p) = g' p.2) (x : N.homology) :
    f (N.orientation.muOfMap g x) = K.orientation.muOfMap g' (f x) := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ξ => ?_)
  have h2 := h.value_mu F hθ h1 (fun _ => hg) (fun _ => hg') (fun _ => x) fun _ => ξ
  rw [Fintype.sum_unique, Fintype.sum_unique, hf, hf] at h2
  rw [map_sub, sub_eq_zero]
  exact h2

/-- **Points** may be moved through the bordism. -/
theorem map_muPoint (h : L.IsLined T P U (fun _ => e) (fun _ => e') a S)
    (hf : ∀ x ξ, F.value L x ξ = ξ () (f (x ()))) {C : Set M} (hC : IsPreconnected C) (hCU : C ⊆ U)
    (hCe : (C ∩ e '' {p | p.1 < -1}).Nonempty) (hCe' : (C ∩ e' '' {p | 1 < p.1}).Nonempty)
    (x : N.homology) : f (N.orientation.muPoint x) = K.orientation.muPoint (f x) := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ξ => ?_)
  have h2 := h.value_muPoint F (fun _ => x) (fun _ => ξ) hC hCU (.inl ()) (.inr ()) hCe hCe'
  rw [Sum.elim_inl, Sum.elim_inr, hf, hf] at h2
  rw [map_sub, sub_eq_zero]
  exact h2

end Bordism.IsLined

end FurtherProofs.InstantonKnot
