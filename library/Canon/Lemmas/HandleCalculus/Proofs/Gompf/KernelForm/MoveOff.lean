/-
Cap products that are represented off a given set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Push

/-!
# Classes moved off a set

Over a field a supported class that evaluates to zero on the homology of an open set is that of a
cocycle which vanishes there.  So its cap product with a relative cycle is represented off any
closed part of this set.

## Main results

* `Canon.EdgeTwist.exists_capHomology_eq_of_supportedEval_eq_zero`
-/

open Finsupp Set Filter Topology

noncomputable section

namespace Canon.EdgeTwist

variable {X P : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace P]
  {F : Type} [Field F] {W B : Set X} {n k j : ℕ} {μ : TwistedChains X F (n + 1)}

/-- **Classes that can be moved off a set.**  Over a field let a supported class evaluate to zero
on the homology of an open set.  Then its cap product is represented by a chain off every closed
part of this set. -/
theorem exists_capHomology_eq_of_supportedEval_eq_zero (θ : EdgeTwist W F) (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X F).boundary n μ ∈ twistedWithin F B n) (h : k + 1 + j = n + 1)
    (a : θ.SupportedCohomology (k + 1)) {i : C(P, W)} (hi : IsOpenEmbedding i) {K : Set X}
    (hK : IsClosed K) (hKi : K ⊆ Subtype.val '' range i)
    (ha : ∀ y, θ.supportedEval (k + 1) a (pushHomology θ.inv i (k + 1) y) = 0) :
    ∃ z : relCycles θ.boundary (twistedWithin F univ) (twistedWithin F (Subtype.val ⁻¹' B)) j,
      z.1 ∈ twistedWithin F (Subtype.val ⁻¹' Kᶜ) j ∧
        relClass _ _ _ j z = θ.capHomology hW hμ h a := by
  classical
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have hO : IsOpen (Subtype.val '' range i) := hW.isOpenMap_subtype_val _ hi.isOpen_range
  obtain ⟨V, hV, hKV, hVO⟩ := normal_exists_closure_subset hK hO hKi
  -- the cocycle vanishes on the cycles of the open set
  have h0 : ∀ c ∈ twistedWithin F (range i) (k + 1), θ.inv.boundary k c = 0 →
      linearCombination F φ c = 0 := fun c hc hdc => by
    obtain ⟨c', rfl⟩ := exists_pushTwisted_eq_of_range hi.isEmbedding hc
    rw [← boundary_pushTwisted] at hdc
    have hdc' := pushTwisted_injective hi.injective (hdc.trans (map_zero _).symm)
    exact ha (relClass _ _ _ (k + 1) ⟨c', twistedWithin_univ (R := F).ge trivial, hdc'⟩)
  -- so it factors there through the boundary
  obtain ⟨e, he⟩ : ∃ e : TwistedChains W F k →ₗ[F] F, ∀ c ∈ twistedWithin F (range i) (k + 1),
      e (θ.inv.boundary k c) = linearCombination F φ c := by
    let D := (θ.inv.boundary k).domRestrict (twistedWithin F (range i) (k + 1))
    have hD := LinearMap.range_dualMap_eq_dualAnnihilator_ker (K := F)
      (V₁ := twistedWithin F (range i) (k + 1)) (V₂ := TwistedChains W F k) D
    have hm : (linearCombination F φ).domRestrict (twistedWithin F (range i) (k + 1)) ∈
        (LinearMap.ker D).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).2 fun c hc => h0 c.1 c.2 hc
    obtain ⟨e, he⟩ := hD.ge hm
    exact ⟨e, fun c hc => LinearMap.congr_fun he ⟨c, hc⟩⟩
  let ψ : SingularSimplex W k → F := fun σ =>
    if range σ ⊆ Subtype.val ⁻¹' V then e (single σ 1) else 0
  have hψ : ψ ∈ locallyZero F ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ k := fun x hx =>
    ⟨(closure V)ᶜ, isClosed_closure.isOpen_compl.mem_nhds fun hxV => hx
      (Subtype.coe_image_subset W _ (hVO hxV)), fun σ hσ => if_neg fun hσV =>
        hσ ⟨simplexVertex 0, rfl⟩ (subset_closure (hσV ⟨simplexVertex 0, rfl⟩))⟩
  have hVi : Subtype.val ⁻¹' V ⊆ range i := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hVO (subset_closure hx)
    rwa [← Subtype.ext hyx]
  have hφ' : φ - θ.inv.coboundary k ψ ∈ θ.supportedCocycles (k + 1) :=
    ⟨sub_mem hφ.1 (coboundary_mem_locallyZero θ.inv hψ), LinearMap.mem_ker.2 (by
      rw [map_sub, coboundary_coboundary, LinearMap.mem_ker.1 hφ.2, sub_zero])⟩
  have hcl : (Submodule.Quotient.mk ⟨φ, hφ⟩ : θ.SupportedCohomology (k + 1)) =
      Submodule.Quotient.mk ⟨_, hφ'⟩ := (Submodule.Quotient.eq _).2
    (show φ - (φ - θ.inv.coboundary k ψ) ∈ θ.supportedCoboundaries (k + 1) from
      ⟨ψ, hψ, (sub_sub_cancel _ _).symm⟩)
  -- the changed cocycle vanishes near the closed set
  have hφV : ∀ σ : SingularSimplex W (k + 1), range σ ⊆ Subtype.val ⁻¹' V →
      (φ - θ.inv.coboundary k ψ) σ = 0 := fun σ hσ => by
    have h1 : ∀ c ∈ twistedWithin F (Subtype.val ⁻¹' V) k, linearCombination F ψ c = e c :=
      fun c hc => by
        rw [linearCombination_apply, ← sum_single c, map_finsuppSum, sum_single c]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        show c τ • ψ τ = e (single τ (c τ))
        rw [← smul_single_one, map_smul]
        exact congrArg _ (if_pos (hc hτ))
    have h2 := θ.inv.linearCombination_boundary ψ (single σ 1)
    have hσ' : single σ 1 ∈ twistedWithin F (Subtype.val ⁻¹' V) (k + 1) :=
      single_mem_supported F _ hσ
    rw [h1 _ (θ.inv.boundary_mem_within hσ'), he _ (twistedWithin_mono hVi hσ'),
      linearCombination_single, linearCombination_single, one_smul, one_smul] at h2
    rw [Pi.sub_apply, h2, sub_self]
  rw [hcl]
  obtain ⟨r, ⟨hr, hr'⟩, hrs, -⟩ := ((θ.capCocycle_spec hW hμ h ⟨_, hφ'⟩).and
    (eventually_subdivisions_small μ (U := fun b : Bool => cond b V Kᶜ)
      (fun b => by cases b; exacts [hK.isOpen_compl, hV])
      fun x => (em (x ∈ K)).elim (fun hx => ⟨true, hKV hx⟩) fun hx => ⟨false, hx⟩)).exists
  refine ⟨⟨_, hr⟩, ?_, hr'⟩
  show θ.cap h _ (restrictChain F W (n + 1) (subdivisions μ r)) ∈ _
  rw [← sum_single (subdivisions μ r), Finsupp.sum, map_sum, map_sum]
  refine sum_mem fun σ hσ => ?_
  by_cases hσW : range σ ⊆ W
  · obtain ⟨τ, rfl⟩ : ∃ τ, inclSimplex W τ = σ :=
      ⟨⟨fun t => ⟨σ t, hσW ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ => rfl⟩
    rw [restrictChain_incl]
    obtain ⟨b, hb⟩ := hrs hσ
    have hb' : range τ ⊆ Subtype.val ⁻¹' cond b V Kᶜ := by
      rintro _ ⟨t, rfl⟩
      exact hb ⟨t, rfl⟩
    cases b with
    | false => exact θ.cap_mem_within h _ (single_mem_supported F _ hb')
    | true =>
      rw [θ.cap_eq_zero h hφV (single_mem_supported F _ hb')]
      exact zero_mem _
  · rw [restrictChain_single_of_not hσW, map_zero]
    exact zero_mem _

end Canon.EdgeTwist

end
