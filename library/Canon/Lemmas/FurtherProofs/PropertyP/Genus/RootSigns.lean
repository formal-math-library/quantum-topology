/-
Signs along the loops over a loop in a simply connected space.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RootCovering
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SignChoice

/-!
# Signs on the space of roots

Let a function on the space of `k`-th roots of `F` be continuous up to sign, and let its sign not
change around the zeros of `F`.  Over a loop in a simply connected space there are `k` paths in the
space of roots.  If they are loops, then the sign of the function changes along an even number of
them.

## Main results

* `FurtherProofs.PropertyP.RootSpace.exists_prod_sign`
* `FurtherProofs.PropertyP.RootSpace.prod_sign_eq`
-/

open Filter Set Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- Signs near finitely many points. -/
theorem exists_forall_isSignChoice {X V : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup V] {w : X → V} {S : Set X} (hS : S.Finite)
    (h : ∀ x ∈ S, ∃ σ, IsSignChoice w σ x) : ∃ σ, ∀ x ∈ S, IsSignChoice w σ x := by
  classical
  obtain ⟨U, hU, hd⟩ := hS.t2_separation
  choose! τ hτ using h
  refine ⟨fun y => if hy : ∃ x ∈ S, y ∈ U x then τ hy.choose y else 1, fun x hx => ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, (if hy : ∃ x ∈ S, y ∈ U x then τ hy.choose y else 1) = τ x y := by
    filter_upwards [(hU x).2.mem_nhds (hU x).1] with y hy
    have h2 : ∃ x ∈ S, y ∈ U x := ⟨x, hx, hy⟩
    rw [dif_pos h2, hd.elim_set h2.choose_spec.1 hx y h2.choose_spec.2 hy]
  filter_upwards [hτ x hx, eventually_eventually_nhds.2 h1] with y h2 h3
  refine h2.congr ?_
  filter_upwards [h3] with z hz
  rw [hz]

namespace RootSpace

variable {W V : Type*} [TopologicalSpace W] [NormedAddCommGroup V] {k : ℕ} {F : C(W, ℂ)}
  {w : RootSpace k F → V}

section Product

variable [Fintype (rootsOfUnity k ℂ)]

/-- The product of the signs over a point. -/
private def fibreSign (σ : RootSpace k F → ℤˣ) (z : W) : ℤˣ :=
  open Classical in if h : ∃ p : RootSpace k F, proj p = z then
    ∏ ζ : rootsOfUnity k ℂ, σ (ζ • h.choose) else 1

private theorem fibreSign_proj (σ : RootSpace k F → ℤˣ) (p : RootSpace k F) :
    fibreSign σ (proj p) = ∏ ζ : rootsOfUnity k ℂ, σ (ζ • p) := by
  have h : ∃ q : RootSpace k F, proj q = proj p := ⟨p, rfl⟩
  obtain ⟨ξ, hξ⟩ := exists_smul_eq h.choose_spec
  rw [fibreSign, dif_pos h]
  refine Fintype.prod_equiv (Equiv.mulRight ξ) _ _ fun ζ => ?_
  rw [Equiv.coe_mulRight, mul_smul, hξ]

end Product

variable [NeZero k]

private theorem eventually_nhds_proj {p : RootSpace k F} {P : W → Prop}
    (h : ∀ᶠ q in 𝓝 p, P (proj q)) : ∀ᶠ z in 𝓝 (proj p), P z := by
  rw [← isLocalHomeomorph_proj.map_nhds_eq p]
  exact h

private theorem exists_proj_eq {z : W} (hz : F z ≠ 0) : ∃ p : RootSpace k F, proj p = z := by
  have h : (F z ^ (k⁻¹ : ℂ)) ^ k = F z := Complex.cpow_nat_inv_pow _ (NeZero.ne k)
  exact ⟨mk z _ (fun h' => hz (by rw [← h, h', zero_pow (NeZero.ne k)])) h.symm, rfl⟩

variable [T2Space W]

/-- Signs over the neighbourhood of a point. -/
private theorem exists_isSignChoice_over (h : ∀ p, ∃ σ, IsSignChoice w σ p)
    (hz : ∀ z, F z = 0 → ∃ σ, ∀ᶠ y in 𝓝 z, (F y = 0 → y = z) ∧
      ∀ p : RootSpace k F, proj p = y → IsSignChoice w σ p) (z : W) :
    ∃ σ, ∀ᶠ y in 𝓝 z, (F y = 0 → y = z) ∧
      ∀ p : RootSpace k F, proj p = y → IsSignChoice w σ p := by
  by_cases h0 : F z = 0
  · exact hz z h0
  obtain ⟨p, rfl⟩ := exists_proj_eq (k := k) h0
  obtain ⟨σ, hσ⟩ := exists_forall_isSignChoice (w := w)
    (finite_range fun ζ : rootsOfUnity k ℂ => ζ • p) fun q _ => h q
  refine ⟨σ, eventually_nhds_proj ?_⟩
  filter_upwards [eventually_all.2 fun ζ : rootsOfUnity k ℂ =>
    (continuous_smul ζ).continuousAt.eventually (hσ _ ⟨ζ, rfl⟩).eventually] with q hq
  refine ⟨fun h1 => (pow_ne_zero k q.root_ne_zero (q.root_pow.trans h1)).elim, fun p' hp' => ?_⟩
  obtain ⟨ζ, rfl⟩ := exists_smul_eq hp'
  exact hq ζ

variable [NormedSpace ℝ V] [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
  [Fintype (rootsOfUnity k ℂ)]

/-- **The product of the signs over a point** can be chosen continuously on the whole space, if the
sign does not change around the zeros. -/
theorem exists_prod_sign (h0 : ∀ p, w p ≠ 0) (h : ∀ p, ∃ σ, IsSignChoice w σ p)
    (hz : ∀ z, F z = 0 → ∃ σ, ∀ᶠ y in 𝓝 z, (F y = 0 → y = z) ∧
      ∀ p : RootSpace k F, proj p = y → IsSignChoice w σ p) :
    ∃ t : W → ℤˣ, ∀ p : RootSpace k F, ∃ (σ : RootSpace k F → ℤˣ) (g : ℤˣ),
      (∀ ζ : rootsOfUnity k ℂ, IsSignChoice w σ (ζ • p)) ∧
        ∀ᶠ q in 𝓝 p, t (proj q) = g * ∏ ζ : rootsOfUnity k ℂ, σ (ζ • q) := by
  choose τ hτ using exists_isSignChoice_over h hz
  choose U hU hUo hxU using fun z => eventually_nhds_iff.1 (hτ z)
  have key {ρ ρ' : RootSpace k F → ℤˣ} {p : RootSpace k F} (hρ : ∀ ζ : rootsOfUnity k ℂ,
      IsSignChoice w ρ (ζ • p)) (hρ' : ∀ ζ : rootsOfUnity k ℂ, IsSignChoice w ρ' (ζ • p)) :
      ∀ᶠ q in 𝓝 p, fibreSign ρ (proj q) * fibreSign ρ' (proj q) =
        fibreSign ρ (proj p) * fibreSign ρ' (proj p) := by
    filter_upwards [eventually_all.2 fun ζ : rootsOfUnity k ℂ =>
      (continuous_smul ζ).continuousAt.eventually ((hρ ζ).eventually_mul_eq (hρ' ζ) (h0 _))]
      with q hq
    simp only [fibreSign_proj, ← Finset.prod_mul_distrib, hq]
  have h1 (x y z : W) (hz : z ∈ U x ∩ U y) :
      ∃ g : ℤˣ, ∀ᶠ y' in 𝓝 z, fibreSign (τ y) y' = g • fibreSign (τ x) y' := by
    by_cases hz0 : F z = 0
    · obtain rfl := (hU x z hz.1).1 hz0
      obtain rfl := (hU y z hz.2).1 hz0
      exact ⟨1, .of_forall fun _ => (one_smul _ _).symm⟩
    obtain ⟨p, rfl⟩ := exists_proj_eq (k := k) hz0
    refine ⟨fibreSign (τ x) (proj p) * fibreSign (τ y) (proj p), eventually_nhds_proj ?_⟩
    filter_upwards [key (fun ζ => (hU x _ hz.1).2 (ζ • p) rfl)
      fun ζ => (hU y _ hz.2).2 (ζ • p) rfl] with q hq
    rw [smul_eq_mul, ← hq, mul_comm, ← mul_assoc, Int.units_mul_self, one_mul]
  obtain ⟨t, ht⟩ := exists_forall_eventually_eq_smul hUo (fun x => ⟨x, hxU x⟩) h1
    fun x y _ g hg => mul_eq_right.1 hg.self_of_nhds
  refine ⟨t, fun p => ?_⟩
  obtain ⟨g, hg⟩ := ht (proj p) (proj p) (hxU _)
  refine ⟨τ (proj p), g, fun ζ => (hU _ _ (hxU (proj p))).2 (ζ • p) rfl, ?_⟩
  filter_upwards [continuous_proj.continuousAt.eventually hg] with q hq
  rw [hq, smul_eq_mul, fibreSign_proj]

/-- **The signs along the loops over a loop**, if the sign does not change around the zeros. -/
theorem prod_sign_eq (h0 : ∀ p, w p ≠ 0) (h : ∀ p, ∃ σ, IsSignChoice w σ p)
    (hz : ∀ z, F z = 0 → ∃ σ, ∀ᶠ y in 𝓝 z, (F y = 0 → y = z) ∧
      ∀ p : RootSpace k F, proj p = y → IsSignChoice w σ p)
    {γ : ℝ → RootSpace k F} (hγ : Continuous γ) {σ : rootsOfUnity k ℂ → ℝ → ℤˣ}
    (hσ : ∀ ζ, Continuous fun θ => (σ ζ θ : ℤ) • w (ζ • γ θ)) {a b : ℝ} (hab : γ a = γ b) :
    ∏ ζ, σ ζ a = ∏ ζ, σ ζ b := by
  obtain ⟨t, ht⟩ := exists_prod_sign h0 h hz
  have h2 : IsLocallyConstant fun θ => t (proj (γ θ)) * ∏ ζ, σ ζ θ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun θ => ?_
    obtain ⟨τ, g, hτ, hg⟩ := ht (γ θ)
    have h3 (θ') (hθ : t (proj (γ θ')) = g * ∏ ζ : rootsOfUnity k ℂ, τ (ζ • γ θ')) :
        t (proj (γ θ')) * ∏ ζ, σ ζ θ' = g * ∏ ζ, τ (ζ • γ θ') * σ ζ θ' := by
      rw [hθ, Finset.prod_mul_distrib, mul_assoc]
    filter_upwards [hγ.continuousAt.eventually hg, eventually_all.2 fun ζ : rootsOfUnity k ℂ =>
      ((hτ ζ).comp ((continuous_smul ζ).comp hγ) rfl).eventually_mul_eq
        (.of_forall fun θ => (hσ ζ).continuousAt) (h0 _)] with θ' h4 h5
    rw [h3 θ' h4, h3 θ hg.self_of_nhds]
    exact congrArg (g * ·) (Finset.prod_congr rfl fun ζ _ => h5 ζ)
  have h3 := h2.apply_eq_of_preconnectedSpace a b
  simp only [hab] at h3
  exact mul_left_cancel h3

end RootSpace

end FurtherProofs.PropertyP
