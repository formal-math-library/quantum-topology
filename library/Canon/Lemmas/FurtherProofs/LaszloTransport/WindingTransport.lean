/-
A path transport with one central value on small circles round finitely many points.
-/
import Canon.Lemmas.Covering.HoledPlanePotential
import Canon.Lemmas.Topology.WindingHom

/-!
# Path transports and winding numbers

A path transport on the plane less finitely many points which takes one central value `z` on small
circles round the points takes the value `z ^ k` on a closed curve that winds `k` times round them.

## Main results

* `LaszloTransport.exists_zpow_of_circles`.
-/

open Complex unitInterval

namespace LaszloTransport

/-- On the plane less a finite set `C`, let a path transport take the central value `z` on a small
circle round each point of `C`, and let the logarithm of `f` change by `2πi` there.  Then the
transport of a closed polygon is `z ^ k` where the logarithm changes by `2πik` along it. -/
theorem exists_zpow_of_circles {G : Type*} [Group G] {C : Finset ℂ}
    (θ : PathTransport ↥((C : Set ℂ)ᶜ) G) {z : G} (hz : z ∈ Subgroup.center G)
    {f : ↥((C : Set ℂ)ᶜ) → ℂ} (hf : Continuous f) (hf0 : ∀ y, f y ≠ 0)
    (hcirc : ∀ c ∈ C, ∃ r > 0, (∀ d ∈ C, d ≠ c → r < dist d c) ∧
      ∀ (x : ↥((C : Set ℂ)ᶜ)) (γ : Path x x),
        (∀ t : I, (γ t : ℂ) = c + r * exp (2 * Real.pi * (t : ℝ) * Complex.I)) →
          θ.toFun γ = z ∧ pathLogChange f γ = 2 * Real.pi * Complex.I)
    {n : ℕ} {V : ℕ → ↥((C : Set ℂ)ᶜ)} (hV : V n = V 0) (E : ∀ l : Fin n, Path (V l) (V (l + 1)))
    {A : ℕ → G} (hA0 : A 0 = 1) (hA : ∀ l : Fin n, A (l + 1) = A l * θ.toFun (E l)) :
    ∃ k : ℤ, A n = z ^ k ∧ ∑ l, pathLogChange f (E l) = k * (2 * Real.pi * Complex.I) := by
  set w : G × Multiplicative ℂ := (z, Multiplicative.ofAdd (2 * Real.pi * Complex.I)) with hw
  have : (Subgroup.zpowers w).Normal := ⟨fun x hx y => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    have h : Commute y w := Prod.ext (Subgroup.mem_center_iff.1 hz _) (mul_comm _ _)
    rwa [(h.zpow_right k).eq, mul_inv_cancel_right]⟩
  let ϖ : G × Multiplicative ℂ →* (G × Multiplicative ℂ) ⧸ Subgroup.zpowers w :=
    QuotientGroup.mk' _
  let τ : PathTransport ↥((C : Set ℂ)ᶜ) ((G × Multiplicative ℂ) ⧸ Subgroup.zpowers w) :=
    { toFun := fun γ => ϖ (θ.toFun γ, Multiplicative.ofAdd (pathLogChange f γ))
      map_trans := fun γ γ' => by
        rw [← map_mul, θ.map_trans, pathLogChange_trans hf hf0]
        rfl
      map_homotopic := fun h => by
        rw [θ.map_homotopic h, pathLogChange_eq_of_homotopic hf hf0 h] }
  obtain ⟨u, hu⟩ := τ.exists_potential_compl_finset C fun c hc => by
    obtain ⟨r, hr, hsep, h⟩ := hcirc c hc
    refine ⟨r, hr, hsep, fun x γ hγ => ?_⟩
    obtain ⟨h1, h2⟩ := h x γ hγ
    change ϖ (θ.toFun γ, Multiplicative.ofAdd (pathLogChange f γ)) = 1
    rw [h1, h2]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers w)
  let F : ℕ → ℂ := fun l => if h : l < n then pathLogChange f (E ⟨l, h⟩) else 0
  have key : ∀ m ≤ n, ϖ (A m, Multiplicative.ofAdd (∑ l ∈ Finset.range m, F l)) =
      (u (V 0))⁻¹ * u (V m) := fun m hm => by
    induction m with
    | zero =>
      rw [hA0, Finset.sum_range_zero, ofAdd_zero, inv_mul_cancel]
      exact map_one ϖ
    | succ m ih =>
      have h := hu (E ⟨m, hm⟩) fun _ => Set.mem_univ _
      change ϖ (θ.toFun (E ⟨m, hm⟩), Multiplicative.ofAdd (pathLogChange f (E ⟨m, hm⟩))) = _ at h
      rw [hA ⟨m, hm⟩, Finset.sum_range_succ, ofAdd_add, ← Prod.mk_mul_mk, map_mul,
        ih (Nat.le_of_succ_le hm), show F m = _ from dif_pos hm, h]
      group
  have h := key n le_rfl
  rw [hV, inv_mul_cancel, Finset.sum_range] at h
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq_one_iff _).1 h)
  refine ⟨k, (congrArg Prod.fst hk).symm, ?_⟩
  have h2 := congrArg (fun x : G × Multiplicative ℂ => x.2.toAdd) hk
  simpa [hw, F, toAdd_zpow] using h2.symm

end LaszloTransport
