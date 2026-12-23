/-
The transports along edges of regular cells and along chains of them.
-/
import Canon.Lemmas.Gauge.CellTorsion.CellTransitions

/-!
# Edge transports of the transitions between regular cells

With the transitions `u` of a transport between regular cells an edge carries the matrix
`(u h e)ᵀ * u t e` from its start `t` to its end `h`. Along a chain of edges their product is the
adjoint matrix of the inverse transport of the path through them.

* `Gauge.CellTorsion.chain_eq_adjointMatrix`: the product along a chain of edges.
-/

open scoped Topology Matrix Matrix.Norms.L2Operator

open Set Metric

open Matrix (specialUnitaryGroup)

noncomputable section

universe u

namespace Gauge.CellTorsion

variable {M : Type u} [TopologicalSpace M] [T2Space M] {C : Type*}
  {R : Topology.RegularCells M C} {v : C → C → Matrix (Fin 3) (Fin 3) ℝ}

variable {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}
  (hpath : ∀ a c, a = c ∨ R.Below a c → ∀ p : Path (R.cell a 0) (R.cell c 0),
    (∀ t, p t ∈ R.cell c '' closedBall 0 1) →
      v a c = adjointMatrix ((τ.toFun p)⁻¹ : specialUnitaryGroup (Fin 2) ℂ))

include hpath

/-- The transport of an edge is that of every path between its ends inside it. -/
theorem edgeTransport_eq_adjointMatrix {t h e : C} (ht : R.Below t e) (hh : R.Below h e)
    {x y : M} (hx : x = R.cell t 0) (hy : y = R.cell h 0) (γ : Path x y)
    (hγ : ∀ s, γ s ∈ R.cell e '' closedBall 0 1) :
    (v h e)ᵀ * v t e = adjointMatrix ((τ.toFun γ)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) := by
  subst hx hy
  have hsc := R.isSimplyConnected_image_closedBall e
  have : SimplyConnectedSpace (R.cell e '' closedBall 0 1) := hsc
  obtain ⟨w, hw⟩ := τ.exists_isPotentialOn (R.cell e '' closedBall 0 1)
  have key : ∀ a, R.Below a e → v a e =
      adjointMatrix ((((w (R.cell a 0))⁻¹ * w (R.cell e 0))⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
    intro a ha
    have hj := hsc.isPathConnected.joinedIn (R.cell a 0)
      (image_mono sphere_subset_closedBall (ha ⟨0, mem_ball_self one_pos, rfl⟩)) (R.cell e 0)
      ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    rw [hpath a e (.inr ha) hj.somePath hj.somePath_mem, hw hj.somePath hj.somePath_mem]
  rw [key t ht, key h hh, hw γ hγ, ← adjointMatrix_star, ← coe_inv_specialUnitaryGroup,
    ← adjointMatrix_mul]
  group

/-- **The product along a chain of edges** is that of the path through them. -/
theorem chain_eq_adjointMatrix {x y : M} (γ : Path x y) {N : ℕ} (node edge : ℕ → C)
    (time : ℕ → unitInterval) (hzero : time 0 = 0) (hone : time N = 1)
    (hnode : ∀ k ≤ N, γ (time k) = R.cell (node k) 0)
    (hmono : ∀ k < N, time k ≤ time (k + 1))
    (hedge : ∀ k < N, R.Below (node k) (edge k) ∧ R.Below (node (k + 1)) (edge k) ∧
      ∀ s ∈ Icc (time k) (time (k + 1)), γ s ∈ R.cell (edge k) '' closedBall 0 1)
    (W : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (hW0 : W 0 = 1)
    (hW : ∀ k < N, W (k + 1) = (v (node (k + 1)) (edge k))ᵀ * v (node k) (edge k) * W k) :
    W N = adjointMatrix ((τ.toFun γ)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) := by
  have main : ∀ k ≤ N, W k =
      adjointMatrix ((τ.toFun (γ.subpath 0 (time k)))⁻¹ : specialUnitaryGroup (Fin 2) ℂ) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hW0, hzero, Path.subpath_self, τ.map_refl, inv_one, Submonoid.coe_one, adjointMatrix_one]
    | succ k ih =>
      intro hk
      obtain ⟨h₁, h₂, h₃⟩ := hedge k hk
      have hseg := edgeTransport_eq_adjointMatrix hpath h₁ h₂ (hnode k (Nat.le_of_lt hk))
        (hnode (k + 1) hk) (γ.subpath (time k) (time (k + 1))) fun s => by
          have hs : γ.subpath (time k) (time (k + 1)) s ∈
              range (γ.subpath (time k) (time (k + 1))) := mem_range_self s
          rw [Path.range_subpath_of_le γ _ _ (hmono k hk)] at hs
          obtain ⟨r, hr, hrs⟩ := hs
          exact hrs ▸ h₃ r hr
      rw [hW k hk, hseg, ih (Nat.le_of_lt hk), ← τ.map_subpath_mul γ 0 (time k) (time (k + 1)),
        mul_inv_rev, adjointMatrix_mul]
  rw [main N le_rfl, hone, Path.subpath_zero_one, PathTransport.map_cast]

end Gauge.CellTorsion
