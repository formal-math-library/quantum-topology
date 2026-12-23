/-
The operators in two systems of homogeneous coordinates.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Operator

/-!
# Operators in different homogeneous coordinates

The operators of `coneOperator` in two systems of homogeneous coordinates are the same at a point
if they agree there on the global holomorphic sections of all levels, and these separate the tangent
vectors of the cone.

## Main definitions and results

* `LaszloHitchin.HasCoordinates`: the holomorphic sections separate the tangent vectors of the cone.
* `LaszloHitchin.coneOperator_eq_of_hasCoordinates`
-/

noncomputable section

open Filter Topology Module FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The global holomorphic sections of the powers of the line bundle separate the tangent vectors of
the cone over the moduli space at the point `p`. -/
def HasCoordinates (Q : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (p : IrrTotal Q) : Prop :=
  ∃ (r : ℕ) (m : Fin r → ℕ+) (t : Fin r → IrrTotal Q → ℂ),
    (∀ a, t a ∈ Q.verlindeFibre (m a) h hh) ∧
    ∀ (b : ℂ) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
      (∀ a, (m a : ℂ) * b * t a p + Q.cov (m a) (t a) p v = 0) → b = 0 ∧ Q.dproj p v = 0

variable {T V V' : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] {ι ι' : Type*} [Fintype ι]
  [Fintype ι'] {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ y, IsTeichmullerPoint (h y)}
  {W W' : Set T} {O O' : Set (IrrTotal Q)} {Z : T → IrrTotal Q → V} {Z' : T → IrrTotal Q → V'}
  {c : T → IrrTotal Q → (ι → V × V) × V} {c' : T → IrrTotal Q → (ι' → V' × V') × V'} {e : T}
  {l : ℕ} {y : T} {p : IrrTotal Q} [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']

/-- A multiple of the operator is one operator of order two on the functions on the cone, for
sections of all levels. -/
theorem IsConeFrame.exists_isOrderTwo (hF : IsConeFrame h hh W O Z) (hy : y ∈ W) (hp : p ∈ O)
    (hV : 2 * finrank ℂ V = moduliDim g n + 2) (c : T → IrrTotal Q → (ι → V × V) × V) (e : T)
    (l : ℕ) : ∃ L, IsOrderTwo (Z y p) L ∧ ∀ (k : ℕ+), ∀ s ∈ Q.smoothSections k,
      ((k : ℂ) + l) * coneOperator O Z c e k l y s p = L (coneExtension O (Z y) k s) := by
  set β := fderiv ℝ (fun y => Z y p) y e with hβ
  have h1 := isOrderTwo_secondOrder ((fun _ : Unit => (Z y p, β)), ((l : ℂ) + 1) • β) (Z y p)
  refine ⟨_, h1.add (isOrderTwo_secondOrder (c y p) (Z y p)), fun k s hs => ?_⟩
  have hk : ((k : ℕ) : ℂ) + l ≠ 0 := by
    have h2 : ((k + l : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := k.pos; omega)
    simpa using h2
  have h2 := hF.isHomogeneousOn hy (isEquivariant_of_mem hs)
  have h3 : (k : ℕ) = k.natPred + 1 := k.natPred_add_one.symm
  have h4 := dHol_self_dHol (k := k.natPred) (hF.contDiffAt_of_mem hy hp hV hs)
    (fun a w ha => by rw [← h3]; exact h2.coneExtension_smul_apply ha w) β
  have h5 : ((k : ℕ) : ℂ) = k.natPred + 1 := by exact_mod_cast h3
  have h6 : secondOrder (fun _ : Unit => (Z y p, β), ((l : ℂ) + 1) • β) (coneExtension O (Z y) k s)
      (Z y p) = k.natPred * dHol β (coneExtension O (Z y) k s) (Z y p) +
        ((l : ℂ) + 1) * dHol β (coneExtension O (Z y) k s) (Z y p) := by
    rw [secondOrder, Finset.univ_unique, Finset.sum_singleton, h4, dHol_smul, smul_eq_mul]
  rw [coneOperator_eq, ← hβ, h6, mul_add, mul_inv_cancel_left₀ hk, h5]
  ring

/-- Operators of order two on the functions on the cone in other coordinates. -/
theorem IsConeFrame.exists_transfer (hF : IsConeFrame h hh W O Z) (hF' : IsConeFrame h hh W' O' Z')
    (hy : y ∈ W) (hy' : y ∈ W') (hp : p ∈ O) (hp' : p ∈ O')
    (hV : 2 * finrank ℂ V = moduliDim g n + 2) (hV' : 2 * finrank ℂ V' = moduliDim g n + 2)
    {L' : (V' → ℂ) → ℂ} (hL' : IsOrderTwo (Z' y p) L') :
    ∃ L, IsOrderTwo (Z y p) L ∧ ∀ (k : ℕ+), ∀ s ∈ Q.smoothSections k,
      L' (coneExtension O' (Z' y) k s) = L (coneExtension O (Z y) k s) := by
  have hF₁ := hF'.inter hF.isOpen_right hF.mem_of_projIrr_eq
  have hp₁ : p ∈ O' ∩ O := ⟨hp', hp⟩
  have hZ : IsEquivariant Q (O' ∩ O) 1 (Z y) := fun p hp b p' hb => by
    rw [pow_one, ← hF.smul_eq y hy p hp.2 b p' hb]
  have hn : ∀ᶠ p in 𝓝 p, p ∈ O' ∩ O := hF₁.isOpen_right.mem_nhds hp₁
  set Ψ : V' → V := coneExtension (O' ∩ O) (Z' y) 1 (Z y) with hΨ
  have hΨp : Ψ (Z' y p) = Z y p := (hF₁.isHomogeneousOn hy' hZ).coneExtension_apply_self hp₁
  have hΨs := hF₁.eventually_coneExtension hy' hp₁ hV' hZ
    (hn.mono fun p hp => hF.contMDiffAt_right hy hp.2)
    (hn.mono fun p hp => hF.isHolomorphicSection y hy p hp.2)
  refine ⟨_, hL'.comp hΨs.self_of_nhds.1 (hΨs.mono fun _ h => h.2) hΨp, fun k s hs => ?_⟩
  obtain ⟨n', c', hc'⟩ := hL'
  have h1 : ContDiffAt ℝ ∞ (fun w => coneExtension O (Z y) k s (Ψ w)) (Z' y p) :=
    ContDiffAt.comp (g := coneExtension O (Z y) k s) (f := Ψ) (Z' y p)
      (by rw [hΨp]; exact hF.contDiffAt_of_mem hy hp hV hs) hΨs.self_of_nhds.1
  have h2 : coneExtension O' (Z' y) k s =ᶠ[𝓝 (Z' y p)]
      fun w => coneExtension O (Z y) k s (Ψ w) := by
    refine hF'.coneExtension_eventuallyEq hy' hp' hV' (isEquivariant_of_mem hs) ?_
    filter_upwards [hn] with p hp a ha
    rw [hΨ, (hF₁.isHomogeneousOn hy' hZ).coneExtension_apply ha hp, pow_one,
      (hF.isHomogeneousOn hy (isEquivariant_of_mem hs)).coneExtension_apply ha hp.2]
  rw [hc' _ (hF'.contDiffAt_of_mem hy' hp' hV' hs), hc' _ h1, secondOrder_congr h2]

/-- **The operators in two systems of coordinates agree** at a point where they agree on the global
holomorphic sections of all levels, if these separate the tangent vectors of the cone. -/
theorem coneOperator_eq_of_hasCoordinates (hF : IsConeFrame h hh W O Z)
    (hF' : IsConeFrame h hh W' O' Z') (hy : y ∈ W) (hy' : y ∈ W') (hp : p ∈ O) (hp' : p ∈ O')
    (hV : 2 * finrank ℂ V = moduliDim g n + 2) (hV' : 2 * finrank ℂ V' = moduliDim g n + 2)
    (hcc : ∀ k : ℕ+, ∀ s ∈ Q.verlindeFibre k (h y) (hh y),
      coneOperator O Z c e k l y s p = coneOperator O' Z' c' e k l y s p)
    (hQ : HasCoordinates Q (h y) (hh y) p) (k : ℕ+) {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) :
    coneOperator O Z c e k l y s p = coneOperator O' Z' c' e k l y s p := by
  obtain ⟨L, hL, hLs⟩ := hF.exists_isOrderTwo hy hp hV c e l
  obtain ⟨L', hL', hLs'⟩ := hF'.exists_isOrderTwo hy' hp' hV' c' e l
  obtain ⟨L'', hL'', hLs''⟩ := hF.exists_transfer hF' hy hy' hp hp' hV hV' hL'
  have hM := hL.add (hL''.const_mul (-1))
  -- the difference on the functions on the cone of the sections
  have hMs : ∀ k : ℕ+, ∀ s ∈ Q.smoothSections k, L (coneExtension O (Z y) k s) +
      -1 * L'' (coneExtension O (Z y) k s) = ((k : ℂ) + l) *
        (coneOperator O Z c e k l y s p - coneOperator O' Z' c' e k l y s p) := fun k s hs => by
    rw [← hLs'' k s hs, ← hLs k s hs, ← hLs' k s hs]
    ring
  obtain ⟨r, m, t, ht, htv⟩ := hQ
  have hζ := hF.isHolomorphicSection y hy p hp
  have hζd := (hF.contMDiffAt_right hy hp).mdifferentiableAt (by simp)
  have hd : ∀ a, DifferentiableAt ℂ (coneExtension O (Z y) (m a) (t a)) (Z y p) := fun a =>
    hF.differentiableAt_coneExtension hy hp hV (isEquivariant_of_mem (ht a).1) ((ht a).1.1 p)
      ((ht a).2.1 p)
  have h0 := fun a => hF.isHomogeneousOn hy (isEquivariant_of_mem (O := O) (ht a).1)
  have h1 := hM.eq_zero (φ := coneExtension O (Z y) k s)
    (g := fun a => coneExtension O (Z y) (m a) (t a))
    (fun a => hF.contDiffAt_of_mem hy hp hV (ht a).1) hd (fun v hv => ?_) (fun a => ?_)
    (fun a a' => ?_) (hF.contDiffAt_of_mem hy hp hV hs)
  · rw [hMs k s hs] at h1
    have h2 : ((k + l : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := k.pos; omega)
    push_cast at h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)
  · obtain ⟨b, w, rfl⟩ := exists_eq_smul_add_vcov hV (hF.eq_zero_of_smul_add hy hp) v
    obtain ⟨rfl, h2⟩ := htv b w fun a => by
      have h3 : fderiv ℂ (coneExtension O (Z y) (m a) (t a)) (Z y p) (Z y p) =
          ((m a : ℕ) : ℂ) • coneExtension O (Z y) (m a) (t a) (Z y p) := by
        refine fderiv_ray_self (hd a) ?_
        filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with x hx
        exact (h0 a).coneExtension_smul_apply hx _
      have h4 : (fun p => coneExtension O (Z y) (m a) (t a) (Z y p)) =ᶠ[𝓝 p] t a := by
        filter_upwards [hF.isOpen_right.mem_nhds hp] with p hp using
          (h0 a).coneExtension_apply_self hp
      have h5 := hv a
      rw [map_add, map_smul, ← vcov_comp hζd (hd a) h3, h3, vcov_congr h4,
        (h0 a).coneExtension_apply_self hp] at h5
      rw [← h5, smul_eq_mul, smul_eq_mul]
      exact congrArg (· + _) (by ring)
    rw [zero_smul, zero_add, hζ.vcov_eq_zero h2]
  · rw [hMs _ _ (ht a).1, hcc _ _ (ht a), sub_self, mul_zero]
  · have h2 := mul_mem_verlindeFibre (ht a) (ht a')
    have h3 : (fun w => coneExtension O (Z y) (m a) (t a) w *
        coneExtension O (Z y) (m a') (t a') w) =
        coneExtension O (Z y) (m a + m a' : ℕ+) (t a * t a') := funext fun w => by
      rw [PNat.add_coe, coneExtension_mul]
    rw [h3, hMs _ _ h2.1, hcc _ _ h2, sub_self, mul_zero]

end LaszloHitchin
