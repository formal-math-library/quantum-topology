/-
The dimension of a space of sections as a function of the order of the pole.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Functions

/-!
# Convexity of dimensions

The dimension of a space of sections of a flat unitary bundle is a convex function of the order of
the pole allowed at the marked point.  So a linear bound that holds for large orders holds from an
order on that depends on the surface and the rank alone.

## Main results

* `LaszloTheta.two_mul_finrank_le`: the dimensions are convex.
* `LaszloTheta.le_of_convex`: a convex sequence that grows linearly in the long run does so early.
-/

noncomputable section

open Set Filter Function Module
open scoped MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops QuantumRep.SUn

namespace LaszloTheta

/-- A convex sequence that grows linearly in the long run does so early. -/
theorem le_of_convex {a : ℕ → ℕ} {c k : ℕ} {B : ℤ} (hc : 0 < c)
    (h1 : ∀ n, 2 * a (n + c) ≤ a n + a (c + (n + c))) (h2 : ∀ n, a n ≤ k * (n + 1))
    (h3 : ∃ n₀, ∀ n ≥ n₀, (a n : ℤ) ≤ k * n + B) {n : ℕ} (hn : (c : ℤ) * (k - B) ≤ n) :
    (a n : ℤ) ≤ k * n + B := by
  by_contra! hlt
  obtain ⟨n₀, hn₀⟩ := h3
  have hnd := Nat.mod_add_div' n c
  have hr := Nat.mod_lt n hc
  set r := n % c
  set m := n / c
  have hd : Monotone fun j : ℕ => (a (r + (j + 1) * c) : ℤ) - a (r + j * c) :=
    monotone_nat_of_le_succ fun j => by
      have h4 := h1 (r + j * c)
      rw [show r + j * c + c = r + (j + 1) * c by ring,
        show c + (r + (j + 1) * c) = r + (j + 1 + 1) * c by ring] at h4
      omega
  have hm : (a (r + (m + 1) * c) : ℤ) - a (r + m * c) ≤ k * c - 1 := by
    by_contra! hcon
    have h4 : ∀ i : ℕ, (a (r + m * c) : ℤ) + i * (k * c) ≤ a (r + (m + i) * c) := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        have h5 := hd (Nat.le_add_right m i)
        simp only at h5
        rw [← add_assoc m i 1]
        push_cast
        linarith
    have h5 := hn₀ (r + (m + n₀) * c) (by nlinarith)
    have h6 := h4 n₀
    rw [hnd] at h6
    rw [show r + (m + n₀) * c = n + n₀ * c by rw [← hnd]; ring] at h5 h6
    push_cast at h5
    linarith
  have h4 : ∀ j ≤ m, (a (r + j * c) : ℤ) ≤ a r + j * (k * c - 1) := fun j hj => by
    induction j with
    | zero => simp
    | succ j ih =>
      have h5 := hd (Nat.le_of_succ_le hj)
      have h6 := ih (Nat.le_of_succ_le hj)
      simp only at h5
      push_cast
      linarith
  have h5 := h4 m le_rfl
  have h6 := h2 r
  rw [hnd] at h5
  have h7 : (n : ℤ) = r + m * c := by exact_mod_cast hnd.symm
  have h8 : (m : ℤ) + 1 ≤ k - B := by
    have h9 : (a r : ℤ) ≤ k * (r + 1) := by exact_mod_cast h6
    rw [h7] at hlt
    linarith
  have h9 := mul_le_mul_of_nonneg_left h8 (Int.natCast_nonneg c)
  have h10 : (r : ℤ) < c := by exact_mod_cast hr
  linarith

variable {g M n c : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ} {t : ℂ → Fin 1 → ℂ}

/-- The order of the pole is a bound. -/
theorem polarSections_mono {n' : ℕ} (hn : n ≤ n') : polarSections h R n ≤ polarSections h R n' := by
  intro f hf
  obtain ⟨b, hb, hfb⟩ := hf.2.2.2
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun s => s ^ (n' - n) • b s,
    (analyticAt_id.pow _).fun_smul hb, hfb.mono fun s hs => ?_⟩
  simp only [← hs, smul_smul, ← pow_add, Nat.sub_add_cancel hn]

/-- A section times a function. -/
theorem smul_mem_polarSections (ht : t ∈ polarSections h (fun _ => 1) c) {f : ℂ → Fin M → ℂ}
    (hf : f ∈ polarSections h R n) : (fun z => t z 0 • f z) ∈ polarSections h R (c + n) := by
  obtain ⟨b, hb, htb⟩ := ht.2.2.2
  obtain ⟨b', hb', hfb⟩ := hf.2.2.2
  refine ⟨fun i => (ht.1 0).mul (hf.1 i), fun x z hz => ?_, fun z hz => ?_, fun s => b s 0 • b' s,
    (analyticAt_pi_iff.1 hb 0).fun_smul hb', ?_⟩
  · simp only [ht.2.1 x z hz, hf.2.1 x z hz, Matrix.one_mulVec, Matrix.mulVec_smul]
  · simp only [hf.2.2.1 z hz, smul_zero]
  · filter_upwards [htb, hfb] with s hs hs'
    rw [← hs, ← hs', Pi.smul_apply, pow_add, mul_smul, smul_comm (s ^ n), smul_assoc]

/-- If a section times a function with a pole of order exactly `c` has no higher pole than allowed
for the section, then the pole of the section has an order less by `c`. -/
theorem mem_polarSections_of_smul_add {b : ℂ → ℂ} (hb : AnalyticAt ℂ b 0) (hb0 : b 0 ≠ 0)
    (htb : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ^ c * t (Complex.I + s) 0 = b s) {f f' : ℂ → Fin M → ℂ}
    (hf : f ∈ polarSections h R (n + c)) (hf' : f' ∈ polarSections h R (n + c))
    (h0 : ∀ z, t z 0 • f z + f' z = 0) : f ∈ polarSections h R n := by
  obtain ⟨b', hb', hfb⟩ := hf'.2.2.2
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun s => -((b s)⁻¹ • b' s), ((hb.inv hb0).fun_smul hb').neg, ?_⟩
  filter_upwards [htb, hfb, (hb.continuousAt.eventually_ne hb0).filter_mono nhdsWithin_le_nhds]
    with s hs hs' hs0
  rw [eq_neg_iff_add_eq_zero, ← smul_eq_zero_iff_right hs0, smul_add, smul_inv_smul₀ hs0, ← hs',
    ← hs, pow_add]
  have h1 := congrArg (fun v => (s ^ n * s ^ c) • v) (h0 (Complex.I + s))
  rw [smul_zero, smul_add, smul_smul] at h1
  rw [← h1, smul_smul]
  congr 2
  ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}
  [CompactSpace X] [ConnectedSpace X]

/-- **The dimensions of spaces of sections are convex** in the order of the pole. -/
theorem two_mul_finrank_le (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin M) ℂ) (ht : t ∈ polarSections h (fun _ => 1) c)
    {b : ℂ → ℂ} (hb : AnalyticAt ℂ b 0) (hb0 : b 0 ≠ 0)
    (htb : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ^ c * t (Complex.I + s) 0 = b s)
    (V : ℂ → Submodule ℂ (Fin M → ℂ)) (n : ℕ) :
    2 * finrank ℂ ↥(polarSections h R (n + c) ⊓ Submodule.pi univ V) ≤
      finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi univ V) +
        finrank ℂ ↥(polarSections h R (c + (n + c)) ⊓ Submodule.pi univ V) := by
  have hfin : ∀ n, FiniteDimensional ℂ ↥(polarSections h R n ⊓ Submodule.pi univ V) := fun n =>
    have := finiteDimensional_polarSections (n := n) hP hc hR
    Submodule.finiteDimensional_inf_left _ _
  set A := polarSections h R (n + c) ⊓ Submodule.pi univ V
  let τ : (ℂ → Fin M → ℂ) →ₗ[ℂ] ℂ → Fin M → ℂ :=
    { toFun := fun f z => t z 0 • f z
      map_add' := fun f f' => funext fun z => smul_add _ _ _
      map_smul' := fun a f => funext fun z => smul_comm (t z 0) a (f z) }
  let Ψ : A × A →ₗ[ℂ] ℂ → Fin M → ℂ := (τ ∘ₗ A.subtype).coprod A.subtype
  have hrange : LinearMap.range Ψ ≤ polarSections h R (c + (n + c)) ⊓ Submodule.pi univ V := by
    rintro _ ⟨⟨f, f'⟩, rfl⟩
    refine ⟨add_mem (smul_mem_polarSections ht f.2.1)
      (polarSections_mono (Nat.le_add_left _ _) f'.2.1), fun z hz =>
        add_mem ((V z).smul_mem _ (f.2.2 z hz)) (f'.2.2 z hz)⟩
  let κ : LinearMap.ker Ψ →ₗ[ℂ] ↥(polarSections h R n ⊓ Submodule.pi univ V) :=
    (A.subtype ∘ₗ LinearMap.fst ℂ A A ∘ₗ Submodule.subtype _).codRestrict _ fun f =>
      ⟨mem_polarSections_of_smul_add hb hb0 htb f.1.1.2.1 f.1.2.2.1 (congrFun f.2), f.1.1.2.2⟩
  have hκ : Injective κ := fun f f' hff => by
    have h1 : f.1.1.1 = f'.1.1.1 := show (κ f).1 = (κ f').1 by rw [hff]
    have h2 : τ f.1.1.1 + f.1.2.1 = 0 := f.2
    have h3 : τ f'.1.1.1 + f'.1.2.1 = 0 := f'.2
    exact Subtype.ext (Prod.ext (Subtype.ext h1)
      (Subtype.ext (add_left_cancel ((h1 ▸ h2).trans h3.symm))))
  have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
  have h2 := Submodule.finrank_mono hrange
  have h3 := LinearMap.finrank_le_finrank_of_injective hκ
  rw [finrank_prod] at h1
  omega

end LaszloTheta
