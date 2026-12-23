/-
The openness of the positive homomorphisms.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.Coding
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.LimitMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.Squeeze
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.PositiveMap
import Mathlib.Topology.Compactness.Compact

/-!
# Positive homomorphisms form an open set

Let a map of flags depend continuously on the homomorphism and on the point of the absolute, be
equivariant, and at a positive homomorphism extend its map of the endpoints.  The endpoints are
dense, so at the positive homomorphism all positively ordered triples are sent to positive ones.
Every such triple is the translate of one fixed triple by a lift of an element of the group times
an element of a compact set, so this persists nearby, and triples give tuples.

## Main statements

* `GarsideBaxter.HigherTeichmuller.eventually_isPositiveRep`: the positive homomorphisms form a
  neighbourhood, given the limit map.
* `GarsideBaxter.HigherTeichmuller.isOpen_setOf_isPositiveRep`: they form an open set.
-/

open Matrix FockGoncharov Filter Topology Set Projectivization GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)} {m : ℕ}

/-- The angles of the endpoints are dense. -/
theorem dense_setOf_circlePoint_mem (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C) :
    Dense {θ : ℝ | circlePoint θ ∈ geodesicEndpoints ρ₀} := by
  refine dense_of_exists_between fun a b hab => ?_
  set δ := min (b - a) (Real.pi / 4)
  have hδ : 0 < δ := lt_min (sub_pos.2 hab) (by positivity)
  have hδ' : δ < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  obtain ⟨v, hv, hmem, h1, hlo, hhi⟩ := exists_endpoint_slope hC hcov (planeRotation (-a))
    (Real.tan_pos_of_pos_of_lt_pi_div_two hδ hδ')
  set s := (((planeRotation (-a))⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
  set φ := Real.arctan (s 0 / s 1) with hφ
  have hcos : Real.cos φ ≠ 0 := (Real.cos_arctan_pos _).ne'
  have hφ0 : 0 < φ := Real.arctan_pos.2 hlo
  have hφδ : φ < δ := by
    rw [← Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi / 2) < δ) hδ']
    exact Real.arctan_strictMono hhi
  refine ⟨a + φ, ?_, by linarith, by linarith [min_le_left (b - a) (Real.pi / 4)]⟩
  rw [mem_ofPred_eq, add_comm, ← sub_neg_eq_add, ← planeRotation_smul_circlePoint]
  convert hmem using 1
  rw [mk_eq_mk_slope (planeRotation (-a)) hv h1 (Real.cos φ) hcos, circlePoint, smul_mk_eq]
  congr
  rw [← Real.tan_arctan (s 0 / s 1), ← hφ, Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos]

/-- Every positively ordered triple of the absolute is a translate of one fixed triple. -/
theorem exists_smul_circlePoint {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hca : c < a + Real.pi) :
    ∃ M : SL(2, ℝ), M • circlePoint 0 = circlePoint a ∧
      M • circlePoint (Real.pi / 4) = circlePoint b ∧
      M • circlePoint (Real.pi / 2) = circlePoint c := by
  have hba : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcb : 0 < Real.sin (c - b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hac : 0 < Real.sin (c - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set r := Real.sqrt (Real.sin (b - a) * Real.sin (c - b) * Real.sin (c - a))
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hr : r ^ 2 = Real.sin (b - a) * Real.sin (c - b) * Real.sin (c - a) :=
    Real.sq_sqrt (by positivity)
  set p := Real.sin (b - a) / r with hp
  set q := Real.sin (c - b) / r with hq
  refine ⟨⟨!![p * Real.sin c, q * Real.sin a; p * Real.cos c, q * Real.cos a], ?_⟩,
    smul_circlePoint_eq q ?_, smul_circlePoint_eq (Real.sqrt 2 / 2 * Real.sin (c - a) / r) ?_,
    smul_circlePoint_eq p ?_⟩
  · rw [det_fin_two_of, hp, hq]
    field_simp
    rw [hr, Real.sin_sub c a]
    ring
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · have key : Real.sin (b - a) * Real.sin c + Real.sin (c - b) * Real.sin a =
        Real.sin (c - a) * Real.sin b ∧
        Real.sin (b - a) * Real.cos c + Real.sin (c - b) * Real.cos a =
        Real.sin (c - a) * Real.cos b := by
      simp only [Real.sin_sub]
      constructor <;> ring
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hp, hq] <;> field_simp
    · linear_combination key.1
    · linear_combination key.2
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- An angle of a non-zero vector, continuous at a given parameter. -/
theorem exists_continuousAt_angle {X : Type*} [TopologicalSpace X] {v : X → Fin 2 → ℝ} {x₀ : X}
    (hv : Continuous v) (h : ∀ x, v x ≠ 0) :
    ∃ θ : X → ℝ, ContinuousAt θ x₀ ∧ ∀ᶠ x in 𝓝 x₀, mk ℝ (v x) (h x) = circlePoint (θ x) := by
  have hc : ∀ i, Continuous fun x => v x i := fun i => (continuous_apply i).comp hv
  by_cases h1 : v x₀ 1 = 0
  · have h0 : v x₀ 0 ≠ 0 := fun h0 => h x₀ (funext fun i => by fin_cases i <;> assumption)
    refine ⟨fun x => Real.pi / 2 - Real.arctan (v x 1 / v x 0), continuousAt_const.sub
      (Real.continuous_arctan.continuousAt.comp ((hc 1).continuousAt.div (hc 0).continuousAt h0)),
      ((hc 0).continuousAt.eventually_ne h0).mono fun x hx => ?_⟩
    refine mk_eq_of_eq_smul _ _ (v x 0 * Real.sqrt (1 + (v x 1 / v x 0) ^ 2)) (funext fun i => ?_)
    have hs : Real.sqrt (1 + (v x 1 / v x 0) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    fin_cases i <;> simp [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.sin_arctan,
      Real.cos_arctan] <;> field_simp
  · refine ⟨fun x => Real.arctan (v x 0 / v x 1), Real.continuous_arctan.continuousAt.comp
      ((hc 0).continuousAt.div (hc 1).continuousAt h1),
      ((hc 1).continuousAt.eventually_ne h1).mono fun x hx => ?_⟩
    refine mk_eq_of_eq_smul _ _ (v x 1 * Real.sqrt (1 + (v x 0 / v x 1) ^ 2)) (funext fun i => ?_)
    have hs : Real.sqrt (1 + (v x 0 / v x 1) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    fin_cases i <;> simp [Real.sin_arctan, Real.cos_arctan] <;> field_simp

/-- **The positive homomorphisms form a neighbourhood**, given a continuous equivariant map `ξ` of
the flags near a positive one that extends its map `Ψ`. -/
theorem eventually_isPositiveRep (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {f₀ : RepSubspace fun _ : Γ →* RealPGL m => True}
    {U : Set (RepSubspace fun _ : Γ →* RealPGL m => True)} (hU : U ∈ 𝓝 f₀)
    {ξ : (RepSubspace fun _ : Γ →* RealPGL m => True) → ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
    (hξ : ContinuousOn (fun p : (RepSubspace fun _ : Γ →* RealPGL m => True) × ℝ =>
      ξ p.1 (circlePoint p.2)) (U ×ˢ univ))
    (hequiv : ∀ f ∈ U, ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = f.1 γ → ∀ x, ξ f (M • x) = A • ξ f x)
    {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
    (hΨ : ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ i, x i ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ ∘ x))
    (hξΨ : ∀ x ∈ geodesicEndpoints ρ₀, ξ f₀ x = Ψ x) :
    ∀ᶠ f in 𝓝 f₀, ∃ ρ : Γ →* RealPGL m, IsPositiveRep ρ₀ ρ ∧ ⇑ρ = f.1 := by
  have hcont : ∀ f ∈ U, Continuous fun θ => ξ f (circlePoint θ) := fun f hf =>
    hξ.comp_continuous (continuous_const.prodMk continuous_id) fun θ => ⟨hf, mem_univ θ⟩
  -- at the positive homomorphism every triple is positive
  have htri : ∀ a b c, a < b → b < c → c < a + Real.pi →
      IsPositiveTuple ![ξ f₀ (circlePoint a), ξ f₀ (circlePoint b), ξ f₀ (circlePoint c)] := by
    intro a b c hab hbc hca
    refine isPositiveTuple_of_dense (hcont f₀ (mem_of_mem_nhds hU))
      (dense_setOf_circlePoint_mem hC hcov) (fun n θ hn hθ hspan hmem => ?_) hab hbc hca
    have := hΨ n (circlePoint ∘ θ) hn hmem
      (isInPositiveOrder_iff_exists_angle.2 ⟨θ, hθ, hspan, fun i => rfl⟩)
    rwa [show Ψ ∘ circlePoint ∘ θ = (fun t => ξ f₀ (circlePoint t)) ∘ θ from
      funext fun i => (hξΨ _ (hmem i)).symm] at this
  -- so are the translates of the fixed triple by the compact set, for nearby homomorphisms
  set T : (RepSubspace fun _ : Γ →* RealPGL m => True) → SL(2, ℝ) → Fin 3 → RealFlag m :=
    fun f k => ![ξ f (k • circlePoint 0), ξ f (k • circlePoint (Real.pi / 4)),
      ξ f (k • circlePoint (Real.pi / 2))] with hT
  have hT₀ : ∀ k : SL(2, ℝ), IsPositiveTuple (T f₀ k) := fun k => by
    have h : IsInPositiveOrder fun i => k • ![circlePoint 0, circlePoint (Real.pi / 4),
        circlePoint (Real.pi / 2)] i := by
      refine IsInPositiveOrder.smul (isInPositiveOrder_iff_exists_angle.2
        ⟨![0, Real.pi / 4, Real.pi / 2], Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i j => ?_,
          fun i => ?_⟩) k
      · fin_cases i <;> simp <;> linarith [Real.pi_pos]
      · fin_cases i <;> fin_cases j <;> simp <;> linarith [Real.pi_pos]
      · fin_cases i <;> rfl
    obtain ⟨θ, hθ, hspan, hx⟩ := isInPositiveOrder_iff_exists_angle.1 h
    have := htri (θ 0) (θ 1) (θ 2) (hθ (by decide)) (hθ (by decide)) (hspan 0 2)
    rwa [← hx 0, ← hx 1, ← hx 2] at this
  have hTc : ∀ k : SL(2, ℝ), ContinuousAt (fun p : _ × SL(2, ℝ) => T p.1 p.2) (f₀, k) := by
    intro k
    refine continuousAt_pi.2 fun i => ?_
    have main : ∀ α : ℝ, ContinuousAt
        (fun p : (RepSubspace fun _ : Γ →* RealPGL m => True) × SL(2, ℝ) =>
          ξ p.1 (p.2 • circlePoint α)) (f₀, k) := by
      intro α
      have hv : Continuous fun k : SL(2, ℝ) =>
          (k : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![Real.sin α, Real.cos α] :=
        continuous_subtype_val.matrix_mulVec continuous_const
      have hne : (![Real.sin α, Real.cos α] : Fin 2 → ℝ) ≠ 0 := fun h => by
        have h0 : Real.sin α = 0 := congrFun h 0
        have h1 : Real.cos α = 0 := congrFun h 1
        simpa [h0, h1] using Real.sin_sq_add_cos_sq α
      obtain ⟨θ, hθ, hev⟩ := exists_continuousAt_angle (x₀ := k) hv fun k => mulVec_ne_zero k hne
      have h1 : ContinuousAt
          (fun p : (RepSubspace fun _ : Γ →* RealPGL m => True) × SL(2, ℝ) =>
            ξ p.1 (circlePoint (θ p.2))) (f₀, k) :=
        ContinuousAt.comp' (g := fun q : (RepSubspace fun _ : Γ →* RealPGL m => True) × ℝ =>
            ξ q.1 (circlePoint q.2))
          (f := fun p : (RepSubspace fun _ : Γ →* RealPGL m => True) × SL(2, ℝ) => (p.1, θ p.2))
          (hξ.continuousAt (prod_mem_nhds hU univ_mem))
          (continuousAt_fst.prodMk (hθ.comp' continuousAt_snd))
      refine h1.congr ((continuousAt_snd.eventually hev).mono fun p hp => ?_)
      exact congrArg (ξ p.1) hp.symm
    fin_cases i <;> exact main _
  have hev : ∀ᶠ f in 𝓝 f₀, ∀ k ∈ C, IsPositiveTuple (T f k) :=
    hC.eventually_forall_of_forall_eventually fun k _ =>
      (hTc k).eventually_mem ((isOpen_setOf_isPositiveTuple 3).mem_nhds (hT₀ k))
  filter_upwards [hev, hU] with f hf hfU
  obtain ⟨ρ, -, hρ⟩ := f.2
  refine ⟨ρ, isPositiveRep_iff.2 ⟨ξ f,
    fun γ M A hM hA x _ => hequiv f hfU γ M A hM (by rw [← hρ]; exact hA) x,
    fun n x hn _ hx => ?_⟩, hρ⟩
  obtain ⟨θ, hθ, hspan, hxθ⟩ := isInPositiveOrder_iff_exists_angle.1 hx
  rw [show ξ f ∘ x = (fun t => ξ f (circlePoint t)) ∘ θ from
    funext fun i => congrArg (ξ f) (hxθ i)]
  refine isPositiveTuple_of_triples (hcont f hfU) (fun a b c hab hbc hca => ?_) hn hθ hspan
  obtain ⟨M, ha, hb, hc⟩ := exists_smul_circlePoint hab hbc hca
  obtain ⟨γ, L, hL, hLM⟩ := hcov M
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (f.1 γ)
  convert IsPositiveTuple.smul (hf _ hLM) A using 1
  funext i
  fin_cases i <;>
    simp [hT, ← hequiv f hfU γ L A hL hA, smul_smul, mul_inv_cancel_left, ha, hb, hc]

/-- **The positive homomorphisms form an open set** of all homomorphisms. -/
theorem isOpen_setOf_isPositiveRep (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C) :
    IsOpen {f : RepSubspace fun _ : Γ →* RealPGL m => True |
      ∃ ρ : Γ →* RealPGL m, IsPositiveRep ρ₀ ρ ∧ ⇑ρ = f.1} := by
  refine isOpen_iff_mem_nhds.2 fun f ⟨ρ, hp, hρ⟩ => ?_
  obtain ⟨Ψ, heq, hpos⟩ := isPositiveRep_iff.1 hp
  obtain rfl : f = ⟨ρ, ρ, trivial, rfl⟩ := Subtype.ext hρ.symm
  obtain ⟨U, ξ, hU, hξ, hequiv, hξΨ⟩ := exists_limitMap h₀ hC hcov ρ heq hpos
  exact eventually_isPositiveRep hC hcov hU hξ hequiv hpos hξΨ

end GarsideBaxter.HigherTeichmuller
