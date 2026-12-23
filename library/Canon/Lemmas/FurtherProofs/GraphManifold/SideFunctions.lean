/-
Functions on a group that have one limit at all ends seen from a simply connected set.
-/
import Canon.Lemmas.Topology.GermContinuation
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Functions on a group and simply connected sets

Let a group act on a connected space with a compact set whose translates cover the space and are
locally finite, and let a function on the group change near a simply connected set only inside two
disjoint open sets.  For the powers of an element that keeps the simply connected set and one
connected subset in each of the open sets, the function tends to one number, the same for all these
elements.

## Main definitions

* `FurtherProofs.GraphManifold.changes D χ`: where the function `χ` changes.

## Main results

* `FurtherProofs.GraphManifold.exists_forall_eventually_eq`: the common limit.
-/

open Set Filter Topology
open scoped Pointwise

namespace FurtherProofs.GraphManifold

variable {E G : Type*} [TopologicalSpace E] [Group G] [MulAction G E]

/-- The translates of `D` where the function `χ` changes: some translate that meets them has another
value. -/
def changes (D : Set E) (χ : G → ℤ) : Set G :=
  {γ | ∃ s : G, (s • D ∩ D).Nonempty ∧ χ (γ * s) ≠ χ γ}

section Continuation

omit [Group G] [MulAction G E]

/-- A function that is constant near each point of a preconnected set is constant on it. -/
private theorem eq_of_eventually {K : Set E} (hK : IsPreconnected K) {σ : E → ℤ}
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝[K] x, σ y = σ x) {x y : E} (hx : x ∈ K) (hy : y ∈ K) : σ x = σ y :=
  hK.constant (fun x hx => (continuousWithinAt_const (b := σ x)).congr_of_eventuallyEq (h x hx) rfl)
    hx hy

/-- Let `f` be constant near each point off a closed set, which meets the simply connected set `V`
in two disjoint open sets only.  Some function differs from `f` by a constant near each point of `V`
in the first open set, and is constant near the others. -/
private theorem exists_continuation_off {V O O' J : Set E} [SimplyConnectedSpace V]
    [LocallyPathConnectedSpace V] (hO : IsOpen O) (hO' : IsOpen O') (hOO' : Disjoint O O')
    (hJ : IsClosed J) (hJV : J ∩ V ⊆ O ∪ O') {f : E → ℤ} (hf : ∀ y ∉ J, ∀ᶠ z in 𝓝 y, f z = f y)
    (hne : (V ∩ O).Nonempty) :
    ∃ σ : E → ℤ, (∀ x ∈ V, x ∈ O → ∀ᶠ y in 𝓝[V] x, σ y - f y = σ x - f x) ∧
      ∀ x ∈ V, x ∉ O → ∀ᶠ y in 𝓝[V] x, σ y = σ x := by
  let P : V → (V → ℤ) → Prop := fun x σ => (x.1 ∈ O → ∀ᶠ y in 𝓝 x, σ y - f y = σ x - f x) ∧
    (x.1 ∉ O → ∀ᶠ y in 𝓝 x, σ y = σ x)
  have hV : ∀ z : V, z.1 ∉ J → ∀ᶠ y : V in 𝓝 z, f y = f z := fun z hz =>
    continuous_subtype_val.continuousAt.eventually (hf z hz)
  have key : ∀ x₀ : V, ∃ (U : Set V) (h : V → ℤ), IsOpen U ∧ x₀ ∈ U ∧ IsPreconnected U ∧
      ∀ z ∈ U, ∀ σ : V → ℤ, P z σ ↔ ∀ᶠ y in 𝓝 z, σ y - h y = σ z - h z := by
    have hc : ∀ (x₀ : V) {W : Set E}, IsOpen W → x₀.1 ∈ W → ∀ (h : V → ℤ), (∀ z : V, z.1 ∈ W →
        ∀ σ : V → ℤ, P z σ ↔ ∀ᶠ y in 𝓝 z, σ y - h y = σ z - h z) → ∃ (U : Set V) (h : V → ℤ),
        IsOpen U ∧ x₀ ∈ U ∧ IsPreconnected U ∧
          ∀ z ∈ U, ∀ σ : V → ℤ, P z σ ↔ ∀ᶠ y in 𝓝 z, σ y - h y = σ z - h z :=
      fun x₀ W hW hx h hP => ⟨connectedComponentIn (Subtype.val ⁻¹' W) x₀, h,
        (hW.preimage continuous_subtype_val).connectedComponentIn, mem_connectedComponentIn hx,
        isPreconnected_connectedComponentIn,
        fun z hz => hP z (connectedComponentIn_subset (Subtype.val ⁻¹' W) x₀ hz)⟩
    intro x₀
    by_cases hx : x₀.1 ∈ O
    · exact hc x₀ hO hx (fun y => f y) fun z hz σ => ⟨fun h => h.1 hz, fun h =>
        ⟨fun _ => h, fun hn => (hn hz).elim⟩⟩
    · obtain ⟨W, hW, hxW, hWJ⟩ : ∃ W : Set E, IsOpen W ∧ x₀.1 ∈ W ∧ ∀ z ∈ W, z ∈ O → z ∉ J := by
        by_cases hx' : x₀.1 ∈ O'
        · exact ⟨O', hO', hx', fun z hz hzO => (disjoint_left.1 hOO' hzO hz).elim⟩
        · exact ⟨Jᶜ, hJ.isOpen_compl, fun h => (hJV ⟨h, x₀.2⟩).elim hx hx', fun z hz _ => hz⟩
      refine hc x₀ hW hxW (fun _ => 0) fun z hz σ => ?_
      simp only [sub_zero]
      refine ⟨fun h => ?_, fun h => ⟨fun hzO => ?_, fun _ => h⟩⟩
      · by_cases hzO : z.1 ∈ O
        · filter_upwards [h.1 hzO, hV z (hWJ z hz hzO)] with y h1 h2
          linarith
        · exact h.2 hzO
      · filter_upwards [h, hV z (hWJ z hz hzO)] with y h1 h2
        rw [h1, h2]
  obtain ⟨z₀, hz₀V, hz₀O⟩ := hne
  obtain ⟨F, hF, -⟩ := GermContinuation.exists_continuation (P := P) (fun x σ τ hστ hσ => by
      obtain ⟨U, h, -, hx, -, hP⟩ := key x
      refine (hP x hx τ).2 ?_
      filter_upwards [hστ, (hP x hx σ).1 hσ] with y h1 h2
      rwa [← h1, ← hστ.self_of_nhds])
    (fun x₀ => by
      obtain ⟨U, h, hU, hx, hUc, hP⟩ := key x₀
      refine ⟨U, hU, hx, fun y hy σ hσ => ⟨fun z => h z + (σ y - h y), ?_, fun z hz =>
        (hP z hz _).2 (.of_forall fun w => by ring)⟩, fun σ τ hσ hτ y hy hστ z hz => ?_⟩
      · filter_upwards [(hP y hy σ).1 hσ] with z hz
        rw [← hz, add_sub_cancel]
      · have hc : ∀ {σ : V → ℤ}, (∀ z ∈ U, P z σ) → σ z - h z = σ y - h y := fun {σ} hσ =>
          eq_of_eventually hUc (σ := fun z => σ z - h z) (fun z hz =>
            eventually_nhdsWithin_of_eventually_nhds ((hP z hz σ).1 (hσ z hz))) hz hy
        have h1 := hc hσ
        have h2 := hc hτ
        have h3 := hστ.self_of_nhds
        linarith)
    (x₀ := ⟨z₀, hz₀V⟩) (f₀ := fun y => f y)
    ⟨fun _ => .of_forall fun y => by ring, fun h => (h hz₀O).elim⟩
  have hσ : ∀ x : V, Function.extend Subtype.val F 0 x.1 = F x := fun x =>
    Subtype.val_injective.extend_apply F 0 x
  refine ⟨Function.extend Subtype.val F 0, fun x hx hxO => ?_, fun x hx hxO => ?_⟩
  · refine (eventually_nhds_subtype_iff V ⟨x, hx⟩ _).1 ?_
    filter_upwards [(hF ⟨x, hx⟩).1 hxO] with y hy
    rwa [hσ, hσ ⟨x, hx⟩]
  · refine (eventually_nhds_subtype_iff V ⟨x, hx⟩ _).1 ?_
    filter_upwards [(hF ⟨x, hx⟩).2 hxO] with y hy
    rwa [hσ, hσ ⟨x, hx⟩]

end Continuation

variable {D : Set E} {χ : G → ℤ}

omit [TopologicalSpace E] in
/-- The function has one value on the translates through a point if one of them is not a change. -/
private theorem eq_of_notMem_changes {γ γ' : G} {y : E} (h : y ∈ γ • D) (h' : y ∈ γ' • D)
    (hγ : γ ∉ changes D χ) : χ γ' = χ γ := by
  by_contra hne
  refine hγ ⟨γ⁻¹ * γ', ⟨γ⁻¹ • y, ?_, mem_smul_set_iff_inv_smul_mem.1 h⟩, by
    rwa [mul_inv_cancel_left]⟩
  rw [mul_smul]
  exact smul_mem_smul_set h'

variable [ContinuousConstSMul G E] [T2Space E] [PreconnectedSpace E]

/-- **A function on a group has one limit at all ends seen from a simply connected set.** -/
theorem exists_forall_eventually_eq (hD : IsCompact D) (hcov : ∀ y : E, ∃ γ : G, y ∈ γ • D)
    (hfin : ∀ y : E, ∃ N ∈ 𝓝 y, {γ : G | (γ • D ∩ N).Nonempty}.Finite) {V O O' P Q : Set E}
    [SimplyConnectedSpace V] [LocallyPathConnectedSpace V] (hO : IsOpen O) (hO' : IsOpen O')
    (hOO' : Disjoint O O') (hP : IsConnected P) (hPV : P ⊆ V) (hPO : P ⊆ O) (hQ : IsConnected Q)
    (hQV : Q ⊆ V) (hQO : Q ⊆ O') (hχ : ∀ γ ∈ changes D χ, γ • D ∩ V ⊆ O ∪ O') :
    ∃ s : ℤ, ∀ g : G, g⁻¹ • V ⊆ V → g⁻¹ • P ⊆ P → g⁻¹ • Q ⊆ Q →
      (∀ γ : G, ∀ᶠ j : ℕ in atTop, (g ^ j)⁻¹ * γ ∉ changes D χ) →
        ∀ γ : G, ∀ᶠ j : ℕ in atTop, χ ((g ^ j)⁻¹ * γ) = s := by
  have hlf : LocallyFinite fun γ : G => γ • D := hfin
  have hcl : ∀ γ : G, IsClosed (γ • D) := fun γ => (hD.smul γ).isClosed
  choose c hc using hcov
  have hJ : IsClosed (⋃ γ : changes D χ, γ.1 • D) :=
    (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun γ => hcl γ
  have hJc : ∀ {y} {γ : G}, y ∉ ⋃ γ : changes D χ, γ.1 • D → y ∈ γ • D → γ ∉ changes D χ :=
    fun hy hγ h => hy (mem_iUnion.2 ⟨⟨_, h⟩, hγ⟩)
  obtain ⟨z₀, hz₀⟩ := hP.nonempty
  obtain ⟨z₁, hz₁⟩ := hQ.nonempty
  have hf : ∀ y ∉ ⋃ γ : changes D χ, γ.1 • D, ∀ᶠ z in 𝓝 y, χ (c z) = χ (c y) := fun y hy => by
    filter_upwards [hlf.iInter_compl_mem_nhds hcl y] with z hz
    refine eq_of_notMem_changes (hc y) ?_ (hJc hy (hc y))
    by_contra h
    exact mem_iInter₂.1 hz (c z) h (hc z)
  obtain ⟨σ, hσO, hσ⟩ := exists_continuation_off hO hO' hOO' hJ (fun y ⟨hy, hyV⟩ => by
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 hy
      exact hχ γ γ.2 ⟨hγ, hyV⟩) hf ⟨z₀, hPV hz₀, hPO hz₀⟩
  have hPc : ∀ x ∈ P, σ x - χ (c x) = σ z₀ - χ (c z₀) := fun x hx =>
    eq_of_eventually hP.isPreconnected (σ := fun x => σ x - χ (c x)) (fun y hy =>
      (hσO y (hPV hy) (hPO hy)).filter_mono (nhdsWithin_mono y hPV)) hx hz₀
  have hQc : ∀ x ∈ Q, σ x = σ z₁ := fun x hx => eq_of_eventually hQ.isPreconnected (fun y hy =>
    (hσ y (hQV hy) (disjoint_right.1 hOO' (hQO hy))).filter_mono (nhdsWithin_mono y hQV)) hx hz₁
  refine ⟨σ z₁ - (σ z₀ - χ (c z₀)), fun g hV hP' hQ' hg => ?_⟩
  have hpow : ∀ {W : Set E}, g⁻¹ • W ⊆ W → ∀ j : ℕ, ∀ y ∈ W, (g ^ j)⁻¹ • y ∈ W := fun {W} hW j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro y hy
      rw [pow_succ', mul_inv_rev, mul_smul]
      exact ih _ (hW (smul_mem_smul_set hy))
  let ω := PathConnectedSpace.somePath (⟨z₀, hPV hz₀⟩ : V) ⟨z₁, hQV hz₁⟩
  have hω : Continuous fun t => (ω t).1 := continuous_subtype_val.comp ω.continuous
  have hz : ∀ᶠ j : ℕ in atTop, χ (c ((g ^ j)⁻¹ • z₀)) = σ z₁ - (σ z₀ - χ (c z₀)) := by
    filter_upwards [(eventually_all_finite (hlf.finite_nonempty_inter_compact
      (isCompact_range hω))).2 fun γ _ => hg γ] with j hj
    have hK : range (fun t => (g ^ j)⁻¹ • (ω t).1) ⊆ V := by
      rintro _ ⟨t, rfl⟩
      exact hpow hV j _ (ω t).2
    have h1 : σ ((g ^ j)⁻¹ • z₁) = σ ((g ^ j)⁻¹ • z₀) := by
      refine eq_of_eventually (isPreconnected_range (hω.const_smul (g ^ j)⁻¹)) (fun x hx => ?_)
        ⟨1, congrArg (fun y : V => (g ^ j)⁻¹ • y.1) ω.target⟩
        ⟨0, congrArg (fun y : V => (g ^ j)⁻¹ • y.1) ω.source⟩
      refine Filter.Eventually.filter_mono (nhdsWithin_mono x hK) ?_
      have hxJ : x ∉ ⋃ γ : changes D χ, γ.1 • D := fun h => by
        obtain ⟨γ, hγ⟩ := mem_iUnion.1 h
        obtain ⟨t, rfl⟩ := hx
        refine hj (g ^ j * γ.1) ⟨(ω t).1, ?_, t, rfl⟩ (by rw [inv_mul_cancel_left]; exact γ.2)
        rw [mul_smul, mem_smul_set_iff_inv_smul_mem]
        exact hγ
      by_cases hxO : x ∈ O
      · filter_upwards [hσO x (hK hx) hxO, eventually_nhdsWithin_of_eventually_nhds (hf x hxJ)]
          with y h1 h2
        linarith
      · exact hσ x (hK hx) hxO
    have h2 := hPc _ (hpow hP' j z₀ hz₀)
    have h3 := hQc _ (hpow hQ' j z₁ hz₁)
    linarith
  have hnb : ∀ {γ γ' : G} {y : E}, y ∈ γ • D → y ∈ γ' • D → ∀ᶠ j : ℕ in atTop,
      χ ((g ^ j)⁻¹ * γ') = χ ((g ^ j)⁻¹ * γ) := fun {γ γ' y} h h' => by
    filter_upwards [hg γ] with j hj
    refine eq_of_notMem_changes (y := (g ^ j)⁻¹ • y) ?_ ?_ hj <;> rw [mul_smul]
    exacts [smul_mem_smul_set h, smul_mem_smul_set h']
  let A : Set G := {γ | ∀ᶠ j : ℕ in atTop, χ ((g ^ j)⁻¹ * γ) = σ z₁ - (σ z₀ - χ (c z₀))}
  have hA : ∀ {γ γ' : G} {y : E}, γ ∈ A → y ∈ γ • D → y ∈ γ' • D → γ' ∈ A := fun hγ h h' => by
    filter_upwards [hγ, hnb h h'] with j h1 h2
    exact h2.trans h1
  have h0 : c z₀ ∈ A := by
    filter_upwards [hz, hg (c z₀)] with j h1 h2
    refine (eq_of_notMem_changes ?_ (hc ((g ^ j)⁻¹ • z₀)) h2).symm.trans h1
    rw [mul_smul]
    exact smul_mem_smul_set (hc z₀)
  have hcl' : ∀ B : Set G, IsClosed (⋃ γ : B, γ.1 • D) := fun B =>
    (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun γ => hcl γ
  have hU : (⋃ γ : A, γ.1 • D) = univ := IsClopen.eq_univ ⟨hcl' A, by
    convert (hcl' Aᶜ).isOpen_compl using 1
    ext y
    simp only [mem_iUnion, mem_compl_iff, not_exists]
    exact ⟨fun ⟨γ, hγ⟩ γ' hγ' => γ'.2 (hA γ.2 hγ hγ'), fun h =>
      ⟨⟨c y, by_contra fun hy => h ⟨c y, hy⟩ (hc y)⟩, hc y⟩⟩⟩ ⟨z₀, mem_iUnion.2 ⟨⟨_, h0⟩, hc z₀⟩⟩
  intro γ
  obtain ⟨y, hy⟩ : (γ • D).Nonempty := (smul_set_nonempty.1 ⟨z₀, hc z₀⟩).smul_set
  obtain ⟨γ', hγ'⟩ := mem_iUnion.1 (hU.ge (mem_univ y))
  exact hA γ'.2 hγ' hy

end FurtherProofs.GraphManifold
