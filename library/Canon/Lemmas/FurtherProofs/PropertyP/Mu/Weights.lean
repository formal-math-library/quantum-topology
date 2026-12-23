/-
Weights for which the transports of many connections span the quaternions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Span
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Weights for sets of connections

Loops with linearly independent transports give weighted sums of transports which take all values at
the points of a compact set, when their coefficients vary.  Finitely many loops are enough for a
compact set of irreducible connections.

## Main definitions

* `FurtherProofs.PropertyP.HasLoops e q C O`: for the connections in `C`, finitely many loops in
  `O` are enough.

## Main results

* `FurtherProofs.PropertyP.HasLoops.exists_surjective_transportSum`: the weights.
* `FurtherProofs.PropertyP.PathSystem.continuousOn_holonomy`: continuity in the connection and the
  point.
* `FurtherProofs.PropertyP.hasLoops_of_isCompact`: compact sets of irreducible connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ : M} {O : Set M}

/-- The weights may be multiplied by numbers. -/
theorem IsTransportWeight.smul {κ : Type*} {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ}
    (hw : IsTransportWeight γ w) (c : κ → ℝ) : IsTransportWeight γ fun k => c k • w k :=
  ⟨fun k => (contMDiff_const (I' := 𝓘(ℝ, ℝ))).smul (hw.contMDiff k),
    fun k => (tsupport_smul_subset_right (fun _ => c k) (w k)).trans (hw.tsupport_subset k)⟩

/-- Products with two quaternions, up to signs, of linearly independent quaternions. -/
theorem linearIndependent_of_eq_or_eq_neg {κ : Type*} [Fintype κ] {v w : κ → ℍ[ℝ]} {a b : ℍ[ℝ]}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : ∀ j, w j = a * v j * b ∨ w j = -(a * v j * b))
    (hv : LinearIndependent ℝ v) : LinearIndependent ℝ w := by
  have h1 : ∀ j, ∃ σ : ℝ, σ ≠ 0 ∧ w j = σ • (a * v j * b) := fun j => (h j).elim
    (fun h => ⟨1, one_ne_zero, by rw [h, one_smul]⟩)
    fun h => ⟨-1, by norm_num, by rw [h, neg_one_smul]⟩
  choose σ hσ hw using h1
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc j
  have h2 : a * (∑ j, (c j * σ j) • v j) * b = 0 := by
    rw [← hc, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hw, smul_smul, mul_smul_comm, smul_mul_assoc]
  exact (mul_eq_zero.1 (hv _ ((mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hb)).resolve_left
    ha) j)).resolve_right (hσ j)

variable (e q) in
/-- Among finitely many loops in the set `O` there are, for each connection in the set `C`, four
with linearly independent transports. -/
def HasLoops (C : Set (ι → M → ℍ[ℝ])) (O : Set M) : Prop :=
  ∃ (n : ℕ) (y : Fin n → M) (g : Fin n → Fin 4 → G)
    (c : ∀ l j, SmoothPath e (y l) (g l j • y l)), (∀ l j s, (c l j).point s ∈ O) ∧
      ∀ A ∈ C, ∃ l, LinearIndependent ℝ fun j => (c l j).holonomy q A

variable {T : Type*} [TopologicalSpace T] {A : T → ι → M → ℍ[ℝ]}

/-- **The transports are continuous** in the connection and the point. -/
theorem PathSystem.continuousOn_holonomy (γ : PathSystem e G x₀)
    (hc : ∀ i, Continuous fun p : T × M => A p.1 i p.2) (hre : ∀ t i x, (A t i x).re = 0) :
    ContinuousOn (fun p : T × M => γ.holonomy q (A p.1) p.2) (univ ×ˢ γ.source) := by
  have hp : Continuous fun z : (univ ×ˢ γ.source : Set (T × M)) × ℝ =>
      γ.point (z.2, (z.1 : T × M).2) := γ.contMDiffOn_point.continuousOn.comp_continuous
    (by fun_prop) fun z => ⟨mem_univ _, z.1.2.2⟩
  have hb : Continuous fun z : (univ ×ˢ γ.source : Set (T × M)) × ℝ =>
      γ.along (A (z.1 : T × M).1) (z.1 : T × M).2 z.2 := by
    unfold along
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun z : (univ ×ˢ γ.source : Set (T × M)) × ℝ =>
        γ.velocity i (z.2, (z.1 : T × M).2) :=
      (γ.contMDiffOn_velocity i).continuousOn.comp_continuous (by fun_prop)
        fun z => ⟨mem_univ _, z.1.2.2⟩
    exact h1.smul ((hc i).comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk hp))
  let B : (univ ×ˢ γ.source : Set (T × M)) → C(unitInterval, ℍ[ℝ]) := fun z =>
    ⟨fun s => γ.along (A (z : T × M).1) (z : T × M).2 s,
      hb.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hB : Continuous B := ContinuousMap.continuous_of_continuous_uncurry _
    (hb.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  rw [continuousOn_iff_continuous_domRestrict]
  have h2 : Continuous fun z => (q γ.element)⁻¹ * transportMap (B z) 1 :=
    continuous_const.mul ((continuous_eval_const (1 : unitInterval)).comp
      ((contDiff_transportMap 0).continuous.comp hB))
  refine h2.congr fun z => congrArg ((q γ.element)⁻¹ * ·) ?_
  exact (isImaginaryPath_along (A := A (z : T × M).1)
    (fun i => (hc i).comp (continuous_const.prodMk continuous_id)) (hre _)
      z.2.2).transportMap_apply (fun _ => rfl) 1

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

section Connected

variable (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hO : IsOpen O)
  (hGO : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) {U : Set M} (hU : IsPreconnected U) (hUO : U ⊆ O)
  (hcover : ∀ x ∈ O, ∃ g : G, g • x ∈ U) (hx₀ : x₀ ∈ O)
include he ht hO hGO hU hUO hcover hx₀

/-- **Weights from loops.**  Finitely many weighted transports are enough for all points of a
compact set: their sums with coefficients take all values. -/
theorem HasLoops.exists_surjective_transportSum {C : Set (ι → M → ℍ[ℝ])} (h : HasLoops e q C O)
    (hC : ∀ A ∈ C, IsConnection I q A) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (n : ℕ) (γ : Fin n → PathSystem e G x₀) (w : Fin n → M → ℝ), IsTransportWeight γ w ∧
      (∀ k, (γ k).RunsIn O ∧ HasCompactSupport (w k)) ∧ ∀ A ∈ C, ∀ x ∈ K,
        Function.Surjective fun c : Fin n → ℝ => transportSum q γ (fun k => c k • w k) A x := by
  obtain ⟨m, y, g, c, hcO, hli⟩ := h
  have hzero : IsConnection I q (0 : ι → M → ℍ[ℝ]) := fun _ =>
    ⟨contMDiff_const, fun _ => rfl, fun _ _ => by simp⟩
  have hjoin : ∀ {x y}, x ∈ O → y ∈ O → ∃ γ : PathSystem e G x, y ∈ γ.source ∧ γ.RunsIn O :=
    fun hx hy => by
      obtain ⟨_, γ, h1, h2, -⟩ := transportsIn_nonempty he ht hO hGO hU hUO hcover hzero hx hy
      exact ⟨γ, h1, h2⟩
  have hy : ∀ l, y l ∈ O := fun l => (c l 0).point_zero ▸ hcO l 0 0
  choose δ hδ hδO using fun l => hjoin hx₀ (hy l)
  choose ε hε hεO using fun (x : K) (l : Fin m) => hjoin (hy l) (hKO x.2)
  have hf : ∀ x : K, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f ∧
      (∀ l, tsupport f ⊆ (ε x l).source) ∧ ∀ᶠ z in 𝓝 (x : M), f z = 1 := fun x => by
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (x : M)).mem_iff.1
      (Filter.iInter_mem.2 fun l => (ε x l).isOpen_source.mem_nhds (hε x l))
    exact ⟨f, f.contMDiff, f.hasCompactSupport, fun l => hf.trans (iInter_subset _ l),
      f.eventuallyEq_one⟩
  choose f hfs hfc hf hf1 using hf
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' _ fun x hx => hf1 ⟨x, hx⟩
  let γ : K × Fin m × Fin 4 → PathSystem e G x₀ := fun k =>
    .append ((δ k.2.1).path (hδ k.2.1)) (.append (c k.2.1 k.2.2) (ε k.1 k.2.1) ht) ht
  have hγ : ∀ {A}, A ∈ C → ∀ (x : K) l, (LinearIndependent ℝ fun j => (c l j).holonomy q A) →
      ∀ z ∈ (ε x l).source, LinearIndependent ℝ fun j => (γ (x, l, j)).holonomy q A z :=
    fun {A} hA x l h z hz => by
      have hne : ∀ {y} (α : PathSystem e G y) z, α.holonomy q A z ≠ 0 := fun _ _ =>
        norm_ne_zero_iff.1 (by
          simp [PathSystem.norm_holonomy (ht.norm_eq_one _) fun i => (hC A hA i).2.1])
      refine linearIndependent_of_eq_or_eq_neg (hne (ε x l) z) (hne (δ l) (y l)) (fun j => ?_) h
      rcases PathSystem.holonomy_append (δ := (δ l).path (hδ l))
        (ε := .append (c l j) (ε x l) ht) (hC A hA) ht hz with h1 | h1 <;>
      rcases PathSystem.holonomy_append (δ := c l j) (ε := ε x l) (hC A hA) ht hz with h2 | h2 <;>
      rw [h2] at h1
      · exact .inl h1
      · exact .inr (h1.trans (neg_mul _ _))
      · exact .inr h1
      · exact .inl (h1.trans (by rw [neg_mul, neg_neg]; rfl))
  let σ := (Fintype.equivFin (s × Fin m × Fin 4)).symm
  refine ⟨_, fun k => γ ((σ k).1, (σ k).2), fun k => f (σ k).1, ⟨fun k => hfs _, fun k => hf _ _⟩,
    fun k => ⟨.append (hδO _ _ (hδ _)) (.append (hcO _ _) (hεO _ _) hGO ht) hGO ht, hfc _⟩,
    fun A hA x hx => ?_⟩
  obtain ⟨x', hx', h1 : f x' x = 1⟩ := mem_iUnion₂.1 (hs hx)
  obtain ⟨l, hl⟩ := hli A hA
  have h2 := hγ hA x' l hl x (hf x' l (subset_tsupport _ (by simp [h1])))
  have hspan : Submodule.span ℝ (range fun k => f (σ k).1 x •
      (γ ((σ k).1, (σ k).2)).holonomy q A x) = ⊤ := by
    rw [eq_top_iff, ← h2.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, Quaternion.finrank_eq_four])]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨σ.symm (⟨x', hx'⟩, l, j), by simp [h1]⟩
  rw [← Fintype.range_linearCombination, LinearMap.range_eq_top] at hspan
  intro y
  obtain ⟨c, rfl⟩ := hspan y
  exact ⟨c, by simp [transportSum, Fintype.linearCombination_apply, mul_smul]⟩

omit [T2Space M] in
/-- **Compact sets of irreducible connections** have loops. -/
theorem hasLoops_of_isCompact (hA : ∀ t, IsConnection I q (A t))
    (hc : ∀ i, Continuous fun p : T × M => A p.1 i p.2) {L : Set T} (hL : IsCompact L)
    (hirr : ∀ t ∈ L, IsIrreducibleOn I e q (A t) O) : HasLoops e q (A '' L) O := by
  have hloc : ∀ t : L, ∃ γ : Fin 4 → PathSystem e G x₀,
      (∀ k, x₀ ∈ (γ k).source ∧ (γ k).RunsIn O) ∧
        ∀ᶠ t' in 𝓝 (t : T), LinearIndependent ℝ fun k => (γ k).holonomy q (A t') x₀ :=
    fun ⟨t, ht'⟩ => by
      obtain ⟨γ, hγ, hli⟩ := exists_linearIndependent_transports he ht hO hGO hU hUO hcover
        (hA t) (hirr t ht') hx₀ hx₀
      refine ⟨γ, hγ, ?_⟩
      have h2 : ∀ k, ContinuousAt (fun t => (γ k).holonomy q (A t) x₀) t := fun k =>
        (((γ k).continuousOn_holonomy hc fun t i => (hA t i).2.1).continuousAt
          ((isOpen_univ.prod (γ k).isOpen_source).mem_nhds ⟨mem_univ _, (hγ k).1⟩)).comp
            (f := fun t => (t, x₀)) (by fun_prop)
      exact (continuousAt_pi.2 h2).eventually_mem
        (isOpen_setOfPred_linearIndependent.mem_nhds hli)
  choose γ hγ hli using hloc
  obtain ⟨s, hs⟩ := hL.elim_nhds_subcover' _ fun t ht => hli ⟨t, ht⟩
  let σ := (Fintype.equivFin s).symm
  refine ⟨_, fun _ => x₀, fun l j => (γ (σ l) j).element, fun l j => (γ (σ l) j).path (hγ _ j).1,
    fun l j => (hγ _ j).2 x₀ (hγ _ j).1, ?_⟩
  rintro _ ⟨t, ht', rfl⟩
  obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 (hs ht')
  obtain ⟨l', hl'⟩ := σ.surjective ⟨l, hl⟩
  obtain rfl : (σ l' : L) = l := congrArg Subtype.val hl'
  exact ⟨l', h⟩

end Connected

end FurtherProofs.PropertyP
