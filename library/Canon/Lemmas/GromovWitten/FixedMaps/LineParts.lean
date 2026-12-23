/-
Differentials with values in a pulled back line bundle on the parts of a curve.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LinePoles
import Canon.Lemmas.GromovWitten.FixedMaps.PullForm

/-!
# Differentials with values in a line bundle on the parts of a curve

The normalisation of a nodal curve is the disjoint union of parts.  A differential on it with values
in a pulled back line bundle and with simple poles is given by such differentials on the parts.

## Main results

* `GromovWitten.FixedMaps.HasLinePoles.pullForm`: the pull-back to a part.
* `GromovWitten.FixedMaps.HasLinePoles.exists_pullForm_eq`: the extension by zero.
* `GromovWitten.FixedMaps.HasLinePoles.exists_mem_lineForms`: regular differentials of the curve.
* `GromovWitten.FixedMaps.exists_hasLinePoles_of_mem_lineForms`
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

variable {X Y κ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {node : κ → Y × Y}
  {φ : Y → OnePoint ℂ} {l : ℤ} {θ : Bool → atlas ℂ Y → ℂ → ℂ} {S : Set Y} {a : Bool → Y → ℂ}
  {i : X → Y}

/-- **The pull-back to a part.** -/
theorem HasLinePoles.pullForm [Nonempty X] (h : HasLinePoles φ l θ S a) (hS : IsClosed S)
    (hφ : Continuous φ) (hi : IsOpenEmbedding i) (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) :
    HasLinePoles (φ ∘ i) l (fun b => pullForm i (θ b)) (i ⁻¹' S) fun b x => a b (i x) := by
  refine ⟨fun b => pullForm_mem_formsOn hi hd
      (hS.union (isClosed_singleton.preimage hφ)).isOpen_compl (h.isForm b),
    fun e z hz c hc hcz => ?_,
    fun b x hx hb => (h.hasSimpleResidue b (i x) hx hb).pullForm hi hd (h.isForm b)⟩
  obtain ⟨D, -, hD⟩ := exists_pullForm_apply hi hd (e := e) (e' := ⟨_, chart_mem_atlas ℂ _⟩)
    (e.1.map_target hz) (mem_chart_source ℂ (i (e.1.symm z)))
  have h1 := h.eq_zpow_mul ⟨_, chart_mem_atlas ℂ (i (e.1.symm z))⟩ _ (mem_chart_target ℂ _) c hc
    (by rwa [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)])
  have h2 := hD (h.isForm false)
  have h3 := hD (h.isForm true)
  rw [e.1.right_inv hz] at h2 h3
  rw [h2, h3, h1, mul_assoc]

/-- **The extension by zero** of a differential on a part. -/
theorem HasLinePoles.exists_pullForm_eq [Nonempty X] {σ : Bool → atlas ℂ X → ℂ → ℂ} {T : Set X}
    {α : Bool → X → ℂ} (h : HasLinePoles (φ ∘ i) l σ T α) (hT : i ⁻¹' S = T) (hS : IsClosed S)
    (hφ : Continuous φ) (hi : IsOpenEmbedding i) (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i)
    (hc : IsClosed (range i)) :
    ∃ θ, HasLinePoles φ l θ S (fun b => Function.extend i (α b) 0) ∧
      (∀ b, RiemannSurface.pullForm i (θ b) = σ b) ∧
      ∀ b (e : atlas ℂ Y) z, e.1.symm z ∉ range i → θ b e z = 0 := by
  subst hT
  have h1 : ∀ b, IsOpen (i ⁻¹' S ∪ φ ∘ i ⁻¹' {framePole b})ᶜ := fun b =>
    ((hS.preimage hi.continuous).union
      (isClosed_singleton.preimage (hφ.comp hi.continuous))).isOpen_compl
  choose θ hθ hσ h0 hr using fun b => RiemannSurface.exists_pullForm_eq hi hd hc (h1 b) (h.isForm b)
    (U := (S ∪ φ ⁻¹' {framePole b})ᶜ) rfl
  refine ⟨θ, ⟨hθ, fun e z hz c hc' hcz => ?_, fun b y hy hb => ?_⟩, hσ, h0⟩
  · by_cases hzi : e.1.symm z ∈ range i
    · obtain ⟨x, hx⟩ := hzi
      obtain ⟨D, hD, hDθ⟩ := exists_pullForm_apply hi hd (e := ⟨_, chart_mem_atlas ℂ x⟩) (e' := e)
        (mem_chart_source ℂ x) (hx ▸ e.1.map_target hz)
      have h2 := h.eq_zpow_mul ⟨_, chart_mem_atlas ℂ x⟩ _ (mem_chart_target ℂ x) c hc' (by
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x), Function.comp_apply, hx, hcz])
      have h3 := hDθ (hθ false)
      have h4 := hDθ (hθ true)
      rw [hσ, hx, e.1.right_inv hz] at h3 h4
      exact mul_right_cancel₀ hD (by rw [← h3, h2, h4, mul_assoc])
    · rw [h0 _ _ _ hzi, h0 _ _ _ hzi, mul_zero]
  · by_cases hyi : y ∈ range i
    · obtain ⟨x, rfl⟩ := hyi
      rw [hi.injective.extend_apply]
      exact hr b x _ (h.hasSimpleResidue b x hy hb)
    · rw [Function.extend_apply' _ _ _ hyi, Pi.zero_apply]
      refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (((chartAt ℂ y).continuousAt_symm
        (mem_chart_target ℂ y)).preimage_mem_nhds (hc.isOpen_compl.mem_nhds (by
          rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])))] with z hz
      rw [h0 b ⟨_, chart_mem_atlas ℂ y⟩ z hz, mul_zero]

/-- **The regular differentials of the curve** with given residues at the nodes: there are no other
poles. -/
theorem HasLinePoles.exists_mem_lineForms (h : HasLinePoles φ l θ S a) (hS : S.Finite)
    (hφ : Continuous φ) (hbr : branches node ⊆ S) (h0 : ∀ x ∈ S, ∃ b, φ x = framePole b)
    (hnode : ∀ k, φ (node k).1 = φ (node k).2)
    (hres : ∀ b k, φ (node k).1 ≠ framePole b → a b (node k).2 = -a b (node k).1)
    (hfree : ∀ b, ∀ x ∈ S \ branches node, φ x ≠ framePole b → a b x = 0) :
    ∃ θ' ∈ lineForms node φ l, ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ S →
      θ' b e z = θ b e z := by
  have hU : ∀ b, IsOpen (S ∪ φ ⁻¹' {framePole b})ᶜ := fun b =>
    (hS.isClosed.union (isClosed_singleton.preimage hφ)).isOpen_compl
  have hV : ∀ b, IsOpen (branches node ∪ φ ⁻¹' {framePole b})ᶜ := fun b =>
    ((hS.subset hbr).isClosed.union (isClosed_singleton.preimage hφ)).isOpen_compl
  have hVU : ∀ b, ∀ x ∈ (branches node ∪ φ ⁻¹' {framePole b})ᶜ \ (S ∪ φ ⁻¹' {framePole b})ᶜ,
      x ∈ S \ branches node ∧ φ x ≠ framePole b := fun b x hx =>
    ⟨⟨(not_not.1 hx.2).resolve_right fun h => hx.1 (.inr h), fun h => hx.1 (.inl h)⟩,
      fun h => hx.1 (.inr h)⟩
  choose θ' hθ' heq using fun b => exists_mem_formsOn (hU b) (hV b)
    (hS.subset fun x hx => (hVU b x hx).1.1) (h.isForm b) fun x hx => by
      obtain ⟨h1, h2⟩ := hVU b x hx
      exact hfree b x h1 h2 ▸ h.hasSimpleResidue b x h1.1 h2
  have hval : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ S → θ' b e z = θ b e z :=
    fun b e z hz hzS => by
    by_cases hb : φ (e.1.symm z) = framePole b
    · rw [(hθ' b e e).2.1 fun h => h.2 (.inr hb), (h.isForm b e e).2.1 fun h => h.2 (.inr hb)]
    · exact heq b e z hz (not_or.2 ⟨hzS, hb⟩) (not_or.2 ⟨fun h => hzS (hbr h), hb⟩)
  refine ⟨θ', ⟨hθ', fun e z hz c hc hcz => ?_, fun b k hk => ⟨a b (node k).1, ?_, ?_⟩⟩, hval⟩
  · have hzS : e.1.symm z ∉ S := fun h' => by
      obtain ⟨b, hb⟩ := h0 _ h'
      rw [hcz] at hb
      cases b
      exacts [OnePoint.coe_ne_infty c hb, hc (OnePoint.coe_injective hb)]
    rw [hval _ _ _ hz hzS, hval _ _ _ hz hzS, h.eq_zpow_mul e z hz c hc hcz]
  · exact hasSimpleResidue_congr hS (hval b) (h.hasSimpleResidue b _ (hbr (.inl ⟨k, rfl⟩)) hk)
  · rw [← hres b k hk]
    exact hasSimpleResidue_congr hS (hval b)
      (h.hasSimpleResidue b _ (hbr (.inr ⟨k, rfl⟩)) (hnode k ▸ hk))

/-- A regular differential of the curve, set to zero at more points. -/
theorem exists_hasLinePoles_of_mem_lineForms (hθ : θ ∈ lineForms node φ l) (hS : S.Finite)
    (hφ : Continuous φ) (hbr : branches node ⊆ S) (h0 : ∀ x ∈ S, ∃ b, φ x = framePole b)
    (ha : ∀ b, ∀ x ∈ S, φ x ≠ framePole b → HasSimpleResidue (θ b) x (a b x)) :
    ∃ θ', HasLinePoles φ l θ' S a ∧ ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ S →
      θ' b e z = θ b e z := by
  have hU : ∀ b, IsOpen (S ∪ φ ⁻¹' {framePole b})ᶜ := fun b =>
    (hS.isClosed.union (isClosed_singleton.preimage hφ)).isOpen_compl
  have hV : ∀ b, IsOpen (branches node ∪ φ ⁻¹' {framePole b})ᶜ := fun b =>
    ((hS.subset hbr).isClosed.union (isClosed_singleton.preimage hφ)).isOpen_compl
  have hsub : ∀ b, (S ∪ φ ⁻¹' {framePole b})ᶜ \ (branches node ∪ φ ⁻¹' {framePole b})ᶜ = ∅ :=
    fun b => sdiff_eq_empty.2 (compl_subset_compl.2 (union_subset_union_left _ hbr))
  choose θ' hθ' heq using fun b => exists_mem_formsOn (hV b) (hU b)
    (by rw [hsub]; exact finite_empty) (hθ.1 b) fun x hx => absurd (hsub b ▸ hx) (notMem_empty x)
  have hval : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ S → θ' b e z = θ b e z :=
    fun b e z hz hzS => by
    by_cases hb : φ (e.1.symm z) = framePole b
    · rw [(hθ' b e e).2.1 fun h => h.2 (.inr hb), (hθ.1 b e e).2.1 fun h => h.2 (.inr hb)]
    · exact heq b e z hz (not_or.2 ⟨fun h => hzS (hbr h), hb⟩) (not_or.2 ⟨hzS, hb⟩)
  refine ⟨θ', ⟨hθ', fun e z hz c hc hcz => ?_, fun b x hx hb =>
    hasSimpleResidue_congr hS (hval b) (ha b x hx hb)⟩, hval⟩
  have hzS : e.1.symm z ∉ S := fun h' => by
    obtain ⟨b, hb⟩ := h0 _ h'
    rw [hcz] at hb
    cases b
    exacts [OnePoint.coe_ne_infty c hb, hc (OnePoint.coe_injective hb)]
  rw [hval _ _ _ hz hzS, hval _ _ _ hz hzS, hθ.2.1 e z hz c hc hcz]

end GromovWitten.FixedMaps
