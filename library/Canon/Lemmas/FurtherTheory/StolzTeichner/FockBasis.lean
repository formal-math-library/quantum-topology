import Canon.Lemmas.FurtherTheory.StolzTeichner.CliffordDensity
import Canon.Lemmas.FurtherTheory.StolzTeichner.FockExists

/-!
# Products of spinors applied to the vacuum

## Main results

* `FurtherTheory.Bordism.IsFockModule.linearIndependent_orderedProd`: the ordered products of the
  members of a basis are linearly independent.
* `FurtherTheory.Bordism.IsFockModule.dense_orderedProd`: their linear combinations are dense.
-/

open TopologicalSpace Set CliffordAlgebra

noncomputable section

namespace FurtherTheory.Bordism.IsFockModule

open CSManifold ModuleSheaf

variable {S : CSManifold.{0}} {Y₀ Y₁ : Collar S} {B : Bordism Y₀ Y₁} {A₀ A₁ V : ModuleSheaf S}
  {m₀ : Bilinear A₀ A₀ A₀} {e₀ : A₀.sections ⊤} {j₀ : Y₀.core.oddFunctions ⊤ →ₗ[ℂ] A₀.sections ⊤}
  {m₁ : Bilinear A₁ A₁ A₁} {e₁ : A₁.sections ⊤} {j₁ : Y₁.core.oddFunctions ⊤ →ₗ[ℂ] A₁.sections ⊤}
  {l : Bilinear A₁ V V} {r : Bilinear V A₀ V}
  {v : (B.closedSpinors [⋀^Fin 0]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤}
  (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) {ι : Type*} [LinearOrder ι]
  {b : ι → Y₁.core.oddFunctions ⊤} {c : ι → Y₀.core.oddFunctions ⊤} {z : ι → ℂ}

include h

theorem anticommute_apply {a a' : Y₁.core.oddFunctions ⊤} {w : ℂ} (hw : Y₁.IsPairing a a' w)
    (x : V.sections ⊤) : l.app ⊤ (j₁ a) (l.app ⊤ (j₁ a') x) +
      l.app ⊤ (j₁ a') (l.app ⊤ (j₁ a) x) = w • x := by
  obtain ⟨-, h₁, -, hlr, -⟩ := h
  rw [← hlr.2.1, ← hlr.2.1, ← LinearMap.map_add₂, h₁.2.1.2.2.2.2 a a' w hw, LinearMap.map_smul₂,
    (hlr.1 x).1]

/-- The ordered products of spinors `b i` that are dual to each other, applied to the vacuum, are
linearly independent if they act on it from the left like spinors on the other collar from the
right. -/
theorem linearIndependent_orderedProd (h0 : v (.constOfIsEmpty ℂ _ _ 1) ≠ 0)
    (hbc : ∀ i, l.app ⊤ (j₁ (b i)) (v (.constOfIsEmpty ℂ _ _ 1)) =
      z i • r.app ⊤ (v (.constOfIsEmpty ℂ _ _ 1)) (j₀ (c i))) {σ : ι → ι}
    (hσ : ∀ i k, Y₁.IsPairing (b (σ i)) (b k) (if i = k then 1 else 0)) :
    LinearIndependent ℂ fun s : Finset ι =>
      orderedProd (fun i => l.app ⊤ (j₁ (b i))) s (v (.constOfIsEmpty ℂ _ _ 1)) := by
  refine CliffordAlgebra.linearIndependent_orderedProd (D := fun i =>
    l.app ⊤ (j₁ (b (σ i))) - z (σ i) • (r.app ⊤).flip (j₀ (c (σ i))) ∘ₗ V.parity ⊤)
      (fun i k => LinearMap.ext fun x => ?_) (fun i => ?_)
        fun z hz => (smul_eq_zero.1 hz).resolve_right h0
  · have e : (if i = k then (1 : Module.End ℂ (V.sections ⊤)) else 0) x =
        (if i = k then 1 else 0 : ℂ) • x := by split_ifs <;> simp
    rw [e, ← h.anticommute_apply (hσ i k)]
    change l.app ⊤ (j₁ (b (σ i))) (l.app ⊤ (j₁ (b k)) x) -
      z (σ i) • r.app ⊤ (V.parity ⊤ (l.app ⊤ (j₁ (b k)) x)) (j₀ (c (σ i))) +
        l.app ⊤ (j₁ (b k)) (l.app ⊤ (j₁ (b (σ i))) x -
          z (σ i) • r.app ⊤ (V.parity ⊤ x) (j₀ (c (σ i)))) = _
    rw [l.app_parity, h.2.1.2.1.2.2.2.1, map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply,
      map_sub, map_smul, h.2.2.2.1.2.2.2]
    module
  · have hp := (h.2.2.2.2.1 (.constOfIsEmpty ℂ _ _ 1)).1
    rw [HasDegree, pow_zero, one_smul] at hp
    refine sub_eq_zero.2 ((hbc (σ i)).trans ?_)
    exact congrArg (fun x => z (σ i) • r.app ⊤ x (j₀ (c (σ i)))) hp.symm

/-- Linear combinations of the ordered products of spinors `b i`, applied to the vacuum, are dense
if the spinors on the two collars are limits of linear combinations of `b i` and `c i`, which act on
the vacuum from the left and from the right in the same way up to factors. -/
theorem dense_orderedProd (hz : ∀ i, z i ≠ 0)
    (hbc : ∀ i, l.app ⊤ (j₁ (b i)) (v (.constOfIsEmpty ℂ _ _ 1)) =
      z i • r.app ⊤ (v (.constOfIsEmpty ℂ _ _ 1)) (j₀ (c i)))
    (hb : ∀ a, a ∈ @closure _ ((Y₁.core.functionsTopology ⊤).induced Subtype.val)
      (Submodule.span ℂ (range b) : Set (Y₁.core.oddFunctions ⊤)))
    (hc : ∀ a, a ∈ @closure _ ((Y₀.core.functionsTopology ⊤).induced Subtype.val)
      (Submodule.span ℂ (range c) : Set (Y₀.core.oddFunctions ⊤))) :
    Dense (Submodule.span ℂ (range fun s : Finset ι => orderedProd (fun i => l.app ⊤ (j₁ (b i))) s
      (v (.constOfIsEmpty ℂ _ _ 1))) : Set (V.sections ⊤)) := by
  set Ω := v (.constOfIsEmpty ℂ _ _ 1)
  set p := Submodule.span ℂ (range fun s : Finset ι =>
    orderedProd (fun i => l.app ⊤ (j₁ (b i))) s Ω) with hp
  obtain ⟨Q, -, -, hQ⟩ := Collar.exists_pairingForm h.1.1 (Y := Y₁)
  have hΩ : Ω ∈ p := Submodule.subset_span ⟨∅, by simp⟩
  have hE {a} (ha : a ∈ Submodule.span ℂ (range b)) {x} (hx : x ∈ p) : l.app ⊤ (j₁ a) x ∈ p := by
    refine Submodule.span_le (p := p.comap ((l.app ⊤).flip x ∘ₗ j₁)).2 ?_ ha
    rintro _ ⟨i, rfl⟩
    refine (Submodule.map_span_le (l.app ⊤ (j₁ (b i))) _ p).2 ?_ (Submodule.mem_map_of_mem hx)
    rintro _ ⟨s, rfl⟩
    refine Submodule.span_mono (image_subset_range _ _) (map_mem_span_orderedProd
      (E := fun i => l.app ⊤ (j₁ (b i))) (fun i k => ⟨Q (b i) (b k), LinearMap.ext fun x =>
        h.anticommute_apply ((hQ _ _ _).2 rfl) x⟩) (fun i => ⟨2⁻¹ * Q (b i) (b i),
          LinearMap.ext fun x => ?_⟩) Ω s i)
    have := h.anticommute_apply ((hQ (b i) (b i) _).2 rfl) x
    rw [← two_smul ℂ] at this
    change l.app ⊤ (j₁ (b i)) (l.app ⊤ (j₁ (b i)) x) = (2⁻¹ * Q (b i) (b i)) • x
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hF (i) {x} (hx : x ∈ p) : r.app ⊤ x (j₀ (c i)) ∈ p := by
    refine Submodule.span_le (p := p.comap ((r.app ⊤).flip (j₀ (c i)))).2 ?_ hx
    rintro _ ⟨s, rfl⟩
    change r.app ⊤ _ (j₀ (c i)) ∈ p
    induction s using Finset.induction_on_min with
    | empty =>
      have := Submodule.smul_mem p (z i)⁻¹ (hE (Submodule.subset_span ⟨i, rfl⟩) hΩ)
      rw [hbc, inv_smul_smul₀ (hz i)] at this
      simpa using this
    | insert k s hk ih =>
      dsimp only at ih ⊢
      rw [orderedProd_insert _ hk, Module.End.mul_apply, ← h.2.2.2.1.2.2.2]
      exact hE (Submodule.subset_span ⟨k, rfl⟩) ih
  have hD := p.isClosed_topologicalClosure
  have hl (a : A₁.sections ⊤) : ∀ x ∈ p.topologicalClosure, l.app ⊤ a x ∈ p.topologicalClosure := by
    have hc (x) : Continuous fun a => l.app ⊤ a x := (l.continuous ⊤).comp (.prodMk_left x)
    refine h.2.1.induction (p := fun a => ∀ x ∈ p.topologicalClosure, l.app ⊤ a x ∈
      p.topologicalClosure) ?_ (fun z x hx => ?_) (fun a x hx => ?_) (fun a a' ha ha' x hx => ?_)
        (fun a a' ha ha' x hx => ?_) a
    · simp only [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => hD.preimage (hc x)
    · rw [LinearMap.map_smul₂, (h.2.2.2.1.1 x).1]
      exact Submodule.smul_mem _ _ hx
    · let := (Y₁.core.functionsTopology ⊤).induced (Subtype.val : Y₁.core.oddFunctions ⊤ → _)
      exact hD.closure_subset (map_mem_closure (f := fun a => l.app ⊤ (j₁ a) x)
        ((hc x).comp h.2.1.2.1.2.2.1) (hb a) fun a ha => map_mem_closure
          ((l.continuous ⊤).comp (.prodMk_right (j₁ a))) hx fun y hy => hE ha hy)
    · rw [h.2.2.2.1.2.1]
      exact ha _ (ha' _ hx)
    · rw [LinearMap.map_add₂]
      exact add_mem (ha _ hx) (ha' _ hx)
  have hr (a : A₀.sections ⊤) : ∀ x ∈ p.topologicalClosure, r.app ⊤ x a ∈ p.topologicalClosure := by
    have hc' (x) : Continuous (r.app ⊤ x) := (r.continuous ⊤).comp (.prodMk_right x)
    refine h.1.induction (p := fun a => ∀ x ∈ p.topologicalClosure, r.app ⊤ x a ∈
      p.topologicalClosure) ?_ (fun z x hx => ?_) (fun a x hx => ?_) (fun a a' ha ha' x hx => ?_)
        (fun a a' ha ha' x hx => ?_) a
    · simp only [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => hD.preimage (hc' x)
    · rw [map_smul, (h.2.2.2.1.1 x).2]
      exact Submodule.smul_mem _ _ hx
    · let := (Y₀.core.functionsTopology ⊤).induced (Subtype.val : Y₀.core.oddFunctions ⊤ → _)
      refine hD.closure_subset (map_mem_closure (f := fun a => r.app ⊤ x (j₀ a))
        ((hc' x).comp h.1.2.1.2.2.1) (hc a) fun a ha => ?_)
      refine map_mem_closure (f := fun x => r.app ⊤ x (j₀ a))
        ((r.continuous ⊤).comp (.prodMk_left (j₀ a))) hx fun y hy => ?_
      refine Submodule.span_le (p := p.comap (r.app ⊤ y ∘ₗ j₀)).2 ?_ ha
      rintro _ ⟨i, rfl⟩
      exact hF i hy
    · rw [h.2.2.2.1.2.2.1]
      exact ha' _ (ha _ hx)
    · rw [map_add]
      exact add_mem (ha _ hx) (ha' _ hx)
  refine fun x => closure_minimal (t := p.topologicalClosure) (SetLike.coe_subset_coe.2 <|
    Submodule.span_le.2 ?_) p.isClosed_topologicalClosure (h.dense x)
  rintro _ ⟨a, d, b, rfl⟩
  refine hl _ _ (hr _ _ ?_)
  have e : v d = d ![] • Ω := by
    rw [← map_smul]
    exact congrArg v (AlternatingMap.ext fun x => by simp [Subsingleton.elim x ![]])
  exact e ▸ Submodule.smul_mem _ _ (p.le_topologicalClosure hΩ)

end FurtherTheory.Bordism.IsFockModule

end
