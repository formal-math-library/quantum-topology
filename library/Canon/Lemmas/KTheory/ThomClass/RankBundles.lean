/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle
import Canon.Lemmas.Topology.VectorBundleOfTrivialization

/-!
# Equivariant vector bundles of constant rank

The equivariant real vector bundles of rank `n` are the vector bundles with fibre `ℝⁿ` in the sense
of Mathlib, with a continuous action that is linear on the fibres.

## Main results

* `KTheory.exists_equivariantVectorBundle_iff_vectorBundle`
-/

open Bundle Module Topology

namespace KTheory

/-- **Equivariant vector bundles of constant rank.** Let `E` be a family of real vector spaces of
dimension `n` over a `G`-space, with a topology and an action of `G` on its total space. It is an
equivariant vector bundle exactly when it is a vector bundle with fibre `ℝⁿ` in the sense of
Mathlib, the action is continuous, and each element of the group maps fibres to fibres by linear
maps. -/
theorem exists_equivariantVectorBundle_iff_vectorBundle {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {n : ℕ} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [MulAction G (TotalSpace (Fin n → ℝ) E)]
    (hn : ∀ x, finrank ℝ (E x) = n) :
    (∃ (B : EquivariantVectorBundle G X) (f : B.Total ≃ₜ TotalSpace (Fin n → ℝ) E),
      (∀ (g : G) t, f (g • t) = g • f t) ∧
        ∀ x, ∃ L : B.Fibre x ≃ₗ[ℝ] E x, ∀ v, f ⟨x, v⟩ = ⟨x, L v⟩) ↔
    (∃ (_ : ∀ x, TopologicalSpace (E x)) (_ : FiberBundle (Fin n → ℝ) E),
      VectorBundle ℝ (Fin n → ℝ) E) ∧ ContinuousSMul G (TotalSpace (Fin n → ℝ) E) ∧
        ∀ (g : G) x, ∃ L : E x →ₗ[ℝ] E (g • x),
          ∀ v, g • (⟨x, v⟩ : TotalSpace (Fin n → ℝ) E) = ⟨g • x, L v⟩ := by
  constructor
  · rintro ⟨B, f, hf, hL⟩
    choose L hL using hL
    have hs : ∀ x v, f.symm ⟨x, v⟩ = ⟨x, (L x).symm v⟩ := fun x v => by
      rw [Homeomorph.symm_apply_eq, hL, LinearEquiv.apply_symm_apply]
    refine ⟨?_, ⟨?_⟩, fun g x => ?_⟩
    · let t : ∀ x, TopologicalSpace (E x) := fun x =>
        .induced (TotalSpace.mk (F := Fin n → ℝ) x) inferInstance
      refine ⟨t, exists_vectorBundle_of_trivialization (𝕜 := ℝ) (fun x => ⟨rfl⟩) fun x => ?_⟩
      obtain ⟨m, e, hx, he⟩ := B.exists_trivialization x
      have hp : π ℝ B.Fibre ∘ f.symm = π (Fin n → ℝ) E := funext fun ⟨y, v⟩ =>
        congrArg TotalSpace.proj (hs y v)
      have hb : Function.Bijective fun v : B.Fibre x => (e ⟨x, v⟩).2 := by
        refine ⟨fun v w h => TotalSpace.mk_injective (F := ℝ) x
          (e.injOn (e.mem_source.2 hx) (e.mem_source.2 hx)
            (Prod.ext ((e.coe_fst' hx).trans (e.coe_fst' (x := ⟨x, w⟩) hx).symm) h)), fun w => ?_⟩
        have h := e.proj_symm_apply' (x := w) hx
        exact ⟨B.vector _ h, (congrArg (fun z => (e z).2) (B.mk_vector _ h)).trans
          (congrArg Prod.snd (e.apply_symm_apply' hx))⟩
      have hm : m = n := by
        rw [← hn x, ← (L x).finrank_eq, (LinearEquiv.ofBijective ((he x hx).mk' _) hb).finrank_eq,
          finrank_fin_fun]
      subst hm
      obtain ⟨e', h1, h2⟩ : ∃ e' : Trivialization (Fin m → ℝ) (π (Fin m → ℝ) E),
          e'.baseSet = e.baseSet ∧ ∀ z, e' z = e (f.symm z) :=
        hp ▸ ⟨e.compHomeomorph f.symm, rfl, fun _ => rfl⟩
      refine ⟨e', h1 ▸ hx, ⟨fun y hy => ?_⟩⟩
      simp only [h2, hs]
      exact ((he y (h1 ▸ hy)).mk' _ ∘ₗ (L y).symm.toLinearMap).isLinear
    · have h : Continuous fun p : G × TotalSpace (Fin n → ℝ) E => f (p.1 • f.symm p.2) := by
        fun_prop
      simpa only [hf, Homeomorph.apply_symm_apply] using h
    · obtain ⟨A, hA⟩ := B.exists_linearMap_smul g x
      refine ⟨(L (g • x)).toLinearMap ∘ₗ A ∘ₗ (L x).symm.toLinearMap, fun v => ?_⟩
      have h := hf g (f.symm ⟨x, v⟩)
      rw [Homeomorph.apply_symm_apply] at h
      rw [← h, hs]
      exact (congrArg f (hA _)).trans (hL _ _)
  · rintro ⟨⟨_, _, _⟩, _, ha⟩
    let f : TotalSpace ℝ E ≃ TotalSpace (Fin n → ℝ) E :=
      ⟨fun t => ⟨t.1, t.2⟩, fun t => ⟨t.1, t.2⟩, fun _ => rfl, fun _ => rfl⟩
    let : TopologicalSpace (TotalSpace ℝ E) := .induced f inferInstance
    let : MulAction G (TotalSpace ℝ E) := f.mulAction G
    have hf : Continuous f := continuous_induced_dom
    let h := f.toHomeomorphOfIsInducing ⟨rfl⟩
    refine ⟨{
      Fibre := E
      exists_trivialization := fun x => ⟨n,
        (trivializationAt (Fin n → ℝ) E x).compHomeomorph h,
          FiberBundle.mem_baseSet_trivializationAt' x, fun y hy =>
            (trivializationAt (Fin n → ℝ) E x).linear ℝ hy⟩
      continuousSMul :=
        ⟨continuous_induced_rng.2 (continuous_fst.smul (hf.comp continuous_snd))⟩
      exists_linearMap_smul := fun g x =>
        (ha g x).imp fun _ h v => congrArg f.symm (h v) }, h, fun g t => ?_,
      fun x => ⟨.refl ℝ _, fun v => rfl⟩⟩
    rfl

end KTheory
