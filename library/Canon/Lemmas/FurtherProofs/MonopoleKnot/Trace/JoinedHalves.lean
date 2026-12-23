/-
Two parts of a four-manifold whose ends are the halves of necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Composite
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Parts

/-!
# Manifolds joined from halves

Let a four-manifold be cut along the middles of necks, and let the ends of the two parts there be
the halves of the necks.  Then the manifold consists of the two parts, whose ends are joined.

## Main results

* `FurtherProofs.MonopoleKnot.isJoined_of_halves`: the two parts are joined.
* `FurtherProofs.MonopoleKnot.exists_isComposite_of_halves`: the composite of two parts.
-/

open scoped ContDiff
open Set Manifold Function

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Joined

variable {L R M κ : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) L]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) R]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ L] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ R]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4} {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {Φ : κ → T₁.End (𝓡 3)} {Φ' : κ → T₂.End (𝓡 3)} {g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice}
  {a : OpenPartialHomeomorph L M} {a' : OpenPartialHomeomorph R M} {c : ∀ k, ℝ × (Φ k).Slice → M}

/-- Two parts of a manifold whose ends are the halves of necks are joined in these necks. -/
theorem isJoined_of_halves (h : AreOpposite Φ Φ' g) (ha : T₁.IsPositive T a)
    (ha' : T₂.IsPositive T a') (hs : a.source = univ) (hs' : a'.source = univ)
    (hd : Disjoint a.target a'.target)
    (hc : ∀ k y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (c k) (0, y))
    (hi : Injective fun p : Σ k, (Φ k).Slice => c p.1 (0, p.2))
    (hr : (a.target ∪ a'.target)ᶜ = ⋃ k, range fun y => c k (0, y))
    (hl : ∀ k s y, 0 < s →
      a ((Φ k).map ((Φ k).sign * s, y)) = c k (-(Φ k).sign * (1 + s)⁻¹ / 2, y))
    (hl' : ∀ k s y, 0 < s →
      a' ((Φ' k).map (-(Φ k).sign * s, g k y)) = c k ((Φ k).sign * (1 + s)⁻¹ / 2, y)) :
    IsJoined (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ Φ' g a a' fun k p => c k (p.1 / 2, p.2) := by
  have hra : range a = a.target := by rw [← image_univ, ← hs, a.image_source_eq_target]
  have hra' : range a' = a'.target := by rw [← image_univ, ← hs', a'.image_source_eq_target]
  exact
    { toAreOpposite := h
      isLocalDiffeomorph_left := fun x => isLocalDiffeomorphAt_of_symm_contMDiffOn a
        ha.contMDiffOn ha.contMDiffOn_symm (hs.ge trivial)
      isLocalDiffeomorph_right := fun x => isLocalDiffeomorphAt_of_symm_contMDiffOn a'
        ha'.contMDiffOn ha'.contMDiffOn_symm (hs'.ge trivial)
      injective_left := fun x y hxy => a.injOn (hs.ge trivial) (hs.ge trivial) hxy
      injective_right := fun x y hxy => a'.injOn (hs'.ge trivial) (hs'.ge trivial) hxy
      disjoint := by rwa [hra, hra']
      isLocalDiffeomorphAt_neck := fun k y => by
        have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => t / 2) 0 :=
          isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ => by fun_prop)
            ((hasDerivAt_id (0 : ℝ)).div_const 2).hasFDerivAt
            ⟨fun a b h => by simpa using h, fun b => ⟨2 * b, by simp [mul_comm]⟩⟩
        have h2 := h1.prodMap ((Diffeomorph.refl (𝓡 3) (Φ k).Slice ∞).isLocalDiffeomorph y)
        exact IsLocalDiffeomorphAt.comp _ _ h2 (by simpa using hc k y)
      injective_neck := by simpa using hi
      compl_eq := by simpa [hra, hra'] using hr
      neck_left := fun k t y h0 h1 => by
        rw [hl k _ y (sub_pos.2 ((one_lt_div h0).2 h1)), add_sub_cancel, one_div, inv_inv]
      neck_right := fun k t y h0 h1 => by
        rw [hl' k _ y (sub_pos.2 ((one_lt_div h0).2 h1)), add_sub_cancel, one_div, inv_inv] }

end Joined

section Composite

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] [T2Space M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {l m n : ℕ} {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice} {Y'' : Fin n → FramedSlice}
  {L : Bordism Y Y'} {R : Bordism Y' Y''} {c : ∀ k, ℝ × (Y' k).Slice → M} {U V : Set M}
  {e : ∀ i, ℝ × (Y i).Slice → M} {e' : ∀ i, ℝ × (Y'' i).Slice → M}
  {a : OpenPartialHomeomorph L.Space M} {b : OpenPartialHomeomorph R.Space M}

/-- A manifold which is cut along the middles of necks is the composite of the two parts. -/
theorem exists_isComposite_of_halves [Nonempty L.Space] [Nonempty R.Space]
    (hL : L.IsEmbedded T U e (fun k p => c k (-(1 + p.1)⁻¹ / 2, p.2)) a)
    (hR : R.IsEmbedded T V (fun k p => c k ((1 - p.1)⁻¹ / 2, p.2)) e' b) (hd : Disjoint U V)
    (hc : ∀ k y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (c k) (0, y))
    (hi : Injective fun p : Σ k, (Y' k).Slice => c p.1 (0, p.2))
    (hr : (U ∪ V)ᶜ = ⋃ k, range fun y => c k (0, y))
    (hM : ∀ x : M, ∃ y ∈ connectedComponent x, (∃ i, ∃ p : ℝ × (Y i).Slice, p.1 < 0 ∧ e i p = y) ∨
      ∃ i, ∃ p : ℝ × (Y'' i).Slice, 0 < p.1 ∧ e' i p = y) :
    ∃ (X : Bordism Y Y'') (j : _) (j' : _) (f : _),
      X.IsComposite L R j j' ∧ X.IsEmbedded T univ e e' f := by
  have h1 (i) {p : ℝ × (Y i).Slice} (hp : p.1 < 0) :
      (L.incoming i).map p ∈ (L.incoming i).map.target :=
    (L.incoming i).map.map_source (((L.incoming i).mem_source_map p).2 (by linarith))
  have h2 (i) {p : ℝ × (Y'' i).Slice} (hp : 0 < p.1) :
      (R.outgoing i).map p ∈ (R.outgoing i).map.target :=
    (R.outgoing i).map.map_source (((R.outgoing i).mem_source_map p).2 (by linarith))
  have hJ := isJoined_of_halves (Φ := L.outgoingEnd) (Φ' := R.incomingEnd)
    (g := fun k => .refl (Y' k).Slice) (a := a) (a' := b) (c := c)
    ⟨fun k l hkl => L.isEndSystem.disjoint (i := .inr k) (j := .inr l) (by simpa using hkl),
      fun k l hkl => R.isEndSystem.disjoint (i := .inl k) (j := .inl l) (by simpa using hkl),
      fun _ => rfl, fun _ => MetricFrame.isIdentification_refl_iff.2 rfl⟩ hL.toIsPositive
        hR.toIsPositive hL.source_eq hR.source_eq (by rwa [hL.target_eq, hR.target_eq]) hc hi
          (by rwa [hL.target_eq, hR.target_eq])
    (fun k s y hs => (hL.outgoing k (1 * s, y) (by linarith)).trans (congrArg (fun t => c k (t, y))
      (show -(1 + 1 * s)⁻¹ / 2 = -1 * (1 + s)⁻¹ / 2 by simp)))
    (fun k s y hs => (hR.incoming k (-1 * s, y) (by linarith)).trans (congrArg (fun t => c k (t, y))
      (show (1 - -1 * s)⁻¹ / 2 = 1 * (1 + s)⁻¹ / 2 by simp)))
  obtain ⟨X, j, j', i, hX, hi, his, hit, hj, hj'⟩ := Bordism.exists_isComposite
    hL.toIsPositive hR.toIsPositive hL.source_eq hR.source_eq hJ fun z => by
      obtain ⟨z', hz', ⟨i, p, hp, rfl⟩ | ⟨i, p, hp, rfl⟩⟩ := hM z
      · exact ⟨_, hz', .inl ⟨i, _, h1 i hp, hL.incoming i p hp⟩⟩
      · exact ⟨_, hz', .inr ⟨i, _, h2 i hp, hR.outgoing i p hp⟩⟩
  refine ⟨X, j, j', i.symm, hX, ⟨hi.symm, hit, his, fun k p hp => ?_, fun k p hp => ?_⟩⟩
  · rw [hX.incoming k p hp, hj, i.left_inv (his.ge trivial)]
    · exact hL.incoming k p hp
    · exact fun h => (mem_iUnion.1 h).elim fun l => disjoint_left.1
        (L.isEndSystem.disjoint (i := .inl k) (j := .inr l) (by simp)) (h1 k hp)
  · rw [hX.outgoing k p hp, hj', i.left_inv (his.ge trivial)]
    · exact hR.outgoing k p hp
    · exact fun h => (mem_iUnion.1 h).elim fun l => disjoint_left.1
        (R.isEndSystem.disjoint (i := .inr k) (j := .inl l) (by simp)) (h2 k hp)

end Composite

end FurtherProofs.MonopoleKnot
