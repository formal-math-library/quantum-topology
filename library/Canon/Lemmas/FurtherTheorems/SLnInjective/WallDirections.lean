/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowRelations
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallArc
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallSort

/-!
# The directions of the ends of a web at the boundary edges

For `n = 2` an end of a web on a wall can be reversed, up to a unit: a trivial arc is put next to
it, and the old end and the end of the arc are joined in a vertex.  So the ends of a web can be
given any directions.  The web does not change over the interior edges.

## Main results

* `FurtherTheorems.SLnInjective.HasEnds.exists_update`: the direction of an end is changed.
* `FurtherTheorems.SLnInjective.HasEnds.exists_directions`: the directions of all ends are changed.
* `FurtherTheorems.SLnInjective.exists_directedPorts`: given directions in every standard position.
-/

open scoped Manifold ContDiff Topology
open Set Skein Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {ι F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {R : Type*} [CommRing R] {v : Rˣ} {W : FramedWeb (𝓡∂ 2) S 2} {d : ι → Bool}

/-- For `n = 2` the end `.inl 0` of a web is replaced by one with the opposite direction. -/
theorem HasEnds.exists_reversed (hk : IsFaceCharts o lam κ) {p : Fin 1 ⊕ ι → S × ℝ} {b : Bool}
    (h : HasEnds W p (Sum.elim (fun _ => b) d)) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S 2) (p' : Fin 1 ⊕ ι → S × ℝ)
      (h' : HasEnds W' p' (Sum.elim (fun _ => !b) d)),
      FramedWeb.AgreeOutside (Prod.fst ⁻¹' lam.interiorEdgeSetᶜ) W W' ∧
      (∀ w r, IsOrdered p w r → IsOrdered p' w r) ∧
      ∀ s, ∃ u : Rˣ, StatedSLnSkein.mk o R v (h.restate s) =
        u • StatedSLnSkein.mk o R v (h'.restate s) := by
  obtain ⟨W₁, p₁, h₁, ψ, f, hL, hψ, ha₁, ho₁, hi₁⟩ := h.exists_hasLegs hk le_rfl one_pos
    (fun i => by rw [Subsingleton.elim i 0]) (Subsingleton.strictMono _) fun j hj => by
      refine (lt_or_gt_of_ne (h.snd_ne Sum.inr_ne_inl hj)).imp (fun h1 i => ?_) fun h1 i => ?_ <;>
        rwa [Subsingleton.elim i 0]
  obtain ⟨W₂, q, h₂, hf₂, hv₂, hq, hlt₀, hlt₁, hout, u, hu⟩ := hL.exists_arc (R := R) (v := v) h₁
  let τ : Fin 2 ⊕ (Fin 1 ⊕ ι) ≃ Fin 2 ⊕ (Fin 1 ⊕ ι) :=
    { toFun := Sum.elim ![.inr (.inl 0), .inl 0] (Sum.elim (fun _ => .inl 1) (.inr ∘ .inr))
      invFun := Sum.elim ![.inl 1, .inr (.inl 0)] (Sum.elim (fun _ => .inl 0) (.inr ∘ .inr))
      left_inv := by
        rintro (i | i | i)
        · fin_cases i <;> rfl
        · rw [Subsingleton.elim i 0]; rfl
        · rfl
      right_inv := by
        rintro (i | i | i)
        · fin_cases i <;> rfl
        · rw [Subsingleton.elim i 0]; rfl
        · rfl }
  have h₃ : HasEnds W₂ (Sum.elim q p₁ ∘ τ) (Sum.elim (fun _ => b) (Sum.elim (fun _ => !b) d)) := by
    convert h₂.comp τ using 1
    funext i
    rcases i with i | i | i
    · fin_cases i <;> rfl
    · rfl
    · rfl
  obtain ⟨W₄, p₄, h₄, ha₄, ho₄, u', hu'⟩ := h₃.vertex (R := R) (v := v) hk le_rfl
    (C := connectedComponentIn ((𝓡∂ 2).boundary S) (p₁ (.inl 0)).1) (Fin.forall_fin_two.2
      ⟨rfl, hq 0⟩) (fun i i' hii => by
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by omega
        exact hlt₀) (by
      rintro (j | j) hj
      · exact .inr (Fin.forall_fin_two.2 ⟨hlt₀.trans hlt₁, hlt₁⟩)
      · exact (hout j hj).imp (fun h1 => Fin.forall_fin_two.2 ⟨h1, h1.trans hlt₀⟩)
          fun h1 => Fin.forall_fin_two.2 ⟨(hlt₀.trans hlt₁).trans h1, hlt₁.trans h1⟩)
  refine ⟨W₄, p₄, h₄, agreeOutside_trans ha₁ (agreeOutside_trans (agreeOutside_of_sdiff_eq
    lam.disjoint_interiorEdgeSet_boundary (B := Prod.fst ⁻¹' range ψ) ?_ hf₂ (by rw [hv₂])) ha₄),
    fun w r hw => ?_, fun s => ?_⟩
  · rintro q ⟨x, hx⟩
    exact hx ▸ hψ x
  · obtain ⟨hw₁, hr₁⟩ := ho₁ w r hw
    obtain ⟨hw₄, hr₄⟩ := ho₄ (fun i => connectedComponentIn ((𝓡∂ 2).boundary S)
      ((Sum.elim q p₁ ∘ τ) i).1) (fun i => ((Sum.elim q p₁ ∘ τ) i).2)
      ⟨fun _ => rfl, fun _ _ _ => Iff.rfl⟩
    have h5 : ∀ k, connectedComponentIn ((𝓡∂ 2).boundary S) (p₄ k).1 = w k := by
      rintro (k | k)
      · rw [Subsingleton.elim k 0]
        exact (hw₄ _).trans ((hq 1).trans (hw₁ (.inl 0)))
      · exact (hw₄ _).trans (hw₁ (.inr k))
    refine ⟨h5, fun k l hkl => (hr₄ k l ?_).trans ?_⟩
    · exact (hw₄ k).symm.trans ((h5 k).trans (hkl.trans ((h5 l).symm.trans (hw₄ l))))
    have h6 : ∀ k, w (.inr k) = w (.inl 0) → (p₁ (.inr k)).2 < (p₁ (.inl 0)).2 ∨
        (q 1).2 < (p₁ (.inr k)).2 := fun k hk => hout k ((hw₁ _).trans (hk.trans (hw₁ _).symm))
    rcases k with k | k <;> rcases l with l | l
    · rw [Subsingleton.elim k l]
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · rw [Subsingleton.elim k 0] at hkl ⊢
      rw [← hr₁ _ _ hkl]
      exact ⟨(hlt₀.trans hlt₁).trans, fun h => (h6 l hkl.symm).resolve_left h.not_gt⟩
    · rw [Subsingleton.elim l 0] at hkl ⊢
      rw [← hr₁ _ _ hkl]
      exact ⟨fun h => (h6 k hkl).resolve_right h.not_gt, fun h => h.trans (hlt₀.trans hlt₁)⟩
    · exact hr₁ _ _ hkl
  · set k := s (.inl 0) with hk'
    have h5 : StatedSLnSkein.mk o R v (h₄.restate s) =
        (u' (Equiv.swap 0 k) * u k.rev) • StatedSLnSkein.mk o R v (h₁.restate s) := by
      have h6 : ∀ σ : Equiv.Perm (Fin 2), StatedSLnSkein.mk o R v (h₃.restate (Sum.elim σ s)) =
          if σ 1 = k.rev then (u (σ 1) : R) • StatedSLnSkein.mk o R v
            (h₁.restate (Sum.elim (fun _ => σ 0) (s ∘ .inr))) else 0 := fun σ => by
        have h7 : h₃.restate (Sum.elim σ s) = h₂.restate (Sum.elim σ s ∘ τ.symm) := by
          rw [← h₂.restate_comp τ, Function.comp_assoc, τ.symm_comp_self, Function.comp_id]
          rfl
        rw [h7, hu, show (Sum.elim σ s ∘ τ.symm) ∘ Sum.inr = Sum.elim (fun _ => σ 0) (s ∘ .inr) from
          funext fun i => by cases i <;> rfl]
        rfl
      have h7 : ∀ (k : Fin 2) (σ : Equiv.Perm (Fin 2)), σ ≠ Equiv.swap 0 k → σ 1 ≠ k.rev := by
        decide
      have h8 : ∀ k : Fin 2, Equiv.swap 0 k 1 = k.rev := by decide
      rw [hu', Finset.sum_eq_single (Equiv.swap 0 k) (fun σ _ hσ => ?_) (by simp)]
      · rw [h6, if_pos (h8 k), h8, Equiv.swap_apply_left, mul_smul, show Sum.elim (fun _ => k)
          (s ∘ .inr) = s from funext fun i => by
            rcases i with i | i
            · rw [Subsingleton.elim i 0]; rfl
            · rfl]
        rfl
      · rw [h6, if_neg (h7 k σ hσ), smul_zero]
    exact ⟨(u' (Equiv.swap 0 k) * u k.rev)⁻¹, by
      rw [h5, inv_smul_smul, StatedSLnSkein.mk_eq_of_isotopic (o := o) (R := R) (v := v) (hi₁ s)]⟩

/-- **The direction of an end** can be given for `n = 2`, up to a unit. -/
theorem HasEnds.exists_update [DecidableEq ι] (hk : IsFaceCharts o lam κ) {p : ι → S × ℝ}
    (h : HasEnds W p d) (i : ι) (b : Bool) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S 2) (p' : ι → S × ℝ) (h' : HasEnds W' p' (Function.update d i b)),
      FramedWeb.AgreeOutside (Prod.fst ⁻¹' lam.interiorEdgeSetᶜ) W W' ∧
      (∀ w r, IsOrdered p w r → IsOrdered p' w r) ∧
      ∀ s, ∃ u : Rˣ, StatedSLnSkein.mk o R v (h.restate s) =
        u • StatedSLnSkein.mk o R v (h'.restate s) := by
  by_cases hb : d i = b
  · exact ⟨W, p, by rwa [← hb, Function.update_eq_self], ⟨rfl, rfl, fun _ => rfl⟩, fun _ _ hw => hw,
      fun s => ⟨1, (one_smul _ _).symm⟩⟩
  obtain rfl : b = !(d i) := Bool.eq_not.2 (Ne.symm hb)
  let σ : Fin 1 ⊕ {k // ¬ k = i} ≃ ι := (Equiv.sumCongr (Equiv.ofUnique (Fin 1) {k // k = i})
    (Equiv.refl _)).trans (Equiv.sumCompl (· = i))
  have hσ : d ∘ σ = Sum.elim (fun _ => d i) fun k => d k.1 := funext fun k => by cases k <;> rfl
  have h₁ := h.comp σ
  rw [hσ] at h₁
  obtain ⟨W', p', h', ha, ho, hs⟩ := h₁.exists_reversed (R := R) (v := v) hk
  have h₂ : HasEnds W' (p' ∘ σ.symm) (Function.update d i (!(d i))) := by
    convert h'.comp σ.symm using 1
    funext k
    obtain ⟨k, rfl⟩ := σ.surjective k
    rw [Function.comp_apply, σ.symm_apply_apply]
    rcases k with k | k
    exacts [Function.update_self i _ d, Function.update_of_ne k.2 _ d]
  refine ⟨W', _, h₂, ha, fun w r hw => ?_, fun s => ?_⟩
  · simpa [Function.comp_assoc] using (ho _ _ (hw.comp σ)).comp σ.symm
  · obtain ⟨u, hu⟩ := hs (s ∘ σ)
    refine ⟨u, ?_⟩
    rw [← h.restate_comp σ]
    refine hu.trans ?_
    rw [← h'.restate_comp σ.symm, Function.comp_assoc, σ.self_comp_symm, Function.comp_id]
    rfl

/-- **The directions of the ends** can be given for `n = 2`, up to a unit. -/
theorem HasEnds.exists_directions [Finite ι] (hk : IsFaceCharts o lam κ) {p : ι → S × ℝ}
    (h : HasEnds W p d) (d' : ι → Bool) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S 2) (p' : ι → S × ℝ) (h' : HasEnds W' p' d'),
      FramedWeb.AgreeOutside (Prod.fst ⁻¹' lam.interiorEdgeSetᶜ) W W' ∧
      (∀ w r, IsOrdered p w r → IsOrdered p' w r) ∧
      ∀ s, ∃ u : Rˣ, StatedSLnSkein.mk o R v (h.restate s) =
        u • StatedSLnSkein.mk o R v (h'.restate s) := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ A : Finset ι, ∃ (W' : FramedWeb (𝓡∂ 2) S 2) (p' : ι → S × ℝ)
      (h' : HasEnds W' p' (A.piecewise d' d)),
      FramedWeb.AgreeOutside (Prod.fst ⁻¹' lam.interiorEdgeSetᶜ) W W' ∧
      (∀ w r, IsOrdered p w r → IsOrdered p' w r) ∧
      ∀ s, ∃ u : Rˣ, StatedSLnSkein.mk o R v (h.restate s) =
        u • StatedSLnSkein.mk o R v (h'.restate s) by
    simpa only [Finset.piecewise_univ] using H Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.piecewise_empty]
    exact ⟨W, p, h, ⟨rfl, rfl, fun _ => rfl⟩, fun _ _ hw => hw, fun s => ⟨1, (one_smul _ _).symm⟩⟩
  | insert i A _ ih =>
    obtain ⟨W₁, p₁, h₁, ha₁, ho₁, hs₁⟩ := ih
    obtain ⟨W₂, p₂, h₂, ha₂, ho₂, hs₂⟩ := h₁.exists_update (R := R) (v := v) hk i (d' i)
    rw [Finset.piecewise_insert]
    refine ⟨W₂, p₂, h₂, agreeOutside_trans ha₁ ha₂, fun w r hw => ho₂ w r (ho₁ w r hw), fun s => ?_⟩
    obtain ⟨u₁, hu₁⟩ := hs₁ s
    obtain ⟨u₂, hu₂⟩ := hs₂ s
    exact ⟨u₁ * u₂, by rw [hu₁, hu₂, mul_smul]⟩

/-- **Given directions at the boundary ports.**  For `n = 2` a web with the highest states is, up to
a unit, one whose strands at the boundary edges have given directions in every standard position. -/
theorem exists_directedPorts [Fintype F] (hk : IsFaceCharts o lam κ) {ε : F → Fin 3 → ℝ}
    (b : F → Fin 3 → Bool) (hW : W.IsTransverse lam.interiorEdgeSet) (hhigh : HasHighestStates W) :
    ∃ (u : Rˣ) (W' : FramedWeb (𝓡∂ 2) S 2), StatedSLnSkein.mk o R v W =
        u • StatedSLnSkein.mk o R v W' ∧ W'.IsTransverse lam.interiorEdgeSet ∧
      HasHighestStates W' ∧ sidePoints lam W' = sidePoints lam W ∧
      ∀ (W'' : FramedWeb (𝓡∂ 2) S 2) (w : F → Fin 3 → List Bool) (δ : ℝ), W'.Isotopic W'' →
        HasBoundaryPorts lam κ ε w δ W'' → 0 < δ → ∀ f k, lam.IsBoundaryEdge (lam.side f k) →
          w f k = List.replicate (w f k).length (b f k) := by
  obtain ⟨m, p, d, h⟩ := exists_hasEnds W
  obtain ⟨c, hc⟩ := exists_wall_eq hk b
  obtain ⟨W', p', h', ha, ho, hs⟩ := h.exists_directions (R := R) (v := v) hk fun i =>
    c (connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1)
  obtain ⟨t, ht⟩ := h.exists_restate_eq
  obtain ⟨u, hu⟩ := hs t
  have hw := (ho _ (fun i => (p i).2) ⟨fun _ => rfl, fun _ _ _ => Iff.rfl⟩).1
  have ha' : FramedWeb.AgreeOutside (Prod.fst ⁻¹' lam.interiorEdgeSetᶜ) W (h'.restate t) :=
    agreeOutside_of_sdiff_eq lam.disjoint_interiorEdgeSet_boundary (fun _ hq => hq) ha.1 ha.2.1
  refine ⟨u, h'.restate t, by rw [← hu, ht],
    isTransverse_of_agreeOutside lam.disjoint_interiorEdgeSet_boundary hW ha',
    h'.hasHighestStates_restate.2 (h.hasHighestStates_restate.1 (ht.symm ▸ hhigh)),
    sidePoints_eq_of_hasEnds h (h'.hasEnds_restate t) hw ha', fun W'' w δ hi hP hδ f k hb =>
      List.eq_replicate_iff.2 ⟨rfl, fun a ha => ?_⟩⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
  obtain ⟨p'', h'', ho'', -⟩ := (h'.hasEnds_restate t).exists_of_isotopic le_rfl hi
  obtain ⟨i, hpi, hdi⟩ := hP.exists_end hk hδ h'' hb j
  rw [← hdi, ← hc f k hb]
  refine congrArg c (((ho'' _ (fun i => (p' i).2) ⟨hw, fun _ _ _ => Iff.rfl⟩).1 i).symm.trans ?_)
  rw [hpi]
  refine IdealTriangulation.connectedComponentIn_boundary_eq hb (hk.mem_edgeSet rfl ?_)
  simpa using (abs_strandPlace_sub_lt k j).trans (by norm_num)

end FurtherTheorems.SLnInjective
