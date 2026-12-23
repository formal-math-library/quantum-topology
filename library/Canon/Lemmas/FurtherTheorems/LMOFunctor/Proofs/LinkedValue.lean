/-
The value of the bracket of flat models whose leaves have the classes of a diagram.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.LeafFactor
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkedFamily
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.UniformSigns

/-!
# The value of a linked family

Surgeries along flat models whose leaves have the classes of a diagram factor through the standard
pairs by a cobordism whose leaves link as the halves of the edges of the diagram.  So their bracket
starts with the diagram, up to one sign for each trivalent vertex and the sign of the linking for
each edge between two of them.

## Main results

* `FurtherTheorems.LMOFunctor.IsLeafBracket.exists_wiring`: the linking of the factorisation.
* `FurtherTheorems.LMOFunctor.leafFactors`: the signs of the parallels and of the meridians.
* `FurtherTheorems.LMOFunctor.exists_value_of_isLeafBracket`: the value of the bracket.
-/

open Set Clasper Jacobi StrandChord FiniteTypeFoundations

noncomputable section

namespace FurtherTheorems.LMOFunctor

variable {g f n m : ℕ} {μ lam : Fin 3 → ℤˣ} {ν : Fin 3 → ℤ} {ε : ℤˣ}

/-- **The linking of the factorisation of flat models with the classes of a diagram.** -/
theorem IsLeafBracket.exists_wiring (hfac : LeafFactors μ lam ν) (hL : LinkingCalculus)
    {M₀ : LagrangianClass g f} {D : Diagram (Fin n) (Fin m)}
    {col : Fin m → Fin g ⊕ Fin f} {M : Cobordism g f} (hM : M.IsLagrangian) {P : M.InteriorPiece}
    {x : yGraphClass M₀ →₀ ℚ} (hx : IsLeafBracket ε M₀ D col P x) :
    ∃ (R : LagrangianClass g (f + 3 * n))
      (L : Matrix (ArcIndex g (f + 3 * n)) (ArcIndex g (f + 3 * n)) ℤ),
      (∀ p, LagrangianClass.comp R (idTensorPair pairE pairY f n p) ∈ yGraphClass M₀) ∧
      pairBracket pairE pairY M₀ R = x ∧ R.HasLinking L ∧ L.IsSymm ∧
      (∀ a s, L (leafArc (Sum.inl a)) (leafArc (Sum.inr (s.1, s.2 + 1))) =
        if wiringPartner D col s = Sum.inl a then -(lam s.2 : ℤ) else 0) ∧
      ∀ t s : Fin n × Fin 3, t ≠ s →
        L (leafArc (Sum.inr (t.1, t.2 + 1))) (leafArc (Sum.inr (s.1, s.2 + 1))) =
          if wiringPartner D col s = Sum.inr t then (μ t.2 : ℤ) * lam s.2 * ε else 0 := by
  classical
  obtain ⟨J, S, W, hJ, h, hS, rfl⟩ := hx
  obtain ⟨R, L, hR, hRx, hRL, hsymm, key⟩ := exists_leafWiring hfac hL hM hJ hS
  refine ⟨R, L, hR, hRx, hRL, hsymm, ?_⟩
  -- a leaf whose edge ends at a leg, off one of this kind
  have hleg : ∀ t s l l', D.pair (Sum.inl s) = Sum.inr l → D.pair (Sum.inl t) = Sum.inr l' →
      (∀ a, L (leafArc (Sum.inl a)) (leafArc (Sum.inr (s.1, s.2 + 1))) =
          lam s.2 * (if a = col l then -1 else 0)) ∧
        L (leafArc (Sum.inr (t.1, t.2 + 1))) (leafArc (Sum.inr (s.1, s.2 + 1))) =
          μ t.2 * (lam s.2 * 0 + if t = s then ν s.2 else 0) :=
    fun t s l l' hs ht => key t s (fun a => if a = col l then -1 else 0) 0
      fun m' γ γ₀ hm' hγ hγ₀ => by
        rw [h.leg s t l l' hs ht m' γ hm' hγ,
          Finset.sum_eq_single (col l) (fun a _ ha => by rw [if_neg ha]; exact zero_zsmul _)
            (by simp), if_pos rfl, neg_one_zsmul, zero_zsmul, add_zero]
  -- a leaf whose edge ends at a vertex, off a leaf of another edge
  have hother : ∀ t s s', D.pair (Sum.inl s) = Sum.inl s' → t ≠ s → t ≠ s' →
      (∀ a, L (leafArc (Sum.inl a)) (leafArc (Sum.inr (s.1, s.2 + 1))) = 0) ∧
        L (leafArc (Sum.inr (t.1, t.2 + 1))) (leafArc (Sum.inr (s.1, s.2 + 1))) = 0 :=
    fun t s s' hs hts hts' => by
      obtain ⟨h₁, h₂⟩ := key t s 0 0 fun m' γ γ₀ hm' hγ hγ₀ => by
        rw [h.other s s' t hs hts hts' γ hγ, zero_zsmul, add_zero]
        exact (Finset.sum_eq_zero fun a _ => zero_zsmul _).symm
      exact ⟨fun a => (h₁ a).trans (mul_zero _), by rw [h₂, if_neg hts]; ring⟩
  refine ⟨fun a s => ?_, fun t s hne => ?_⟩
  · rcases hs : D.pair (Sum.inl s) with s' | l
    · obtain ⟨t, ht⟩ : ∃ t : Fin n × Fin 3, t ∉ ({s, s'} : Finset (Fin n × Fin 3)) := by
        by_contra! hall
        have h₁ := Finset.card_le_card (show Finset.univ ⊆ ({s, s'} : Finset (Fin n × Fin 3)) from
          fun t _ => hall t)
        have h₂ : ({s, s'} : Finset (Fin n × Fin 3)).card ≤ 2 := Finset.card_le_two
        have h₃ := s.1.pos
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h₁
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      rw [(hother t s s' hs ht.1 ht.2).1 a, if_neg (by simp [wiringPartner, hs])]
    · rw [(hleg s s l l hs hs).1 a]
      simp [wiringPartner, hs, eq_comm, mul_ite]
  · rcases hs : D.pair (Sum.inl s) with s' | l
    · by_cases ht : t = s'
      · subst ht
        rw [(key t s 0 ε fun m' γ γ₀ hm' hγ hγ₀ => by
          rw [h.edge s t hs γ γ₀ hγ hγ₀]
          exact ((congrArg (· + _) (Finset.sum_eq_zero fun a _ => zero_zsmul _)).trans
            (zero_add _)).symm).2, if_neg hne, if_pos (by simp [wiringPartner, hs])]
        ring
      · rw [(hother t s s' hs hne ht).2, if_neg (by simpa [wiringPartner, hs] using Ne.symm ht)]
    · rw [if_neg (by simp [wiringPartner, hs])]
      rcases ht : D.pair (Sum.inl t) with t' | l'
      · rw [← hsymm.apply, (hother s t t' ht hne.symm ?_).2]
        rintro rfl
        rw [← ht, D.pair_pair] at hs
        exact Sum.inl_ne_inr hs
      · rw [(hleg t s l l' hs ht).2, if_neg hne, mul_zero, add_zero, mul_zero]

/-- In the factorisation of surgeries along flat models a new handle has the meridian of its leaf as
meridian and the parallel of its leaf, run backwards, as longitude. -/
theorem leafFactors : LeafFactors (fun _ => 1) (fun _ => -1) fun _ => 0 := fun M hM P J hJ => by
  obtain ⟨R, hR, ι, hι, hS, h⟩ := exists_leafFactor M hM P J hJ
  refine ⟨R, hR, ι, hι, hS, fun s₀ ι' hι' => ⟨(h s₀ ι' hι').1, fun v i γm γp hm hp => ?_⟩⟩
  simpa using (h s₀ ι' hι').2 v i γm γp hm hp

/-- **The value of a bracket of flat models with the classes of a diagram.**  It starts with the
diagram, up to a sign for each trivalent vertex, chosen once for all, and the sign `-ε` for each edge
between two of them: it is `1` if the leaves at an edge have the linking number `1`. -/
theorem exists_value_of_isLeafBracket :
    ∃ σ : ℤˣ, ∀ {Φ : CompletedChordAlgebra ℚ (Fin 3)}, IsAssociator ℚ Φ → IsGroupLike Φ →
      ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ {M₀ : LagrangianClass g f} {z : yGraphClass M₀ → topSubstantial ℚ g f},
        (∀ c, IsLMOValue Φ w v c.1.1 (z c)) →
      ∀ {n m : ℕ} {D : Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f},
        DiagramSpace.IsSubstantial univ D col → D.LegsOnVertices →
      ∀ {ε : ℤˣ} {M : Cobordism g f}, M.IsLagrangian → ∀ {P : M.InteriorPiece}
        {x : yGraphClass M₀ →₀ ℚ}, IsLeafBracket ε M₀ D col P x →
        Finsupp.linearCombination ℚ (fun c => JacobiSeries.iDegreePart ℚ _ n
            (JacobiSeries.yPart ℚ _ (z c).1)) x =
          ((σ ^ n * (-ε) ^ ((3 * n - m) / 2) : ℤˣ) : ℤ) • JacobiSeries.ofDiagram ℚ D col := by
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_isAssociator_isGroupLike_rat
  obtain ⟨c, hc⟩ := exists_pairValue_standard Ψ hΨ hΨ'
  obtain ⟨hex, -, -, -⟩ := lmoValueLaws hΨ hΨ'
  obtain ⟨yE, hyE⟩ := hex (w := tripleWord) (v := 1) rfl rfl pairE
  obtain ⟨yY, hyY⟩ := hex (w := tripleWord) (v := 1) rfl rfl pairY
  refine ⟨c, ?_⟩
  intro Φ hΦ hΦ' g f w v hw hv M₀ z hz n m D col hD hleg ε M hM P x hx
  obtain ⟨R, L, hR, rfl, hRL, -, harc, hedge⟩ :=
    hx.exists_wiring leafFactors linkingCalculus hM
  simpa using linearCombination_pairBracket (μ := fun _ => 1) (lam := fun _ => 1) (σ₀ := 1)
    (τ := -ε) (fun i => rfl) hΦ hΦ' (fun zE zY hzE hzY =>
      (iDegreePart_pairValue_eq hΦ hΦ' hΨ hΨ' hzE hzY hyE hyY).trans (hc yE yY hyE hyY))
    hw hv hz hD hleg hR hRL (fun a s => (harc a s).trans (by simp))
    fun t s h => (hedge t s h).trans (by simp)

end FurtherTheorems.LMOFunctor

end
