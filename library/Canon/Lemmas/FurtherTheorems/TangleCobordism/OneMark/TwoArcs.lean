import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedMorphism
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ErasedMark
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.Class
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.TangleAdding

/-!
# A mark between two arcs

A mark of a marked tangle diagram that lies between two arcs can be erased together with either of
them.  If one of the two maps, tensored with the identity outside, induces a multiple of the
identity of link homology, so does the other: the section of the one map, followed by the other, is
an endomorphism of the arc that remains.

## Main results

* `FurtherTheorems.TangleCobordism.exists_ne_zero_induces_smul_id`: maps with a section.
* `FurtherTheorems.TangleCobordism.exists_induces_smul_id_of_erase`: the two maps.
-/

noncomputable section

open KhovanovRozansky KhovanovRozansky.DiscMatching FurtherTheorems.TangleMovie
open scoped DirectSum

namespace FurtherTheorems.TangleCobordism

variable {X : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {m m' : LinkMarking X}

/-- If a morphism of marked complexes of one diagram induces a multiple of the identity and has a
section that is a morphism, both induce nonzero multiples of the identity. -/
theorem exists_ne_zero_induces_smul_id (hm : ∀ l, 0 < m.loopMarks l)
    (hm' : ∀ l, 0 < m'.loopMarks l) {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    {g : m'.Chain n →ₗ[ℚ] m.Chain n} {c : ℚ}
    (hf : Induces (X := X) (Y := X) ⟨m, m', ⊥, ⊥⟩ n 0 0 0 f (c • LinearMap.id))
    (hg : m'.IsChainMap n m 0 0 0 g) (h : f ∘ₗ g = LinearMap.id) : ∃ k : ℚ, k ≠ 0 ∧
      Induces (X := X) (Y := X) ⟨m, m', ⊥, ⊥⟩ n 0 0 0 f (k • LinearMap.id) ∧
        Induces (X := X) (Y := X) ⟨m', m, ⊥, ⊥⟩ n 0 0 0 g (k⁻¹ • LinearMap.id) := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_induces (X := X) (Y := X) (L := ⟨m', m, ⊥, ⊥⟩) hm' hm hg
  have e₁ := induces_comp (P'' := ⊥) (M'' := ⊥) hφ hf (by rw [h, add_zero]; exact isChainMap_id)
  rw [add_zero (0 : ZMod 2), h] at e₁
  have e₂ : c • φ = LinearMap.id := by
    rw [← Induces.eq hm' e₁ induces_id, LinearMap.smul_comp, LinearMap.id_comp]
  by_cases hc : c = 0
  · have h0 : ∀ ψ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2),
        ψ = (1 : ℚ) • LinearMap.id := fun ψ => by
      rw [← LinearMap.comp_id ψ, ← e₂, hc, zero_smul, LinearMap.comp_zero, smul_zero]
    exact ⟨1, one_ne_zero, h0 _ ▸ hf, inv_one (G := ℚ).symm ▸ h0 φ ▸ hφ⟩
  · refine ⟨c, hc, hf, ?_⟩
    rwa [← e₂, smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {D₀ D D' : MarkedCode ε} {c : ClosureDatum D₀ D m}
  {c' : ClosureDatum D₀ D' m'} {E E' : ErasedArc D D'} {γ₀ : D'.Index n} {y : D.Mark}

/-- **A mark between two arcs** can be erased together with either of them. -/
theorem exists_induces_smul_id_of_erase (h₀ : ∀ l, 0 < D₀.marking.loopMarks l)
    (h' : ∀ l, 0 < D'.marking.loopMarks l) (hm : ∀ l, 0 < m.loopMarks l)
    (hm' : ∀ l, 0 < m'.loopMarks l) (hD' : ∀ r s : D'.Position, D'.ends r = D'.ends s → r = s)
    (hy : y = (D.arcs.get E.arc).1 ∨ y = (D.arcs.get E.arc).2)
    (hy' : y = (D.arcs.get E'.arc).1 ∨ y = (D.arcs.get E'.arc).2)
    (hb : ∀ p, D.marking.boundaryMark _ p ≠ y) (hE : ∀ z ≠ y, E.mark z = E'.mark z)
    (hne : E.arc ≠ E'.arc)
    (hends : ∀ r, y ∈ D.ends r → r = .inr (.inl E.arc) ∨ r = .inr (.inl E'.arc))
    {F F' : m.Chain n →ₗ[ℚ] m'.Chain n} (hF : c.Extends c' (E.erase γ₀) F)
    (hF' : c.Extends c' (E'.erase γ₀) F') {k : ℚ}
    (hk : Induces (X := X) (Y := X) ⟨m, m', ⊥, ⊥⟩ n 0 0 0 F' (k • LinearMap.id)) :
    ∃ k : ℚ, Induces (X := X) (Y := X) ⟨m, m', ⊥, ⊥⟩ n 0 0 0 F (k • LinearMap.id) := by
  obtain ⟨g, hg, hg'⟩ := E'.exists_isInsideMap_erase_comp hD' γ₀ hy' hb
  obtain ⟨σ, hσ⟩ := E'.exists_section hy'
  have hQ : IsMarkMatching fun (x : D'.Mark) (z : D.Mark) => z ≠ y ∧ E'.mark z = x :=
    ⟨fun x z z' h h' => ((hσ x z).2 h).symm.trans ((hσ x z').2 h'),
      fun _ _ _ h h' => h.2.symm.trans h'.2, fun q => ⟨hb q, E'.mark_boundaryMark q⟩⟩
  obtain ⟨G, hG⟩ := c'.exists_extends c g (isMorphism_of_isInsideMap hQ hg).linear
  have hM := matchesInside_matchMarks (c := c') (c' := c) hQ h₀
  have hM' := hM.symm
  rw [← MatchesInside.areOutside_flip] at hM'
  have hf := E.isInsideMap_erase hD' γ₀ hy
  rw [funext fun z => funext fun x => propext (and_congr_right fun hz => by rw [hE z hz] :
    z ≠ y ∧ E.mark z = x ↔ z ≠ y ∧ E'.mark z = x)] at hf
  have he : (0 : ZMod 2) = 0 + D.code.numCrossings + D'.code.numCrossings := by
    rw [zero_add, E.numCrossings_eq, CharTwo.add_self_eq_zero]
  have hG' := hM.isInsideMap_of_extends hG hg (he.trans (add_right_comm _ _ _))
  have hF₁ := hM'.isInsideMap_of_extends hF hf he
  obtain ⟨k, hk₀, -, hk⟩ := exists_ne_zero_induces_smul_id hm hm' hk hG'.isChainMap
    (ClosureDatum.Extends.unique c' c' (hg' ▸ hF'.comp hG) (ClosureDatum.extends_id c'))
  obtain ⟨φ, hφ, -⟩ := existsUnique_induces (X := X) (Y := X) (L := ⟨m, m', ⊥, ⊥⟩) hm hm'
    hF₁.isChainMap
  -- the arc that remains of the two
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, E'.factor.symm (.inr s₀) = .inr (.inl E.arc) := by
    obtain ⟨_ | s, hs⟩ := E'.factor.symm.surjective (.inr (.inl E.arc))
    · rw [E'.factor_symm_inl] at hs
      exact absurd (Sum.inl.inj (Sum.inr.inj hs)).symm hne
    · exact ⟨s, hs⟩
  have hs₁ := (E'.kind_symm s₀).symm.trans (congrArg _ hs₀)
  obtain _ | j | _ := s₀
  · exact absurd hs₁ Sum.inl_ne_inr
  swap
  · exact absurd (Sum.inr.inj hs₁) Sum.inr_ne_inl
  obtain ⟨i, hi, -⟩ := c'.exists_linkArc j
  have h₁ : ∀ r r', r' ∈ matchEnds (c'.matchMarks c hQ) r → m'.kind r = m.kind r' := by
    intro r r' hr
    obtain ⟨s, rfl, rfl⟩ | ⟨s, s', rfl, rfl, hs⟩ := hM.factor_cases hr
    · rw [c.kind₀, c'.kind₀]
    · obtain ⟨rfl, -⟩ := E'.eq_of_areOutside (fun x => ((hσ x _).1 rfl).2) hD'
        ⟨hs.1, hs.2.imp fun x z => (hσ x z).2⟩
      rw [c.kind₁, c'.kind₁, E'.kind_symm]
  have h₂ : ∀ x, c'.matchMarks c hQ x ≠ none := by
    intro x
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := c'.exists_mark x
    · exact Option.ne_none_iff_exists'.2 ⟨_, hM.mark₀ z⟩
    · exact Option.ne_none_iff_exists'.2 ⟨_, (hM.mark₁ z _).2 ((hσ z _).1 rfl)⟩
  have h₃ : ∀ r, r ≠ .inr (.inl i) → matchEnds (c'.matchMarks c hQ) r ≠ none := by
    intro r hr
    obtain ⟨s | s, rfl⟩ := c'.factor.symm.surjective r
    · exact Option.ne_none_iff_exists'.2 ⟨_, hM.factor₀ s⟩
    · refine Option.ne_none_iff_exists'.2 ⟨_, (hM.factor₁ s (E'.factor.symm (.inr s))).2 ?_⟩
      rw [TangleMovie.AreOutside, E'.ends_eq, List.forall₂_map_left_iff, List.forall₂_same]
      refine ⟨E'.ends_eq s ▸ ends_ne_nil h' s, fun z hz => ⟨?_, rfl⟩⟩
      rintro rfl
      rcases hends _ hz with e | e
      · exact hr (by rw [Sum.inr_injective (E'.factor.symm.injective (e.trans hs₀.symm)), hi])
      · exact E'.factor_symm_inr_ne s e
  obtain ⟨k', rfl⟩ :=
    exists_eq_smul_id_of_isInsideMap_symm hm' h₁ h₂ h₃ hG' (inv_ne_zero hk₀) hk hF₁ hφ
  exact ⟨k', hφ⟩

end FurtherTheorems.TangleCobordism
