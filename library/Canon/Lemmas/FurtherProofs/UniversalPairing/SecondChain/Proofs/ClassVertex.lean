/-
Seifert vertices of a part are the vertices of fibre classes.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Charts
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.VertexTypes

/-!
# The vertex of a fibre class

Let a group act on a tree of tori and map injectively to a group that acts on another tree.  If the
group of a Seifert vertex is carried onto that of a vertex of the other tree, and its edges to the
edges there, then this vertex is that of the class of its fibre.

## Main results

* `UniversalPairing.IsPieceVertex.isClassVertex`
-/

open Function MulAction LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

/-- A whole group has no boundary tori. -/
theorem boundaryFlats_top (H : Type*) [Group H] : boundaryFlats (⊤ : Subgroup H) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun F ⟨hF, _, h⟩ => ?_
  have hcomm : ∀ a ∈ F, ∀ b ∈ F, Commute a b := fun a ha b hb => hF.centralizer_eq.ge hb a ha
  rcases h with ⟨K, hK, hKF⟩ | h
  · rw [top_inf_eq] at hKF
    subst hKF
    rcases hK with hK | ⟨d, hd, rfl⟩
    · have : Subsingleton K := ⟨fun a b => Subtype.ext (by
        have key : ∀ a ∈ K, a = 1 := fun a ha => hK.eq_one a ⟨ha, fun k hk => .inl (by
          rw [(hcomm k hk a ha).eq, mul_inv_cancel_right])⟩
        rw [key a a.2, key b b.2])⟩
      exact hF.not_isCyclic inferInstance
    · obtain ⟨a, ha, b, hb, hab⟩ := hd.isLarge.exists_not_commute
      exact hab (hcomm _ (mul_mem ha ha) _ (mul_mem hb hb))
  · exact h le_top

variable {X Γ V V' : Type} [Group X] [Group Γ] [MulAction X V] [MulAction Γ V']
  {T : SimpleGraph V} {T' : SimpleGraph V'} {v : V} {v' : V'} {t : X} {f : X →* Γ}

/-- **A Seifert vertex that is carried to a vertex of another tree**, with its edges, is the vertex
of its fibre class. -/
theorem IsPieceVertex.isClassVertex (hT' : IsPieceVertex Γ T' v') (hf : Injective f)
    (hv : IsSeifertVertex T v t) (hv' : (stabilizer X v).map f = stabilizer Γ v')
    (hedge : ∀ F : Subgroup Γ, (∃ a, T.Adj v a ∧ (stabilizer X v ⊓ stabilizer X a).map f = F) ↔
      ∃ w, T'.Adj v' w ∧ stabilizer Γ v' ⊓ stabilizer Γ w = F) :
    IsClassVertex T v f (.mk (f t)) := by
  obtain ⟨ε, g, r, n, α, β, e, -, hL, -, rfl, -⟩ := hv.exists_chart
  let f₀ : stabilizer X v →* Γ := f.comp (stabilizer X v).subtype
  have hf₀ : Injective f₀ := hf.comp Subtype.val_injective
  have hr : f₀.range = stabilizer Γ v' := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, hv']
  let d : PowerClass (stabilizer X v) := (PowerClass.mk fibre).map e.symm.toMonoidHom
  have hd : IsFibreClass d :=
    (isFibreClass_map_equiv_iff e.symm).2 ((isFibreClass_iff_of_bordered hL).2 rfl)
  have hd' : stabilizer (stabilizer X v) d = ⊤ := by
    rw [PowerClass.stabilizer_map_equiv, stabilizer_mk_fibre, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 e.symm.surjective]
  have hc : stabilizer Γ (PowerClass.mk (f (e.symm fibre))) =
      (⊤ : Subgroup (stabilizer X v)).map f₀ := hd' ▸ hT'.stabilizer_map hf₀ hr hd
  refine ⟨by rw [hc, ← MonoidHom.range_eq_map, hr, hv'], fun {F} => ?_⟩
  rw [hedge, hc]
  constructor
  · intro hF
    obtain ⟨F, rfl⟩ : ∃ F₀ : Subgroup (stabilizer X v), F₀.map f₀ = F :=
      ⟨_, Subgroup.map_comap_eq_self (hF.2.1.trans (Subgroup.map_le_range f₀ _))⟩
    rw [hT'.map_mem_boundaryFlats_iff hf₀ hr, boundaryFlats_top] at hF
    obtain ⟨⟨w, hw, h⟩, -⟩ := hF.resolve_left id
    exact ⟨w, hw, h.symm⟩
  · rintro ⟨w, hw, rfl⟩
    rw [← MonoidHom.range_eq_map, hr]
    exact hT'.edge_mem w hw

end UniversalPairing
